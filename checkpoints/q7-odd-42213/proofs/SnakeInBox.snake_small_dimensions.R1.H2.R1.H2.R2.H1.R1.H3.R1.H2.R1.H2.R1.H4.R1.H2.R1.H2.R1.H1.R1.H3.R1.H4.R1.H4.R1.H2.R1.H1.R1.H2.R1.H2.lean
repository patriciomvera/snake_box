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
private def s1970206 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 92919941079177) (lf 1810629) (lf 1148555359906676926)) (node (lf 25840603766799) (lf 106114751766697) (lf 598041) (lf 3440961)) (node (lf 118209782145159) (lf 864792845495894168) (lf 9076870067985174806694) (lf 10201096216)) (node (lf 123708011454623) (lf 9371806279240076607646) (lf 2007219) (lf 117659958689846))) (node (node (lf 11074117765) (lf 8560118009301034107016) (lf 132505178546321) (lf 14167666970339222224960)) (node (lf 14161240211) (lf 3959873587) (lf 1826911) (lf 3490135)) (node (lf 828750302635278472) (lf 68723839311925) (lf 68727060930661) (lf 117658213859356)) (node (lf 811043) (lf 869298094524989600) (lf 958517) (lf 13422362691))) (node (node (lf 13356032135) (lf 11611185293) (lf 134705007206597) (lf 3473689)) (node (lf 86321931657349) (lf 9002857885867424759972) (lf 123709957996704) (lf 3178861)) (node (lf 103914654638235) (lf 139100905971885) (lf 69826438291535) (lf 13422362659)) (node (lf 810742502202318980) (lf 15369674949) (lf 16577781975) (lf 123159530176596))) (node (node (lf 92919001325701) (lf 16040452263) (lf 1108007568553951430) (lf 3391789)) (node (lf 30238650327047) (lf 9076626847213796245654) (lf 9003056068993060733092) (lf 83572547584016)) (node (lf 122608365609119) (lf 106115691405471) (lf 132507191877809) (lf 138549740404776)) (node (lf 127005875314855) (lf 40136939708425) (lf 8389500989) (lf 15033262176)))) (node (node (node (lf 9798992004) (lf 128105521160359) (lf 1810573) (lf 8523849825)) (node (lf 97317584773257) (lf 132504104607917) (lf 68725718605853) (lf 3227973)) (node (lf 1253401) (lf 8254906427) (lf 128108608430249) (lf 123155503644696)) (node (lf 106113677893777) (lf 106115691421857) (lf 2023603) (lf 139650191573046))) (node (node (lf 7231862348606289805445) (lf 1532079) (lf 5704933395) (lf 3252619)) (node (lf 46731190509587) (lf 12550856883) (lf 140202699579551) (lf 3318163)) (node (lf 50029859676187) (lf 106115557187741) (lf 139104396091621) (lf 10603487262)) (node (lf 55528088969221) (lf 811075) (lf 7852564533) (lf 15301640259))) (node (node (lf 13745036271621) (lf 1433647) (lf 990909030104334484) (lf 3490079)) (node (lf 117108257235077) (lf 9002857885867424645268) (lf 15436906723) (lf 3359091)) (node (lf 103914654638229) (lf 9298023808194401632412) (lf 132507192058031) (lf 15301640227)) (node (lf 1026919682631049348) (lf 1630279) (lf 8523849851) (lf 131955623329876))) (node (node (lf 110512261177481) (lf 8781505959783715618958) (lf 1108007568553853078) (lf 3391797)) (node (lf 118207768879251) (lf 101717107974313) (lf 61029808136231) (lf 116557896908816)) (node (lf 18144022470681) (lf 140200686117047) (lf 1085498367919390896) (lf 109963242962996)) (node (lf 127005338427527) (lf 114912455614601) (lf 1139548160517701820) (lf 138553766936676)))) (node (node (node (lf 4630618117) (lf 128104447385737) (lf 15101206729) (lf 1040449)) (node (lf 1812127763) (lf 132504104607889) (lf 123709890928797) (lf 3195211)) (node (lf 101715631349911) (lf 16845873339) (lf 132506789159081) (lf 131951596797976)) (node (lf 123708011454617) (lf 106115557171361) (lf 1859795) (lf 117660629778496))) (node (node (lf 4764917767) (lf 7315267629) (lf 14295916691) (lf 3416479)) (node (lf 46732801155093) (lf 11363464594523139899412) (lf 1843297) (lf 3457381)) (node (lf 102265185861787) (lf 139100906021021) (lf 139104396091565) (lf 117658348077086)) (node (lf 95119098552453) (lf 55531042021381) (lf 16980549813) (lf 17046683715))) (node (node (lf 79791760533807327459983364) (lf 4228243495) (lf 1098999269653250196) (lf 3457321)) (node (lf 6641530511650192507012) (lf 1396146124410372118) (lf 13134604253569890156580) (lf 3252619)) (node (lf 8117414157133615890572) (lf 69823350956087) (lf 139654017630382) (lf 17046683683)) (node (lf 30239321546759) (lf 127008023060679) (lf 17114833147) (lf 125358687682646))) (node (node (lf 7379454313395251101828) (lf 35737416572945) (lf 712777) (lf 3522869)) (node (lf 100615582834823) (lf 101717107875993) (lf 1612349146650951718) (lf 139647641436176)) (node (lf 35736342749201) (lf 105015911309471) (lf 1007667) (lf 125356405981236)) (node (lf 1035923583082487942) (lf 936859236700815496) (lf 8523735103) (lf 17046683755)))) (node (node (node (lf 10000343173) (lf 6789194545579406164104) (lf 15101206673) (lf 8389533761)) (node (lf 12013707411) (lf 1466419) (lf 16980353237) (lf 3342675)) (node (lf 101715631349897) (lf 9224227824150620029082) (lf 1080992019110232232) (lf 98966515908636)) (node (lf 8265006124671624773776) (lf 869299194305118384) (lf 2007157) (lf 12885778496))) (node (node (lf 10134610055) (lf 11879686309) (lf 6241820693) (lf 3178761)) (node (lf 99516071190675) (lf 11363716799950764670996) (lf 123709958095056) (lf 3424615)) (node (lf 85835946946058649289785356) (lf 106115557073053) (lf 16980484269) (lf 11274616867)) (node (lf 125905424130181) (lf 13490495621) (lf 1135041811574325428) (lf 131954818023496))) (node (node (lf 110511187370119) (lf 12819243183) (lf 12617996332616565440534) (lf 3195179)) (node (lf 1237015) (lf 135801968320663) (lf 128108474179749) (lf 3416479)) (node (lf 86441664369572614550798358) (lf 34638307647519) (lf 7584194609) (lf 116559507521576)) (node (lf 56628540137479) (lf 126457260597382) (lf 2072701) (lf 138552827412566))) (node (node (lf 10537279629) (lf 97318524493969) (lf 5704851481) (lf 3506487)) (node (lf 118209782145171) (lf 106115288604825) (lf 131407143297191) (lf 92369177608216)) (node (lf 106113677910173) (lf 140200551833759) (lf 2023669) (lf 105565330604086)) (node (lf 1333091880732508196) (lf 1486246157188972610) (lf 140203773386943) (lf 1333091880732508196))))) (node (node (node (node (lf 1106053) (lf 128104447402149) (lf 1941701) (lf 1148553160883421374)) (node (lf 95668115996815) (lf 97318390276241) (lf 12691792315561036808216) (lf 3473729)) (node (lf 6715326495144419672198) (lf 864792845361676440) (lf 128108608659657) (lf 109961363914776)) (node (lf 88521223381137) (lf 1581121) (lf 2056439) (lf 123157516910646))) (node (node (lf 11074183301) (lf 10994736881380318609442) (lf 132506252353681) (lf 3162371)) (node (lf 7748434236364146507923) (lf 12282405043) (lf 140202833862871) (lf 3539287)) (node (lf 828750302635262088) (lf 33538661785629) (lf 62129722662957) (lf 123155772080156)) (node (lf 1351717) (lf 565315) (lf 8389566565) (lf 14227767363))) (node (node (lf 7305658333200028598407) (lf 15906218149) (lf 121510330671253) (lf 3490073)) (node (lf 99516339658901) (lf 9002857885867424759956) (lf 123709823778976) (lf 3342701)) (node (lf 121506840682651) (lf 139100905971869) (lf 69826438291503) (lf 14227767331)) (node (lf 1026919682631073957) (lf 14295801989) (lf 16577781943) (lf 125358553464916))) (node (node (lf 110511187370117) (lf 12819226767) (lf 999917328870719638) (lf 3522861)) (node (lf 47832447049751) (lf 9076653869361651826838) (lf 9003074083391570215076) (lf 86871082516496)) (node (lf 122608365592719) (lf 140200686117051) (lf 1085498367919587536) (lf 139649252048936)) (node (lf 127004935774343) (lf 128106595147973) (lf 1139548161054703836) (lf 131956428636256)))) (node (node (node (lf 1089541) (lf 97318121808009) (lf 1941645) (lf 8523849793)) (node (lf 7674638247921714299016) (lf 132503030833297) (lf 68725718556701) (lf 3293509)) (node (lf 10330320810210796666888) (lf 12819341499) (lf 132506789388489) (lf 125354526933016)) (node (lf 123708011454621) (lf 106115691389105) (lf 2056419) (lf 12885450816))) (node (node (lf 1105927) (lf 12483674284) (lf 6107586579) (lf 3293443)) (node (lf 29139004497941) (lf 12282388627) (lf 123160269340830) (lf 3514795)) (node (lf 102814874558611) (lf 139101174472891) (lf 16175177957) (lf 105563719991326)) (node (lf 55528894341157) (lf 1613893) (lf 7852433461) (lf 15435874371))) (node (node (lf 22541666230281) (lf 3288719399) (lf 1098999269653364884) (lf 3375401)) (node (lf 117110136316053) (lf 1499191) (lf 1876069) (lf 3391859)) (node (lf 8117288054694580748428) (lf 9298010295745849426076) (lf 140203907735727) (lf 15435874339)) (node (lf 1368103) (lf 56630687948871) (lf 8389615707) (lf 138552693194836))) (node (node (lf 110512261243017) (lf 1450033) (lf 9076798001593970114710) (lf 3424565)) (node (lf 87421443301511) (lf 101717107974297) (lf 1612349146651181126) (lf 117657408552976)) (node (lf 18144022470673) (lf 106115691307167) (lf 1085498367650955440) (lf 116560312827956)) (node (lf 127005875298439) (lf 128106595147913) (lf 1139544861982818492) (lf 139653278580836)))) (node (node (node (lf 2483200005) (lf 101716705222793) (lf 16174948553) (lf 1024113)) (node (lf 82814444134824463330082835) (lf 7084346957107568115856) (lf 16980386013) (lf 3244363)) (node (lf 101715094462601) (lf 12819325083) (lf 1080992019110461640) (lf 138548666662936)) (node (lf 123708011454609) (lf 106115557105825) (lf 1859763) (lf 123158187999296))) (node (node (lf 10134560903) (lf 4094009381) (lf 14430134419) (lf 3514795)) (node (lf 29139004465157) (lf 11363716799950764785700) (lf 123710025212113) (lf 3539301)) (node (lf 102265051635858) (lf 106115557138605) (lf 16175177901) (lf 123155906297886)) (node (lf 125905692598437) (lf 11953868501719538221060) (lf 16443547861) (lf 116561655005256))) (node (node (lf 84122371432583) (lf 7449600047) (lf 1761367) (lf 3506473)) (node (lf 7822122132367603810436) (lf 1396149973036613654) (lf 107598678076771388835266596) (lf 3449251)) (node (lf 1302559) (lf 69823350956063) (lf 1974385) (lf 105564391079976)) (node (lf 56628540153895) (lf 118210990497927) (lf 16980598971) (lf 126458199326806))) (node (node (lf 1155085) (lf 62125695639569) (lf 712729) (lf 3359031)) (node (lf 118207768879239) (lf 106115288703145) (lf 13208364209366475784230) (lf 85772107743256)) (node (lf 53330676293663) (lf 140200551866551) (lf 811059) (lf 131953475846196)) (node (lf 1035927981128999046) (lf 1044945627757707400) (lf 14093884496544365527102) (lf 138554572243056)))) (node (node (node (lf 11074084997) (lf 8560118009301034123428) (lf 16174948497) (lf 925793)) (node (lf 14161191059) (lf 3691421747) (lf 14832803997) (lf 3473749)) (node (lf 720660063086346376) (lf 1548349) (lf 893035) (lf 105563585773596)) (node (lf 303139) (lf 869299194305118368) (lf 1024117) (lf 131954281152576))) (node (node (lf 11208351879) (lf 12685025453) (lf 5704818709) (lf 3358995)) (node (lf 117108257235091) (lf 103915996881045) (lf 1013431976714698912) (lf 3457383)) (node (lf 85837127663781805736280084) (lf 139101174472877) (lf 1135039063399366828) (lf 12080021539)) (node (lf 99517413499013) (lf 125908377215173) (lf 17114783975) (lf 138551887888456))) (node (node (lf 110512261111943) (lf 16040468655) (lf 122609976631495) (lf 3244331)) (node (lf 30238650343447) (lf 7010591510958326464662) (lf 9003074085041039229124) (lf 3383707)) (node (lf 86441664369572614550765582) (lf 69823216672815) (lf 132507192107241) (lf 117659019165736)) (node (lf 100617059377319) (lf 126458200121478) (lf 8389615725) (lf 139652339056726))) (node (node (lf 10537246853) (lf 132503030849705) (lf 696345) (lf 3522871)) (node (lf 100615985488007) (lf 864792845495992488) (lf 9076870068535266394310) (lf 98966247473176)) (node (lf 88521357598865) (lf 140200551768223) (lf 2056437) (lf 12214362166)) (node (lf 1333088032240467976) (lf 1712325) (lf 1148555360443678942) (lf 1333088032240467976))))) (node (node (node (node (lf 1204357) (lf 97318121824393) (lf 1613965) (lf 9408965512754617893054)) (node (lf 95668115988614) (lf 132503030833321) (lf 104576584825608357357961242) (lf 3547567)) (node (lf 7895918115861830975622) (lf 1531963) (lf 132506789404873) (lf 116558433779736)) (node (lf 106113677893785) (lf 11806208975238779502624) (lf 2023651) (lf 131953610063926))) (node (node (lf 13221666949) (lf 1433773) (lf 1728595) (lf 3187075)) (node (lf 1220629) (lf 12550840499) (lf 123710025162911) (lf 3178841)) (node (lf 17044376608787) (lf 68723570810909) (lf 68726792429613) (lf 138548935098396)) (node (lf 55528357437477) (lf 581699) (lf 8389566517) (lf 14362001475))) (node (node (lf 1122313) (lf 15906349229) (lf 134705007206549) (lf 3490077)) (node (lf 117108525703317) (lf 9002839869819446395028) (lf 1859683) (lf 3211631)) (node (lf 121506572230805) (lf 139100905906333) (lf 110621361578709332567638062) (lf 14362001443)) (node (lf 1026915284316102788) (lf 15369543813) (lf 16577650871) (lf 126458065109076))) (node (node (lf 110512261111941) (lf 16040583343) (lf 1108007568553951382) (lf 3178801)) (node (lf 87421443301523) (lf 9076653868811560468630) (lf 9003074085041038983332) (lf 9663963152)) (node (lf 8191210140627843072142) (lf 106115691372719) (lf 1085498367919587504) (lf 105565196386356)) (node (lf 100617059360903) (lf 110514274869385) (lf 1139548161054703804) (lf 138553498501216)))) (node (node (node (lf 1409359877) (lf 128104984289445) (lf 1062970472298741900) (lf 1040497)) (node (lf 7674638256168252833928) (lf 132504104607913) (lf 15101305045) (lf 3162439)) (node (lf 88520954929301) (lf 12685107379) (lf 132506789388457) (lf 126454038577176)) (node (lf 106113677861009) (lf 106115691389089) (lf 2056403) (lf 109964048269376))) (node (node (lf 4764803079) (lf 3288703013) (lf 102157552558725185994768402) (lf 3326211)) (node (lf 46731190542357) (lf 12550824083) (lf 139653010940062) (lf 3375461)) (node (lf 837756402579759250) (lf 103916399665309) (lf 132507057823917) (lf 10603749406)) (node (lf 55528894275589) (lf 55531042054213) (lf 16980549861) (lf 16107044931))) (node (node (lf 40133852274697) (lf 4228259887) (lf 1098995421161226388) (lf 3408169)) (node (lf 117108525670533) (lf 1396149973036711974) (lf 13134604257418382426180) (lf 3473779)) (node (lf 8117414157133615939732) (lf 1564735) (lf 140203773452463) (lf 16107044899)) (node (lf 30239724216359) (lf 56630687883271) (lf 8389615675) (lf 139652204838996))) (node (node (lf 6198790635083801870468) (lf 26941189333009) (lf 712789) (lf 3473717)) (node (lf 100615985504407) (lf 106115288719529) (lf 1612349146651181094) (lf 123154966773776)) (node (lf 35736342749213) (lf 140200686117039) (lf 1085497268139327664) (lf 117659824472116)) (node (lf 819750800968704134) (lf 128106595131529) (lf 2089087) (lf 138553901154406)))) (node (node (node (lf 4630683653) (lf 128104984289417) (lf 14027399313) (lf 1024097)) (node (lf 10134659219) (lf 8855234388183685070992) (lf 15101304989) (lf 3293515)) (node (lf 88520954912905) (lf 16845889723) (lf 1080992019110461608) (lf 139648178307096)) (node (lf 7084274890716363292816) (lf 106115288670369) (lf 1728691) (lf 125357211287616))) (node (node (lf 11208302727) (lf 7315365933) (lf 1744981) (lf 3547567)) (node (lf 46732801187861) (lf 11363716799950764785684) (lf 123710025212065) (lf 3359079)) (node (lf 102265185853586) (lf 106115557138589) (lf 16980484325) (lf 138549069316126)) (node (lf 99517145063557) (lf 14295834821) (lf 16443547829) (lf 117661166649416))) (node (node (lf 110510650499207) (lf 7449468943) (lf 6376054855) (lf 3522857)) (node (lf 7822230220957885309074) (lf 101717107859607) (lf 13134604257418382180388) (lf 3187075)) (node (lf 34636831121431) (lf 34638576148511) (lf 7584211053) (lf 11274838056)) (node (lf 56627600613383) (lf 127007083520135) (lf 17114816699) (lf 14362173526))) (node (node (lf 15944059559941) (lf 91882494649641645491191824) (lf 794709) (lf 3408183)) (node (lf 118209782161559) (lf 106115288703129) (lf 131407277777063) (lf 86871619387416)) (node (lf 18143888220177) (lf 140200551866527) (lf 679987) (lf 138550545711156)) (node (lf 1035927981531652230) (lf 1044949476249747592) (lf 140204578824415) (lf 139654083887216)))) (node (node (node (lf 13221568645) (lf 8560118005452542083208) (lf 132506252353737) (lf 925761)) (node (lf 10403111059) (lf 3959857203) (lf 139103053717661) (lf 3490133)) (node (lf 828750302635278484) (lf 33539064504349) (lf 909419) (lf 10469531676)) (node (lf 319523) (lf 869299194305052832) (lf 958565) (lf 138551351017536))) (node (node (lf 11208417415) (lf 15906250925) (lf 102762974726246480931749908) (lf 3375385)) (node (lf 117108525670547) (lf 134702322458773) (lf 123709958095008) (lf 3506535)) (node (lf 85837127663781805736280076) (lf 139101174472861) (lf 1957999) (lf 12214255651)) (node (lf 125906229502117) (lf 117111478853765) (lf 17114783959) (lf 139651399532616))) (node (node (lf 84122371432581) (lf 12819226791) (lf 122609976631447) (lf 3309867)) (node (lf 47832447000599) (lf 9076653869361651925158) (lf 9003074085041039229092) (lf 3441023)) (node (lf 88521357615255) (lf 69823216672799) (lf 132507192107185) (lf 123156577386536)) (node (lf 96218610196615) (lf 1646665) (lf 8389615677) (lf 125359358771296))) (node (node (lf 774704907479523460) (lf 106114751783057) (lf 794697) (lf 3375425)) (node (lf 118208171532423) (lf 864792845495992472) (lf 9076870068535266394278) (lf 100065759117336)) (node (lf 106113677910169) (lf 7084410014100092207262) (lf 2007267) (lf 109963377180726)) (node (lf 1333091880732508168) (lf 1810641) (lf 1148555360443678910) (lf 1333091880732508168))))) (node (node (node (node (lf 1204359) (lf 128104984289447) (lf 1941725) (lf 1040509)) (node (lf 26939175837705) (lf 106114751766673) (lf 1810525) (lf 3178821)) (node (lf 7896026205551422750854) (lf 4228358203) (lf 132506789404841) (lf 117657945423896)) (node (lf 123705863938201) (lf 106115691421873) (lf 2023635) (lf 138550679928886))) (node (node (lf 13221798021) (lf 1532077) (lf 6107603027) (lf 3227907)) (node (lf 29139004465171) (lf 12148170899) (lf 140202833862815) (lf 3391835)) (node (lf 32437673631771) (lf 106115557187765) (lf 13429788193594314407980) (lf 139648446742556)) (node (lf 55528894308389) (lf 680003) (lf 7852564565) (lf 15033172035))) (node (node (lf 22541129293831) (lf 8707709976289488437388) (lf 1098999269653364932) (lf 3522845)) (node (lf 99516071190661) (lf 9002857884217955877012) (lf 6913040483) (lf 3482023)) (node (lf 121508719730843) (lf 7084401006900703232156) (lf 140203907735783) (lf 15033172003)) (node (lf 1026919682362613892) (lf 125908377182341) (lf 2056315) (lf 14227955796))) (node (node (lf 110511187435657) (lf 16040452239) (lf 1108003719927611542) (lf 3375413)) (node (lf 100615582834835) (lf 106115288719541) (lf 1892455) (lf 105562780467216)) (node (lf 1318945) (lf 106115691372703) (lf 8892402629997261095088) (lf 12080144436)) (node (lf 127005875364007) (lf 128107132035271) (lf 1139548161054572732) (lf 139653010145376)))) (node (node (node (lf 4630585349) (lf 128105521160357) (lf 7449731143) (lf 1040481)) (node (lf 1543675923) (lf 132503030800529) (lf 139103322218709) (lf 3162443)) (node (lf 88520954929289) (lf 12685107355) (lf 128108474212521) (lf 10201423896)) (node (lf 123705863905425) (lf 106115691323553) (lf 2056371) (lf 116561118134336))) (node (node (lf 2617434119) (lf 4094042157) (lf 14430150867) (lf 3350935)) (node (lf 29138736029701) (lf 1482805) (lf 139652943757470) (lf 3391845)) (node (lf 86871888846994) (lf 139100906021045) (lf 16980517101) (lf 116558836432926)) (node (lf 99517413531813) (lf 55530236715013) (lf 16980549845) (lf 16912449603))) (node (node (lf 40134926016521) (lf 7449485359) (lf 9003002017000365523092) (lf 3424553)) (node (lf 117110136283269) (lf 1396149973036711958) (lf 13134604257418382426148) (lf 3539315)) (node (lf 8117414155484147122316) (lf 35738356211743) (lf 131957436235950) (lf 16912449571)) (node (lf 56628003282983) (lf 98530627489893313900199942) (lf 8255135803) (lf 123159664394326))) (node (node (lf 7379382255801213173892) (lf 26941055115281) (lf 794711) (lf 3506485)) (node (lf 118208171548823) (lf 106115288719513) (lf 1612345298024710182) (lf 138548129792016)) (node (lf 18144022437905) (lf 140200686117023) (lf 958515) (lf 123157382692916)) (node (lf 1035927981531660455) (lf 1044949476249747652) (lf 8523833407) (lf 139653412798566)))) (node (node (node (lf 9463472261) (lf 128105521160329) (lf 16175079633) (lf 1024065)) (node (lf 10403094675) (lf 8855301943827497320592) (lf 139103322218653) (lf 3342667)) (node (lf 101715631349909) (lf 16845856923) (lf 1049465172316979368) (lf 10469269532)) (node (lf 8264866511433774596240) (lf 7121298999747529801888) (lf 9224480056518695862450) (lf 126456722931776))) (node (node (lf 13355786375) (lf 90673421238059478307602444) (lf 5704933445) (lf 3383707)) (node (lf 86321931657363) (lf 11363716796102272647188) (lf 123710025113761) (lf 3408231)) (node (lf 1286173) (lf 139101174472885) (lf 139104127590573) (lf 139648580960286)) (node (lf 125906229469349) (lf 15369576645) (lf 16443416757) (lf 123158724870216))) (node (node (lf 92919001325703) (lf 11879702695) (lf 5839052823) (lf 3162411)) (node (lf 7822230220957683957892) (lf 105015642742935) (lf 130307766132901) (lf 3219847)) (node (lf 34636696870935) (lf 69823216705591) (lf 62129856946225) (lf 109962437656616)) (node (lf 56628540203047) (lf 127008023044231) (lf 139654890217658) (lf 131955757547606))) (node (node (lf 24740957921293) (lf 106114751783081) (lf 696393) (lf 3473719)) (node (lf 100615985488019) (lf 101716973658265) (lf 128108608413863) (lf 10200834072)) (node (lf 53330676293649) (lf 140200551833775) (lf 13651140117477859147826) (lf 139650057355316)) (node (lf 1384489) (lf 1044949476249731208) (lf 140204310388927) (lf 139654889193596)))) (node (node (node (lf 10000375941) (lf 8560118009301034123400) (lf 123709085524113) (lf 794689)) (node (lf 12013756563) (lf 3557187603) (lf 16980353181) (lf 3539285)) (node (lf 828746454143238280) (lf 35738221977629) (lf 1941613) (lf 116558702215196)) (node (lf 417827) (lf 869299194036617376) (lf 958549) (lf 139650862661696))) (node (node (lf 13355901063) (lf 12684992677) (lf 121510330785941) (lf 3408153)) (node (lf 117110136283283) (lf 6936804533563976614036) (lf 1013431976714698912) (lf 3539303)) (node (lf 85837127663781805736230924) (lf 103915996946589) (lf 69826572574823) (lf 12885426211)) (node (lf 125906229436549) (lf 125907571875973) (lf 17114783927) (lf 117661971955796))) (node (node (lf 110510650499205) (lf 11745419407) (lf 122609976533143) (lf 3326251)) (node (lf 30238650327059) (lf 9076653869361651925142) (lf 8707908163813707907236) (lf 3178881)) (node (lf 122606352326807) (lf 106115691405495) (lf 132507192074417) (lf 131952670539816)) (node (lf 100616656707719) (lf 4899528773) (lf 8389501021) (lf 126458870415456))) (node (node (lf 17043571204103) (lf 132504104607919) (lf 794649) (lf 3408193)) (node (lf 118209782210711) (lf 833265998702641304) (lf 9076843046387410583718) (lf 105563317338136)) (node (lf 123705863954585) (lf 9371810785588751483038) (lf 2007251) (lf 116560447045686)) (node (lf 1333091880732491784) (lf 1941713) (lf 1148555360443547838) (lf 1333091880732491784))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fe623e84750f65 0x1efc3fdc46f0f81 0x11d423687ce8ffb 0x162417147fd8ffa) (w 0x160416442db85b6 0xa8c16f42bf857e 0xd8c1b6822a85c7 0x1abe36c86ae86c7)) (q (w 0x17a62f5857b0bd1 0x17ae19a82f50585 0x13923ffc6db0ce5 0x13f226fc4df0afa) (w 0x17ea272c5890b26 0x4d2400c5870b1a 0x52e0a58151061e 0x1126228857f0891))) (q (q (w 0x178c228c58d0895 0xa6c16748038b5e 0x178a403c0e3100b 0x202e2d788098ba2) (w 0x3bc406c5bd08c9 0x118c2c38468901f 0x33c1de844c88c7 0x204e2c6857b1023)) (q (w 0x8aa40ac5830bc5 0x4821b0c36106d6 0x131c275436b82fa 0x20662e885e6902f) (w 0x19fa40dc0cb0895 0x5f4399481d8db2 0xbe4090881f8322 0x208e20e84b89043)))) (q (q (q (w 0x1c542db83371031 0x209638286ff0e26 0xcdc413c5b11031 0x18dc36485769053) (w 0x17441a085e68d93 0x19ae369866a9057 0x20863ae88210f25 0x20840c8817f0e55)) (q (w 0xf4c02148218242 0x20be3ff8666905b 0x20c62df837905bd 0x136a419c52909b5) (w 0x19cc16648358a1e 0x20de31b86668ce7 0x20761c2881d0cd1 0x20dc33948398562))) (q (q (w 0xf442334837856e 0x20f625284649077 0x179241fc3b5088d 0xf4c23448418ba2) (w 0x206a234c5bd0952 0xf4c231481b8b6e 0x10f2422c4a31087 0x1ffc33e443d8b3e)) (q (w 0x1a0433582b8908f 0x19ae41c83850ade 0x8aa41cc5890585 0xd8c3e648498502) (w 0x21361da84489097 0xada427c41d0985 0x15bc15848518536 0x14a42f442b18572))))) (q (q (q (q (w 0x16042c785e48573 0x214e065811e8adf 0x1daa319c6330c89 0x32c3e646458b5e) (w 0x16c432248558eee 0x1dcc06587c88c8b 0x1974354869490af 0xb8234ac22307f2)) (q (w 0xa9c161485983be 0xa341cc485b817e 0x217e1e9800890bb 0xe7a430c3370bcd) (w 0x197a431c17d06de 0x119a32fc2230c5e 0x10bc22548658afe 0x20de14d883690cf))) (q (q (w 0xb6a434c5bf05bd 0xd8c1cc486b83be 0x21be2b984d090db 0x21c61a185b10bcd) (w 0x203a439c5d30455 0x16bc225480f8952 0xfcc1fd83f490eb 0x21e611c822a90ef)) (q (w 0x17a243dc6d90cd1 0x21fe24f887d8a5e 0x1a7634e86ab0cdd 0x22440c3d308cd) (w 0x76c16d48838556 0x221e1b9822a910b 0x22263b781910ec9 0x222e3e081910f1d)))) (q (q (q (w 0x22363e781910f21 0x223e0c381850f25 0x12f2448c51f0bd1 0x1ad2449c17f091e) (w 0x225e35688958db6 0xb8244cc5290ac5 0x13ba44dc5870b2a 0xc7c335489d912e)) (q (w 0x228624984b8913f 0xb82451c5bf05c1 0x197411148a58532 0x16bc24788188cbb) (w 0x5fc25384c0914f 0x21c624b88709153 0xb82455c4030ac5 0x7842e183d51106))) (q (q (w 0x22b620084c29107 0x1c42457c5810bc5 0xa142b648b18c3a 0x18c433a48b38a62) (w 0x18c614d8669059e 0x48a45ac5a110a2 0x2245bc1850186 0x22ee07888b981ce)) (q (w 0x22f6288828d043d 0xe8245fc8bb0f11 0x2132460c185067a 0xd4416648c38936) (w 0x19a436c864c918b 0x116431a86a28cd3 0xeec27046a38cf6 0x23260d181f8918f)))))) (q (q (q (q (q (w 0x189a465c5d10bf5 0x432d88cd8da2 0x23461a0822a919f 0x2342327c6d30c9d) (w 0x233434948d1865e 0xb12466c3f90002 0xa6c15948d38376 0x235e14d82cc91ab)) (q (w 0xcc619883450455 0x28a316c62f0c59 0x8fc115462f854e 0xb8c16282c306e2) (w 0x1aac35043718546 0x23660d381f88d43 0x235a46dc2a90455 0xd7c1cd435186a2))) (q (q (w 0x15ac11e856291bb 0x23862ea822a91bf 0x2471c0ad0e31 0x19ca313c6290c4e) (w 0x95c1cc46298c6e 0xffc2b5463784ba 0x236c16f46738aca 0xa8c16048e583ce)) (q (w 0x23a618a859691cf 0x19ea32ac6350ca9 0x18d4338467b8c6a 0x19c646782228c6b) (w 0xfe232dc65b0445 0xc9c11546938d26 0xcfc196822a919f 0xcfe357864c865b)))) (q (q (q (w 0xada475c23f0585 0x238a476c5ab0162 0x36c16948e38162 0x1894311800091df) (w 0x189636386508c47 0x23b2328c3690bf9 0xc62476c19b033e 0xd3c16948f18552)) (q (w 0x23d62e885fc91e7 0x192a47bc3c709c1 0x127422548f98db6 0x23f6217846491f7) (w 0xb0c47fc333119d 0x8fc1a4490183ce 0x241641782b49207 0x7e2483c3ab0891))) (q (q (w 0x15cc26749098caa 0x97c042490b856e 0xb0c46988ce921b 0xe6c13e88fe919f) (w 0xa1c1b148d3873e 0xb02487c39b0742 0x8f42f2858f0472 0x49c09486949223)) (q (w 0xa242ad82469227 0x1b7636986dc922b 0x245e00280030209 0x3e448cc43308cd) (w 0x8e415f491b8b8a 0x13d42b6491d8742 0x128c2ff491f8ad2 0x8aa490c5c506d2))))) (q (q (q (q (w 0x17fa194c3290672 0x7141604923894e 0xe82492c227054a 0x10417049278316) (w 0x150c34a4929807e 0x9740f845438a82 0x24b601a81209257 0xb8416f89291255)) (q (w 0xb12495c0f508ce 0x24be06381230036 0xca2498c27f073d 0x24ce1cf83a106ca) (w 0x9fc115832911b9 0x130a46ec9330512 0x24de24989358822 0x1ae249cc51f0bc9))) (q (q (w 0xd822f9c5f30dba 0x1b761cd83a10512 0x130235dc6c70d75 0x23e435a493b894a) (w 0x95c07881f08d6b 0x19c247cc2dd05be 0x49c092807f0102 0x1fe0b5815902b6)) (q (w 0xda42fe84f505b9 0x119c27b82e08103 0x13de36386b082d7 0x1ac609080190239) (w 0xb14161830b1205 0x240e12b839e8d8f 0xd7c1b282890455 0xb7249ec39b0742)))) (q (q (q (w 0x181c389493f83ce 0x123c24b80d29283 0xd7c11549438bce 0x16fc1b482dc928b) (w 0x25261d584d0928f 0xafa4a5c60d0e21 0x1c424a6c0190036 0x250438a494f8c26)) (q (w 0x166c2cf87ca9283 0x254e29485e492a3 0x1eea4aac6070f95 0x181c3f449578c0e) (w 0x256e30387ec92b3 0x21e24aec6070f11 0x257e1d0887984b2 0xb2616182c9054a))) (q (q (w 0x11324b0c03709fd 0x7427049638196 0xe061c0839692cb 0xb121cbc58b0bf9) (w 0x258a4b3c57d0b26 0x17f24b4c5b7085e 0xffc261496b84b6 0x18b6316800092db)) (q (w 0x23fa4b7c4a308c5 0x240c16e497184fe 0xd7c43c490386ca 0x15ec2bc865092e7) (w 0x25d630387cc8ca3 0x1fda4bbc1eb05c1 0xd9447f49798c1a 0xdfa4bdc3a1073e))))))) (q (q (q (q (q (q (w 0x151c0f8437f8616 0x16fc2fe82dd0a96 0x221e1bb888692fb 0xb124bfc2290691) (w 0x17f24c0c5b5037e 0x98416e49838a7a 0xddc4c3c5fd130b 0xb824c4c5bf0ba2)) (q (w 0x262e15182e304ba 0x13b24c6c6070f39 0x170c49f498f898e 0xb8c4c5837e927f) (w 0x2646306879a86ff 0xb124c9c3d507e9 0x128c40648eb91d6 0x265e12b82da932b))) (q (q (w 0x13ba4ccc88705c5 0xdc41bf499b898e 0xdc615182c31316 0xb8a1bfc5bf1331) (w 0xe624ccc3690b7e 0x2624468499d91fe 0x23842fe499f8546 0x268e1dd81c49343)) (q (w 0x13424d2c2c5089a 0x9cc3e449a7912e 0x14141fa49a98dd2 0xd841cf49ab883a) (w 0xc06949ad8302 0x1b4c35c49af800e 0x1b4e247844a8d73 0x26c619d832b0455)))) (q (q (q (w 0xd2a4d9c6070ee9 0x23d24dac2250452 0xe7a4dbc9b104b6 0x4ea4cbc365132e) (w 0x11320aac15502ae 0xf544d549b9803a 0x17fc2a588e09357 0xd342ff49bb8c06)) (q (w 0x184430e87f4937b 0x185c30e87f2937f 0x270e20188029383 0x32c4e2c48f0892) (w 0x25ec4b8893c938f 0xccc14483a092f7 0x178c2c584e29393 0x8ac1ba85fe9397))) (q (q (w 0xb241cd437591c2 0x184c4bc42c9866e 0x18042c1860292f3 0xa8c15381068c03) (w 0xee01d890c8c07 0x17aa486c2e71331 0x146c29345eb8186 0x10b61d3842c8a4f)) (q (w 0x15121e7c3a5079d 0xe8c1d945458a3a 0x21462d088508767 0x11a2415c5b11055) (w 0xbd445b446981fa 0x231e2d988c6916f 0x258a47bc5b311ed 0x168441b49638b6e))))) (q (q (q (q (w 0x23ce07188f2906f 0x24424ccc5ad1395 0x170c47249118682 0x2062df808091cb) (w 0x22a1c51d0a85 0x18ec04940018c56 0x18ae32b82228127 0x8da111c6590445)) (q (w 0x198c11b463b8cc2 0x195e34783f8846f 0xfe232cc69107f1 0x1a6421643f98d2e) (w 0x12163538484885b 0x15da330c6cb0aed 0x1b342bb46638d9e 0x24e36d80928aef))) (q (q (w 0x121231dc6d90c75 0x1b6433044858db2 0x190e35586428cc3 0x191a324c6ab0c91) (w 0x1a1411b46478d0a 0x1a1636a868c846f 0x195a315c6d50c55 0x1b5c11146578daa)) (q (w 0x196636b86588447 0x1a2a344c6d10d11 0x1aa4000468b8d52 0x1a362d889108003) (w 0x26da347c8e505b5 0x17144954691870e 0x1a660d3890a8d2f 0xd3c40388470709)))) (q (q (q (w 0x69c43782b28d4f 0x1aae29788028d53 0x1644d546cb891e 0x10c41de80088d9b) (w 0x123c22584490d9f 0xc8439246d18b5e 0xeec1fb4321863e 0x71236ac41d0a16)) (q (w 0x1b5e16288eb0036 0x16a443d86af0d51 0x10741df83f68d53 0x170c27f46d98a16) (w 0x105c2b146db83c2 0x9142f348478a56 0x2396201844890df 0xb0a485c35d100d))) (q (q (w 0x175447589118692 0xa9c162492b8b1e 0x221c43449ab836e 0x107428883f4936f) (w 0x11b423887b29397 0x146c1188694939b 0x9941be49cf899e 0x27462e888cb0bfe)) (q (w 0xd4e1a9834f0f11 0xa8c4e9c1b50589 0x18443fb49d58b62 0x24aa4ecc61713af) (w 0x16743f4492b8af6 0x10c400449db8b36 0x16843b849dd9036 0x100c22347718b3a)))))) (q (q (q (q (q (w 0x16bc4f0c80b13bf 0x49404949e3891e 0xdcc43c4093853e 0x139410f821d05ba) (w 0x7842df85470a0e 0x21e61d584cc853f 0x201a353c31f0d4d 0x24161a7829b120a)) (q (w 0x26c4348836d073d 0x9f414389448d23 0xe7a143c3a10736 0x26c413e89e586ca) (w 0x1a441cd427d850e 0x1a4601182c0850f 0x8ac492c925054a 0xe841cd868d04b2))) (q (q (w 0x1a1c1d949e78592 0x10a421388cc8d0f 0x179c11e8872919b 0x75433848738bd2) (w 0x17442ff41cf839e 0xcdc2d889e693d3 0x8c12181c493cf 0x179c2c782c10586)) (q (w 0x249416149eb8bd2 0x16342334925854a 0x27be0e9898e93db 0x27c60ce819b03f1) (w 0x179a4f9c5bd13d1 0xdbc4f949f58ba6 0x74c27749f78952 0x2fc067800893f3)))) (q (q (q (w 0x27f620385e693f7 0xe724ffc499107d 0xb9c16f4a0186de 0x68426787489407) (w 0x36c1674a058336 0x210e07e8842940f 0x2202504c0a50895 0x16dc40840fd81fa)) (q (w 0x220629888409023 0x14f42b44a0b86c6 0x5e60bc8a00941b 0x146c32b86c10a4d) (w 0x9d431586648caf 0x149e118852684eb 0x199615182e70585 0xda41cc83331375))) (q (q (w 0x3e40044a0f85ce 0xb32509c1011423 0x66c0fd4a15849a 0xc42774a17833a) (w 0x93c125898e8063 0x16c419b8664849f 0xbe01780308ccb 0xde42de84a90bfd)) (q (w 0x151c2b540318ba2 0x286626384cc86f3 0x286e2d883371081 0xb9c2d8833711cd) (w 0x149c32f86c2943b 0x151c300451b8a36 0x1b0e2db87ca8cbf 0x1ebc3c588290f61))))) (q (q (q (q (w 0x28861e884fa943f 0x280a511c5470a0a 0x9c0044a038546 0x4e00981fa944b) (w 0x1b0a513c42f1075 0x171450146c38b62 0x28ae307879e9453 0x1f32516c60f0f79)) (q (w 0x9fc1154a2f8c1e 0x187c30a879c9463 0x28d606d82d09467 0x220251bc4010899) (w 0x2102440c5b10682 0x24941154a39880e 0x28f60e582e49477 0x28fe2a481e709f9))) (q (q (w 0xda450782891375 0xd941cc4a0f8b7e 0x2140454a4185ce 0x2fc47589a49487) (w 0x269640885b7054e 0x17141e9810108cd 0x291e1da83f0948b 0x28ea524c42f08d5)) (q (w 0xd8c4dd4a3b91a2 0x293635a81fc9497 0xa2413f83631341 0x134419f81fa9343) (w 0x283219fc4c703a6 0x103c2774a0d8a3e 0x103e0e984c713de 0x268428285470ce5)))) (q (q (q (w 0xf441fa4a4f8a8e 0x112a529c50514a3 0x295605f8a37946e 0xdd252bc5d30bc9) (w 0x22044f988cb04ca 0x296629885e486eb 0x1afa52dc22b11a2 0x297e1668a5d8cf6)) (q (w 0x13ba314c6290c95 0x293626381d3149a 0x298633c86430215 0xd8a518c2891461) (w 0x163c1624a639102 0x299e518839894cb 0x23fc1b1854d0c01 0x10bc4084a698666))) (q (q (w 0x29b61dc83f694d7 0xfba537c26b1499 0x1132538c3f5003a 0x1a441614a73817e) (w 0xf8c53980088d23 0x29d6535842f07a6 0x232c53bc2650a9d 0xcc1f84a7993e6)) (q (w 0x118c06c82d294f7 0xee420a83f094fb 0xc6c49c4a7f80be 0x2a062a585fc9273) (w 0x2a0e29784991015 0x2a162a5837b0bf9 0x299a35cc6b90d01 0x29d42304a67924a)))))))) (q (q (q (q (q (q (q (w 0x1b142a24a75885e 0x76c1bb82dc950f 0x2a2e0ed82dc9513 0x111a511c5bd1445) (w 0x27409a4a8d891a 0x2a461e8891a951f 0x2a4e03180c70245 0x24761b183331239)) (q (w 0x23d2164c5b10591 0x12d42f34a958b7e 0x2a662478448952f 0x1c254dc5290bc5) (w 0x2a7609080d7000e 0xa1e1b485bf050d 0xcac4d88a3113c9 0x170c4bb4a9f927a))) (q (q (w 0x2a8607a811c92ef 0x2a8e2dd85471341 0xf62552c6070ec1 0x3bc41e4aa7806e) (w 0x258601a8960907b 0x1d82554c52b0ad9 0x3d42324aab8c2a 0xe642ae8840955b)) (q (w 0x16bc557c54b1362 0x2abc47a4ab191ea 0x98427c81f0955f 0x17409144f98082) (w 0x3d444d84669567 0x2ade02c8008956b 0x14c0bd80eb0241 0x2aee1b1839a9573)))) (q (q (q (w 0x13640e24abd9392 0xcc0914abf804e 0xef44d14ac1823a 0x2b0e2db82c29347) (w 0x2612272c4e505b9 0x10bc233498584ca 0x268e4d18448958b 0x2abc4c484f50a9d)) (q (w 0x251c2df836911ea 0x2b1e5318aae89eb 0x2062564c03d03e1 0x2382565c33d093a) (w 0x221c30085ff130a 0x2b3e3098760959b 0xb12568c3bb088d 0x95c0f849a39346))) (q (q (w 0x239a56ac2db15a7 0x123c2f448e792e6 0x2b5e20e856c92e7 0x2b1213ec19304f9) (w 0x131c2674ad98202 0x2b7620e84c095b7 0x2b7e0ce819f0599 0x25161cc8a411289)) (q (w 0x112a520c3bd088d 0x2892570c447004a 0x2b8e15f82c3054e 0x1802572c0970011) (w 0x3245724ae78a96 0x2ba623a87a295cb 0x1e92575c1910979 0x11ec3d14aed88e6))))) (q (q (q (q (w 0x3341de844895df 0xad4055871c95e3 0x179c18d833d15e7 0x16742664af58f5e) (w 0xe8c28f85290f52 0x11dc3d04af78752 0x16ec2a385fa95f3 0x2bf630f878a95f7)) (q (w 0x1e9a57fc42f101d 0x2c0e3c58b018c3e 0x1ec2582c6170f5d 0x2c262de8b078c22) (w 0x24097807b0295 0x2c1c4ca809d0297 0x2c1a585cb09107a 0x61c097809d132a))) (q (q (w 0x2c26584883d1616 0x2c2e0c3817f025d 0x52c586c4a50979 0x52e58484331616) (w 0x2c2c0608b0d025d 0x52e0a580970012 0x1e8a510c5c11441 0x11c43d04b0988da)) (q (w 0x1ebc36587ac961b 0x2c0c57286170c3a 0x105c2614b0f8f16 0x1e945878b089623) (w 0x52e581878b0296 0x185c587c4930f5d 0x28404e84649627 0x128c2de84c11616)))) (q (q (q (w 0x1e8a58ac46d0f4a 0x2c5658a8b17891a 0x1a7615a869d0879 0x1e2c5818b130295) (w 0xad41928b0e8297 0x18d43b3829b1607 0x2438e869f018e 0x29404b8145087a)) (q (w 0x167c24383a3074e 0x1a7c31a8b02828b 0xe9c14d80b5087a 0x2c0e2cf84870746) (w 0x2c0c3b382f50735 0x1c74099830f0626 0x1e92581c4950322 0x2d415a4b0f88da))) (q (q (w 0x1ebc38e83251633 0x1a7c31a8493092a 0x1a7e14d87a30b3e 0x10f405a84950e39) (w 0x121c1d183a70d3e 0xbd408e469f8f46 0x2c0c04e869f0ece 0x5163d18191028a)) (q (w 0x1a7e18783350265 0x514581c4750f4d 0x16544b141458f46 0x2b9434f82c315c6) (w 0x47234fc2f50b6e 0x2b8e098896382fa 0x27c16185eb061e 0x16dc17a869f013a)))))) (q (q (q (q (q (w 0x16f4558409f95ca 0x186c3d887af0f5a 0x1e9434fc60f0c2a 0x4740c887a708de) (w 0x2ac604e8ae30626 0x2b8e3d386150f5d 0x2ac65588491093a 0x4ba58dc5291081)) (q (w 0x1e8258ec18502fa 0x24091847100c6 0x5145728ab1163a 0x2b8a58fc14b0ef6) (w 0x113409785af0922 0x48c358801d01de 0x2c7458f87a5085e 0x5145728ab10012))) (q (q (w 0x119a00ec77b0296 0x69c2684ab18b82 0x2c7e2d083a90746 0x26543d786070f61) (w 0x27423e87a7091e 0xf1c1dd80090f42 0x10bc57285b3089a 0x12643d74b21828a)) (q (w 0x1b2415985dd1647 0x2c7c35986ad0c6a 0xe9c59087a9034e 0x1d9c2d0829b0752) (w 0x1d543bd8145013e 0x760a5801d05f2 0x181c3d883fd1629 0x177612181c0813f)))) (q (q (q (w 0x1e9c247809f0f5d 0x51400e87a508de 0x17a200ec14b0ef6 0x1ac08f409f867a) (w 0x1e8c0c88b02828b 0x20ee2e0883a9607 0x2c561d483a513f1 0x1e82590c4a30979)) (q (w 0x11d423b87a7126a 0x2c443d34b25803a 0x1ebc30986150f5a 0x10bc22585af164f) (w 0x1e8a594c01d15ca 0x1eba592cb29164a 0x11d430a87a310ea 0x2c743d380970142))) (q (q (w 0x740a58b250322 0x1e84572884c8297 0x1e9423684710f46 0x1eb200ec01d0296) (w 0x183c30d87b11636 0x2b9623f87a68297 0x1e9258dc3bb0899 0x11cc3d187a114d6)) (q (w 0x2c96004847b0902 0x1e8c2db848d0895 0x28423f847b0f4e 0x2ca600e8701164a) (w 0x1c0459480971649 0x248c3d84b25803a 0x1ebc30a86070f4e 0x4bc06a83130b5e))))) (q (q (q (q (w 0x15ec2bc80970266 0x2cae0668aee9653 0xfca594c7011652 0xa3417f4b2d87a2) (w 0x1ec40c08a010736 0x185430387ad0f4e 0x12642f34b2f8c26 0xc5c1898b2f0f5e)) (q (w 0x4cc09780d5061e 0x2ca404b87011656 0x2c9400e80970012 0x51c0a08b2681ab) (w 0x12445884147867a 0x18543d687a70316 0x11442f343178c26 0xc5c3d785af093a))) (q (q (w 0x18d457a4147828e 0x112c57b858d0d66 0x168414d848f1006 0xc5e3d685af0bb2) (w 0x2b92228c36311e9 0x27143d34317862e 0x133218bc3170c36 0x19b436484f70bb6)) (q (w 0x1ebc19282b50cce 0x51c38e80ab062e 0x1c041d483a3074e 0x16843bd829b003a) (w 0x3543d48b250ece 0x35600e870115de 0xcf44d88a850261 0x17442de814b061e)))) (q (q (q (w 0x1ebc3d887ad0b5a 0x51e30a860f0c36 0x16b42e8833b0bc9 0x11ac56e83d88297) (w 0x4d4547818b0142 0x17ec1b785470262 0xc5e25185bd0bfe 0xe7406d834d059d)) (q (w 0x5e60bc818b0e5a 0x5e4098836f165d 0x1dec3b3829b0e02 0xc6c19c8af282f3) (w 0x1b2433a866702f2 0x1ebc18b85c70cc2 0x89c144852d0296 0xe9c2de84a31496))) (q (q (w 0xa6c00e87010752 0x2c943b385a10ef6 0x5e606a81470f4e 0xc5e294897315dd) (w 0xbfc133850d108d 0x26b4252818102ca 0x4cc098809d06c2 0xcf419d89b11462)) (q (w 0x181c3d78317061e 0x7438081790f62 0x3540a387a7164a 0x52e29b814a82f3) (w 0x16f425185ff06c6 0x18343d787b10ba2 0x1e9c0bc87ad0c26 0x1c0457680d5028e))))))) (q (q (q (q (q (q (w 0x2c143c540d5803a 0x16bc369414781aa 0x1e9c23d87a302f3 0x1c0404b80a10c3e) (w 0x51c06a878b003a 0x16bc2478a40812f 0x1e8c3d087a5085e 0x2423d848108e6)) (q (w 0xc5e29785e28143 0x51c00e80a10e01 0x3543c58b01012e 0x25e48486b2803b) (w 0x472050c6350d65 0xa6c50340d58322 0x16ac05a869c828f 0x7fa19cc3a3074e))) (q (q (w 0x14f4275446b8c9a 0x38c351880689d7 0x128c39687a5069e 0x12841d383a5094e) (w 0x14de1a6839e8a5b 0x11920a3c35d028d 0x19e234ec461007e 0xf423348478c92)) (q (w 0x17ec53b85fe9213 0x15c17c821e9483 0x2a162d98b1a94ef 0x10bc579c5af13fd) (w 0x2bde2e9813295eb 0x10bc2d780c511f5 0x32c58e811c9603 0x16c45634b1b85ea)))) (q (q (q (w 0x2c9630787b0958f 0x19843aa86b71629 0x1ec409085c905f2 0x16f43d5829b163a) (w 0x119c41d87670b36 0x2bd42178b1b0f5e 0x1e843d183d300b2 0xea41d3847d08ea)) (q (w 0x7457e80f3000e 0x11bc3d246618ef6 0x2ca617a82c8964f 0x1c02330c661164d) (w 0x4ca330c66108fe 0x123c57b85e7061e 0x1e9c00e80070b5e 0x60425e4b278cc2))) (q (q (w 0x2cbe2d68a9a9657 0x178a584cb271611 0x2a642c68b278806 0x1e8c2d780c50896) (w 0x1e9c584849708da 0x16342f34b098cc2 0x2c2423987009663 0x12941ff84be9613)) (q (w 0x12fe00385d3026a 0x2cce2f385af15dd 0x62c19e85e9097e 0x4ba25fc701092e) (w 0xc3c5994b35894a 0x2cd457b8b2b025a 0x1c0425f8493000e 0x18444f987b0897f))))) (q (q (q (q (w 0x1c59a81330626 0xdd2099c4bf0f16 0x163434e43758b7a 0x5045994af78b06) (w 0x1c0457b8497097a 0x1e9c58487a50266 0x2c1a099c01d0cc2 0x12fc3c581330946)) (q (w 0x1e9433087a7003a 0x211c16741339612 0x25b42f4414182b2 0x4d424b830f097f) (w 0x1c2528b351616 0x2c1e24984bc908f 0x1e2a585c0071616 0x2cce5758b2b8c22))) (q (q (w 0x1e9409988471615 0x19843d3801d1612 0x211e14d82b48267 0x15e406284910895) (w 0x10bc2318467166a 0x2c160998b049613 0x11dc3d28b090f45 0x1c01b803308e2)) (q (w 0x15dc35d8b149617 0xa6c3d587550b92 0x1d9c1eb82f90f62 0x2c6c5848121132a) (w 0x1e943d180f3085e 0xea41d3847108ee 0x166c5858191000e 0xd34187839a8aef)))) (q (q (q (w 0x36407582cf025a 0x1eb2096c0070242 0x2c7c3d486130daa 0x13dc09682f90eaa) (w 0xad4333866d0ffe 0x1d9c38e829b064a 0x166c05280cb018a 0x15dc3d080590322)) (q (w 0x4bc2488934825b 0x1c096811b01d6 0x15dc3d080590322 0x64424a8934825b) (w 0x35a2e4c5770f42 0x2c26090811b05ea 0x172458480f3161d 0x1e8402c812d0f46))) (q (q (w 0xc00381910aee 0x1e9459a8842825b 0x1c04003812f08e6 0x1ebc582878b025a) (w 0x7433087a70266 0x125458845778ef6 0xfc22e4c6130f5a 0x2b72421c411076e)) (q (w 0x181c3d687b10946 0x62c2e44b0b8c26 0x1ebc582878b0aee 0x15de33087a70266) (w 0x15dc2e4c4810f41 0x2c143c5812d0e02 0x19843d381330f5e 0x1e2a00ec77b003a)))))) (q (q (q (q (q (w 0x158a096c1910c2e 0x14a44688ad704b6 0x107409687af0572 0x2c343d2412d95f2) (w 0x206c224842f0776 0x4ce09687a30196 0xfbc21880370011 0xeec56888c70036)) (q (w 0x12043d0841d0daa 0x19862e88a9a8aef 0x4cc380857715dd 0x10bc56841338b6a) (w 0x1e8c3d087a50aef 0x2a6e23d848108e6 0x1e94577c42f1035 0x2c1623b84710f46))) (q (q (w 0x2c3606583bb0891 0x130a099c1331621 0x164440d87a3025a 0x1e8c57c8133083a) (w 0x4b609985911036 0x16d40968a9b0e01 0x12045828700825b 0x4b6096850b0f42)) (q (w 0x1ebc3d885b11011 0x6443c586170c22 0x1abc266851f0986 0x1eac3aa8b150d6e) (w 0xea41d185050a22 0x1e92099c41d0b3a 0x1cb43c584a311e6 0x96c0bf81910aa2)))) (q (q (q (w 0x15b42b184c30972 0x19ec35784cd0a3e 0x2c540e986bf0d6e 0x16741d483a309ce) (w 0x9641cb84fc9013 0x237c2b5829304ae 0x18443d885bb0a8e 0x130c0c8818f0f16)) (q (w 0xe5e3aa88090f56 0x11b43d186cf1035 0x10743668a530f4a 0x2772366cb050f42) (w 0x32c1de811f007e 0xa9c21980a28d9f 0x7d2404c0e90172 0x2894110821d04f6))) (q (q (w 0x11b43d283d31012 0xfd436686cf0f46 0xe5c17b806b07ee 0x1ea400e877b0266) (w 0x2c143d0841d025a 0x4b625184b8803b 0x1e942db842f107d 0x11ec23987a10f46)) (q (w 0x7600e87010902 0x4ce10d825d073d 0x1e9212ec52914ad 0x11dc23687a11616) (w 0x124c24687af0f46 0x11ec58b4397803a 0x741cb81910e02 0x1b3612c8568872f))))) (q (q (q (q (w 0x741cb8b130f15 0xe5e03186d8803b 0x210a367c41107e1 0x1e2a36cc05907a6) (w 0x10c454248438c3a 0x184c3068a1e94af 0x11ec3804a1f8c3a 0x2be62178a8c9537)) (q (w 0x27143d74aed95da 0x287a582c7ad0c26 0x32c3808aed0886 0x743d685b7160a) (w 0x1eb42008a1e8887 0xf4c3674a1f803a 0x31c05c800900b2 0x1e8c23d8701143e))) (q (q (w 0x10042f146cf8886 0x1b3c3d24a1f8806 0x1b3e22187a308da 0x1e2a421c1911085) (w 0x1ebc421861d1652 0x7600e87ad0c26 0x110c3d18a9b0d9e 0x1c022e4c5c90887)) (q (w 0x1e8a00ec5c9003a 0x120423b87010196 0x7622187a1003a 0x532221c5ad12a5) (w 0x2b2a0a6c187092e 0xc9419c45c98b5e 0x124c24a87af0e3a 0xa6c24687a3090e)))) (q (q (q (w 0x38c351890a8673 0x24d21d2c3a7074a 0x743b3833902fe 0x1c0423887a10ef6) (w 0x64449a43a788e6 0xe943d8852d0f16 0x1e8438083a70e5a 0x1d9c19c847108e6)) (q (w 0xe96250877b003a 0x1e2c0c883fb0985 0x111c24087010c22 0x1ebc57a85af0f42) (w 0x10bc25187b10c0e 0x1d9c19c83a50f4a 0x178a1d2c77b003a 0x14b622383a78b1a))) (q (q (w 0x1a8e2d783fb07fe 0x1ebc30984170f59 0xce41d284b90d46 0xe963bd801d0ece) (w 0x1e2a367c06307e1 0x1ec430884c30322 0x743b383390946 0x1c0423687a50ef6)) (q (w 0x11dc3d0841108f6 0x104425c83a50f46 0xe943d184770f42 0x1dec00e87670672) (w 0xce60bf84ae803b 0x20ea1d2c0bb0011 0x3241d2471d8866 0x1d9e2e884428e5b))))))))) (q (q (q (q (q (q (q (q (w 0x2b9203cc0790119 0x186c3d647a1803a 0x254e0fb85169087 0x2c8a54dc3d908c1) (w 0x2ba400e87a70c2a 0x2b8a565c01d0f4e 0x11bc3d34ae3803a 0x1abc2664ae5803a)) (q (w 0x147c2ce83a90746 0x1e2c22887b08747 0x743d3861f0c1e 0x2b943d285c115c6) (w 0xea42a38b248753 0x2b8c00e87a70a62 0x7430d87a68753 0xbe41b1869e88a3))) (q (q (w 0x1d543c587b10f46 0x2c5430f860f08ea 0x1eb429883a90f56 0x1e9c1d186b708a2) (w 0x2b8c3d08701003a 0xe8e3bd8ae50f4a 0xd8c2e885bd1501 0x1ec41d4c9b10676)) (q (w 0x187c30785e90f16 0x2b8c565801d0f4e 0xe8c228cae50f4a 0xe8e00e87a71086) (w 0x1ea234fc0cb10cd 0x14a422843a38746 0x743d3861b0f5a 0x2bf200ec3a315c6)))) (q (q (q (w 0x174449043a385de 0x13842ee84da88a3 0xfda2eec57f0b22 0x6441434755883a) (w 0x184c3c587b10f5e 0x1dee00e861d0c1a 0x28c414682a911f1 0x16fc1b4839f1546)) (q (w 0x2a7c3d786070f62 0x2ec52b47a1803a 0x1eae02c81208f53 0x1dec3d3484381e2) (w 0xb923bdc7ad0c36 0x1e843bd48678b8a 0x740c882ef0ef7 0x19862d686608f43))) (q (q (w 0x2c0c2d785bf155d 0x1e2c3d883690ef6 0x185430f860f0f5e 0xe8c30d87ad003a) (w 0xda416d43a3803a 0x23e63d0878a8ef7 0x295e1d187a70c2e 0x221c24985390bc5)) (q (w 0x15fc2c6801d13e6 0x2ccc3d34acb88b6 0x2b2c3d8845b0746 0xe8c3d38a570f5e) (w 0xe8c24987a69597 0x12fa571ca570f5e 0x64417789031362 0x25bc3d88b2b003a))))) (q (q (q (q (w 0x1e9c2ca8ae31596 0x171452b87af0746 0x23e2565c01d01ea 0x2b2c4ca87b10c22) (w 0xe8c3d3801d01ea 0x123c2d7844691f3 0x123c297880a9597 0x1ec43d6846d0f46)) (q (w 0x1e843c586110c3a 0x295c3d783a30f4e 0x202a1d1c8f90f4a 0x78417047a1891e) (w 0x32c2db82c48f5b 0x1ec618585e88f5f 0x171401a80371569 0x295e2e288fc91f3))) (q (q (w 0x23d255ac06b0241 0x9040e04ae38a7a 0x2ba620183ee95cb 0x1594576c27f1361) (w 0xb0257ec5290886 0x2122581c1b7054a 0x170c16e484984ee 0xfdc01b83da960b)) (q (w 0x17045134b0b87de 0x2c3e01381c0944f 0x1b8a589c3430e35 0x28020b9c17702e6) (w 0x221c54a41778302 0x2806185822a8dc7 0x2a562f385e3048a 0x2c5601180190431)))) (q (q (q (w 0xb222bbc5b30aed 0x123441f4b178172 0x2c6e2c8857d107f 0x2258fc2670a9d) (w 0x2c8e02b80611356 0xa8c2db890105b9 0x22480c5c305ce 0x2602592c2c3012a)) (q (w 0x3c40738009018e 0xd945454b298546 0x1d2c29f84ec9657 0x67428585030e9a) (w 0x33c4e9453f8342 0x40442c4b338b6e 0x2fc475837e90b3 0xa8c42c800901f2))) (q (q (w 0x2cd617485b70b7e 0x23ac101888705b9 0xba42df82a3058a 0x32c23986f68407) (w 0x1d4459a87450406 0x1cfa59ac5b70c0e 0x2ce64a38b378c2e 0x2ce401e890d166d)) (q (w 0x2afc2264b398546 0x2fc21882c511d6 0x1d441518b390012 0x2afe59a85b70c0e) (w 0x2afc59ac2e7166d 0x261c4674abf8e86 0x33c47588870b7e 0x204c59b82a30b6e)))))) (q (q (q (q (q (w 0x1d0c59a86070ea2 0x18543a34813957e 0x145c4808b36919f 0xa8c4758981110e) (w 0x16dc55f80cf0406 0x204c30387510e86 0x77c00440cf966a 0x66c1d684d09027)) (q (w 0x184c3a643ad8342 0x261e23d86f69203 0x243459a80cf1652 0x181c3a886170e7e) (w 0x2c963488b24957f 0x11ec37b8191119d 0x23fc0f3851512f6 0xa8c59a8947019e))) (q (q (w 0x181c3a886170e7e 0x2040f840cf957e 0x2c942bd89470c6e 0x2cd44a3803d019e) (w 0x185c39f890d0546 0x2672040c6070ea2 0x251c04081db040e 0x2cd430b873f06d2)) (q (w 0x20615186070ea2 0x2512067c60f0ea1 0xcdc50e81af041a 0x81e17480810e9e) (w 0x8360ef80f105c1 0x80c05c80c70012 0x1d3c2d882a30b7e 0x1cfa101c2e90102)))) (q (q (q (w 0x2afe103899d8c3e 0x262444084431475 0x17442d882a3133e 0x2c9630d874c9477) (w 0x2afc040874f1476 0x2afc173899c957f 0x9cc4f84abf819e 0x2a7c0c886f69653)) (q (w 0x2ca40fd874d0096 0x9f4372819b033a 0x14fc24789ea9653 0x120423d87410e86) (w 0x1d3454f81910dee 0x2ca432588950c1a 0x13d43a882070e72 0x16c415182e7066e))) (q (q (w 0x2afc3a380810e9e 0x13d63088750840f 0x1cfc040874f1476 0x1d3229fc1f7040e) (w 0x81c39f853f0c3a 0x202c2ad86e28a7f 0x18443a687511056 0x2043a7848f0c3a)) (q (w 0x81c39f8abf0e8e 0x20ae23d87428103 0xbac37b80818102 0x31c4ea453f8a7e) (w 0x80c27a4a3b85d2 0x14fc39c80810dee 0x2812040c2070e7e 0x184439f42038a3e))))) (q (q (q (q (w 0x87415d88e7040f 0x77c02b82db043e 0x20405c80c70012 0x16fc3a8857905d2) (w 0x2afe30787468a7f 0x181c39f86650e9d 0x16fc3a8853f0c22 0x22ec06389d28a7f)) (q (w 0xba415185790a7e 0x76c47f8b368a7f 0x28ec15f821d0e9e 0x22ec06381b500c2) (w 0x28024e9c2e90102 0x18415f82210476 0x2cdc3a74a01836a 0xafc2d88a3b91fe))) (q (q (w 0xa8c4e9898b058a 0x28a594c2e90a7e 0xd7c18983710afe 0x2ca40d7837f0456) (w 0x262c0408a010012 0x274c17081df05c6 0x2806174853f0546 0x2ca605c80c70011)) (q (w 0x274c17081df1402 0x14fe17482a30a7e 0x6dc11584c911d1 0x1d3a474c2bd035e) (w 0x1cfc16085b10c16 0xdcc1af830b0ea2 0x1d421b9c2e90546 0x1cfc486860b8c0e)))) (q (q (q (w 0x274e2d8874f0c2e 0x274c16083411475 0x26c47483730456 0xb840f082e31316) (w 0x1a420f0c2e90546 0xdcc115823b13a6 0x240da80190442 0x262c17181df03c2)) (q (w 0xba404082a305c2 0x6d400c821c83c3 0x23a627a873e86e7 0xaec0d788e7110e) (w 0xcc10e821f057a 0x20416b83730012 0x1d3a15ec09505d2 0x2ccc41542d78c2e))) (q (q (w 0xb7401e88e78012 0xa8c0f08095057a 0x78629f86f705d2 0x1cfc146860d0e99) (w 0x24019821f0c22 0x20404a82d906e6 0x7842df875105d2 0x1d341468944857b)) (q (w 0xba415d81af0c1a 0xaee0f085bf0ea2 0xb0447f83651109 0x15e417482a30576) (w 0x1d4410382bd03c2 0xb5a0f0c1e10b7e 0x3ec00482bb93aa 0x18443a8883101ee))))))) (q (q (q (q (q (q (w 0x3de0f082e90546 0x41207dc8d105ad 0xc640efc1df013a 0xdfc443822b05ba) (w 0xb0c15f857b035e 0x78417482a301f6 0x18443a885bf08a6 0x16fc544853f01ee)) (q (w 0xba415186110ea2 0x240da821a81ef 0x262c16e80f904b2 0xba442c808103b6) (w 0x239a07dc2a30b8a 0x216429f86f701f2 0x1d1415185c505d2 0x78415d42bd81ee))) (q (q (w 0x16c416b42bb85d2 0x28c189822b11d6 0xb8c15d80090866 0x171442c80fb057a) (w 0xba415180f70e8a 0x27440940f783c2 0xd7c18c82e305ba 0x15ec0da81af0456)) (q (w 0x23fc16182bf0af2 0x1cfc0f082e90546 0x251c30540fb81ee 0x19943a780fb03b6) (w 0xba40f080f70e7e 0x181c3a740f78546 0x16fc3a8866501f7 0x7862df8751040e)))) (q (q (q (w 0xaee1b2837711d1 0x16dc0c881871221 0x1d043a18a930da2 0x11bc238846d0e8e) (w 0x3c445d80f50e8a 0x8a411282a30dee 0x2215ec1e11316 0x1d0c08080f914d6)) (q (w 0x11cc23d87410e8a 0x7844c582d98902 0xb6437b41e1857a 0xb740f28009018e) (w 0x262c04a82a30576 0x11cc3a242bb83c2 0x1d0a15ec2bb0b8a 0x1bdc06582e388da))) (q (q (w 0x17143a281e1057a 0x187439f41e18576 0x152c37142bb85ce 0x185c3a8874f057b) (w 0x89415d874d0c22 0x7860f082e70e7e 0x1d2a15dc4d10e91 0x6741e483d11336)) (q (w 0xfd41d589a705d3 0x16740d0819b07ee 0xbac07a88528627 0x11fc23a86f70e86) (w 0x204189841f0e8e 0xba435a8a1686e7 0x15402f80091236 0x3dc39c8373008a))))) (q (q (q (q (w 0x10bc522806c86e7 0x1bdc23d874314d6 0x2a440f8441f81ee 0x18c02c82e10012) (w 0xa8c20f82eb01ea 0x7862e281e101ee 0x47c594892910ed 0x20415182eb01ea)) (q (w 0x10443a3441f8b8a 0xc4c20f86f708fe 0x2043a4837303c2 0x2b4425983f686e7) (w 0x1d0c21788fd0776 0x11fc23d82d90e8e 0xdcc2da85c50102 0x1d0c23a87468103))) (q (q (w 0x47c59480cb0db2 0x20437b82eb01ea 0x29cc3a1408186e6 0x10cc48d847b07ca) (w 0x17c03380090dee 0x16d404081e100aa 0x12d408e405586e6 0x10bc065881b08ca)) (q (w 0x1bdc3a182eb01ea 0x11f424084770e8e 0x1562e280550e82 0x32c475848d1345) (w 0x1d0c3a082eb0b6e 0x11b423886f70e8e 0x1543a2847308de 0x48202ac0f70546)))) (q (q (q (w 0x110c14a408191f2 0x15c0298925062a 0x9640798b090456 0x32c06180c70d1a) (w 0xe8458b839b1652 0xbd419b81910592 0x14bc42040f78b62 0x9942498a9483c3)) (q (w 0x128c2e888cb13d2 0x1cfc2d884f50b7a 0x123c34f40f781ee 0x128c4f442d98b62) (w 0x1d441a683158b7a 0x67c0ce88c515be 0x107e2ca82c486e7 0x3dc3a289c705c5))) (q (q (w 0xb8e253889281ef 0xdcc16880dd0e89 0x261a1b9c19f033a 0x16744a444b381ee) (w 0x15dc21787491596 0x11cc24087450e82 0x1abc2598743091e 0x6840cd83730cea)) (q (w 0x15439e80f70dee 0x21842c689fe80ab 0x15439f85b1091e 0x15607b86f71056) (w 0x1bdc02a84810e81 0x5f41cd405581ee 0x15423f874681ef 0x16ec47a43738dee)))))) (q (q (q (q (q (w 0xbd44ce44b38a8e 0xdce02a874706e6 0xe64221828d14cd 0x298c1b985b1066e) (w 0x1d1c3a8899d0ba2 0x3a4004437380aa 0xdca305c0f30a7f 0x2c9402a87470c1e)) (q (w 0x1d2a02ac0550e8e 0xdce29e854709e6 0x2c8a16bc05505ad 0x184c3a744f39652) (w 0x10c44d2468d80aa 0x16d41938b028d3f 0x15c27946d185e6 0xb5c39f82f30b6a))) (q (q (w 0x259c4b2800889e7 0x88401a85b51356 0x1a343a6850d0436 0x1cfc17986d11092) (w 0x20aa409c1b705ae 0x204c00c8009017e 0x86c01a84f30dee 0x1a343a6850d0442)) (q (w 0xbcc0db86d11092 0x2be2279c2d70e7e 0x1d1c3a187410776 0x16d423f847b0902) (w 0x472368c4730e8a 0x11f43a381910c16 0x25a454283c70e82 0x204e16b873f085e)))) (q (q (q (w 0x64408e8a930a7d 0x11d43a087470db2 0x1cfc409874308ee 0x1b643a3453f85ae) (w 0x1d0c23b84750e82 0x14fe29f80cb1652 0x6440918a93156d 0x1d0c3a3869f0196)) (q (w 0x11c4236846f0e82 0xb5c39f853f0e8a 0x1b4437b44f389e6 0x14fa279c4f30a7f) (w 0xb5c39f84f305ea 0x3ee02a80fa89e7 0x118418983e51519 0x128c2db842f14ea))) (q (q (w 0x11ec3a38743083a 0x3ec3a885bd08fe 0x1d143a684810e82 0x13cc3a484730d1a) (w 0x23fc1b1893081f7 0x644189cabd1392 0x181c30a87510e8e 0x1543a7868d0e9a)) (q (w 0x1cfc07d86f705ea 0xeac15d405585ae 0x12440c584c281f7 0x107445442bb883a) (w 0x13ce168873c85af 0x107429fc48d0985 0x1cfc37b87410322 0x1d1c30b847308e2))))) (q (q (q (q (w 0x11b448087430c2a 0x1b4615482dc8d1b 0x179a409c31b1121 0x2d418d8717092e) (w 0x66c0cf82b70566 0x206e02a873b0b56 0x1afa415c0a5120d 0x19a44f848318c6a)) (q (w 0xc6c13588538566 0x66c0cf839b073e 0x3da42cc0550e76 0x12742f340f785f2) (w 0x187c171874690c3 0x1a343a783510ea2 0x15439d846d0e86 0x67416880e30e52))) (q (q (w 0x1a8c26142e3833e 0x26c2448c48f06a3 0x174457e84430a96 0x183c30d87510e9a) (w 0x231623787469127 0xb8c39f817d1122 0x11b43a1868d0e9e 0x67416880e30e52)) (q (w 0x1b4a171c6f7033e 0x23142d7848f1662 0x214415980a50636 0x67c171867510f6) (w 0x1d3c23687430336 0x15439d85a10d1a 0x16fc1b48aae85c7 0x186c17787510e9a)))) (q (q (q (w 0x1b4e30f873f0c1e 0x1d3c23687430b5e 0xb8c39e86f70d1a 0x147c269874885c7) (w 0x100c56544d38756 0x22464b985e70b1a 0x231624785af0636 0x239e247819106a1)) (q (w 0x202c28f85351409 0x123c02a873b0b42 0x239c39f84f511d3 0x2314159866d09ee) (w 0x66c0cf82e30e8e 0x11b43a1868d0e9e 0x1bdc02a873b0b42 0x1b4c3a342e388e6))) (q (q (w 0x15fc2c0869689eb 0x241e1b282da8d1b 0x1d4424b81871641 0x1d1430f86110e8e) (w 0xadc05a871705c6 0x1d0c0cd819f0b42 0x244602a873b0b5e 0x24c617c80610245)) (q (w 0x11d43a38497097d 0x1c5c488873f030a 0xadc15980b50636 0x1cec2d0819b033e) (w 0x24462d7874300aa 0x15439d85a10759 0x36407a84f2875b 0xeac20883ee89e7)))))))) (q (q (q (q (q (q (q (w 0x11d43a384d105d2 0x225427b83ad0e82 0x66c48886670cda 0x168417187450342) (w 0x16b43a480550e76 0x1c72174c5af0e86 0x67427943ad81d2 0x13ce1718745033e)) (q (w 0x2baa38ec8e90e85 0x1d4439f84a30926 0x186c3a3860d0c3a 0x12fa3a4c2e30e8a) (w 0x2d438b8497030e 0xc6c15b88c50e86 0x1cec2d0819b0566 0x1d32488c19f00aa))) (q (q (w 0x64427a49458e92 0x251417482ef153e 0x5f41ae872889eb 0x12cc42c89498ea2) (w 0x15439d85a1069a 0x189402281fa90b3 0x235c0528677023e 0x66c0ce8859106e)) (q (w 0x12ca42cc0550e76 0x183c08d8751071a 0x24440fd8747008a 0x19d433b887b0c4a) (w 0x2afa4b2c19b033a 0x285c326887b1222 0x1ca40be811b008a 0xd34259875106ba)))) (q (q (q (w 0x216642c896515be 0x1b2439484251079 0x183c2f7835d0e8e 0x199c1a684b30ea2) (w 0x216405282b7106e 0x6840cd819f033a 0x251402a873b0b42 0x1d142e084f50e7a)) (q (w 0x25241cf45ef85c6 0x28da42cc34d0966 0x2d43a18949885e 0x216441b8965814a) (w 0xbe414688c10e2e 0x66c0ce85ef0e72 0xb8c3a280550e76 0x13d439e894505d2))) (q (q (w 0x1544b2873a8bdf 0x1c5c17482e30e8a 0xbe44a2828d1182 0x1d442de8aae90b3) (w 0xe7c0be872906ba 0xa3442c8837069a 0x1cec0cd819d05f2 0xba4171874500aa)) (q (w 0x216627a873d128a 0x17c43a885bd11e9 0xd3444a84ed0a7a 0x67415b88370cce) (w 0x1d140d0819b033e 0x15439d85a105c6 0x152c4d881e09183 0x17c427641e191ea))))) (q (q (q (q (w 0x11450b864b112a 0xd74394817d0236 0x782394c1a1033a 0xd3439487510b7a) (w 0x230405282e30e8a 0x224c10185648e53 0x13b43a3826b0a7a 0x189435d891113e2)) (q (w 0x19d433b887b0d5e 0x216439c872911ae 0x13d439e85ef0e96 0x1cec2d081a1033a) (w 0x13d64a282e900aa 0x21ec488861f0e8d 0x1cec0ce88d70cea 0x22541b945ef80aa))) (q (q (w 0x128c33383c90bf6 0x1d1c2e8891112de 0x171430886d30ea2 0x6840ce85ef0e7a) (w 0x251417482e30e8a 0x1d1a1b9c4f50e7e 0x184430f8751062a 0xa4a2f7c2e30e8a)) (q (w 0xd342f746d38476 0xdce27a873f06e6 0x1d442de8a0b03c1 0x1d1430f860f0e7e) (w 0x2a3c0a641e185c6 0x206c05a85d30e2e 0x7843a388c50e86 0xadc15980a50636)))) (q (q (q (w 0x3bc279867510f6 0x67c174894506e6 0x168417187450336 0x15b20a6c0550e76) (w 0x9c0e0827b07f6 0xd1419884dd09b6 0x14a459782b90b16 0x218215cc5ad00aa)) (q (w 0x23b418d87430b5e 0x16840cd819f0566 0x1d1a174c0550e76 0xdce23f847b0e3a) (w 0x80a279c14d0dee 0x1cfc24b809f0572 0x183c308874d0e8e 0x168427987510c1a))) (q (q (w 0x23ea101c0550e76 0x2943a1857b0b1a 0x18d415b88ed05d2 0x66c0cf82030d66) (w 0x1cec0a686f70b42 0x105c2b6420380aa 0x1cfc51882b98a5e 0x174c30686110e9a)) (q (w 0x2b4426985e285d3 0x10bc2d7848f088e 0x11ec24087430e82 0x13dc17187450342) (w 0x67c2d082b70cda 0x183c3a382e90336 0x1cec10187170156 0xba60a686f700aa)))))) (q (q (q (q (q (w 0xadc33684f706e5 0x1bdc10187170156 0x1cec0cf85a1029a 0xba43a8819b00aa) (w 0x111c2bb80fa829b 0x1d0421785af091e 0x11ec24087470e86 0xadc33684f708fe)) (q (w 0x1d140d0819b033e 0x15439d85a105c6 0x3ec3a486f681f7 0x1274217887481f7) (w 0x2ac05887170e86 0x3ec05289450dee 0x15439d82e30e8a 0x124c25f40fb8e9a))) (q (q (w 0x292c19d81e08407 0x183c3a187510b5e 0x33a174c0fb08ea 0x187c39f82e90b7a) (w 0x33e3a382e30e8a 0x1b9418f827110a5 0x61c0c7873f0e2e 0x144456e87390322)) (q (w 0x1cec2d0819b033e 0x33c07d814d00aa 0x63c21184c0829b 0xdce58380ce85d3) (w 0x1d4447484770e85 0x1d0433684f70c22 0xdcc0c8873f029a 0x1c5c18f82b3019e)))) (q (q (q (w 0xdcc0c881870e7e 0x16840cd819f019e 0x5e2067c0550e76 0x1a8c25c414d885e) (w 0x1d1c23d8743091e 0x33e06786f708fe 0x12043a18af50e81 0xdce171874508f6)) (q (w 0x23d224ec33d10fd 0xcec4d883630a96 0x1d142de80fb097f 0x11d43a144d385c6) (w 0x1cfc26981e10b5e 0x3ec307861f0ea2 0x64410341e18e9e 0x1d4424984170986))) (q (q (w 0x1bdc0f087470946 0x1d3c07d80cf06e6 0x185c067c2e30e8a 0x78630380ce81f7) (w 0x644103c4170981 0x18543a383738946 0x1d4407d873f019e 0x134e171874503c2)) (q (w 0xb8c3a284a3040d 0x33c46781e10ea2 0x1c5c0c588ce840f 0xda439e88370156) (w 0x1cec0cd819d069a 0x225427644f380aa 0xc943a582b30cce 0x180438b853d0a8e))))) (q (q (q (q (w 0x67c0ce84a30316 0x1d142d081a10336 0x13cc02a873b05c6 0x33c26986f7040e) (w 0x3ec39f81e10ea2 0x33c48080cf119e 0x33e1d1870080ab 0x1a8a07dc5b315a1)) (q (w 0x16b412e419b87fa 0x67e2e28ad8833b 0x1a9a049c0a70125 0x174449541a182da) (w 0x81e2db8a5483c3 0x293a12ec2e712f5 0x16f453c42e38b76 0x134e2d889ea8747))) (q (q (w 0x1a62099c2770265 0x170c0b544f38b52 0x13d62d88a5a82d7 0x81a2f7c5bf1599) (w 0x25448c42078862 0x1a8e0d78a1c8d33 0x131c0d385a909a1 0x17a420581508d4f)) (q (w 0x23c01786708dcb 0xadc159824d060e 0x18d446b82d103f2 0x74c14d867b0caa) (w 0x8bc159430780aa 0x195431a830703f2 0x7e2117c1d30536 0x74c12782530c52)))) (q (q (q (w 0x23c000424f93de 0x13441688015005e 0x21ec35787ff056e 0xa6c2d4864d0c96) (w 0x69c26382cb003a 0xada017c05503a6 0xa6c31a822f001a 0x198a047c2cb003a)) (q (w 0x41d985cb0852 0x3c1f085570a4e 0x1acc26884cf139e 0x7ec0fc802d011e) (w 0x18ac34586c1005e 0xb2c00e85a90cba 0x131c0e984ef081e 0x14740d3829b049e))) (q (q (w 0x198a017c05513de 0x198a117c5cf0856 0x1a242e683b3119a 0x93e02a86930cae) (w 0x198c31184270d0d 0xbc12785cf045e 0x133c1f085570462 0x16a404786b309a2)) (q (w 0x147420782cb003a 0x7ec01681f913de 0x15426381d309de 0x6b60d682b6805b) (w 0x1342117c4030bd1 0x2862d482b70142 0x93e06585b7146d 0x1fd2129c0570011))))))) (q (q (q (q (q (q (w 0xc1e4bc87f30c0e 0xd0629883410bd1 0x1fda174c4a305d1 0x186c3fa43b38c2a) (w 0x1c00180d687c3 0x109e0638ab281af 0x10a607480b90239 0x93a215c1910245)) (q (w 0xbd4599851d8b2a 0x155e14683068a4f 0x172e30a861b0fe5 0xc4c2e6c60f0fed) (w 0x173630a85cc8b9f 0xccc53489bb0a25 0x181c3f345138956 0x18ae10380088c53))) (q (q (w 0x1f8a32bc0cb1582 0x10c451b46638c26 0x198a338c0cb0b6e 0x1f9413486878a96) (w 0xcdc47f83890726 0x6bc424886c84d3 0x9a416182bf054a 0xf401c86570b6e)) (q (w 0xbd40658057023e 0xe629386710012 0xb0a134c60d0fc5 0xbd406585b70a3a) (w 0x195e30387e48a3b 0xe43f3851d066e 0x149c53b80088073 0xe4c10581228ce3)))) (q (q (q (w 0x1a2410386708d13 0x28da338c0cb05ea 0x16dc16286898b2a 0x18aa345c2f50196) (w 0x80408f803d0a4e 0x80617a80cb0d16 0x183c30a85130fed 0x172c45e824f0b0e)) (q (w 0x6dc19b803901e6 0x47c091838902fa 0x80428e86710422 0x18ac17a80cb0d16) (w 0x11f43da40398a4e 0x1abc27941b788de 0xcc01b84628403 0x1fe02a807e8423))) (q (q (w 0x150a127c0551225 0x1540e7451380aa 0x147602a8622839f 0x189a293c0550c59) (w 0x154000454380aa 0x188e02a865c8003 0x88a313c0550cb5 0x15434a422380aa)) (q (w 0x9d602a82748c57 0xfca02ac0550a35 0x4311451b877a 0x1f440d3875a8c5b) (w 0x90c11c85668cb7 0x147628e86388acf 0x18e629784130ac5 0x20a232ec329124d))))) (q (q (q (q (w 0x16c4338c3371472 0x171407c84648d17 0x14a42b646938866 0x8be200822e8d2b) (w 0x86a360c1a7056d 0x22ba37bc21f0036 0x2ac38f47018b1e 0x64426140b18162)) (q (w 0x1c76175898a8e2f 0x161c07a82ef05bd 0x3d452b47298b2a 0x1cee17a8a928e73) (w 0x1cf61128229068d 0xb6c4db81db11b5 0x31c17589808e7f 0x1d0e44386048e83))) (q (q (w 0x1d162d5831f1631 0x1d1e30e86130f39 0x27343da84770f7d 0x1d2e2e187ac8e93) (w 0x1d361de80c90891 0xef4224801907e1 0x48404a81228e9f 0x1eb60e988d68ea3)) (q (w 0x7f240dc1d311dd 0x17c44f741fd83a6 0x192c3ff88950f5a 0x74c0d381f910a7) (w 0xd5c11a802e90b3 0x21ec14d87ad0566 0x133c32588950ffe 0x131c0d3864d0d5e)))) (q (q (q (w 0xb7456482de805f 0x25e04b84ce8c97 0xa8c5018ac905b9 0x21b60c984c290c3) (w 0x7fc334c6690565 0x21d62d481a70536 0x136a449c5bb0bf9 0x24b226ec4dd161e)) (q (w 0xbbc55048af807a 0x3a405d811e9183 0x2de05b8008918b 0x60c08d88cd8182) (w 0x23a62178aca919f 0x123c2d7842f15c1 0x8cc11a84ce91db 0x1840da821c91df))) (q (q (w 0x24062c082dc91f7 0xb6a028c51d00a1 0x3bc231451d81ea 0x119c553811a9223) (w 0x7bc020819e9227 0x104484419f83e2 0x236435a898e9213 0x249e02981209233)) (q (w 0xaca495c82f0565 0x24aa496c1a70b52 0x702495c1a70b52 0xc6c15a49458046) (w 0x2186173886092cb 0x13424bdc4a50975 0x266a0d4c1a90762 0x150a0eac1d5079a)))))) (q (q (q (q (w 0xe7a1e6c62703a2 0x27a4c3c36705da 0x32408f409f892e 0x26760d286229317) (w 0x34a4d1c3371625 0x34e3328a1d0046 0x134a4d2c04b03fd 0x142c34a49a7866e)) (q (w 0x26ae30687848d2b 0xac24e3c6070f3d 0x1d924e7c1a7063e 0x10741f749d38c22) (w 0x228a4f5c50513ab 0xbbc3bd48a385d6 0x27c630f87648ef7 0x1bec389868b0e29))) (q (q (w 0xbbc1b482de8d17 0xd7c1b2822a93ff 0x4a501c2df1403 0xbac3c34013801a) (w 0xa8c4514a058e26 0x2636308898c9147 0x27fa136c26d0c4d 0x61c42749ff8b7e)) (q (w 0x28e62df82e4942f 0x28e251dc2ef0239 0x9bc1364a4f910e 0x92c02881fa84db) (w 0x33c2a1862704da 0x14606781cf03f2 0x285a125c2f5057d 0x845724627892e)))) (q (q (q (w 0xda44f44a5589c6 0x151c4494a578b7e 0x16fc1b485fe94b7 0x299e0e984f094c7) (w 0x22534c2ef128d 0x162c26d4a7581e2 0x2a2600781fa94f3 0xbd40c8891d0735)) (q (w 0x3960728008951f 0x2a460d1826b03f1 0x207c38481810de9 0xda4481864a9543) (w 0x1c8a481c2a30b7e 0x2672557c1850322 0x184c3f2499d8002 0x2af613b83289567))) (q (q (w 0xe8455fc33306c5 0x23fc55d4ac9873e 0x2aee56482770502 0x2b2603585110ea9) (w 0xe6c1d0828106c5 0x2b4605a8aae959b 0x26ea56cc6130ee9 0x212256fc5bf110e)) (q (w 0x21241cf4ae58656 0xcec195836315f3 0x2122566c191159a 0x2bf61d0839b06be) (w 0xcac4d8884913c9 0x9e595fa 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1823994134176776196),(9,1333088032240345093),(14,1491011),(22,59488956659663841706005026728650768388),(23,735374771010397199157640470569),(24,1148557007630295199),(28,8265100717857529208985),(29,11208474767),(40,3300654586221377625692393813007578311145078788),(42,37480832969650263864754220),(60,7674638256169058181256),(63,389300641935207681905832873525591345864708),(64,64986552030352146263359623),(71,589428544812898782149255199876197487247369),(73,124824616379946375282081811),(75,287234733838021500808156463140),(79,1139540463197888669),(80,30528992813381748808515604),(88,954848886466486293),(91,707149264137011332),(103,548888),(105,626461740068109465145184551058),(106,8301904129062719373460),(107,954862087519248519),(114,716156463525970052),(123,7121298999746523029657),(125,1031445275242807497),(126,9076766473647195152519),(150,1148541614803312848),(153,70124818809619494066225312),(160,232751467765222564116929134614),(162,7416419872881677353108),(163,11437553313092724842521),(165,1148557008569901229),(166,1139534415213011092),(170,703177749932507118923143110676),(181,576949881706115761722038304918),(185,711647912471830561),(187,9408852893623519674527),(188,1139534415078768788),(205,16980287697),(206,1139543212245352635),(207,8486470664935945076903),(208,26296534901074886576562205),(212,107598678045244541303595013),(214,93091568209844249846513669),(219,14362935393),(231,2150190453584585897409895756611588),(234,13208332683068834127879),(239,529893651406141811864989008023),(240,77078282130749907755303060),(254,10920936392637465042952),(256,126041880375618785197236244),(257,139103321948320),(259,14295670931),(262,74355727132375419045748871),(264,122060220211335),(273,1769972931565568044),(279,16980156604),(283,130870204740245898366582796),(293,7121289988698641997972),(295,262466864817160511051377385499),(297,761192459464155268),(302,1085473625350774944),(308,131956428759136),(310,14610298719827592028177),(314,277330607695589446404865884176),(318,9335065917328413089937),(323,9408978994412817670304),(335,77077913371508819166044296),(344,1387141674136010772),(348,1139543212446982320),(349,8892344070555641061533),(350,9408979020801029562540),(351,846777897163456660),(356,9334921797192333394068),(363,9408924968810615922841),(364,9335065929424987136153),(365,855785096552431766),(369,1148550411634417857),(372,9408924968811555397777),(387,17047716080),(393,9408924951217289207968),(394,1148557008301646014),(395,1139548161054744796),(400,1134992872366907445),(404,106115557081245),(406,103915996954781),(408,139100905914525),(412,9371959421970519695513),(415,287233222680611878381157646344),(416,1139543211641315501),(424,1139534415548555424),(425,1144014365272825887),(432,106115691282591),(433,140200686117036),(437,7121271962204766388360),(440,5152341179578412069757485218709652),(441,9408924968811555725465),(442,77078356138423477337497759),(444,9408924972660920287408),(447,9408668240540769550486),(448,42206903836746260348224330628091609246),(459,8892362091551219982469),(465,9408979020254428250327),(466,959350843269759108),(467,1139544861982818515),(468,9408979020803177193661),(470,1040449724912705683),(473,139654889193569),(486,17613609726801645310645872814238875652),(487,12027664488512367419398),(496,139654083887201),(508,1837526928123871298),(519,13208332683068297371689),(527,9002961468658854166676),(531,6789217058628868120709),(532,7932928713543084351635),(533,8301904129062719357064),(534,15052948535398095282194),(542,12544200348022960848916),(545,1139548160853319868),(548,120960574849172),(552,9408979012007084171447),(561,122060220711062),(564,1148536115969646727),(565,1873523836016951304),(578,126035018123768025208995866),(590,139104395731101),(601,1148557009375518910),(607,9408979023553701093565),(617,76472970796818191319736488),(622,604186074354943536044875022504),(623,1062977070777794724),(626,609138438975003851867372839078),(629,1612420065151172678),(633,107605761626495690282967060),(634,9335178533707510620334),(635,3481957),(636,131404995559591),(649,38387490413869083889451052),(653,8560248627436069126277),(654,7932955736791659626649),(659,1842008532686258180),(662,9335151509363249291460),(667,869295894964731967),(671,123709354016928),(673,1787965337157812228),(674,13503584177088541343790),(683,1144052856770666665),(691,8892402627796626940069),(695,139104060145843),(699,1031445275377049801),(740,1148557007496159389),(741,16913399905),(742,17047715937),(743,623994624701735414256798498913),(750,70126147096801536703266948),(756,139104060407996),(757,9002880402216092672153),(759,9408839377876499710124),(761,13245334269153726152766),(768,140203706269886),(769,7896021713497137275014),(773,118207768879236),(785,1819512527466643500),(786,3481897),(787,9335137992515777699993),(788,139653010137184),(789,32039854985037999560310828),(790,262463237744553761983627837444),(791,7748447747163028619411),(792,1391646373409366038),(793,3514653),(794,3547445),(795,869298094524981415),(796,1139543212849692873),(797,126034501461787381667758092),(801,3514649),(802,139104663273524),(803,3547421),(804,3514655),(805,609136019573626447386241253544),(807,3449129),(808,1148552611127369911),(810,3547433),(811,138553498525792),(812,1769972933713313858),(813,8412679160296561352741),(814,8301904129064263073949),(815,1148550411634589886),(816,1148557009375502556),(817,131956428742752),(818,1139516820879220884),(820,10957888430329154650148),(821,160950945671151468505186172948),(824,1148557009576534197),(825,132507124957360),(829,3547447),(834,3187015),(835,9408915961059860258912),(836,134154714243220),(837,7121127828872801714200),(838,74055192922045030581207193),(839,8523251547150365327510),(840,9002857885867424759941),(841,122060220588179),(842,9335137994715271078064),(843,569517405582540486678446145689),(844,1108003719121903763),(846,1108007568553951367),(847,7859218300092588294291),(848,3514711),(849,9334921796642577686697),(851,13134545706772720951337),(852,15385039458423552778281),(853,1139543211641577620),(855,3416421),(856,828750302635278469),(858,2941225),(860,2941249),(861,3481959),(864,93091568209844249846685716),(865,134702322122836),(867,5111771392894879038909064716451988),(868,15237560107816880586802),(869,1139543211977121940),(870,8892402629995650343087),(871,7674750867053080682629),(872,9076653871010986516646),(873,7084401001952498221200),(874,8892362091552025682056),(875,604183654732200676539210301577),(876,8449622213886123122823),(877,8560329705973257527465),(878,8892199941622528737439),(881,1148557009173799084),(882,9335043396579886342292),(891,8560118009301034123397),(896,139104060407987),(907,1013430876397641881),(910,9076622342514455814294),(916,7933050317332106633369),(918,117108257235078),(924,999917329071923353),(925,7416460411875863240837),(926,864795044384989340),(927,77076031591943567811354774),(928,8449433044008532385925),(929,77078245480485829779841196),(930,11363577191111095369757),(931,16913006705),(932,14363033800),(933,8523224525002509721750),(934,990909029500002437),(935,8117526773515532419205),(936,828750302635253896),(938,8892375602350102446216),(947,1148557009375502524),(952,15302295669),(957,9408708772936409096342),(976,1148557009039925461),(980,1031441426146336915),(981,7416419867933875028103),(982,11437445230550093045801),(983,7859141737249454194841),(984,1139540462862327995),(1020,14228717665),(1021,123159530102868),(1022,15034138836),(1023,3383607),(1024,140203706269907),(1025,1139540462862508180),(1026,1396149973036736534),(1027,11437373172956055117855),(1028,968373436022988947),(1029,1148557009039884501),(1030,1148539965200285846),(1031,1148536116573626521),(1032,959382182841196677),(1033,139102985756733),(1034,1139546511787262172),(1035,1612349146651205702),(1036,1148557009576755388),(1037,93695551328666361425813529),(1038,11400380605617169367072),(1039,869283249036984350),(1040,455608181404255965171851526174),(1041,1085491220154384585),(1042,544748326787282603061881077784),(1043,1148557007965880501),(1044,1148557007965921461),(1045,120960573808661),(1046,64987179143083960426365063),(1047,2548021),(1048,2941237),(1049,76473561187228334476247236),(1050,73753182891143743537709225),(1051,2287643992259098345492),(1052,9113790554088039424148),(1053,1040449725517078678),(1054,9076811512392851906713),(1055,1099002018432434377),(1056,1148557009576886460),(1057,7416419880578728534151),(1058,9408852905719019782279),(1059,11363716799950899027988),(1060,106115355779241),(1061,7822288786995836600404),(1062,120960574890132),(1063,1085491220020011168),(1064,1387138925356941332),(1065,89767428043307229095829545),(1066,9371635122109512581172),(1067,8855126288044705611828),(1068,38387195256937462955900969),(1069,9002970478057333629075),(1070,8892199942722308997289),(1071,968384434159108228),(1072,609136019684333933426464112808),(1073,9408708773486836048025),(1074,1108020212937572502),(1075,7932955736241568268438),(1076,9408695262688423854230),(1077,7010591510957722353799),(1078,1013430876397641873),(1079,9335178535360200933549),(1080,1139548159779184797),(1081,9335151500565008490670),(1082,30527590802285351592599560),(1083,127556839325832),(1084,13134969053386715734114),(1085,3416373),(1086,139104395952316),(1087,139104395690141),(1088,1148557009375109293),(1089,571989054014914226403918659716),(1090,7010591510958125162646),(1091,140200551833772),(1092,6641553030194527731764),(1093,7822144650911939199040),(1094,7895931627206777421888),(1095,725165861937872960),(1096,9335151503315935338684),(1097,1148555359906750654),(1098,3383655),(1099,2941285),(1100,9335137999664684245200),(1101,950360688727212182),(1102,1607841698397339686),(1103,160950945412874526877777371156),(1104,139103322226896),(1105,9408663735840623763606),(1106,9076626847212990808115),(1107,1148557008301629628),(1108,1148541613997547673),(1109,1085498367650955461),(1110,123709018382496),(1111,828754151395762311),(1112,131951596412952),(1113,9335137996364538290345),(1114,2287643992258964013076),(1115,869294244422164616),(1116,824242854582861956),(1117,100615582834820),(1118,72845197092194933510815880),(1119,9371635123209427206198),(1120,7932969247039242313876),(1121,117111478526100),(1122,7933059319581075726472),(1123,8560320698775009566884),(1124,1333156202632519718),(1125,1148557009711120606),(1126,86321931657350),(1127,5792966772360890876038),(1128,139100905971886),(1129,7121298997548305088657),(1130,11363716799950899028004),(1131,1396149973036736550),(1132,10920927384338698674214),(1133,100617327853740),(1134,8892199939423438373021),(1135,1085498367650955437),(1136,140204578291884),(1137,810733700538114069),(1138,130306893586580),(1139,1139534415078629529),(1140,1139534415213011140),(1141,9002839869819446468756),(1142,1139534415213011077),(1143,13134604253569890099245),(1144,9224227824150620070042),(1145,11437373174605322436639),(1146,1148557009711120574),(1147,8560320698775009263749),(1148,7932928714642126086279),(1149,70124486754712069675884677),(1150,1108007568553975958),(1151,106115557138606),(1152,9076901570639759335590),(1153,631418940391443756776884076704),(1154,287228385649131817761157406740),(1155,7121271975400382447766),(1156,1108003719927357575),(1157,11437553330685045284895),(1158,1148524020133961878),(1159,9408708775686396182673),(1160,999917328065093785),(1161,4990042279903893536822650238845076),(1162,596759340850327303037004316812),(1163,963857191877664901),(1164,33249260523574189116170278),(1165,118210789040275),(1166,77076142303933757819977876),(1167,8892393620047616409767),(1168,9408965501208202059959),(1169,9408965512753745215647),(1170,73752887558569537844977832),(1171,6789122479188201316487),(1172,9076694401758298259591),(1173,11474329710398611537961),(1174,11363649245956354228265),(1175,73751264213560904599675013),(1176,7121204408760111628421),(1177,7121271975400449507485),(1178,123709823721632),(1179,139103322054816),(1180,1139548161053663293),(1181,1013428127618302111),(1182,8892199941622528925856),(1183,8523251547150365376687),(1184,139654889406488),(1185,5132068673496292185481955922559108),(1186,810742502202318997),(1187,9408708773487305965734),(1188,134154848739476),(1189,131951596920856),(1190,846777897163235461),(1191,131951596904472),(1192,16913170549),(1193,1049465172316979241),(1194,138552693219412),(1195,138551887913032),(1196,138553766961252),(1197,138553901178982),(1198,139650191564854),(1199,58337718299421011604709536),(1200,9076843046387410083975),(1201,7121271962204766388372),(1202,11364045593509888409620),(1203,1022418282630906004),(1204,968391031027835033),(1205,9408965512751396298927),(1206,130307229188256),(1207,1148541614467629206),(1208,1085473625753428145),(1209,1139540463198052540),(1210,139652204830804),(1211,8523224525002509566087),(1212,17047715953),(1213,8302025743298779676831),(1214,5172633491795609871536364742574214),(1215,9298023808193663434908),(1216,8449437547608159715461),(1217,1148555360443285615),(1218,9076874545743393079471),(1219,7121267467952061677727),(1220,9408978989464948195503),(1221,7859141721854412128389),(1222,16913006719),(1223,1612349146651205670),(1224,131954281275456),(1225,8560329696077853819015),(1226,1148541614467727510),(1227,7121271975400382398614),(1228,9335115476717939490980),(1229,1612345298226036774),(1230,17614319630945720442027993338986151940),(1231,9408978992213794414773),(1232,9408947495607329104049),(1233,1139514621720789020),(1234,10920688686960572833809),(1235,76472970796820940098805928),(1236,8855391997672062066729),(1237,131953610186806),(1238,8301904129064263057567),(1239,954848893111279751),(1240,139101174472878),(1241,138550545735732),(1242,1135011022027219100),(1243,9408668240540568223894),(1244,9002970490149545255045),(1245,9408947495606255337644),(1246,1148555360443547711),(1247,17047617601),(1248,16913399873),(1249,1139531666299592852),(1250,139103322153108),(1251,139650862653504),(1252,8892199939423304261792),(1253,8892344063958369771656),(1254,14228717655),(1255,93091014645392451370721300),(1256,631425893670432554441829171358),(1257,105565196902452),(1258,8892375602350102462660),(1259,139654889177153),(1260,17047715905),(1261,16913301621),(1262,8117526758668903694468),(1263,1099008615971987666),(1264,9408979022452780343506),(1265,1148557008301629650),(1266,9334921797192467685536),(1267,76472970675218802156044448),(1268,1148557009710989502),(1269,8892371098750475092164),(1270,1130538760830238870),(1271,13208364209366676987945),(1272,105565196656692),(1273,1148557008100319422),(1274,1139544860908814523),(1275,1148557007630377119),(1276,13208332681418425950249),(1277,117110136283270),(1278,1139548161054711996),(1279,9408708772937214402710),(1280,106115691372716),(1281,74356059178275094828253334),(1282,9297992278594801811480),(1283,11437260579116744433689),(1284,1098999269653364757),(1285,77078356151944720103760060),(1286,1085481871217647725),(1287,9408924967160811806901),(1288,968374535333134468),(1289,118209782145156),(1290,11437229051170506792998),(1291,8892344074403931463833),(1292,13134604257418516668484),(1293,1148557009039663285),(1294,1139516820879220900),(1295,139105000128709),(1296,8781695141208057897161),(1297,9408924972110828986569),(1298,108312969494662),(1299,1040449725718405270),(1300,7932969250889076744342),(1301,139650862424128),(1302,139651399295048),(1303,139652204601428),(1304,132504104681649),(1305,16913006689),(1306,11437229051169768464409),(1307,134154714497172),(1308,9408695262138332397718),(1309,7121267459154894831764),(1310,9076653868811560337447),(1311,74357830281905344559374511),(1312,9408965512754752176350),(1313,515036255498959824157760618630),(1314,968389382095954055),(1315,959381083329708168),(1316,9076798001594171441302),(1317,9408947495606255362220),(1318,31133566412661804285370376),(1319,9408663734191759081622),(1320,8560329699926614810760),(1321,8892371093253386739848),(1322,604186074244249544311061151885),(1323,1148557008100139191),(1324,9335178535360469106861),(1325,1148555360108077246),(1326,2941239),(1327,1616826354777866278),(1328,11474018942780788867080),(1329,1148555358832697527),(1330,9261364504478491115668),(1331,13208364209364596613161),(1332,9408708772937214509209),(1333,968391031363379333),(1334,1044949476249239685),(1335,53498768002128574111096840),(1336,1044949476249747589),(1337,9002970490152766840979),(1338,824242854582960260),(1339,70124818773587398310961287),(1340,9261364533069216522436),(1341,7674750867053080666247),(1342,93699942342885263777652774),(1343,110514207334533),(1344,9408965512754818957487),(1345,140204713058517),(1346,1031441426750709908),(1347,14462814868921438027822),(1348,10920783262552881922053),(1349,74355948497810652570968233),(1350,1099002018432434372),(1351,77077322904563873509220500),(1352,1333162807554023462),(1353,7416419879479216906373),(1354,9335178535359059845294),(1355,76473782561664169179316385),(1356,1139534415078654100),(1357,74357424408490929508909190),(1358,2364151247513677956551495202796186372716757124),(1359,9335137974922451017888),(1360,869283245211238424),(1361,1148550411634352305),(1362,138549740429352),(1363,126457260597385),(1364,1085495068914745520),(1365,138549740183592),(1366,9076798001593969991833),(1367,869283249036984348),(1368,1040449725517054102),(1369,138553498411104),(1370,7416419872882147139734),(1371,905307647540011140),(1372,828749752879423623),(1373,9408708773487171674272),(1374,869298643810984093),(1375,1148524020670898357),(1376,828750302635262087),(1377,7859159753297432559764),(1378,1108003720128938134),(1379,77078356160951919358443701),(1380,8892344063958235553945),(1381,1139534415078768836),(1382,77078356066349938300493977),(1383,138549740314664),(1384,58336611337101117405700117),(1385,1035925232349929606),(1386,569509848836932696514374058118),(1387,8892393620598513279152),(1388,138550545621044),(1389,13134604257418516668452),(1390,1085491220154228896),(1391,1148550411030290604),(1392,1098999269653364869),(1393,1148557009710727279),(1394,1139516821281841321),(1395,1148550411030347951),(1396,1067480668995920070),(1397,1013431976714576025),(1398,1139543209829441713),(1399,990910129817165977),(1400,990909029500035205),(1401,139102516822217),(1402,139102651064521),(1403,138003609215111),(1404,7121298998648018116768),(1405,1148555360108077278),(1406,7121289990349184639136),(1407,1148536116774953113),(1408,1139528917520195737),(1410,8523251547150365376678),(1413,8560325195777231626436),(1414,8449599694788474871961),(1416,132506252443808),(1418,6789194545579406041221),(1420,93091568137790504300855325),(1421,124809670992073),(1422,869283249171669138),(1423,131957436235919),(1427,1139548161054572741),(1428,99516071190662),(1429,74356059178275094828277929),(1430,8560329699926145007752),(1431,1139548160853319900)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1970206,get4 s1970206 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1970206 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdee468837b15cd 0x77a41cc5791071 0xaa418c82dd02ba 0x77e2df873f0456) (w 0x13424e5c06b1395 0x2d437d4b03898e 0x1d7a471c8e30de6 0x144456b4b078c3a)) (q (w 0xdee1bd88269613 0x1352587c6170f25 0x3c443544d58a42 0x9ec142822a8a43) (w 0x6440c3871a90d7 0x2c4e30b879e8e37 0x1bfa4c3cae5130d 0xa040ef4ae58d16))) (q (q (w 0x77e1b4839904ee 0x1cfa4f4c4ab13d1 0x96c468473f910e 0x104c31c85e50ada) (w 0x15a258bc5b10a5e 0xcbc468886b0a96 0x14bc2f185e507fa 0x221a590c5b10ba2)) (q (w 0x155456d4b2391be 0x16ec2a688f4964b 0x1074288856a9663 0x260e47089829667) (w 0x1b6a59ac2ab0e95 0x1b6e284874b0b26 0x2bf23a5c5111615 0xd824c3c181130e)))) (q (q (q (w 0x3de07b83a10502 0x7760ee80570431 0x86410f850d0391 0x2ce63078782966f) (w 0x143429485ad14f1 0x72410d4b2f965e 0x220c36d4b3b8dee 0x220e518839c8db7)) (q (w 0x24ce57e8abd1265 0x2af626f840b0051 0x2bf620883b907e1 0x2cae1518b2b11fd) (w 0x12e259ec4230985 0x124c59fc41d095e 0x2d0e03082529683 0x8aa5a2c1f51629))) (q (q (w 0xb0c15f82a5035e 0x1c6419e8764968f 0x24ce0c589328e33 0x137a5a4c895102d) (w 0x19ca5a5c52b076e 0x3925a6c3290a96 0xf6c1f940eb81d6 0x59458f8604969f)) (q (w 0x1816494800882cb 0x88410e825703e9 0x10744568ac8843b 0x2d46209856c963f) (w 0x18b2499c2ed1265 0x9e411541d983b2 0xd8457c42798506 0x5f407b833b0656))))) (q (q (q (q (w 0xedc53c85e281ef 0xe62141c5ad0a6a 0xbb414685311402 0x27942e881de94f3) (w 0x2d439341df85da 0x2d4e44a802c95f3 0xadc05086670762 0x16ac0d384c7005e)) (q (w 0x964439402f8536 0x1ab432a8b52856f 0x131c0d384cf0d66 0x157c4d048738536) (w 0xb7431b864a96a7 0xac440984f296ab 0x204e11f81c089e7 0x1382505ca0b0965))) (q (q (w 0xe625abc3bf037e 0xedc26d4b5984ee 0x2d762a489b096b7 0x16b4221858b16b5) (w 0x39c3474b5b8a52 0x6a40164b5f9402 0x19dc35786250d76 0x69c26385a70cea)) (q (w 0x96c2a74b618536 0x5f4076899696c7 0xcec1b18b3081db 0x142c5ad4b319362) (w 0x261e176898696b7 0x1a525b2c6a31401 0x2d6c3ee4695883a 0x2da63f187b716cf)))) (q (q (q (w 0x2cea5b5c03300dd 0x28c259dc2ed03b6 0x14bc2b6419d833a 0x14c41154b6d8826) (w 0x2dc65b087ac96df 0xaf619883450579 0x8aa1a2c34d0cd5 0x19ae2c585d3147e)) (q (w 0x137251fc54f11e9 0xd1a26ec5e30b16 0xffc2f143478616 0x2dd614d874496e7) (w 0x14823a0c2a30e81 0x142c5a5452185e2 0x23ee17b88fa9697 0x211a5abc5b516ad))) (q (q (w 0x12a41ba48478b42 0x156118805486eb 0x1d0a0d6c5a90359 0x169c0d447438b7e) (w 0x2cae1798b2a8353 0x2aea26ac5a309a9 0x62c46e4abb85e6 0x3de17c80f691bb)) (q (w 0x240a4f2c2ed13c9 0x69c016490385ce 0xa1e1778286805b 0x21ca5afc2ef16bd) (w 0x125c26948738b52 0x174c5b744d38686 0x1eb25b7c5e70bd2 0x18940164b77905e)))))) (q (q (q (q (q (w 0x115c5334b79912a 0x74c33a86b705a2 0x259643d896496f7 0x1adc169845709dd) (w 0x29745334b7d8cea 0xfc39f4b7f85a6 0x272c14f88b307b6 0x20ca14fc06b083a)) (q (w 0x129c1bd48338a16 0x22ce4fe884086f7 0xfc24fec2ef153d 0x144414f4b818802) (w 0x2e0e29e89ee853f 0xcbe2d8832f1249 0xdf202ec05d0235 0x1cf451f8b858616))) (q (q (w 0x64417a89e6970f 0x2d065908b409713 0x1dda5c5c17f163d 0x27d41154b8d8c22) (w 0x2d024fac5b111a2 0x15f42f34b419716 0x187c3f14b8b8b16 0x1abc2794b8f8c3a)) (q (w 0x802279c1a710f6 0x2cc440c420190f6 0x2e4e01184489723 0x202a1e3c3c711ee) (w 0x21be2d785d110de 0xade1cd82b70741 0x86c37b82430391 0x1bde12c822a8743)))) (q (q (q (w 0x23de2ca89df0e01 0x188e18e83230c45 0x2e5629783a715e5 0x1b025cbc2a905c9) (w 0x2a841a846c18b52 0xada1a8c48f0962 0x21fa15bc33d0316 0x73446b42bd857a)) (q (w 0x39c59a435b86b6 0x3240044b3585e2 0x2e6e2478b109733 0x14a43ee81a7099d) (w 0x20ac1584b9d8a3e 0x1f740d386a98d52 0x2804347482b8eba 0x29c0598000973f))) (q (q (w 0xa6c49640018c46 0x24ae49588068c47 0x21ec5bd85f116f9 0x74c14d84c7125a) (w 0x8de03b82368be3 0x13d440882250389 0xb0c197858f0b2a 0xcdc17a8b5b057e)) (q (w 0x6b25bdc5af0072 0x155404b41ad8166 0x131c0d385a91232 0x27bc44b8ada812f) (w 0xf8630783e08aab 0x1aec36080b30059 0x19d433b887b0c4a 0x2cc450548978536))))) (q (q (q (q (w 0x152c25586009417 0xbe403588bc96fb 0xa3417c83989743 0x28ae30f8a2a9747) (w 0x2e9614682f30731 0x2e9e298823b0ad1 0x37607180dd0de9 0x1bf42d481a70aa9)) (q (w 0x1b022aac6f90e16 0x1acc32a86350026 0x16a40d3887315b6 0x24b2439c1d30536) (w 0x24e614d88731272 0x25a597c3c1165d 0x25e0e988730ab2 0x1c522acc8e51015))) (q (q (w 0x23965cd819108e6 0x13ca5d4ca830fce 0x6445cd4bab8156 0x2ea62378ba8975b) (w 0x1f7c28285490c71 0x11bc18d89b10be2 0x1edc177878310fa 0x11bc23984710e12)) (q (w 0x2ebe23887b68be3 0x17c25d8c4730e11 0x1dbc3ae87dd0932 0x1be22f8cba908de) (w 0x2c425d9cbad08e6 0x1c2a5dac48f0722 0x2ed44484bb788e6 0x17c62f8848f0b5e)))) (q (q (q (w 0x242a448c4730df5 0x1ccc159c2b3105e 0xe7c3c183610536 0x28c419d831b153e) (w 0xa6c159482f8656 0x147c13682368567 0x754401854300a2 0x29405980a7053a)) (q (w 0x20ac158892d0d6e 0x1f843d386550c6a 0x2ce3ae87dd034e 0x1a9c5ce83ab0a59) (w 0x16bc26380b30d66 0x1392059c7dd0eba 0x170c2a481e70a0a 0xacc3c180b30fbe))) (q (q (w 0x207c0c683890dda 0xcf44d88723105e 0x11cc38481a70636 0x1d743ee84710f6e) (w 0x1dc424c846f10fa 0x17c45d4846f0ede 0x11c459f87028167 0x123c2f6845308e6)) (q (w 0xcec51889ad175a 0x38c45a41d58656 0x5e41a886fd014a 0x2edc5d681a708e6) (w 0x28c41cc834d1402 0x179c298858d0ba6 0x123c2d781d512e6 0x22420eacbb3175a))))))) (q (q (q (q (q (q (w 0x17c405981d5175a 0x142c5d740b39752 0x75619d852909ba 0x7520f3c47116d1) (w 0x154c0f385af0932 0x251422741d58996 0x162c2c683c109c6 0x123c4b985e30676)) (q (w 0x16bc059852903aa 0x2a0c3f340b388de 0x11bc0eac7930c22 0xed43de41e78166) (w 0x178c2c684711596 0x14bc24785af1016 0x2e6c19c8822846f 0x11cc23886ff0f1a))) (q (q (w 0x114c11b85ed0c22 0x2ce0f3848f0166 0x25ca0f3ca830eed 0x11c43c6426d8a5e) (w 0x32c5bd8bae853b 0x1f9c30887931762 0xace23780b31506 0xacc059833704d9)) (q (w 0x137606586ca889f 0x137626e8a830e29 0x1bfc06589c31531 0x123c05984dd0c22) (w 0x2ce239844f0566 0x2dba159c4730dfd 0x7240ee444f9362 0xbe4355872d0192)))) (q (q (q (w 0x16bc2278225051a 0xcdc43e44dd9762 0x2cc24c84dd09cb 0x75623781d508de) (w 0x2cc0ea8499165d 0x75654188e48167 0x2cfa26ec0ab108d 0x11c41a8870302a6)) (q (w 0x123c5d6845308e6 0x2dac59b43518bda 0x76c4428511122e 0x261c13e8a011676) (w 0x14b6112828d05da 0x7522a1c4730df9 0x1c0a0eac0b306a2 0x12e21a8c47308e2))) (q (q (w 0x144415c45f1882e 0x208c19c82b28d57 0x123c229829d109e 0x8de11b86110bda) (w 0x8da19cc3310329 0x1eda059c0b303aa 0x114c28a84711616 0x100c3c98b9116e6)) (q (w 0x16bc3f385d11016 0x3de07b8bb083ab 0x3dc4f4858715e5 0x21bc1b181d5175e) (w 0x12643c987e708a6 0x2cc3f1860d171e 0x14d440540f788de 0x112a0eac7e70932))))) (q (q (q (q (w 0x75407b42378e5a 0x2cc23787e30c1a 0x1c3429e855481ef 0x2e444d8898911ea) (w 0x2b941c883890b0e 0x11cc49b88f715e6 0x17641c1871706a2 0x1e8428f88190bda)) (q (w 0x123c2d785d116e6 0x123c065855883ab 0xfc41ea80088aab 0x1ee41eac0c9022a) (w 0x1e32365c4310e22 0x1b2c30e86ff07aa 0x52439e8347147e 0x20921eac4310b0e))) (q (q (w 0x111c1ea85551162 0x11cc23884c30ab2 0x17645b9840303aa 0x17442f680b308da) (w 0x21bc2d788190f42 0x1e8429a80f7091e 0x252c38a41d581ee 0x1b2e473847307ab)) (q (w 0x200e0ea80f70166 0x20964df89910f3d 0x75605981d51006 0x123c2d78b730e2d) (w 0x98458a48038ba2 0x10c41c888f501a2 0x15644f184c30b0e 0x21bc1b189b11092)))) (q (q (q (w 0x2dcc40c832b0b92 0x16bc2e8848f1052 0x3dc0ea86cb1006 0xa5c10c45c98166) (w 0x1cf40e48b8703c6 0x161c004818f022e 0x31406480bb022a 0x22a42ac89e30986)) (q (w 0x17445b9886f1032 0x1bfa0f1c48f0b5e 0x21a40f146cb9162 0x3140868117068e) (w 0x155447b85590986 0x17445b9886f1032 0x1b2a0f1c48f0b5e 0x75441281e308e6))) (q (q (w 0x14d405985c901ee 0x2cc2e488250f42 0x25406840b381ee 0x75620884b881ef) (w 0x2dcc0f1c3910985 0x78c11745558bce 0x15542c684470336 0x15a20f1c48f0b5e)) (q (w 0xe9c56545558aa2 0x123c2d783c10a6a 0x15660c889fc874f 0x172624985d1062d) (w 0x179e19b8b651749 0x24aa365c0b31399 0xd044fa48038536 0x20ae14682b88683)))))) (q (q (q (q (q (w 0x1fea417c2f91599 0x1c123fdc46d0166 0x2bb434a489188e6 0x64449b48b196b6) (w 0x1fec365889111cb 0x200a473c0b308da 0x1c7c397831f069e 0x1f343ac86271152)) (q (w 0x18743e4841d0c22 0x2cc23688e70f1e 0x11b444887fb0d96 0x196436248038166) (w 0x56c09482550a8a 0x103c4cd845502b2 0x19e435d864913de 0x5b40e988f30cee))) (q (q (w 0x2c5a0acc34f01c6 0xdea0adc5d10a0a 0x56439782558926 0x21c438f815b0f8a) (w 0x1f242e888030ed6 0x1e8c308861d0f9a 0x1fec3ac86cb0f8e 0x2cc3e188e70f1e)) (q (w 0x2ddc49c415988da 0x72c0888a3882b7 0x14f42fc89190c96 0x17a439e86d30ad2) (w 0x63c37482710a5e 0x1d64313884f0972 0x16c42c0841d0f1e 0x16fc24985c90c8a)))) (q (q (q (w 0x1f34365889109ce 0x1e3c30e87c90c22 0x1fec0ac877f11ce 0xdee23680b30f86) (w 0x141425985471645 0x1f2420e837b0f8a 0x1b2c308861d0f9a 0x1dfc473878f0ff6)) (q (w 0x566059846d02b2 0x1f241bdc4930cc1 0x564308861d0f9a 0x2cc23688e70f1e) (w 0x144441541598ff6 0x1c7c0d0872e88ab 0x15e4198830b1246 0x17a42a5826b10d6))) (q (q (w 0x14bc31c82b90bc6 0x11543c785110ba2 0x11b436587fb02b2 0x6863fd84930166) (w 0x11cc38282f1053d 0x11b422981a10efe 0x56436587fb0166 0x1dac5a088908343)) (q (w 0x1fec36584530342 0x686059846d02b2 0x18743c7882f1121 0x5643fd81a10f92) (w 0x2c7a0d0c0b308da 0x1f24448829f8322 0x1f34308860d0f1e 0x1b2c23680b30342))))) (q (q (q (q (w 0x1d52059c1590ff6 0x158c109851f10f2 0x131c40b853d1666 0x11bc5d74159883a) (w 0x84e13585688343 0x1c62076c2ef01d9 0x7ac58245459346 0x196628183f68b93)) (q (w 0xeec035850f07ed 0x123c2d78b948d8b 0x1c6606485dc8d97 0xfba3d1c0210381) (w 0x1c523fdc3f7006e 0xe24545480390aa 0x20ae2ca85871362 0x484129c0bb04a5))) (q (q (w 0x9cc4d248558d62 0x21ae1af88f084e7 0x1faa438c2290681 0x20ea43cc7ef10e6) (w 0x128c230489181ea 0x22a62e289210b1a 0x15a2473c0631315 0xe444d88393130a)) (q (w 0x23c629785e90e02 0xf32479c57f08c1 0x1c6422343cd839a 0x3d417247198892) (w 0x1b744b889ac91ef 0x120438246dd9392 0x1f5a495c7b31217 0x1f6a49cc7910c3a)))) (q (q (q (w 0x11ec38349458c1a 0x1bea4c4c46d12e3 0x1a741ec498b88f6 0x11ec23b87029323) (w 0x269605987be9347 0x1f224dfc2ed1109 0x18343eb49c38c1a 0x273619d85e89393)) (q (w 0x15e448049e98a62 0x86426b81c89203 0x12043da44d7843e 0x1eca54cc7071517) (w 0x279a026c6e9009a 0xe6a4f3c9e505ce 0xb9c19b81bd1402 0x14b42274acb943a))) (q (q (w 0x14b62d7848f0bce 0xb6c2c180951285 0x67414a863705ba 0xcdc0de8a010732) (w 0x199450e80230546 0x34a14ac2e704fa 0x123c25a87bf0d26 0xa544f384d3134e)) (q (w 0x2cc2ec86c305ce 0x120441d87b2852b 0x100c4b944d38e0a 0x7c4269866591d2) (w 0x280c17082250676 0x1c2e2843301f2 0x241c22749438556 0x7ec06c87d70396)))))))) (q (q (q (q (q (q (q (w 0x18fc326810b04e6 0x5d6055817509e6 0x123c02582b70e42 0x1d6c37587d10cb6) (w 0x250c3b687bf0e0e 0x241e13e82950166 0xb8411284d303e1 0x16bc3df80f91406)) (q (w 0xaac48385790afe 0x7c2483c0b3000e 0xb8411284d31212 0x23743e444d39406) (w 0x42c055860d0e3e 0x17a2329c6530c86 0xe2450085310926 0x1f240e58a9f1202))) (q (q (w 0x5bc329827303f6 0x134c06c80ff0e5e 0x248402581a70f9a 0x1c1437487590f86) (w 0x16042d786450f7e 0x2cc2bc857b0afe 0x124c27944d384fa 0x1c7c055810b0c7e)) (q (w 0x194c13987c911ba 0x69c13e86e90096 0x36407f872f02de 0x11443e6827d0dd2) (w 0x124c5d5871e82df 0x193430687c911ba 0x2802298c4510f9a 0xb6c2c7838914b2)))) (q (q (q (w 0x1f240e58a9f05c2 0x5bc298827303f6 0x1dac2e2804b034e 0x1c1437487590f86) (w 0x9f414a80b30f7e 0x3440bc416f89a6 0x5d2139c42f11da 0x1f44390865b0096)) (q (w 0x1db4383875b0dd6 0x5bc24782b704e6 0x2cc13e890709a6 0x26a4235416f852a) (w 0x12c055852f09e6 0xe44374871f0bd2 0x1ecc49b81930316 0x124c3e181a70902))) (q (q (w 0x78c38287590ed6 0x1e8a0b7c29502de 0x10342f489990676 0x124c20883b70a6a) (w 0x78e24087b282eb 0x5bc14a870502ea 0x25120b7c16f074e 0x5bc29687d703be)) (q (w 0x1ed20bac0b3074e 0x120410c844707da 0x221459d89170392 0xe4c4d8882b03b6) (w 0xbb40ba833b0712 0x261c24785af0e0e 0xe9c059816f13ca 0x2d945ac89f482eb))))) (q (q (q (q (w 0xbb40ba83370d46 0x8ba0bac48f02de 0xe2411741df866e 0x9cc15580f905be) (w 0x23a40ef893313ca 0x5bc17681750b8a 0x17a453c89c282eb 0x77e22887cd0926)) (q (w 0x13430688bd0f91 0x19bc321810b008a 0xb7406c8299056a 0xe244d881db110a) (w 0x168405581df0636 0x1c7c13e85c50ed6 0x1f344f281671266 0x280a026c2ed08a2))) (q (q (w 0xa8c35180d301f2 0x1c142e28933009a 0x5bc17681750f7e 0x34e23d804d8166) (w 0x1320b7c9890099 0x23c41ea404d9346 0x171424989370822 0x5bc22880d3009a)) (q (w 0x11b44e487da809b 0x5be472804c81a7 0x3b44cb80f5095d 0xa1c25e82031362) (w 0x5d602682ef0322 0x6442ac828701a5 0x2b2c5c440d3809a 0x76e026819113ca)))) (q (q (q (w 0x123c05980d30f7d 0x1ac454e40d382ea 0x76c06980f51476 0x123c24b89e504fa) (w 0x644177816f02ea 0x1644230404d809a 0x5be0d3833e81a7 0x1da20bac9ab0f11)) (q (w 0x168433441db88ee 0x1f0c4cc81a303fe 0xa6c18d89a910ea 0x105c1ff83fb009e) (w 0x1ba43b5877f0406 0x1c5c02687b30eb2 0x105c3dc41df8322 0x9ce23b87bd0c1a))) (q (q (w 0x64425e84a30e2e 0x10d438b841903be 0x66c0ef427d8926 0x9f424987170832) (w 0x77c19b820283bf 0x15e440a41df8322 0x9cc4e1884a84fb 0x124c38b819b082e)) (q (w 0x9dc1cf882f044a 0x77e0c881df05f2 0x77c0c889b10405 0x80e2bc88f283bf) (w 0x77e0c8893703bd 0x1c54139c47b0f99 0xa562c189ec850f 0xa5413e88650bc5)))))) (q (q (q (q (q (w 0xb762568462856f 0x2321f6c32509b9 0x20a046c4210516 0x1604344416382c6) (w 0x10662ca84608517 0xaa451844518b12 0x125e325839f08d7 0x134e17988ff168d)) (q (w 0x119a26ec0b30ed9 0x10bc2e280f507b2 0x14c624689348a5b 0x19b22acc4a30981) (w 0x194e14d866716f2 0x24ea32dc4a311f9 0xff425e46698302 0xe6e4af839a8d13))) (q (q (w 0x412351c5b7088d 0xa8c1bf85ef094e 0x16042bc820c86ff 0x108c436420d85e2) (w 0x1e8e064844c8bdf 0xb9c486803d128d 0x184c3ec48158546 0x20be0658ac29057)) (q (w 0x21963c4829b0141 0x472436c0271725 0x94e075812104a6 0x94c064801b0245) (w 0x8fc1c0425382fe 0x2821c0c225044e 0x236c5014875898e 0x22f624087bc910b)))) (q (q (q (w 0x2a3246dc42f107d 0x23c62d9842f0782 0x15dc30a84990fed 0x1f342d988db0fce) (w 0x23ce240871491b7 0x1f9a480c47d0fcd 0x1ef43e6847d11e2 0x11f43de48db91b6)) (q (w 0x241e30a87e691e3 0xeca48bc47f0e29 0x24d622689338b5e 0x12344364943885e) (w 0x257e41f88bc928b 0x71c38a85b7085e 0x1f9a4b9c9450c16 0x8c01389731286))) (q (q (w 0x261e4b489169287 0x1f9c4a1860b122d 0xbd4515494392e6 0x11fc4018a3692e7) (w 0x10bc0e382af0b6e 0x67a4c4c7cd11b6 0x186447b87f5123e 0x5840be879f05f6)) (q (w 0x11943fb84ad07fa 0x11342bc85810b5e 0x10bc08d811f10da 0x245c01180270036) (w 0x70c11282390486 0x12c44c48027130e 0x5863e688db1286 0x25140e3848d0d45))))) (q (q (q (q (w 0x257c401419f885e 0x71c2db82af085e 0x5843f3819f004e 0x16dc51b87cd11b6) (w 0x1f9c0cf8027038e 0x236c3e6842f02c2 0x5440c58b1282c3 0x54600480a30262)) (q (w 0x1c5410688d50f11 0xc9435986350902 0x53c263872709a2 0x1c1eb81350fde) (w 0x9041da87bd02a2 0x7242528227047e 0x110423384650eee 0x68c2bc85810b6e))) (q (q (w 0x9c1d587eb0b3a 0x28dc21781790fee 0xbdc0a24135885e 0x1f9c4998a36829f) (w 0x1f9a09ac42f026a 0xecc3f3415188fe 0x70e1da88bc833f 0x4d4106c60b0e2a)) (q (w 0x22940504135804e 0x70c38a880305e2 0x119c1e484ef0396 0x4d4052842f0b8a) (w 0x1ab444a87cd02c2 0x68c3f784c709a2 0x236c3f5859d0756 0x4d40e188028483)))) (q (q (q (w 0x11063e688db02c2 0x1fbc12084c710c9 0x2941d587eb0346 0x1f3446d8161026a) (w 0x2ec38a42418882 0x119c1eb81c30012 0x9c120842f0b82 0x1f3446d8161026a)) (q (w 0x4d63e68027041a 0x5461f7841d02a1 0x70e11285510acd 0x724106c5b714e5) (w 0x5441e883e90386 0x1ac02d87150012 0x546288842f0036 0x5440e1c41307ed))) (q (q (w 0x236c0b081350a22 0xf843f341518f9a 0x5440b0c30711d2 0x23ca0a8c7cd026a) (w 0x123458842418322 0x1e7c3f382410883 0x1ef40b086170c2a 0x5863e6813502a2)) (q (w 0x5843fb88e91201 0x1f3409a81510f7a 0x5464ec879e826b 0x1f9c0b0c1910881) (w 0x9063fb8615060e 0x1f6a268c8551475 0xac2277c13508e6 0x8322b3c0ab064a))))))) (q (q (q (q (q (q (w 0x2cc0cf420d8862 0x2adc36a419f8fb6 0x27622e0c7a9072e 0x186609a87db0166) (w 0x134236ac0231261 0x134617c8789117e 0x199c3ff8537100d 0x1244393832511aa)) (q (w 0xe040e485b30896 0x41c21882070eee 0x68c2158ac10416 0x1f6c05987f70b36) (w 0xb2c17c82530e6e 0x12460c886d509a2 0x155c17c8b37060d 0x6ce0c886d50366))) (q (q (w 0x4721c0c2390701 0x12460c882f90922 0x22bc06581b30391 0x124405d800900ae) (w 0x1b5426882cb0702 0x1f34059819104a6 0x1e7c17c81350fb6 0x241c27787150c32)) (q (w 0x4d43ed80b30fee 0x67e09a819e8367 0x2b0400d848d13b9 0x1ddc40182f50856) (w 0x1e7c0cf81910f9a 0x94e27787150c32 0x1fd423885c10f79 0x71c05987f70c26)))) (q (q (q (w 0x94c3ed8945055e 0x13bc38a81b3033e 0xb4209ac7cd026a 0x67e14d81d3112e) (w 0x21d2040c2ef0101 0xf444f541b3834e 0x5560aa82d084a7 0x241c0c3bd0f45)) (q (w 0x224434b868d0556 0x2e62248c42f148a 0x12440358145118a 0x5162178a4501ea) (w 0x144400483d310ed 0x872248c06b118a 0x124400183bd165a 0x12460a2851100d6))) (q (q (w 0x13461de80c91269 0x1faa277c41307e1 0x13bc1d583bb0366 0x29440183d30536) (w 0x1e24462811f0012 0x182c41d87ef028a 0x14de38a87cd085e 0x16bc46a85e10fed)) (q (w 0xeac326844d10f6 0x21e40d3833f03f6 0x1ea43bb87710fd6 0x16400480bb0d3e) (w 0x1fbc0e98537008a 0x1d8c268860b1076 0x10bc0a287890922 0x11bc38a87bd0fb6))))) (q (q (q (q (w 0x1f3409a847f08fa 0x4d45a5414588ea 0x74c44e449188ea 0xbea268c4c70d4e) (w 0xb2c15781450706 0x182c089851a8a6f 0x10bc1e885051076 0x11342d782408227)) (q (w 0x22540474241885e 0x1a9c19f86b30d5a 0x14dc3cf82410756 0x69c0fb85a90fe2) (w 0x1f6c08987ef098e 0x51423a87cd08de 0x2a22047c4910fd6 0x6cc33686530c4a))) (q (q (w 0x74c04780a50d82 0x1f340a281130fde 0x69c23787db08ea 0xbfc14d84910fd6) (w 0x7dc15781450596 0x1c541778a2a811f 0x514047878908fe 0x51417c8a2a811f)) (q (w 0x23e48b808f0ec6 0x1ddc23f89730e29 0x194a047c145011e 0xa6c49684d1075e) (w 0x23e04788f08227 0xc031865907b5 0x9062998b50828b 0x46a248c0e908cd)))) (q (q (q (w 0x63c59e44d18182 0x14de00180d08a37 0x205a2abc4931621 0x3fc47e459b8792) (w 0x9fc2a845c18b8a 0x2d8c1cc46198ac6 0x11ac1cc464d8bfa 0x186630c856c88d7)) (q (w 0x156232cc6150edd 0x10741c1876f1112 0x1db43bb84750ede 0x1a364c581db08da) (w 0x2e5a34bc4131551 0x67234fc5c506be 0x11020cec27f1362 0x28a356c76f1112))) (q (q (w 0x186c3b740a3855a 0x1dcc3468764855b 0x186c30786d58c3e 0x124c3b784990ed6) (w 0x1fc62e28aac8f47 0x105c3b987a315b1 0x19663d187750cb2 0xfc23d1c47b0ed5)) (q (w 0x128c1d1480380b2 0x116c50f83f08747 0x18c55b48078afe 0x1bec57a87a290ab) (w 0x1d943d1c4dd03be 0x2282156c2ad0c3a 0xab43b9876f083a 0x1dbc3d189d290cb)))))) (q (q (q (q (q (w 0x1dac15686d48f47 0x1ddc2518864855b 0x1b5626e876f0f46 0x1b5426e8af50559) (w 0x17c2156c6d50c1e 0x137436ac4930946 0x130432c84bc8f47 0x21962de8a4a8cb3)) (q (w 0xb821ebc3d71561 0x21b62e282ab01f2 0x26e243ac2ad1365 0x128c32c48918192) (w 0x184c35687728cb3 0x2b8244ec6170c2a 0x22743ba85af0932 0x1dba44ec60b085e))) (q (q (w 0x183430d8777132a 0x1ab44ca8b8c9143 0x227445087730ede 0x79c3ba46ad885e) (w 0x1dcc35686150c1e 0x79e44e842f1142 0x21d4356c4810ed1 0x205a43ac1e70df6)) (q (w 0x1c29b45138a26 0x104435686fa8a6f 0x1ddc0f384a30972 0x99446546ad90ea) (w 0x22762e885ff152a 0x11fc3b7848d0d59 0xfd2356c1e70df6 0x17c2450c41d07b6)))) (q (q (q (w 0x1b543df48a58926 0x1f343e087c90166 0x184430f861d0f96 0x3bc1b548bd8c2e) (w 0xc2c11d86f686d7 0x25bc21981028def 0x22fe2de84a308c2 0xfae23383eb154d)) (q (w 0x1c82465ca550819 0x236e3b687070156 0x1eea478c46d12e9 0xf1427148f38c26) (w 0x2a2a480c5b5037e 0x27043cd490786a2 0x26dc1b847478e8e 0x1c1a1b8c2a311d6))) (q (q (w 0x1d6a48bc70508da 0x1f8a48fc75908da 0x24c62e5892d9566 0x5c637681710e65) (w 0x1d1a415c82b0fad 0xed40e1493385de 0x250e29c89cc926b 0x58a32dc5bd0cb5)) (q (w 0x16dc42d416384c6 0x170625285c084c7 0x241a42dc365137d 0x12340ea49078212) (w 0x257e0c88558928b 0x1a5a47bc5c511ed 0x10cc24846978a16 0x20607880808923))))) (q (q (q (q (w 0x19aa016c29b0059 0x16cc38c466b8b06 0x201e2c688068e33 0x21320acc51102b1) (w 0x10741bc4973817a 0x253e4a78712930f 0x26324c4c19115b9 0x181c3f7498b85ea)) (q (w 0x1b4644386d0932f 0xde24cccb4d0739 0x95c27e49a79546 0x95e2dd858b11c2) (w 0x94a2c5c9b30eed 0x8944bf49a9876e 0x1f7435387de92ff 0x26ce11684ce9357))) (q (q (w 0x169614d85a50569 0x89c114854f0e85 0x1e3c23687908e87 0x26e650a81f8936f) (w 0x2824dfc4770f6d 0x7ec329800f001a 0xa6c0e9885311aa 0x1a72006c1a7098e)) (q (w 0x24ea007c5bd0946 0x21fa344c4a50d12 0x404433493b8636 0x1f2c23687d89387) (w 0xb840b581f09393 0x80a0b5c45f1252 0x18c26842e19322 0x24a620083ee89a3)))) (q (q (q (w 0xb24c8c6bb0059 0x19d443d86c1015e 0xb4433b86bb0c4a 0x280c112816a815f) (w 0x20443dd416b88ce 0x273623d84810f96 0x2d0c10384291391 0x17f44eb49d3821e)) (q (w 0xa5c162855f0af2 0x1bdc1a482a50622 0x25fc47d82190476 0xe0c06381b5057e) (w 0x270428382208477 0x1ffc33e838504d6 0xc6c4bf82d303ea 0x6d411d82bf0396))) (q (q (w 0x1e1c1a780c70006 0x288c3dd423b8f3a 0x1fb423b89c113b2 0x19f43ff82d303a6) (w 0x259c15f831b070a 0x7e214bc761069e 0x14f40e989ef0d6a 0x128c57d85fb0fda)) (q (w 0x1fcc3fb81e10b7a 0x6fc3f4861d0c22 0x1d8413882970346 0x1f6407a87870476) (w 0x1bbc0b380d908da 0x1e740bf8735031e 0x31c09181870322 0xa5e0e989188477))))))))) (q (q (q (q (q (q (q (q (w 0x1f92188c5cb0fc9 0x26d431b43499466 0xec61d886528c6f 0x81c5a1842b0e8d) (w 0xc4417b846d0f96 0xfc2a388a08623 0x2b2420e89cb1156 0x274c23887bb0a22)) (q (w 0x1e7430f89d90fca 0xc46229831105ee 0xbdc01c89d30855 0xc4623687cb0622) (w 0x23ac187897f0455 0x10c4153862f04c6 0xc3c5a1811e861f 0x1f2c17b83110d86))) (q (q (w 0x35401c430f88da 0x1f2c17b8311061e 0x11bc3f2430f88da 0x1fca06ac0d50623) (w 0xf6a2e7c61b0b9e 0x644188462f8a0a 0x241e0820c8623 0x54c30186d7125e)) (q (w 0xc3c06a86c308a6 0x48c23687cb1582 0x1654497430f8622 0x1cd407586539122) (w 0x1b0c3e58123061e 0xc3e18880d508da 0x168446a800110a1 0xc4623887ba8003)))) (q (q (q (w 0x1f640658449076a 0x1ad63f2848d15de 0x187c3ce85eb061d 0x182c07587d90c06) (w 0x47456081230ca6 0x3ae35a85b70196 0x17ae17a861f0f39 0x28ca075c6b501d6)) (q (w 0x17ac35a465385ea 0x1b0e4a487d88bd7 0x35606585b701aa 0x35435aca330d69) (w 0xc3c36140d58bd6 0x16dc06586b5116e 0x3ac06a810f0222 0x224400d841e81ab))) (q (q (w 0x1812075c5b70196 0xc3e15180c70172 0x1f940c8861d0f39 0x21dc28887f30c36) (w 0x241e98ab500d6 0x1f6430582f70172 0x31c06a87cb08da 0x8842b08a208bd7)) (q (w 0x1586288821d14e2 0x14442b083d10439 0x6d43f289670b96 0x3d4079860b0476) (w 0x11b43ec82f7029e 0x17ac03580d50f96 0x8762bd8a64829f 0x28ca20fc57f083d))))) (q (q (q (q (w 0x11dc3e545618b9e 0x53c2e7c7bb01aa 0x17ae23b87ba829f 0x173c35ac0f30f55) (w 0x3543e5846d0fb2 0x17aa2e7c7f71316 0xbd4091842910aa 0x1f2c23687d9131a)) (q (w 0x173c59487f701aa 0x158632985608b9f 0x1cec35a84290011 0x1f2c23687d905ea) (w 0x15843f2465381aa 0x3a421989948ac3 0x194c56e87468d87 0x1f642e785610946))) (q (q (w 0x17ac06a87cb08da 0x8ea2b0c0d50f96 0x11b43ec860b021e 0x8ee2b080d50f96) (w 0x2ca408a882d0bd5 0x13e413286c70106 0x16342ca88010bfe 0x61c11d899512de)) (q (w 0x53c2b0818f0946 0x1f2c23687d90b7a 0x2322132c34901aa 0xc2c35f82c70caa) (w 0x152c1be81d314ce 0x20042ff87ed0a7a 0x9c430e87f315f6 0x1bbc2c685950792)))) (q (q (q (w 0x63c251899512de 0x1d842b089d90b7a 0x1f2c23687d9029e 0x8ea0a7c79d01aa) (w 0x99211dc5610222 0x15fc165814f022e 0x11b43ec823b132a 0x28cc3f2817f13b2)) (q (w 0x3543e585610f3a 0x28141878370829f 0x25bc2bf814f0f0e 0x27642de823b132a) (w 0x4243ce8a330fca 0x3543e5846d0fb2 0x8ee23a87ca829f 0x53c0c887e501aa))) (q (q (w 0x12fc40c40d58ac2 0x191430d87730932 0x1ddc2de86150eea 0x76a0a7c43510ea) (w 0x1bea0edc775055a 0x76c3b581e70902 0x1dd4156876909ba 0xf0c22441db8c26)) (q (w 0x9964c2864a83cf 0x29b2156c57f05c1 0x19c46742e180ca 0x104c536406787a6) (w 0x177400d88c68617 0x604427430f8b22 0x76e0ed87728693 0x1721bec5ed0d19)))))) (q (q (q (q (q (w 0x12a447e405d8182 0x1db207fc5bf01fe 0x1ca43f843c38d5a 0x53c1be876a8ac3) (w 0x1ddc3ba877309ba 0x1dbc30786150c36 0x11040a7c76f13e2 0x11b432c876c86fb)) (q (w 0xdf60a7837d0ed6 0x53c30b87a30ee9 0x155e2ab814e89bb 0x13763b284dd1719) (w 0x11ec23983c30ed5 0xdf42ab858a8787 0xe0c1e186fb1112 0x53e0a784b109ba))) (q (q (w 0x76a1bec3fb0891 0x3bc08d414f829e 0x6744928a3083b7 0xf0e14683370b62) (w 0x73433d86551371 0x1f6c16b87d6839b 0x24dc3ec86070c26 0x105c0cd882a89bb)) (q (w 0x1f3c0cdc48d0986 0x21ca0dbc1b70e92 0x198440587d10a3e 0x1f6454187d68aaf) (w 0x183c30a861b0fb6 0xc4a0cdc19b0f9e 0x157c585458b85ea 0x16fc177839f1342)))) (q (q (q (w 0x554166455f86d2 0x199c33787ff0c66 0x1e040e9829b108e 0x53c05a83250abe) (w 0x1f643e987210b16 0x124c17184950802 0x1d6c4278487083a 0x1efc56e84af053e)) (q (w 0x66c3fe84dd0e62 0x24dc3ec4155836e 0x55414fc7d70c26 0x5560db819b0ffa) (w 0x1f3c5cd89370e91 0x24e430b861f0fb2 0x1f3a0aac1550f22 0x11ec3df847f0882))) (q (q (w 0x1f3c14f81550e0e 0x554383847f120e 0x123c4b687a082ab 0xdbc50387308337) (w 0x1bdc2b441b7869a 0x53a14fc52f0bd2 0xc9442344dd8b16 0x1a5a2e7c0b50b17)) (q (w 0x1cc22eecb4b1522 0x19161a6836f1036 0x25c2329c8ff029d 0x1fa32cc1550322) (w 0x42c25082330092 0x190c3248823108e 0x19d433c890710f6 0x36c0558147116a))))) (q (q (q (q (w 0x13940a7404986ba 0x59c3d287d50092 0x64c375818b0e42 0x64438381810e62) (w 0x123c026878102aa 0x1f6a024c6590f7e 0x19643df80491506 0x18d450488468093)) (q (w 0xeac223407f8d66 0x161c3c0807f1432 0x1f4c18d84bf0dc6 0x282c40c851f0a96) (w 0x16bc437880b089e 0x19843b887d1029e 0x1f3c30787db1052 0x1fe02487fd0092))) (q (q (w 0x1fc24c80490ff9 0x1fe23d87be8093 0x1f6c30d87cf114e 0x2c5426b42338c1a) (w 0x74c02289c50eb6 0x1e8451a810b0396 0x19bc3df87ff0c86 0xa6c423847b0cce)) (q (w 0xcec3e9814f11b6 0xe4c1c88b31066e 0x18343ed81670636 0x223438380db0316) (w 0x5540c087310706 0x186c3e7804d0f02 0x1c1c11980490fae 0x1243eb861b111a)))) (q (q (q (w 0x269a024c38302aa 0x1912119c41d0a0a 0xda43c0804b14c2 0x1d6c2998b0889af) (w 0x241c11987d309ae 0x64c37586130fae 0x1e0406d8363071e 0x1cc430387db06d2)) (q (w 0x223438387cf0302 0x1243ec83830c2a 0x1f4a26bc15502ce 0x189411981fb03a6) (w 0x12c0db8677120e 0xb0c3ad81a30532 0x236c2db84d3057e 0x11ec3df84d7014a))) (q (q (w 0xe341b683690f02 0x1f5c30387db0712 0xe0c44687070c26 0x1f3c0c986eb0316) (w 0x55402487d90c2a 0x251425a884c836f 0x2b43df84d3920e 0x1f3c0c58721014a)) (q (w 0x1f6430a888d0e0e 0x2b60aa83830092 0x2a1a26bc41d0e95 0x1f4411184ed081e) (w 0xd541ac8573045a 0x28d40fe81fb0bba 0x1ffc44a86251036 0x74c085863d0c82))))))) (q (q (q (q (q (q (w 0xed426b875b0096 0x2b4483847b0f7e 0x181c0b387d501b6 0x223438386130fae) (w 0x1bac0c087310706 0x1f6430a87cf0326 0x2b627381550092 0x69413780770c75)) (q (w 0x7f6357852511de 0x205405f822506fd 0x2fe2df82e710c2 0xf6c1f8874f00d9) (w 0xed426b80bf0a6e 0x1efc2698945096a 0x1c1c0c9818b08f6 0x6dc0aa8383111a))) (q (q (w 0x1f6c056878109ce 0x18543e7841d0c0e 0x1243ec86130fae 0xe0c4468707120e) (w 0x55402487d90c2a 0x11e422387be815b 0x15ec2c685690806 0x224c25b84b50f6a)) (q (w 0x151c551865f0466 0x1c1c0db80ad0fa6 0x1f6c3e7888d0fae 0x1f6430386150c26) (w 0x2b60aa83830092 0x2bec25b84b5053d 0x2fe2e884b30a8e 0x152c369851b12e1)))) (q (q (q (w 0x17a437b827d11ea 0x24e42978a830f7e 0x1f3c24986110fb6 0x1e4430b87d90c3e) (w 0x18d442341b7815a 0x205c29086bf0f02 0xdec3e883c907b6 0x1f640aa80bf0fa6)) (q (w 0x1f6c30f87cf0c2e 0x2b449c87910c22 0x88c4e587488447 0x2d40db828f032a) (w 0x14f42a583310e42 0x16c447a8923029e 0x9f43df831b0dee 0x14bc54185e90bc6))) (q (q (w 0x1f640aa85d10926 0x1f6c30f87cf0c2e 0x2b449c87910c22 0xc7c40e82b4836f) (w 0x124c41342238536 0x384150899c845b 0xb340d481f901be 0x1ffc357864f05a6)) (q (w 0x92433e867f0d02 0x8b418d88d1070a 0x59c3d287d50e62 0xdec3e884c70f22) (w 0x2fc3e9875b03a6 0x1c1c065844884df 0x1abc266881b0756 0x19f433f851f0ffe))))) (q (q (q (q (w 0x1efc1c2848f0f42 0x1d6c116826f0636 0x1f4c263859d02ce 0xdec3e88155017e) (w 0x1f3c12a8731069e 0x1f6c30b87d90c3e 0x2b43c889390c22 0x1f6c30b87d91642)) (q (w 0x2b43c889390c22 0x185c59087d8845b 0x1e4449c86110fb6 0x15a212ac14f015a) (w 0xcbc27a854b0a5e 0x1bac211818f0602 0x8b412a875b04e2 0x5541bd85d10596))) (q (q (w 0x187c3e7814f036e 0x18443ed86170fb2 0x8b605689390f22 0x2b7c2a588d1152d) (w 0x220411687810dc6 0x24e40aa814f0b62 0x1f6c2e8861f0f9e 0x1e4430b87d90c22)) (q (w 0x12d418b422d815a 0x956249889d0ba2 0x24e430f88a50f9d 0x2b43c886170fb2) (w 0x9c451e891884df 0x2c241dc875b1176 0x1c1c0c786eb0e92 0x1f4c1bd87d108f6)))) (q (q (q (w 0x160411681b7017e 0x55412a85af0f7e 0x1f6c49c85bf0a5e 0x1f6430f87cf0c22) (w 0xa7e05687910c2e 0x46435b859b07e1 0x99428b84f30606 0xabc3e987d10eb6)) (q (w 0x14f42fc829f0a7a 0x2d43a485691612 0xae42f483310e42 0x1efc13784b70a5e) (w 0x124c12a85810b5e 0x55405f837b0b7e 0x187c3e786170fb2 0x24e43c886110fb6))) (q (q (w 0x46611681b7015a 0xd3c5b886ab0eb5 0x11ec383817f0e62 0x1f4c1bd87d10e92) (w 0x185c3ec8155017e 0x18443ed861f0f9e 0x6dc05689390f22 0x1efa0bfc435045a)) (q (w 0x4643c0817f1506 0x1f6430887db1272 0x46605687910c2e 0x1d6c0c38b331531) (w 0x123c45385570e7a 0x1b8c3c0817f0f7e 0xabc08c82250a96 0x2fc3e981b7045a)))))) (q (q (q (q (q (w 0x187c3ed87d90f9e 0x1e4449c86110c2e 0x53a05fc155015a 0x20fc3dd4119866e) (w 0x10bc23f84810fca 0x1c4c2db84730fb2 0x2734389415581aa 0xbac1b8417f81aa)) (q (w 0x1ed20dbc57f0b0e 0x12340f3422d8166 0x9be07983d684ab 0x6ca0f0c1e1029d) (w 0xa7e14d86c10762 0x1d52057c1d3015d 0x107445683db006e 0x2be14d80ae8543))) (q (q (w 0x1f2415acaf5060d 0x1ee4239847b0fae 0x1f2425189448603 0x11fc23d87d70fc6) (w 0xc063dc830108e6 0xeb41e888030011 0xb4412881d88607 0x1f220ecc29b100a)) (q (w 0x2cc3eb8af508ea 0x257a128c7b90b96 0x77c18387e30822 0x14c43e443178fc6) (w 0x64418b87d708da 0xc0438882510fc6 0x123442642518f72 0xc6218bc0cb0603)))) (q (q (q (w 0xc7e115836311c2 0xfc2197c2e7029d 0xfda020c041006a 0x1d3c00c83d10a2a) (w 0xef4208848d04aa 0x107428882e08663 0xdc62518ade85c3 0x28a416d86371109)) (q (w 0x192a1bdca010b8a 0xdfe4da834b061a 0xa1a1d8c46b16a9 0xec41bf817f0c0e) (w 0x2bf4282801904aa 0x107422e845f14e2 0xdc450082e10b8a 0x13446e837b01ea))) (q (q (w 0x994151837e82ff 0xe4c56b85690a0a 0x29c21bdc41d009a 0x15a21bfc50507a2) (w 0x108e2a883d78a66 0xe3c500836906ca 0xdfc2e2893d0762 0x1552235c2e1083a)) (q (w 0x28041b28387048a 0xe4c24b4387883a 0x8942a8447984fe 0x171420e856906f6) (w 0x5fc411437b873e 0xdea0bfc245080e 0x23742e2838708f2 0x18042c78264848b))))) (q (q (q (q (w 0x17141b484a31242 0xec40bf824484cb 0x10741bf82650b8a 0xe1c235417f85c2) (w 0xdfc170826502fe 0x101c2b4417f883a 0xe2c1c684c30aa2 0x91620e837f06ca)) (q (w 0x996379847b0e3d 0xdee389847b0f95 0x2b841c3c2870c0e 0x1a7c18c845d0af6) (w 0x4bc299822b0552 0x208c261818b0722 0x1343348005080e 0x7c40bf824505de))) (q (q (w 0x10741bf82e10006 0xc6620e837f0aaa 0xe2e0c584950985 0x13425a8945070d) (w 0x80435b899a88bb 0x1fbc3b187eb0403 0x80610087e888d7 0x11ac30387610fda)) (q (w 0x1034433851f0396 0x117c052801f0b02 0x1d3c12a883f0792 0x11e61dc8387085e) (w 0x20fc0e5858105c9 0xf2422f845b08d6 0x11e4411446b8b8a 0x117420e837f0d2e)))) (q (q (q (w 0xe740a782ef05c2 0xc6420e838b136a 0x5fc12282e7009a 0x130c2468386848b) (w 0x5fc1778245072a 0x992122c04d083a 0x2ac13243198ace 0x21ec18c42658216)) (q (w 0x1ba2132c2650c7e 0x99423d87590096 0x20c440b4265829e 0xc9447182b10633) (w 0x1bcc38687050e16 0x68c1bd814f04ca 0x10244ca891501b2 0xe441208697128a))) (q (q (w 0x14f414481670326 0x2b7425c83c90b1a 0x22a4490860106e2 0xe2c12283690946) (w 0xdfc0bf82e705de 0x5fe20e804d05c2 0x2fa122c2890481 0xb860bf826588e6)) (q (w 0x18c3aa862f15f9 0x1fa1c3c3b90006 0x23c405f407f88e6 0xe1c17089168717) (w 0xb8c1ed42e182fe 0x12341a4874f095e 0xc20e82e1128a 0xe5456a417f82fe)))))))) (q (q (q (q (q (q (q (w 0x5fc12842e1871e 0x1c84236871e82ff 0x11761c589c8871f 0xb6a12ec25d029d) (w 0x11aa23cc0350066 0x13e42b4851f0c0e 0x5ac170838d10ce 0x2540a7891b0eaa)) (q (w 0x242c0806d014a 0x17bc22486a301f6 0xed4522883f0946 0x10bc4a2848d0a62) (w 0x1b627385c5083a 0x100c26183950ad1 0x79402085510802 0x171420e886705be))) (q (q (w 0x29142ca8101108a 0xd94518842282d7 0x5ac1cac35f1402 0x40620e8101108a) (w 0x29403682010ec1 0x101c2cb85b90892 0x175c26483e30a3e 0x8a434b86730ad2)) (q (w 0x1340f88ad309f2 0x219c0e5891b0792 0xb7c1778a29029e 0x10742198995072a) (w 0x40400482ab01f2 0xb7c17685c509ce 0x3e42198995072a 0x139c08080090556)))) (q (q (q (w 0x265a036c5c5083a 0x1fb40048433132a 0x3e602685050202 0xdc402689970fd9) (w 0x219a080c0f9048a 0x246c2ca8009006a 0x4041e8883b14a6 0x107407c82451402)) (q (w 0x1f12036c06d1426 0x41207cc7d308da 0x25407b84af102a 0x14c418083490322) (w 0x40615d8945091a 0x3c403fc07f122d 0x24073807e81e3 0x1542078c10101e2))) (q (q (w 0x216c59982450e7e 0xbb414685110db6 0x1004171855e8203 0x6444c4884f095e) (w 0x5ae20e8265122e 0x241448b5f03e1 0x210c076839f05b6 0x6041b3810105de)) (q (w 0x5ae078816b00fe 0x20fc0f882610ca1 0x10c408082e31472 0x243406885370556) (w 0xd240c884af06d2 0x251424685310602 0x1b4078816b0576 0x1ef2036c25102fe))))) (q (q (q (q (w 0x6441a840f18c0e 0x1b43da81018882 0x128c078416b84a2 0x5ac20b848d0972) (w 0x13403687bb04a2 0x163457b8a9a82d7 0xda425189210cbe 0x11b43da80f10b8a)) (q (w 0x94402687bb0f66 0x1eea036c06d02d6 0x5fe19d816b8c2a 0xbbc1cc83691459) (w 0x28b20bfc28902fe 0x11b43da85c5097e 0x1ed2100c6150f76 0x2e8c1d8846d0b8a))) (q (q (w 0x5fc50082ef0402 0x3d423687b48403 0xbbc0bf8b9e8577 0x1edc12882bb0402) (w 0x2a7c0b5417f80da 0xbbc03687b704a2 0x182452c87ba8403 0xb6c2c785810712)) (q (w 0x245cf81eb12ee 0x47a0f5c2ef1176 0x8b421780f51122 0x1eea15dc0c90b5e) (w 0x7ac15d83498c12 0x12cc0b541eb85de 0x7ae0f587bd06d2 0x23143de822d0691)))) (q (q (q (w 0x39c59a807113fe 0x7ac00280070556 0x1edc1288201031a 0x5fc3d982ef00da) (w 0x14b4484877a83d7 0x8062df842f01ea 0x1ef4100822d02d5 0x7ac3d987b70c1e)) (q (w 0x1eda0b5c06d02fe 0x21720bfc70308fe 0x5ac0bf41eb85da 0x5544e4416b80da) (w 0x5fe06a871282ab 0x806036860f0cad 0xe645d28aa315a5 0x12ac02f8a10845b))) (q (q (w 0x10842b4840b0116 0xaee23687c080bf 0x43407a8a370f9e 0x19442c6805f032e) (w 0xe4c2a5825f12fa 0x8b419a88ff1656 0x243440a894702be 0x16fc1b48313141e)) (q (w 0xd2615182e70fce 0x65a1a8c61501a9 0x24340af835100be 0xcd41738313141e) (w 0x97c0f283271462 0xd241d988ff04c2 0x17c4a383b280bf 0x17e1a482a305ce)))))) (q (q (q (q (q (w 0x1b40b583b30691 0x8b44a3415f84a2 0x17c0af8369102a 0x5ac03682510402) (w 0x17e0a782a305ce 0x104c12085050729 0xe640e2815f86d2 0x28741e1869116b6)) (q (w 0x17c2d885e7066e 0x9440a782e70546 0x28c40af405f82d6 0x1220afca0106be) (w 0x11d438240498166 0x57c0b541e588fe 0x28c42b4415f84a2 0x16bc24c844e8403))) (q (q (w 0x90623d87c0845b 0x183c116c709045a 0x8b4047825100da 0x1f3a116c25100da) (w 0x39c170425f8166 0x160c4358b1d000e 0x27f41cc83b11462 0x57c0f5822d05de)) (q (w 0x3d402441eb84a2 0xbbc1cc82890d1e 0x2e2c2ae84fa845b 0x4140a183d10bd2) (w 0x2742e4815d032e 0x28c434782a910d6 0x2a7c1cc82910512 0x20ea082c5c30a0a)))) (q (q (q (w 0x15f42bf84ff05aa 0x14141e8852f0bca 0x12411681050b86 0x414122866a820b) (w 0x57c03681eb0a0a 0x1f02082c25102d6 0x50e23f847b0932 0x576384860f0e29)) (q (w 0xe64177806d0286 0x414128815f04fe 0x1f02082c25110fa 0x2cc3e7847b15ea) (w 0x12b42b0414388fe 0x26c40ae80ed0092 0x57c0b5806d0286 0x21ec35440ed820a))) (q (q (w 0xd9449f4105834e 0x17402980088287 0x126c0f340538236 0x396072811c80bb) (w 0x5764878abf11a5 0x3920afc9611325 0x3960bd8ab9084e 0x1a220b5c4991721)) (q (w 0xef45a7417b8302 0x15ec2518a4083cf 0x8b624c89e083d7 0x2cc2d7875b085e) (w 0xb563b18aab0553 0x1d62170c0ef12c5 0x1e216ac2d508ea 0x25ca03cc1890522))))) (q (q (q (q (w 0x126c3a641898936 0xb5429f875c8523 0x11b42ac875a85cf 0xb543ae82e70eb2) (w 0x128c25e83fd0ec6 0xb543ae846d0eb6 0xaa456742e78ec6 0x1d8c17387590553)) (q (w 0xc4e23d86f885cf 0xb543ae82e70322 0x1d64154876285cf 0x120437c42a985ce) (w 0xb543ae84410322 0xb9e3ab82a90ebe 0xb9c3ac84770ead 0x257c220891e85cf))) (q (q (w 0xb9c20e87630322 0xb543ae82a90ebe 0x208a19bc313066b 0x1d6a1a4c4a3091a) (w 0xcdc3ac834908e6 0x1d7c17383350df2 0x1d8c16a875d0552 0xaa449b8aa48553)) (q (w 0xaa43658aa485ab 0xb540c883130eb2 0xb9e1dd871885ab 0x12e2189c505130d) (w 0xf4c10884111702 0xaa40ef8aa4866b 0x1d8c36a8b06866f 0xd2630b86110ec2)))) (q (q (q (w 0x1d7c16a84810ead 0xaa419b860d0df2 0x1d4a16ac3490ea6 0x185c30382a98552) (w 0x2cc16a875a866f 0xaa216ac3370ec2 0xb543ae861f0c1e 0x152c36685fc8553)) (q (w 0x17f45d3834685ab 0x30c0a743378ba2 0xa9e153814e8187 0x53a12ac0c904a9) (w 0x2544ca42f585ea 0x6ec0a7409b8136 0x6be0d7814e8377 0x53a160c2c1029d))) (q (q (w 0xb0c0a742c5858a 0xc9e193814e8587 0x53a199c333029d 0xb1c0a740cb8196) (w 0xafe15f814e858f 0x53a068c2af01a1 0x31c0a740b98172 0xd1e2d8814e818f)) (q (w 0x53a1a4c5b7029d 0xbcc0a743518b6a 0xbde17b814e85e7 0x53a0dac1b5029d) (w 0xa8c0a742eb85d6 0xd2e157834a8547 0x53a152c2a5029d 0x6fc0a741bd837a))))))) (q (w 0xbfe15782fe837f 0xbea17ec2af05f9 0xabc0e042fb855e 0x71e15781c68383) (w 0xe4c2af0391 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6247244621162348395399592877989894),(6,314471832627739589806016340009),(7,1148541614467727495),(9,1333088032240345093),(14,1491011),(22,886454532439467932373360123908),(23,314467903544966805623409025044),(24,1148557007630295199),(28,8265100717857529208985),(29,11208474767),(32,936859236566360199),(36,16980295873),(38,139103321989303),(40,3300654586221377625692393813007578311145078788),(41,48362825751357528080531601),(42,4575296993365510725678),(46,117108525662341),(47,869295340913229876),(51,64987179291706597158600849),(54,1013416031312281672),(60,8892267498363906302088),(63,14363033752),(64,7932969247039242313863),(70,72845197002109745213046920),(71,139654150996065),(73,124824616379946375282081811),(75,4169428086949006450729),(77,1148541614467227795),(79,1139540463197888669),(80,30528992813381748808515604),(81,7748474768760792842387),(86,14362878038),(87,31133566345106709893292054),(88,954848886466486293),(89,2072663),(91,707149264137011332),(92,84122639949876),(95,1753174),(97,86321931657268),(99,84122639835188),(101,117108257234996),(103,548888),(104,5756068780064155664437),(105,1108010317802823878),(106,138550613057660),(107,954862087519248519),(110,711652309847171095),(114,6789217058079112331409),(117,7859141737247776252037),(118,9372085506265330876488),(120,139651399524424),(123,6641530511650326749316),(124,126458200227942),(125,1031445275242807497),(126,9076766473647195152519),(127,1148536116775149727),(128,8892344070555573952599),(130,126038634221539773659914281),(137,255046176163273525740431646761),(140,139101174472756),(150,1148541614803312848),(153,70124818809619494066225312),(154,139649050722388),(160,232751467765222564116929134614),(161,8523265057949247488175),(162,567041223198804416167482171525),(163,11437553313092724842521),(165,1148557008569901229),(166,1139534415213011092),(167,1474612),(168,139654889734270),(170,138552827879548),(172,487343504965214156688976142665970896117830),(173,5132068673491790788065318878486569),(174,9408708773487171600529),(175,74357498236005668173193351),(176,1085491219550183577),(177,122608365469839),(178,42374213577184149730500987348122329238),(181,9408979022453518540993),(183,287233222680611878381962993672),(184,8264852992934283845665),(185,711647912471830561),(186,139654084345910),(187,9408852893623519674527),(188,1139534415078768788),(189,123709488111775),(191,138550612819992),(196,117111478526099),(205,1148557008301629600),(206,1139543212245393585),(207,31133566345106709893324822),(208,15034024023),(212,13134536697925339521029),(214,11363649242107862032389),(215,95119098552372),(217,31133566403653505653219348),(218,92919806599220),(219,63777921358654241313570964),(221,95118829854772),(222,125905692565556),(223,125905155432500),(224,774711505958502453),(225,1085495067035598984),(227,1026913085091250229),(228,1026915284114505781),(230,15975128093302922223652),(231,2150190453584585897409895756611588),(234,123709958095049),(236,421967749342159459622661977496996930535428),(237,7932820615056929751176),(238,55617081744409742328144007),(239,1139534415212847257),(240,77078282130749906077515828),(241,116561655005209),(242,14228324449),(243,574473699359210129509103747205),(245,77078097902030740524900567),(254,8458074324795143364359369208864785),(256,8892402629995650359482),(257,134705074331846),(259,14295670931),(262,117111143178387),(264,122060220211335),(265,1085498367919390769),(270,1130504673687797908),(273,2352920464969080453205648971374612),(278,1148557009576698066),(279,16980156604),(281,9408924972110761763009),(283,9003002017000365170822),(285,138552693194849),(288,123159530176537),(290,1085495067035574445),(293,7121289988698641997972),(295,262466864817160511051377385499),(296,131954348261448),(297,8892371098751414640836),(298,123709353566341),(299,77078282337941882249027756),(302,1085473625350602804),(303,139103255052384),(305,959370087072440467),(306,1753113),(308,131956428759136),(310,1139543211977121980),(311,1040449725516685447),(313,139652204838937),(314,277330607695589446404865884176),(316,102266461036689),(318,139104798736604),(321,1139538264443289801),(323,139652205052030),(325,14295654548),(328,959377232085852293),(330,138003139313814),(331,33249260523575288963399721),(334,109964048392256),(335,31133566480215799031472148),(336,596757225119606642477297623200),(337,12282388532),(338,12550823988),(339,12013690932),(340,1376296),(342,9076901592632542290120),(344,1387141674136010772),(345,105563317526592),(346,1144046261177589961),(347,9335115471769801638038),(348,1139543212446982320),(349,123159530176599),(350,1148557009375125661),(351,846777896022474804),(352,9002857885867223318580),(353,9002857885867223187508),(354,9002839868169239298100),(355,9002857882567748780084),(356,9334921797192333394068),(362,77078245480487479987011759),(363,9408924968810615922841),(364,9335065929424987136153),(365,855785096552431766),(366,9371954913971772047510),(368,7932969247588931018900),(369,1148550411634417857),(371,574473397349116154739277758617),(372,9408924968811555397777),(373,101717107744820),(377,106115288604724),(378,106115288473652),(379,101716168220724),(381,864792845495894069),(382,864792845495762997),(383,833265997897203765),(384,123709353959572),(385,69823399119555766512722052),(387,17047716080),(389,1085495067035107461),(391,4706086068968265568331064403099785),(392,138551887888471),(393,9408924972110761762992),(394,1148557008301646014),(395,1013427027637084313),(396,1391672764910051398),(399,77076142290419659933319322),(400,1134992872366907445),(403,106115557187636),(404,106115557081245),(406,103915996954781),(407,106115288719412),(408,594280135930703790015199379589),(409,106115557072948),(410,1013431976379097223),(411,42374274424413263212052018733197459612),(412,626455695291396896018006212752),(415,287233222680611878381157646344),(416,1139543211641315502),(418,472912742265432008751646507028),(419,16980549684),(420,16443416628),(421,9298010295745312423989),(424,16443547700),(425,1144014365272825887),(429,11437553313092724973609),(432,106115691282591),(433,140200686117036),(437,7932969247588931018888),(441,9408924968811555725465),(442,9408979020803177095327),(444,9408924972660920287408),(445,138552693424252),(446,120960574955668),(447,8892371093253386739845),(448,9002970490153102155909),(451,8892344071105396547717),(453,139652339761277),(455,117661972529180),(459,8892362091551219982469),(461,7121289991448763343008),(464,586853704731351957705168593062),(465,9408979020254428274903),(466,959350843269759108),(467,139103590686933),(468,9408979020803177193661),(470,1040449724912705683),(472,4990069519117602404424450269700264),(483,8560320698775479427205),(486,2150098843603716459575852614696964),(487,12027664488512367419398),(490,139654084100120),(491,1085498366040080557),(496,17047617633),(501,74357535124984168784773257),(502,11363757329598631878681),(508,1837526928123871298),(519,13208332683068297371689),(524,1108007568553853107),(527,950360688592978068),(532,7932928713543084351635),(533,8301904129062719357064),(534,15052948535398095282194),(542,12544200348022960848916),(544,132506252386464),(545,1139548160853319868),(548,120960574849172),(551,9335151512112028197038),(552,122060220711091),(554,9335137992515777994921),(558,139654889914580),(561,122060220711062),(564,1148536115969646727),(572,855785096552194183),(578,126035018123768025208995866),(584,1108003719121936531),(590,139104395731101),(601,1148557009375518910),(607,9408979023553701093565),(616,7416311779893550694533),(618,13134644792563807584292),(622,9408924951215678365748),(623,1062977070777794724),(629,1612420065151172678),(631,1085478024404041864),(635,3481957),(649,7261417106010843001104984716034092),(654,7932955736791659626649),(659,1842008532686258180),(662,69521167687169556727668870),(664,123709353959584),(667,810733705035423879),(673,100065759387702),(674,1139514613868953628),(695,139104060145843),(699,1031445275377049801),(709,11363757329598631878676),(722,11363757332347545362452),(736,1013428127954034847),(741,16913399905),(742,17047715937),(743,11363757346091440709661),(750,10921557985053821444134),(756,139104060407996),(757,138551887888469),(759,1085491220019945617),(760,132506252460252),(761,13245334269153726152766),(768,140203706269886),(769,7896021713497137275014),(770,74356280539203979342659716),(773,118207768879236),(780,76775681939149551442723009),(785,11363649245956488470569),(786,3481897),(787,9335137992515777699993),(788,139653010137184),(789,32039854985037999560310828),(790,262463237744553761983627837444),(792,1391646373409366038),(793,3514653),(794,3547445),(796,1139543212849692873),(801,3514649),(803,3547421),(806,5172633493308612027633103388770488),(808,1148552611127369911),(809,106115557081140),(810,3547433),(813,1148541614467752086),(814,8301904129064263073949),(817,131956428742752),(818,1139534415213011132),(820,1013428127618572447),(824,1148557009576534197),(825,132507124957360),(829,3547447),(834,3187015),(835,9408915961059860258912),(837,7121127828872801714200),(841,122060220588179),(842,9335137994716411928752),(843,132506520723632),(844,1108003719121903763),(846,1108007568553951367),(848,3514711),(849,990909030104334517),(851,13134545706772720951337),(855,3416421),(856,828750302635278469),(858,7933005276386017091719),(860,2941249),(861,3481959),(864,11363649242107862130708),(865,1148541614467260563),(866,8449568166842304110745),(868,15237560107816880586802),(869,1139543211977121993),(871,7674750867053080682629),(872,77078097640791172657283238),(874,1148557009375469783),(876,8449622213886123122823),(878,72846082535910472374550687),(882,9335043396579886342292),(896,139104060407987),(907,1013430876397641881),(909,1013398437112578076),(910,9076622342514455814294),(918,117108257235078),(924,999917329071923353),(925,7416460411875863240837),(926,864795044384989340),(928,1031424932129742981),(929,77078245453459833969139895),(930,11363577191111095369757),(931,16913400000),(932,14363033800),(934,990909029500002437),(935,8117526773515532419205),(936,828750302635253896),(938,8892375602350102446216),(947,1148557009375502524),(957,9408708772936409096342),(976,1148557009039925461),(980,1031441426146336915),(982,11437445230550093045801),(983,7859141737249454194841),(984,1139540462862327995),(1016,999917328870596761),(1020,14228717665),(1021,1044949476249731207),(1022,15034138836),(1023,3383607),(1024,140203706269907),(1026,1396149973036736534),(1027,76472786306872102081863816),(1028,968373436022988947),(1029,1148557009039884501),(1030,1148539965200285846),(1031,1148536116573626521),(1032,959382182841196677),(1033,851279296895164548),(1034,1148524020133961863),(1035,1612349146651205702),(1036,1148557009576755388),(1037,93695551328666361425813529),(1039,869283249036984350),(1040,455608181404255965171851526174),(1041,1085491220154384585),(1042,17047617728),(1046,64987179143083960426365063),(1047,7859159753297432559769),(1048,2941237),(1049,76473561187226685007274180),(1050,73753182891143743537709225),(1051,2287643992259098345492),(1052,1112492474403037332),(1054,9076811512392851906713),(1055,1099002018432434377),(1056,1148557009576886460),(1058,9408852905719019782279),(1059,1387141674270367764),(1060,106115355779241),(1061,7822288786995836600404),(1063,1085491220020011168),(1064,1387138925356941332),(1065,89767428043307229095829545),(1066,110511187443849),(1067,8855126288044705611828),(1068,38387195256937462955900969),(1070,8892199942722308997289),(1071,968384434159108228),(1073,9408708773486836048025),(1074,9408924967162288283820),(1076,9408695262688423854230),(1077,9224241334949502181530),(1078,968375087236694163),(1080,1139543211641364661),(1081,3984960646211910934569),(1083,127556839325832),(1084,628943061603883831368224251945),(1085,3416373),(1086,139104395952316),(1087,139104395690141),(1089,8892199942722309013664),(1090,74356059178275094559817878),(1091,140200551833772),(1093,7822144650911939199040),(1094,7895931627206777421888),(1095,725165861937872960),(1097,1148555359906750654),(1098,3383655),(1099,93997782959210404992327709),(1100,9335137999664684245200),(1101,950360688727212182),(1102,9408979023553902657756),(1103,160950945412874526877777371156),(1105,9408663735840623763606),(1106,139104395993310),(1109,1085498367650955461),(1111,828754151395762311),(1112,9335137994716411928769),(1113,1148557009979605180),(1114,2287643992258964013076),(1116,824242854582861956),(1117,100615582834820),(1118,14227767361),(1119,631417430045889027577119703174),(1120,7932969247039242313876),(1121,117111478526100),(1122,7933059319581075726472),(1125,4949492320208892375097999055290536),(1126,86321931657350),(1128,139100905971886),(1129,7121298997548305088657),(1130,11363716799950899028004),(1131,1396149973036736550),(1132,10920927384338698674214),(1135,1085498367650955437),(1137,810733705034899477),(1138,1139534414273323161),(1139,7859218300090709098629),(1140,1139534415213011140),(1142,1139534415213011077),(1144,139652204830807),(1145,138551887798344),(1146,1148557009711120574),(1147,7932955736241568268441),(1148,7932928714642126086279),(1152,1062975421308903557),(1153,77077507372001861825790112),(1154,287228385649131817761157406740),(1156,1108003719927357575),(1157,116558433779785),(1158,1148524020133961878),(1160,999917328065093785),(1161,4990042279903893536822650238845076),(1162,596759340850327303037004316812),(1166,77076142303933757819977876),(1168,9408965501208202059959),(1171,6789122479188201316487),(1172,1044956623545114822),(1173,116561655562324),(1174,138554573062240),(1176,16913400032),(1177,1135039059909337241),(1178,1085495067840946312),(1179,139103322054816),(1181,139104395436093),(1184,139654889406488),(1185,139102986444973),(1186,123709958037705),(1189,131951596920856),(1190,846777897163235461),(1191,138554572472344),(1192,16913170549),(1193,1049465172316979241),(1194,138552693219412),(1195,138551887913032),(1196,138553766961252),(1197,138553901178982),(1198,139650191564854),(1199,9408852905719489896601),(1202,15385435801578570661908),(1203,1022418282630906004),(1204,968391031027835033),(1205,9408965512751396298927),(1207,1148541614467629206),(1210,139652204830804),(1212,17047715953),(1213,8302025743298779676831),(1216,8449437547608159715461),(1217,9408947467565487456367),(1220,8892344075503443386521),(1222,16913006719),(1223,1612349146651205670),(1224,1052338497703708889209842769924),(1226,1148541614467727510),(1228,631422266376334271001060966557),(1229,1612345298226036774),(1231,9408978992213794414773),(1232,9408947495607329104049),(1233,13423018069),(1234,139102583947348),(1236,8892371100951109099721),(1237,881482829618542753614930550825),(1238,8301904129064263057567),(1239,954848893111279751),(1240,139101174472878),(1241,107598678076771388835110957),(1242,1135011022027219100),(1243,117661972824128),(1245,9408947495606255337644),(1246,1148555360443547711),(1247,123158724870229),(1248,16913399873),(1249,7932955736241568268423),(1251,139650862653504),(1252,138552828133500),(1255,93091014645392451370721300),(1256,631425893670432554441829171358),(1258,8892375602350102462660),(1260,17047715905),(1261,16913301621),(1263,1099008615971987666),(1265,1148557008301629650),(1268,1139543211641413805),(1271,13208364209366676987945),(1273,1148557008100319422),(1275,1148557007630377119),(1276,13208332681418425950249),(1277,117110136283270),(1279,9408708772937214402710),(1286,1085481871217647725),(1291,8892344074403931463833),(1293,1148557009039663285),(1297,9408924972110828986569),(1298,108312969494662),(1299,1040449725718405270),(1303,139652204601428),(1304,132504104681649),(1305,16913006689),(1306,11437229051169768464409),(1307,134154714497172),(1308,9408695262138332397718),(1311,77078356160951372085706926),(1313,515036255498959824157760618630),(1314,968389382095954055),(1315,959381083329708168),(1316,9076798001594171441302),(1317,9408947495606255362220),(1318,31133566412661804285370376),(1319,9408663734191759081622),(1320,8560329699926614810760),(1323,1148557008100139191),(1325,1148555360108077246),(1326,2941239),(1327,1616826354777866278),(1329,1148555358832697527),(1331,13208364209364596613161),(1332,9408708772937214509209),(1333,968391031363379333),(1335,53498768002128574111096840),(1336,1044949476249747589),(1338,824242854582960260),(1339,70124818773587398310961287),(1341,7674750867053080666247),(1342,93699942342885263777652774),(1343,110514207334533),(1344,9408965512754818957487),(1345,140204713058517),(1346,1031441426750709908),(1351,77077322904563873509220500),(1353,7416419879479216906373),(1357,74357424408490929508909190),(1360,869283245211238424),(1361,1148550411634352305),(1367,869283249036984348),(1369,138553498411104),(1371,905307647540011140),(1373,1148524019999645856),(1374,70126147029229947958919301),(1376,828750302635262087),(1378,1108003720128938134),(1379,77078356160951919358443701),(1384,58336611337101117405700117),(1387,8892393620598513279152),(1389,13134604257418516668452),(1390,1085491220154228896),(1392,1098999269653364869),(1393,1148557009710727279),(1395,1148550411030347951),(1396,1067480668995920070),(1397,1013431976714576025),(1399,990910129817165977),(1400,990909029500035205),(1402,139102651064521),(1403,138003609215111),(1404,9371648620261259255829),(1406,1013420430365622405),(1407,1148536116774953113),(1408,1139528917520195737),(1409,13134604254669603110948),(1413,8560325195777231626436),(1414,8449599694788474871961),(1415,123158188236896),(1420,93091568137790504300855325),(1421,124809670992073),(1426,107598678099294884866072612),(1427,1139548161054572741),(1432,1148557008704118973),(1435,4888516330822665503396764843049092),(1436,123157517164598),(1442,4665409825786960047547857780129925),(1444,1860047126156582982),(1445,132506520723620),(1448,1085497268139270320),(1449,9408947495606993559729),(1451,8560320698774204096645),(1453,1139543212245459132),(1454,9335138000214372655293),(1456,93997782959226897801060393),(1459,76473450430185653370912864),(1462,1139543212446785712),(1464,31133566480219647456485417),(1466,11363577191111229612061),(1470,77077913340000114918678686),(1471,272377941065462160914611748886),(1473,13208945173718607781929),(1474,7084410015749359648926),(1479,16107962433),(1488,8892235973167320187033),(1489,8892199942722308874393),(1491,9335137999663073304749),(1494,9335137992516583301273)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1970206 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x53a1a1c343029d 0x24340a7432d865a 0xd964a6814e86bf 0x53a1b3c969029d) (w 0x267c0a7437191a2 0xece4c0814e872b 0x53a1e1c8d3029d 0xabc4da442192ce)) (q (w 0xb26164814e8847 0x53a213c603029d 0x81c0a7437586ea 0x11ae408814e840f) (w 0x53a24bc91d029d 0x2a4c0a744b5958e 0x1336586814e897b 0x53a269c809029d))) (q (q (w 0x1ebc0a742d985b2 0x1396535814e89af 0x53a279caef029d 0x10a40a740398072) (w 0x13d64fd814e8853 0x53a06bc2af01ad 0x1c740a744f98e76 0x13fe3a0814e89f7)) (q (w 0x53a28dc2af0e79 0x228c0a74521951e 0x14fe481814e8a4b 0x2cda2aac2af11c5) (w 0x2aec0a74557855e 0x157641c814e8ab3 0xe822afcb57029d 0x21c40a743a1855e)))) (q (q (q (w 0xd061a0814e8ac3 0x3da2b3c6dd029d 0x92c0a740f7855e 0x15f6417814e8497) (w 0x204a2c1c6a3029d 0x8340a7459b855e 0x98e131814e841b 0x53a2cec815029d)) (q (w 0xabc46545b19202 0x14de15785368b6b 0x53a06ac0d5029d 0xabc187421d843a) (w 0x107e20f814e861f 0x53a075c0eb029d 0x5540a7417f82fe 0x6de0db814e82ab))) (q (q (w 0x53a2dbca1b029d 0x19c40a74317862e 0x5760ae814e8b73 0xb9a072c0e5029d) (w 0xabc19b414f855e 0xbfc240806c855f 0x7dc3e483730e0a 0x7ec0d182c685cf)) (q (w 0x26c27886bf0caa 0x14f423081030792 0x15ec2c6858f15ee 0x1ba42ff86010096) (w 0x1ecc56e8193071a 0x1dfc0bb81d30902 0x154c173832f0ca6 0x292c14482250212))))) (q (q (q (q (w 0x12e3e284a30b7a 0xe340bbc6170f1d 0x2b744ca858d0bfe 0x78e0f184a30b7a) (w 0x12e0f1804b02ed 0x137a0bbc29b1631 0x78e295856d07f6 0xb9e0e98a5f13dd)) (q (w 0xcbe25184110981 0xc0a19bc5bd1491 0x17a2181c3d10d9e 0x24421b9c3fd07fe) (w 0x64427c44618952 0x137e25188228983 0x15dc3f586cb12b1 0x2f400444f189be))) (q (q (w 0x290a2e1caf109f3 0x14ec0ca8279044a 0x137c25d87430662 0x1034303879f0946) (w 0x1d3c00c801f07a2 0x10442e0857704aa 0x1e741da883f0af6 0x291418085c315ea)) (q (w 0x26c4e34279885e 0x29143ce82790012 0x26e217830115ea 0x2bd41ee897900d9) (w 0x10bc41f857b1242 0x1726208874e84f3 0x128c57a89d90135 0x290a2ebc2790d26)))) (q (q (q (w 0x14ec0ca8225047a 0x1fdc25184df0976 0x6400f840d0c22 0x15dc00485c30e9a) (w 0x10442eb8a450b82 0x10bc1da830115ea 0x26c30b82790136 0x2bd44ad409b84f2)) (q (w 0x1fbc26f81ea84f3 0x10bc41f857904f2 0x9e6019800883d7 0xf442e4809507e2) (w 0xed418081eb144e 0x29ec56241eb8822 0xbf45a244bb87a6 0x14ec0c08225047a))) (q (q (w 0xcc4081840d12f6 0x254004874d003e 0x7ac273809b0aee 0x12ec2c1830115ea) (w 0xed4217883f0af2 0x196c15a40958822 0x1aec2894095812a 0x19dc0d58129024e)) (q (w 0x36c0b488b50282 0x1c4c392835d028e 0x50614d86070e6a 0x56430c81cb0741) (w 0x13dc288828d146a 0x19b43b187ff112a 0xfb4057879f0cce 0x1cdc39380db0c2e)))))) (q (q (q (q (q (w 0xa6c0a087f70e2a 0x25743c3414189ce 0x50600e814102b3 0x15e425d85c30601) (w 0x10441da842f107e 0x8f63a683a48357 0x3de562874f01ed 0xf240a084a51289)) (q (w 0x2bd404d857701ee 0x137c2cc80a50b06 0x12ec11e809509e2 0xed4217883f0af2) (w 0x6ac0f583010822 0x2542508944812b 0x26e1e789f8812b 0x206a07bc2510f35))) (q (q (w 0x123404a414194ba 0x6ae23d872e812b 0x20020f5c41d0cd1 0x25bc4ca83c909d6) (w 0x2004232423d8946 0x8c44d942518b7a 0x108420585b08463 0x6fc03183bf0052)) (q (w 0xc1402a42b585ea 0x225c3d68873049a 0x16dc3e182970456 0x1f1438f853d0a96) (w 0x21fc47a852f0886 0x1f2c2e884b3097e 0x128c3e086150f92 0x16f43e488651096)))) (q (q (q (w 0xa6c168424d8f9a 0x1edc5b387e4852f 0x254240878c85fb 0xcc423d878e8663) (w 0x118c08882c48743 0x6da101c20308a2 0x29f20dbc7f101ea 0xb121e7c3c909d2)) (q (w 0x5721f6c5790b12 0x55c46b415d85ea 0x74407082d082af 0xa6c0ab82d083a3) (w 0x257c1fe8aea82af 0x142c26d440b8946 0x46a210c3b70a56 0xe62221c05901e6))) (q (q (w 0x25ac1cc427f84fe 0x70a228c3630456 0x5401641c38a16 0x5614d86c10d4e) (w 0xb61778ba30761 0x2fa1d8c1810acd 0xbd43a344bb8166 0x13340658499023e)) (q (w 0x10bc1ed803f0a16 0xeec1f883f70a06 0x4d226fc7a910aa 0xe3425586010c1a) (w 0x10bc21a82fb02fa 0x24cc21f811f0236 0x10fc08f83dd01ee 0x704112854f1382))))) (q (q (q (q (w 0x1264246840709c6 0xf6c01f81450a16 0xfc41fb8503085e 0x16cc26f88550776) (w 0xfe36285910f52 0x1d1c30987170fc9 0x27041ee80f70b96 0x137c01f85b50a6a)) (q (w 0x16cc36283f70a16 0x1ea442a85910776 0x51630a8662807f 0x24c221fc3fd007d) (w 0x104421f814f0a16 0xffc41a414f807e 0xfc2c883bb0b66 0x53c21784ba8823))) (q (q (w 0xff4266414f8822 0x3ea01fc03f029e 0xfc20a7c03f091a 0x1641e9841187fa) (w 0x2fc0598930887f 0x1ea4004814f087e 0xfc07d85b30702 0x2adc1fb414f8776)) (q (w 0x11be23780be8977 0x53c28583fd0975 0x1ea401f80fb0702 0x54201fc3bb0b66) (w 0xc3c54240fb931a 0x661dd80650032 0x1a5c11c820b0381 0x6628580191696)))) (q (q (q (w 0xeec00c83fd07ed 0x164421040198a16 0x10c41e380d0829f 0x6422384490b22) (w 0x142c01f83bb0b66 0x16cc0a784468033 0x6600c849b0776 0x64068c20d0011)) (q (w 0x104c3fd414f8776 0x157c2c8846a82a3 0xeec0a8814e841b 0x662858019041a) (w 0x53e2e686290fc9 0x2172106cb0f0fc9 0x97c0a7423986c6 0xe0644385fc861f))) (q (q (w 0x1032156c5790559 0xb541b843bb87ce 0xf9e31a8176878f 0x21f20eac4a303a9) (w 0x124c0ea44318926 0x9ce04a827303ab 0x122235c46d0159 0x2394382427384e6)) (q (w 0x1c1c446819a8977 0x12c423584bb0166 0x1c520cdc1d50706 0x66e139819b11ca) (w 0x66a139c0f70c1a 0x12ee02481df1296 0xaa45b881190861 0x12ec458870b08aa))))))) (q (q (q (q (q (q (w 0x2a841ae80950e0a 0x12c402481df126e 0xe4c11744558336 0x1414129852f15ae) (w 0x24dc22a870d07aa 0x66c2f6804903be 0xe0c297827288ab 0x51c0d5427387ba)) (q (w 0x183407b41478ffe 0x211c0a386668357 0x17a418d81190162 0x9cc04f817b0926) (w 0x12422a819b012a 0x2c617c82a8813f 0x145a0a3c1df0091 0xe4c15c856916ba))) (q (q (w 0x14bc2f484170986 0x11dc485417b8926 0x66c4d187b28337 0x51c139c09f0337) (w 0x15a413085568573 0xfec201822b00de 0xe441c9853702f6 0xe9c2f7832b067a)) (q (w 0x10bc136844102f2 0x2eb405688e911da 0xae424780b313d2 0x6ac3de406f813e) (w 0x10bc4f183d50902 0x124037809f0706 0x2692037c14704e6 0x11ac17a82c90196)))) (q (q (q (w 0x2b603781df0322 0x1220a3c09f1256 0x1bc08c81470cca 0x12604f80ad1346) (w 0x1be3bf846d0f01 0x213a04fc3c51579 0x12ac53140ad831e 0x13cc2008366828f)) (q (w 0x17f20bdc0bf02f3 0x181c3f3818f8d0e 0x464329838901aa 0x9c15f821d07da) (w 0x9e06382f50246 0x4640d5c60701a9 0x9ce06382f5057e 0x2b6c3ef83d10831))) (q (q (w 0x1edc2f2851f095a 0xb3c33a86af08ee 0xb0c2ae82990b1e 0x181c06a83470232) (w 0x17b41ae82730346 0x1e0c06c82e10e66 0x31c17a811f01ea 0x9ce3e087dd0b4e)) (q (w 0x26fa15cc3470b71 0x1f8c432845f09de 0x63a167c1bb0c26 0x87432983890b7a) (w 0xae406a82cf057e 0x1f0401382730fce 0x31c17a811f0246 0x86428c809e804f))))) (q (q (q (q (w 0x17f4130854d0a96 0x63e11082a8813f 0xe2406a809f0c51 0xafc08c86530726) (w 0xecc0df85890b1e 0xbd40918027056a 0x43c2334027818e 0x153412d83d9073e)) (q (w 0x181c3f383630bfa 0x464199865301aa 0x18c20f821d07da 0xbd4013801b06ca) (w 0x13743314027818e 0x6fe13085fc813f 0x9e0bd8027017d 0x88625184970bfd))) (q (q (w 0xfb4110847701e1 0x8844ba801b043a 0x35400d821d07da 0x64416484c10246) (w 0x2fc17a80c7004e 0x10a4004401b82f6 0xb0a013c2f50322 0x1f9a110c3470232)) (q (w 0x88406a8607013e 0xbd400480b9054e 0x27e05f801b004e 0x6aa139c3270261) (w 0x2405c82a70442 0x198a0d5c01b05ea 0x92c17a81c50472 0x7141138130838b)))) (q (q (q (w 0xb0c1a881ab0fce 0x27c447817d04e6 0x88406a84d30706 0x9c00480b9054e) (w 0x6e17a801b017e 0x9e3db84770f81 0x17b401383d305b9 0xfc2013c17d01e6)) (q (w 0x198a04fc40307fe 0x1641f880b98826 0x1f7c51187e28357 0x1a6c27b8b0309aa) (w 0xeac26c843d0fba 0x1f042cf81a30356 0x16e406a8591084a 0xbd408f80a50afe))) (q (q (w 0x16f4233805910ee 0x99c02141ab81e6 0x194c1c485fd04c2 0xbd402c81ab0582) (w 0x3542458595052a 0x16f4233857f0b72 0x1f0401387e701e6 0x9e3e089bf155e)) (q (w 0x6c01383d3137d 0x9e0bd87c1017e 0x20a0d5c61301a9 0x10e021850104ce) (w 0x26fa0e2c60d0fcd 0x9c3e082f50d6a 0x9e05f817b0036 0x3c6078847712e9)))))) (q (q (q (q (q (w 0x1f3411cc4770f79 0x84425180f084e7 0x1ad406a80f30242 0x9c17a819103be) (w 0x6e05f817b0036 0x28941f840278c2a 0x3c607980e90406 0x6a0bdc4750035)) (q (w 0x5ec05f8179145e 0x6e01380d50572 0x27e2013c61501a9 0x3d427d417b94ba) (w 0x8460c689268407 0xb0a0eec27703b9 0xaea153c57b0b1e 0x15f4290801b004e))) (q (q (w 0x17ea110c2f50442 0xb9c3ef42b58956 0x18543ee42c38f06 0x157425a8026859f) (w 0x14f42a382c305ea 0x28c41cc834d0532 0x6f40d782a9059e 0x35415382a508a2)) (q (w 0xa8c17a855d096a 0xad412585210442 0x6c22984dd02fa 0x148417a82a70aba) (w 0x6f630a87c082fb 0xae40a2c14501a9 0x6a0bec17d0a42 0x53a110c0d50166)))) (q (q (q (w 0x5f411082a78bb2 0x15f4478801a8443 0xbd416480d502fa 0x2cc06a417d8322) (w 0xe6c152817c856b 0xbd412582210322 0x114c26e84ae82fb 0xec44c481910036)) (q (w 0x4640d5422185ea 0x8841c183dd01ee 0x135c42541ab82fa 0xccc30382f5026a) (w 0xf0c236811901aa 0x6c229842702ba 0xbd408e8ac102fa 0x39617a80e50322))) (q (q (w 0x1f220aec46d0035 0x1f3426e82218c26 0x5f408c80d50c0e 0x2b04038424b8322) (w 0x64417a842b01d6 0x6c236824a80e3 0x1c60d580e500e2 0x26b4083820712e9)) (q (w 0x39619984530416 0x23c2075c1330ca5 0x6c2298107040e 0xe7c1b0811901aa) (w 0x47407280eb042a 0xbd400d8ac10246 0x64408c80d50666 0x15640be807102ba))))) (q (q (q (q (w 0x2df2038c19100e2 0x6c229865306c6 0x218c038817d0666 0x5f41938a3105ea) (w 0x39408c814481cb 0x9a072c07102fa 0xa9c06a40278232 0x394038817d0232)) (q (w 0x1f0400c87b680e3 0x3ae15d801a81cb 0x3ac013c02702f9 0x167445c835e81d7) (w 0x3540138662820f 0x18a2013c17d0232 0x5f408c80d514d2 0x19ca08ec0710546))) (q (q (w 0xe428b811d04c2 0x50c1ee83271462 0xbd40be80eb0ca6 0x9c2a9805f0546) (w 0x41c0a7402780e2 0x5f408c802709fe 0x46406a861500e2 0x156429f402782fa)) (q (w 0xbd43298143060e 0x1c40c8825d0546 0x9e0be8119004e 0xe600d86130569) (w 0xe2a02bc0570551 0xe442b819109ba 0x6c05980d508a6 0x6f401380cb02ba)))) (q (q (q (w 0x32c00d80b301aa 0x4ea013c15d004e 0x178a01cc63302ae 0x44c3ee405f93be) (w 0x12b439c40718f06 0x2a0c3c340cb8f12 0x1e0c30d86150f0a 0x3cc2de89090ef6)) (q (w 0x12b434e40eb8012 0x3cc090819101d6 0x41e1b588c50012 0x113c288840102a1) (w 0x8940e481dc8227 0x171459c411d804e 0x64407580cb020e 0x231400480f30242))) (q (q (w 0x11f43dd40cb86d6 0x10b2083c61501d7 0x4ec36485270252 0xebc2ef85db01be) (w 0xd3458184cf116a 0x14f410c85fd0346 0xaa440b87e3051a 0x225427b86330c26)) (q (w 0x199c336866f00e2 0x162c19284c70fce 0x2a8455787dd0c0e 0x41c3f287df0f6e) (w 0xa6c1658109019e 0x48e0c88167004e 0x242456283c910be 0x15ec2cc85af0b66)))))))) (q (q (q (q (q (q (q (w 0x231422984350af2 0x484137802b0196 0x4ce079811f014a 0x199c33787ff0071) (w 0x644593814e8073 0x3cc090880d15ee 0x41a0a1c133088e 0xdac25684031016)) (q (w 0x111c07981210322 0x15a20a2c1430266 0x17542fa82a91092 0xfec20181231356) (w 0x168421a83ab0782 0x162c33684f7029e 0x9c55786130fc6 0x18b2091c1910fca))) (q (q (w 0x55c03a807703ae 0x4ec09f8127024a 0xf240918447090e 0x242456287ff0c66) (w 0x162c2de86670cde 0x33c3f2814f064a 0x2940b3802b08a6 0x4245508027023e)) (q (w 0x1f8410886ed155e 0x3cc09081910fbe 0x8b4256402b84de 0x4840c8836b0056) (w 0x1264083402b81e6 0x32c099802b028a 0x1d624c814e8057 0x644015880d0286)))) (q (q (q (w 0x44a015c0f30242 0x1f8c0ad82a9023a 0x1f740a7835d0c1a 0x4243ef8aa10fce) (w 0x1de013803f0322 0xa5456285bd0c1e 0x3cc09088c510be 0x47408983e0819f)) (q (w 0x217c56285bd007e 0x178a089c0f3118a 0x6cc28f83ab087e 0x1fac08982a910f2) (w 0x29414d80cf0fde 0x16f403b8027007e 0x231442f8295158a 0x53c0798121023e))) (q (q (w 0x217c56285bd0322 0xac0798121118a 0xae065826f0266 0x2202ac05511b1) (w 0xff42b440778056 0x15a41fe837c819f 0x15ec44983630a66 0x10bc137872d146e)) (q (w 0x120423b87090f82 0x65a089c5471546 0x4761cf82df01ea 0x44e17181130f6d) (w 0x48e2a38aa30ce5 0x1f3c09185050341 0xf4406941138226 0x1f72069c5bb1446))))) (q (q (q (q (w 0x11ec44a80e5102e 0x2ac42386670902 0xf9c07241238f06 0x3453387dd0d7e) (w 0x1f9c3db8ba10552 0x48c38487830b42 0xaa40f18070824b 0xf640018a770b36)) (q (w 0x48c384812507ba 0xcac51881190636 0x98429e833d0e46 0xf244d885490fbe) (w 0x48e177851c8233 0x496282885510ed 0x26e263840f0135 0x119c2098855100d))) (q (q (w 0xf3c3f385bd0922 0x27e427686110792 0x97c1a782cd0ae6 0x4ce35b867503a6) (w 0x1a1425f809b05f9 0x18843f386df0b7a 0x1e4c00d87ad06ba 0x97c2ec85530266)) (q (w 0x36435b86750f6e 0x2cc06d870901c2 0x124442a83f08267 0x299c2f183c907fa) (w 0x16b429e8535076e 0x1f742e885bd11ea 0xd341ae80970fce 0x97c059801b0f5a)))) (q (q (q (w 0x1e4a00dc6b70cea 0x1f8c00d8097971e 0x1edc06d87090266 0x13b42de8ae28037) (w 0xd341ae85730fce 0x97c00d82d305a2 0x6e35b867503a6 0xe72099c289048d)) (q (w 0x185c3f2414386c6 0x5c20abc25f028b 0x18443f3415d82e6 0x1f9c04a87bc82e3) (w 0x42423f82870902 0x5f6182822a82e7 0x20ca0d5c5d11165 0x144415441b38b5a))) (q (q (w 0x75e013868a837b 0x1720eecad1004d 0x106c03c405d819a 0x3361b6827e80f3) (w 0x5da0f1c36d1501 0xefc0e141778b56 0x82e2df83808387 0x14a0dbc027036d)) (q (w 0x168c0fe40538306 0x5ae2d7816a83fb 0x17a108c3e30775 0xa04154405f8b5e) (w 0x92e14282a8842b 0xaa20d8c1b10551 0x9dc15441af835e 0x9de14682a884bb)))))) (q (q (q (q (q (w 0xaa213fc50d0551 0x141c15442818a1e 0xa3628482a8850b 0xaa2151c2ed0551) (w 0xa3c15442a585e6 0x9ee13d82a8851f 0xaa2102c2050551 0x1ac154406980d2)) (q (w 0x18603082a880d7 0xaa202dc05b0551 0xbc415441b5836a 0x85e10b82a8854f) (w 0xaa2107c20f0551 0x6e415442098412 0x19603282a88373 0xaa215ac2f70551))) (q (q (w 0x864154421b8436 0x87e10f82a88433 0x7ba0f9c1f703e5 0x7dc0f641ef83ee) (w 0x7c60fb81f083db 0x71a0e0c1f70381 0x7dc14941c783ee 0xaa60fb85188527)) (q (w 0xbfa15dc1f70a29 0x7dc17d42c383ee 0x136c12181c083ef 0x6f41f942c989c2) (w 0xda401642cf80d6 0xb7e151839e805b 0x2942173c3db13a9 0xa941cc42ed883a)))) (q (q (q (w 0x92c13d822a85e3 0x79e00181e68457 0x92e03581bd07e9 0x482179c42303e1) (w 0x2217ac75114ea 0x2da17ac2f508f2 0x61446086b10102 0x222a040c0f505de)) (q (w 0x184358811f0192 0x15c01540b781ea 0x10bc29680b7030b 0xeb40928268816f) (w 0x54c256426987a2 0x182c16e42f78bda 0x54c2f682cf077e 0xcf40bb8722859f))) (q (q (w 0x18443c982fd0636 0x19d443d814f0c0e 0x17b41ae82cf0f5a 0x132c13487df07ba) (w 0xb720bbc03f0f82 0x17b40bb878301ea 0x1264223417782a6 0x9a612f85af085e)) (q (w 0x10bc52284f90891 0xed420983ee859f 0xbe628283d105bb 0xbee3e785bd029d) (w 0xbec562869904f1 0x111c22683fd07e2 0x9e63db87cf085e 0x17542fa82010f25))))) (q (q (q (q (w 0xff4203814f0c2e 0x11143f280990b2e 0x26442f82788133 0x1edc3e7842f088a) (w 0x2be06d80ae8133 0x291407e87830e66 0x185c328879281b7 0x205c3c1853d029e)) (q (w 0xc9408286b713f2 0x2f434c87230792 0x160c22380db0012 0x131c264842f0132) (w 0x1f3c3f282f90fbe 0x1f0400c87dd08e6 0x11fc24087b708f6 0x9dc1b482de8133))) (q (q (w 0x1a40cb86170f26 0x1f94254841307ee 0x1f3c21784470b5e 0x11ec3e0810908e6) (w 0x11fc3c184810f6e 0x241678693029e 0x1f3c21784470b5e 0x1edc23d87c108e6)) (q (w 0x1a623f87830902 0x2bc205ec4e501a1 0x6f443b40d18936 0x217c02d86130fc6) (w 0x11cc3e780d10012 0x11fc3e084810f6e 0x2643f140db88f6 0x170c06d869d0c26)))) (q (q (q (w 0xed4461849b0312 0x1f3c06885bd085e 0x1f0424087b708e6 0x1f9204cc5d908f6) (w 0x1edc04c80d195ea 0x11cc24087c10f9e 0x44c3c9409988f6 0x36e30986170fc6)) (q (w 0xa5a07ec0c51185 0x26ac0e986b30cf6 0x3f438441058fbe 0xddc0f840fd8132) (w 0xeb4155886d10d2 0x18c03580590012 0x25a0c4c0f5023e 0x187444740978102))) (q (q (w 0xcf424f86e48403 0x2e3c3c986130fca 0x26438487e30402 0x82410088ae859f) (w 0x8940e084e28413 0xb7e15d81ef076e 0x7a419488411565 0x80435a81f705be)) (q (w 0x1e0a0f4c7e30596 0x1f8c10481e9012e 0x16f423385910afe 0x1640798877013e) (w 0x894041409787a6 0xfc427184150382 0x2aca0e0c09f076e 0xaec0218415100e))))))) (q (q (q (q (q (q (w 0x15fc23487e30382 0x21dc2de84670b22 0x16441683d308c6 0x18743c9404381e6) (w 0x10c10086b50162 0x233406080c3012e 0x26438487e3059e 0x28a021c0fd0ffa)) (q (w 0x8ac2b640978256 0x182c0048433012e 0xfdc46683b90806 0x1ac43b841307a6) (w 0x26438480a3837a 0x30602180fd0ffa 0x17fc29e834d16fd 0xd340dd89ba8257))) (q (q (w 0x1afc33d82d3052e 0x117c26381d313f2 0xa43ee87df0792 0x1ec0e1837f09de) (w 0x1e0c46680630772 0x36407a80f30c16 0x4aa014c4130b7a 0x16f423282510b1a)) (q (w 0x1f7203dc1d30792 0x189435d85dd1336 0x28c44cc412b83a6 0x13441f58009012e) (w 0xd3c3c9888f0236 0x23341e885bd069a 0x12a4399845b07a6 0xe1449d817e812f)))) (q (q (q (w 0x1e4c0ae861704e2 0x12a404b87ad004e 0x1a0c38480670dda 0xf241e887df0256) (w 0x156c420817e80cf 0x7dc1fb8617065a 0x47c1dc8aaf111e 0x21542a580090236)) (q (w 0x1194128857f0866 0x104c2de813700ce 0x1c241e988cd0052 0xf2409586770596) (w 0x832033c3d10fbe 0x1e0c04bc081057a 0x232033c70900ce 0x270c44381630306))) (q (q (w 0x1ad40fb80c2811b 0x21540c1807900a6 0x14c16a808280a7 0x1014004882d011a) (w 0x215404f83f10772 0x119c23182950b2a 0xa403384610922 0x26438480c10826)) (q (w 0x10c07e87fd0b7a 0x25c16a81ee80a7 0x2154092809f0b7a 0x104c2de8491052a) (w 0x7ca014c0a30052 0xa41e983d1012e 0x1ff402180530146 0xa604c870901fa))))) (q (q (q (q (w 0x185c06d888f1225 0x182c58087e50b7a 0x1f3c062842f00ba 0x1edc23b87c10e12) (w 0xa604c80290342 0x2254168845713f1 0x2e3a021c1d30ffe 0x14e30b87e51506)) (q (w 0x17621785b30459 0xf044fc84c50591 0x3242c58667112a 0x1743f28a37014a) (w 0x1c8c0d087cf085e 0x1f3a02ec5b30052 0x1c2033c5bd0342 0x17616583dd00ba))) (q (q (w 0x41439685b3146d 0xf7c56280d901e6 0x1f3c217805d0792 0xf7427380670342) (w 0x1dec029879280bb 0x1e0c07a852d1212 0x6843e7842f00ba 0x1761ee84e700ce)) (q (w 0x1f942d784991031 0x2aca033c31b064a 0x1e4c08987e302d6 0x12642254071828a) (w 0x9bc39680710b5e 0x10bc033805d0fbe 0x1c8c1ee81a10f9e 0x2bd4038405d8052)))) (q (q (q (w 0x97c06d87e480e3 0xf6c1f7407180e2 0x1e61da841302a2 0xcfc3c188bb0ef5) (w 0xeac2a5804503e2 0xfbc4558a7107ea 0x199a041c7df0fba 0x131c14d86230086)) (q (w 0x184c03c87e28087 0x1743db80710fca 0x29bc2b6407984be 0x11244ff84070f06) (w 0xf24022845f0516 0x20c1fb88650e5a 0x1e4c209824502a2 0x1f9430986170fc6))) (q (q (w 0x1f7c03c8af5076a 0x1f740d385a900e2 0x17602e87b7007e 0x74433388950135) (w 0x1c614d8623112e 0xbbc1f588e70195 0x1a14038878301ea 0x1e4c1ee84830d4a)) (q (w 0x424265861712a6 0x1f7c2178453086a 0x16944188a6680e3 0x1dec2b487830a7a) (w 0xff430b879316a6 0xf241e0852b088e 0x1cb43058909158a 0xaa451b80a50192)))))) (q (q (q (q (q (w 0x1c43ee803f0b66 0x10bc2de805d0fbe 0x1ccc014872300ce 0x1f9406d87e515fe) (w 0x9bc24c823680e3 0x254a03cc5af085e 0x182c56283c107a6 0x112c2238ae10e5a)) (q (w 0x1c42d780790932 0x1c602e85bd085e 0x163c4ff810d146d 0x218c0a3857b0b1a) (w 0xbbc1b48b53073e 0x1f7c02187830b7e 0x184c06d87930fc6 0xfc19287dd0c2e))) (q (q (w 0x1f3c12f81a10fca 0x174014872300e2 0x1e4c0bc815680bb 0x18e202ec05d004e) (w 0x1c65c785050a8e 0x2cc411783730605 0x36c3f280710f26 0x1f043fe84770f6e)) (q (w 0x25940d5407180ba 0x20e14d85ad0036 0x19b43f186250bb9 0x20c3f285cf0c26) (w 0x1f740e987b70b3e 0x1e4c01380b5053e 0x164421081648107 0x3bc1b7858d0afe)))) (q (q (q (w 0x1ccc40f880f0952 0x2d414f87dd0106 0x1edc2de8793004e 0x10845c740838fbe) (w 0x23605a829f0fba 0x2e3c30b83750fc9 0x203c2bf8591011a 0x104c29783c6811b)) (q (w 0xd1c2e88b8f0356 0x1f9400d887b16ea 0x20c04687330c2e 0x6e3db85bd0fbe) (w 0x15fc3f283950355 0x13ec0f889090c2e 0x3d42de82eb0a4a 0xc644e740838f06))) (q (q (w 0x6cc1f887dd0792 0x2362c8843310aa 0x6cc3338b490fb9 0x23dc14c85930e8a) (w 0x1fc40f883c90bf2 0x14f40468a4508ce 0x6ac2f182af0802 0x1c8c05a83830fbe)) (q (w 0x3d4209852f05aa 0x84a046c5bd0ba2 0x69c51c889f0bf2 0x29143f887dd03e2) (w 0x2342bf85810b5a 0x2e3c209852f05aa 0x1c8c05a80f50b7a 0x7c447b40978ba2))))) (q (q (q (q (w 0x14bc04682d50b02 0x2662e885bd0826 0x23404c857f1489 0x2365c78097069a) (w 0x2340b680310e65 0x1c8c04186170fca 0x6fc0f840318f06 0x27fc0c4858f01ae)) (q (w 0x9c17783690ef6 0x1e0c07a80310f26 0x11dc2de87b70036 0x1f0401487230ffa) (w 0x217a00dc07100ba 0x1edc21988550616 0x1ff423b880f08c2 0x6f44df4031886a))) (q (q (w 0xc65c7801b0062 0xc43e08aff02ad 0xd3c31840318e66 0x36407a878316ea) (w 0xec202808a80bb 0x6f4147821f07ee 0x6645c7803b882a 0x11dc3db806b0242)) (q (w 0x1740a983830036 0xa439180310f82 0x6f45b6405d80a6 0x9ac30b8b8f0fca) (w 0x1e0c3db834f0446 0x2d402e82a708ee 0xc40b6801b0b56 0x14c3e080290e46)))) (q (q (q (w 0x48401d819880bb 0xa3c0c7403b80d6 0x182c25e81b50332 0x1edc03581bd0076) (w 0x54c1c1802908ee 0xad402987c10062 0x1ff402e8b8f0036 0x97c496403180a6)) (q (w 0x263c52e88d68077 0xd341b4853d0f06 0x8fc12183990aca 0x87c0c781c90396) (w 0x9dc0de87df03ce 0x1ac3ee803b0226 0x1f3c3fe81a1007e 0x1e4c00d80b1004e))) (q (q (w 0x9141b1403b8062 0x21dc1e981f4807f 0x108c1a5830d023a 0xe7c25f823f031a) (w 0x87c0c7803f0732 0x16f4013806b037a 0x2c413b88630226 0x14e48481f4807f)) (q (w 0xf7c11f8983102d 0x19b444a84f71606 0x9fc46a87dd0cce 0x14c10c821f0346) (w 0x16841cc84bf0846 0x19c3ef82770b7a 0x2dc3c1842f0e46 0xfc3db84770f82))))))))) (q (q (q (q (q (q (q (q (w 0xec00d80b10052 0xc43c980270226 0x8640d8807680bb 0x1741b1836d00a6) (w 0x10bc13b85bd118a 0x1edc23b87c1016e 0x6c0588029007e 0xc43c981130076)) (q (w 0x182c1ec8ac480a7 0x1f04029806100ae 0x44c01f87b708ee 0xc43c9801b0052) (w 0x2aca01fc03b0b7a 0x1f041ec805380f2 0x1edc00484770922 0x6c035806100ae))) (q (q (w 0xfc3f1803b0b7a 0x14e02987e280bb 0x1edc14683d110ed 0x6c02987c108ee) (w 0x14e02e803f0076 0x1b2445a830903b1 0x10dc06c85230126 0x13dc050811f15b6)) (q (w 0x131c00580230ffe 0x1f740e486670cda 0x68c140829b108e 0x48c10c821f0f06) (w 0x193412e82610636 0x1e9c1b18a3f11ea 0x1ccc2de85a10fc2 0x1c8c05a80b106d6)))) (q (q (q (w 0x1edc55985d1004e 0x14c3ef87c108ee 0xec01f87e300ba 0xc4014801b0f26) (w 0x13dc59288168047 0x2144333866d112a 0xfc40d187830792 0xff43ee824706d2)) (q (w 0x14e451f84010812 0x8544a1833b0296 0x1edc5598023044a 0x1c8c3e080b508ee) (w 0x9c2d0801b0052 0x1f7c02e803b0b7a 0x1e4c01f87e300a6 0x126402f401b8062))) (q (q (w 0x6c559842f0ba2 0x6e01d803f0fc6 0x160a011c61301a1 0xc621783b50822) (w 0xc41e984f5146d 0x1eda018c42f0692 0x6f449a403b8046 0xee3db803b0fc6)) (q (w 0x18d42d2840700d1 0x1f9429e88170d7e 0xfa457a856d0ad6 0x16c03283c907ca) (w 0x1edc00c87dd037a 0x1c8c03380ab0902 0xfe00d87090052 0x2f2029c1bd05b9))))) (q (q (q (q (w 0x1f7c02983e5007e 0x16c3f1811304ee 0x6c38484810f6e 0x12043db803b0046) (w 0xee3c9801b0e12 0x440938091039d 0x5a409f813b0216 0x3fc3f287330bbe)) (q (w 0x8c40e9878304d2 0x7fc0fd8adb1606 0x189427b86430c66 0x131c158866d0cde) (w 0x643ef87dd034e 0x168401187e30226 0x1f843d380ab00ce 0x461da80450f26))) (q (q (w 0x2f41e980331589 0x462de83b50022 0x13dc40b8a0d15b5 0xac4333866d112a) (w 0x104c3ee8b53034e 0x8c3f18019126a 0x16f41e483d10fbe 0x168403380ab0022)) (q (w 0x2e43f240238f26 0xc40118a4715ea 0x1eda008c7230022 0xec00880238902) (w 0x4600d87090052 0x8e00d80230e11 0x440118af50289 0x4423987ce8023)))) (q (q (q (w 0x1c24120801b0e12 0x2e0c0de40118036 0x9e200dc56d0ad2 0x440a74023876a) (w 0x1f3c24087b715ea 0xa623d87c108e6 0x53a018c0110389 0xf742a9801101da)) (q (w 0xc601887e28077 0x441e08075088d 0x208201fc5b3085e 0x2082029c0570162) (w 0xc202bc0b100d6 0xaa01dc7930076 0x10bc177800311f2 0x1cb417084ac8057))) (q (q (w 0x11dc3e087390056 0x44177803b0f6e 0xae3c980290e12 0x112a01dc5af029d) (w 0x10bc008803b00ea 0x1edc23b87c10e5a 0x9d201dc0290e12 0x214c0fd8235009e)) (q (w 0x69c006885910e6 0xfc3ee400d83a6 0x1eb41ab800d007f 0x443f387e106b6) (w 0x1e0c01885530b42 0x9bc3ef80270056 0x11dc3e0842f0076 0xa438487930f6e)))))) (q (q (q (q (q (w 0x1aec00a803e801b 0x19dc43d86af0c4a 0x1e0c029800d0cea 0x1f7c07980270056) (w 0x1f04217803b04de 0xa438487b708ee 0x126413e400d8f26 0x14a4256842f0d3a)) (q (w 0x10bc0588184807f 0xfc0a7404f8006 0x189435d80150fba 0x19d433b887b0d5e) (w 0x54c1ae804f0f5a 0xec13787df001a 0x1edc23b87c1085e 0x1e0c01880110fce))) (q (q (w 0xa438480270056 0x2bd4011400d8f26 0xf742298ac50af2 0x3cc00683d30006) (w 0xa7a00ac0290e12 0x207c02b8443014a 0x443f387dd05ee 0xac3c18793004e)) (q (w 0x3cc00683d308c6 0x543e080290e12 0xc42858876802b 0x1c2400683d300b2) (w 0x14143ef40238052 0xf4c0118877002a 0xc4014870900b2 0x104c5384015801a)))) (q (q (q (w 0xeb41e885050012 0x3401880290e12 0x207c0ed4023802a 0x9dc0c7403b8e66) (w 0xec1ae8b710162 0x9451287c10fba 0x18c1f983bd077e 0x9c00887e7000a)) (q (w 0xc43c980290e12 0x54006802b0f06 0x21da012c0230fbe 0x181c3f2815b00d6) (w 0x1f9c1ae81770fba 0xac3c180310022 0x1f7c0068793004e 0x15e430582950046))) (q (q (w 0x5401280090922 0x5ba01fc0290e12 0xfbc02287dd0756 0x15c20988770842) (w 0x12442bc8585007e 0x1684012860b0012 0x9c01587830062 0x343c980290e12)) (q (w 0x9601187df002a 0x294396802f0f81 0x19dc0098990805f 0xec1ae87ad106e) (w 0x214c0fd8045005e 0x142c0e987dd034e 0xc400887e7037a 0x1c24013802b0f06))))) (q (q (q (q (w 0x5400687930052 0x1eb2009c0230fbe 0x29744cd403f82f6 0x9dc10f81cb059a) (w 0xa6c263803f0162 0x77408d404f804e 0x6e441b860b014a 0x87c0c781cb0346)) (q (w 0x14e01380b104ee 0x14a41fd81190ac5 0x13140a781b316b6 0x1f740728053007e) (w 0x1e0c0188011009e 0xa438480270056 0x1f7c00683dd0f26 0x4c01283c90046))) (q (q (w 0x53c0d987dc809f 0xf9401f84c5098e 0xc4008804f00d6 0x1c24013802b0f06) (w 0x1f7c00687930052 0x4c01283c90046 0x67408c8564809f 0xc40a78b5b0a52)) (q (w 0xac0088013004a 0xea009c793001a 0x214c01781fb008a 0x74c00987dd034e) (w 0xd7439980ef00ae 0x5401187df009e 0x1f9c0158783001a 0xa438480270022)))) (q (q (q (w 0x36008830f0f26 0x36006801102e1 0x4601980371589 0x4e07382ab13fd) (w 0x9d200ac5bf0da1 0xf3446c81fb008e 0xc8c18e8001014e 0x188c0d386c1039a)) (q (w 0xa6c31a81ad0caa 0x221401e81f08003 0x9dc5188289002a 0x561b48399019a) (w 0x178c1b883fd05a9 0xd1c2e8852f0356 0x2a0c23a878e8047 0xa63b383a9004b))) (q (q (w 0xab200ac2a30029 0x50a015c3990bf2 0x85c099808b032e 0x6f401580b1041e) (w 0x9dc2b4856d0a8e 0x11d4126877e8057 0x12cc04e81f1149e 0x71c0998363063e)) (q (w 0x15bc1fe84090056 0x127415c81ab0bd2 0x240148a830a5e 0x17440f180850752) (w 0xbe01289f70b7a 0x1fe41dc806309dd 0x6a018c45f1506 0x1f0c20988650512))))))) (q (q (q (q (q (q (w 0x14bc3fc878f0f8a 0x19dc35d84751506 0x6e4f9834d100a 0x6c25480310205) (w 0x2cc05f861f01b2 0x1941fb401b800a 0x10240154031837a 0x127442085e907fa)) (q (w 0x792015c52f0752 0x56c3cb40379506 0x15fc0d583a90f2a 0xd342de85d108ca) (w 0xcdc3fc403b93e6 0x6f4185403d87b2 0xee01d8061007a 0x1e543cb8b710f1d))) (q (q (w 0xd342fc856916a6 0x1274000871e807b 0x11d43c787c70f86 0x11d43e240018d7e) (w 0x23d429e800114ce 0x13bc1fb83c9007a 0x18c20983b90062 0x62978a830b7a)) (q (w 0x17440f180850055 0x43fc402b8b7a 0x6c01b803b1506 0x2cc05f802f0052) (w 0x34307861f0c36 0x11d43bf4001803a 0x600680011506 0x65c22f8a7f12a5)))) (q (q (q (w 0x28c444182e50ada 0x15bc43581f107fa 0xb4015812f0bd2 0x78c1d48a5706d2) (w 0x14bc15e802513ee 0xa42de85d10002 0x2cc05f802f000a 0x34307861f0c36)) (q (w 0x2cc05f85bd0046 0x2a8c06785e88003 0x151c29780250752 0x187c05980bf0002) (w 0x6f43fc4001801a 0x4cc14481c70ada 0x4bc1fe8409063e 0x8c24e85e90ade))) (q (q (w 0x27dc0148a830a5e 0xea42de85d103c6 0x2fc0008003000e 0x94006861f0166) (w 0xd8a000c00d0c3e 0x11d40064005835e 0x119c42f80ea8037 0xc003871301e6)) (q (w 0x1f2c2de847f085e 0x430a801b08de 0x11bc0064003801a 0xd6432a8054800f) (w 0x27e401f86bf06aa 0x131c2de84670792 0x1c9200dc87303a6 0x182c14b8291112e))))) (q (q (q (q (w 0x10bc0e9801b01b2 0xbca00dcaff0e6a 0xda401681230102 0xb8c3f6801b0f0e) (w 0x1c4c3dd80190fd2 0x16f423f847d03ae 0x186c30787cb000e 0x340008a330c2a)) (q (w 0xe00684750006 0x7d41b181af0435 0xa94329801505e2 0x11fc006400784ee) (w 0xbc400282be802b 0x108c0664005854a 0x8e0de80ea8037 0x960068001020d))) (q (q (w 0x8c012806b1269 0x185400a80030e26 0x411d8001001a 0x2d42000c00d0c2a) (w 0x40474003837a 0x3da000c00d0c1e 0x187c30d800108fa 0x11dc3dc4001801a)) (q (w 0x1fd43e481d50c3a 0x2cc05f861d0c22 0x1b54000400d8002 0x5600680b3017e) (w 0x8e2011c61104e6 0x96c2a840258c22 0x26a428586951132 0x2fc0008023083a)))) (q (q (q (w 0x8e00a800d0166 0xc2b1827b0aa1 0xa4c2b44003837a 0xe12014c551174e) (w 0x1e241a989f90d72 0x87457e82eb0792 0x1f400f80170042 0xada00bc6f104e2)) (q (w 0x10341dc885f0c16 0xd1c26985e3002e 0x894114851b0262 0xe0c31380ad0052) (w 0x1cdc3f7893702ce 0x10c418d8823094a 0xa1c20e852f0006 0x2fc00687cd004a))) (q (q (w 0x1fbc26380010166 0x5430880230fd6 0xce200bc0010926 0xadc2a484a5021e) (w 0x2242f48563114a 0xbb4574856d1252 0x24dc00b850507a2 0x543e68025083a)) (q (w 0x41c18611001a 0x1e32006c0b3017e 0x5e3c7801588ee 0x1e3c024804d0efd) (w 0x27441ff87b0803f 0x77c41e87f10972 0x124c44e857f062a 0x2fc0cd84a30b7a)))))) (q (q (q (q (q (w 0x2fc0ea80010166 0x5d2010c0010166 0x44128049009a 0x2fc0ef80148047) (w 0x4006801f0166 0x15a44a9822a802b 0x540cd40258ac6 0xae2858282802b)) (q (w 0x189c056851b0051 0x11ec37f4029883a 0x7c0018029005b 0x42978431083a) (w 0x340108023002a 0x2407486fe8053 0xdfc1d082b70066 0x107428283d105da))) (q (q (w 0x17cc4c7402f8a5e 0x4e40d2824e8063 0x1afc32a864703f2 0xf2410889f900e6) (w 0xb12019c1d3098e 0x44407983f1144a 0x1c0415b810f021a 0x4a409e4037868e)) (q (w 0x11c293864707f2 0x1cc05484390d7e 0xcc4fc8a4d0016 0xdc1e4885f0422) (w 0x150431c856904d6 0xd740e980310a7a 0x134c37382030ef2 0x59c250801f015a)))) (q (q (q (w 0x1cac3cc878b0986 0x131c13e831b0f3e 0xc01587950f2e 0xd041248545083a) (w 0x10c41a185610262 0x178c2e38823094a 0x14bc0178029068e 0x2cc05f8015001a)) (q (w 0xb401080230002 0xe000800d003e 0x77c026847b0df9 0x3400f80030092) (w 0x124c00080b3017e 0xe8c41240038002 0x2e00080b3017e 0x65400480110115))) (q (q (w 0x146c12d82d9040e 0x174c012855104ce 0x9f42f184a50292 0x2a0c4528441080a) (w 0x9b41e0840307f6 0x123c0a685af0016 0xc47488ed012a 0x2e00080b3017e)) (q (w 0x10bc006c26f0749 0x440b987148023 0x53420187a10c22 0xc47488ed0016) (w 0x4600080b3017e 0x44198800d0dfd 0x23b40a6842f0016 0x405980bf0006))))) (q (q (q (q (w 0x1bf4240877c8017 0x2c02481df009a 0x2cc05f8003012a 0x17ac45e40038002) (w 0x5c005c0030c2e 0x128c0078a9a801b 0x1b64004400f8b7a 0xee43aa4011872e)) (q (w 0x6f4125806b10be 0x8f200ac6c3083a 0x1e1c00bc89501ea 0x131c4e7829f0cce) (w 0x35439280b50fd2 0x61c30b88bd0fda 0xcbc00a86c30022 0xc3a380fb001a))) (q (q (w 0x5c3bc401f8002 0x2d4158829f0cce 0x1e5426381a7064a 0x3c200bc6c30022) (w 0x27e4086810f0792 0x8620e84a3047a 0x7e42f08087027d 0x22011c4cf03f6)) (q (w 0xb1a012c0c7066a 0x15fc2ca85ff170a 0x9444ca854b0b1a 0x26f2014c5bd0946) (w 0x36408882d303c2 0x68c0be80508057 0x37c07081bb0a96 0x1ec00488010052)))) (q (q (q (w 0xac422899512de 0x195435781fd0352 0x8435f86b70cf6 0x4241ee877903a6) (w 0xba43738799030e 0x1e5426382d70e56 0xcbc38d8017004a 0x128c2de86c30022)) (q (w 0x1c6c00b8025036e 0x7c3c7879d0f2e 0x3419786c3002a 0xc07d84a30e8e) (w 0x185c1bd40118002 0x1e3a00ac0110006 0x460088015005a 0x444e48617136d))) (q (q (w 0x25400740118006 0xc07d8001085e 0x185c18840158022 0xa7400a80bf0006) (w 0x200bc015017e 0x7e0088017128a 0x69c138834505b5 0x24140de80410f0e)) (q (w 0xc8437789350012 0x43408a81170176 0x5fc0568387142e 0x2940b384730e26) (w 0x12341808531076a 0x1fa400f84a70e6a 0x5405f80fb0c2e 0x644ed8001083a)))))))) (q (q (q (q (q (w 0xc0088747002e 0x860a882e6803f 0x16fc3028581107d 0x10c02087791136) (w 0x2ec19283f10012 0x1c6c0868115022e 0x2fc23986ff070e 0x1e543cb879d083a)) (q (w 0xc04246884f0032 0x7c1da8021037a 0x5c07d8011002a 0x8600080030e8e) (w 0x7c01083170565 0x4400a80bf002e 0x12342f840118002 0x43a3800b002b))) (q (q (w 0x11c405f400b8006 0x2c00fc4a3002f 0xc00080fb0f76 0x88c392400b8c2e) (w 0x2942e1816709ea 0x2c6c298815f13b6 0x272400c848d0602 0x82c1a684a30f0e)) (q (w 0x9ac12b8a5b0bf6 0x1074282831311be 0x151c00086170016 0x3ec00885bb0e8e) (w 0x543a3400b8006 0x360008003001a 0x151c1bc88df04ad 0x1e3400f800c802b)))) (q (q (q (w 0xc005800101f6 0x13f40f68204801b 0x22ac58d815f07ee 0x82c12c84a3136e) (w 0x237c00a8a5b0bf6 0x3420e85050626 0x442a385bb0016 0xc000874701f6)) (q (w 0xc47980f68017 0x882006c00b0706 0xc05f89c908da 0x56001894e8023) (w 0x2c000840b002d 0x5e0068003060e 0x3400b84810029 0x3e217800e801b))) (q (q (w 0x644009825505e9 0x66a009c36905de 0x2c00087490816 0x173c32e86f2802f) (w 0x438987051462 0x200fc00b0006 0x78a007c017001e 0x100c22385870b1a)) (q (w 0x152c57384b70ad2 0x861a4848d0ca6 0x5c00681010015 0x3e000800f017e) (w 0x151c14282770ce5 0xa2420b83d6804b 0x277c2b4402986c6 0x1754518848d082e))))) (q (q (q (q (w 0x151c52d857b0b1a 0x3c2a380170052 0x3e006800b0002 0x1f3200bc00308b9) (w 0x1ef2014c00312aa 0xae007800312ae 0x1e1c39a835d0f59 0xa2016c7f70fda)) (q (w 0xbe007802b08ee 0x1204018c0031281 0xde00181588067 0x2c00081610065) (w 0xbc015800f001a 0x440098014801b 0x2c000806d0aa6 0x92a007c00d07ba))) (q (q (w 0x107411981bd0542 0x11b400580110e0a 0x4006832f017e 0x4e00680010a62) (w 0x225c31285dd0f85 0x125414b838f0cee 0x3e439781d301c6 0x1c14427823305ae)) (q (w 0x11b4005801100de 0x34197800f017e 0x429880010026 0xcbc05f8473001a) (w 0x130a007c00d0002 0x9dc56b8011880e 0xc1c20e800b037a 0x4e00680010006)))) (q (q (q (w 0xb43f68b610fd1 0x1fac14f87ee8057 0x142c015860715f2 0x125420082530c32) (w 0xa40f580110986 0xdc183841d002e 0x4001897900da 0x4c005800d07ba)) (q (w 0x340008531001e 0x3dc309837a801f 0xf741c180030023 0x2c0078191001a) (w 0x11ec3bf40138002 0x91443240178dfa 0x4c03f81bd0946 0x2c0078191001a))) (w 0x2b8002 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,224),(1,253),(2,77076142290418558675877928),(3,42374132435163916879195646364744056872),(5,192),(6,200),(7,1310773),(8,9298239993618616614976),(9,16107864117),(10,16107372568),(11,116560447602742),(12,132506520821961),(13,631425591254379601259461312565),(14,1491011),(15,51180166423376539656167588949058297880),(16,42374030983496073600995624338903539764),(17,2182495169632214524407582476233725986588549203985367728145),(18,1148550411634352168),(19,12953264180),(20,17047388244),(21,140201960054824),(24,17046896664),(28,51343297467445340944379911182812946452),(37,347128061918241600168461002407894090850329),(50,110510113595432),(54,1013416031312281672),(63,14363033752),(74,123709488275657),(87,31133566345106709893341209),(95,1753174),(105,9408924972110560551113),(110,711652309847171095),(123,131948912115776),(150,1148541614803312848),(154,139649050722388),(160,108504892618945568815964185),(170,138552827412532),(199,8560118009300698333224),(207,31133566345106709893324822),(222,132506789158952),(235,869264005636980760),(245,8892344071655152689311),(254,1032479775422553786822154231825),(269,8560118009300832780328),(281,9408924972110761763009),(290,1085495067035574445),(294,4361243009698783186267561357926441),(295,262466864817160511051377385499),(305,959370087072161844),(306,1753113),(315,132504104607784),(338,106115287646248),(352,9002857885867223318580),(353,833265996822650921),(376,7121298999746991915048),(407,1148541614467653792),(409,106115557072948),(410,1013431976379097223),(420,16443416628),(433,140200686117036),(445,138552693424252),(578,126035018123768025208995866),(664,123709353959584),(673,100065759387702),(682,702645110458195989),(768,140203706269886),(789,32039854985037999560310828),(803,3547421),(809,106115557081140),(810,3547433),(814,8301904129064263073949),(829,3547447),(848,3514711),(855,3416421),(1041,1085491220154384585),(1055,1099002018432434377),(1074,9408924967162288283820),(1119,631417430045889027577119703174),(1162,596759340850327303037004316812),(1192,16913170549),(1226,1148541614467727510),(1229,1612345298226036774),(1232,9408947495607329104049),(1239,954848893111279751),(1276,13208332681418425950249),(1360,869283245211238424),(1409,13134604254669603110948),(1413,8560325195777231626436),(1449,9408947495606993559729)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1970206 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x64400ac4730029 0x25405f800b001e 0x2c2a016c001001a 0x107411981bd076a) (w 0xac04a802d005f 0xae006800b0002 0x1b40078191002d 0xf7400080130aa6)) (q (w 0xe2019c00b001a 0x7c2aa832503a6 0x1c1437a86f30e1a 0x154c03682c30316) (w 0x6441bd800d07ba 0x59c000800b0302 0x1f0a00fc003001e 0x11ec39787c5015e))) (q (q (w 0xcc00f82450a16 0x21940968227090e 0x8cc20e81810946 0x154c03682c30036) (w 0xac0c8800d07ba 0x2c000800f0316 0x64403f80130006 0x4e000800b001e)) (q (w 0x1bcc386819f0e15 0x1b42a180dd08e6 0x2fc2a982330032 0xac0098095005a) (w 0x6040c5800d07ba 0x4005800f0322 0xc423d80288027 0x400781910037)))) (q (q (q (w 0x99200fc0130016 0x4c018801f012a 0x2c000800f0322 0xe0c008400f801a) (w 0x3c013800d07ba 0x1a008c0030016 0xbc400285f7135e 0x15ac2a586530cba)) (q (w 0x10740de8277004a 0x3400082a50022 0x16005800f004e 0x2452003c4a30669) (w 0x2652009c6010812 0xa6406c82c10afe 0xd341c682cd05a6 0x4e19984a30026))) (q (q (w 0x68c581843b0045 0x195432386af0026 0x27e435f86b70cf6 0x131c00388bf0792) (w 0x59c0f5850b0e16 0x75c20e812d090e 0x64c370818b0de6 0x74c2f68865065e)) (q (w 0x9c25180d30e1a 0x25443828865048a 0x1b425180170006 0x341ee80110aa6) (w 0x3c01380050002 0xc1bd40138016 0x7e005800f004e 0xe644cd834d0281))))) (q (q (q (q (w 0xccc00388bf0792 0x3c013886516a6 0x128c1ee855300da 0x400581eb0b7a) (w 0x1f143e181d3001a 0x142c23d872f0096 0x128c069801703d6 0xf74008855300da)) (q (w 0x9c0028001001a 0x7c009800b001e 0x11ec122824c800f 0x9c00b8013000e) (w 0x1b400285ed001e 0xf7400080110aa6 0x9c03f800b001a 0x6a002c00b001e))) (q (q (w 0x2c002800f004e 0x184c01780f6800b 0x4002809502aa 0x341ee800f0006) (w 0x98a003c00b0706 0x98403280090ca6 0x4d410d818f006a 0x6f413b856b000e)) (q (w 0x184c30380f7083a 0xe0c00182a502aa 0x10d400783dd0016 0x40068005012a) (w 0x3c0138014800f 0x340028095017e 0x150a004c0010016 0x25405f800f004e)))) (q (q (q (w 0xf74000855300da 0x3400280090016 0x93c24484848023 0x15d422c83cb0c56) (w 0xb441ac83550ae2 0x7f435084a105a6 0x1adc35e88230cf6 0x14f4276848d0d7e)) (q (w 0x1c2c26381d30e1e 0x841cc40138032 0x3c2b4853306c6 0x14c4004841d0016) (w 0x56000800d000a 0x544d08587107d 0x2400783490016 0x560068001000a))) (q (q (w 0x20fc2c3858d0bf9 0x5c1c68014802f 0x2a8437986e10026 0x64c0c583490e1a) (w 0x7400184b102aa 0x3741ee855300da 0x2fc00480070022 0x6040078027012a)) (q (w 0x2c00680050a62 0x25405f84730002 0x8cc00680050002 0x3400580010012) (w 0xc23980308007 0x9c0028095017e 0x4005800d001e 0x0)))))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h60 h64 h81 h102 h103
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u38 := (R u102 Z1905 102)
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
  have good : Claims4 f s1970206 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1018,(R u102 (R u101 Z1936 101) 102),(R Z3261 u128 128)⟩,⟨Z308,Z1219,(R u60 (R u44 Z2243 44) 60),Z3616⟩,⟨Z558,(R Z1445 u124 124),Z2646,Z3926⟩,⟨Z813,Z1605,(R u121 Z2934 121),Z4055⟩⟩,⟨⟨(R u65 Z67 65),Z1041,Z2056,(R u64 Z3288 64)⟩,⟨(R u65 Z450 65),(R u57 Z1248 57),Z2382,Z3722⟩,⟨(R Z616 u108 108),Z1513,Z2764,Z3951⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1658 u128 128),(R u60 (R u57 Z2950 57) 60),Z4079⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1108 85),Z2160,Z3436⟩,⟨Z496,Z1336,(R (R Z2486 u108 108) u128 128),Z3810⟩,⟨Z700,Z1544,Z2823,Z3993⟩,⟨(R Z930 u81 81),(R u102 Z1755 102),(R u121 Z3039 121),Z4115⟩⟩,⟨⟨Z181,(R u85 Z1168 85),(R Z2217 u108 108),Z3528⟩,⟨Z529,Z1391,Z2591,Z3895⟩,⟨Z760,Z1582,Z2895,Z4032⟩,⟨Z971,Z1822,(R u64 Z3173 64),Z4135⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1024,(R u102 (R u101 Z1940 101) 102),(R u64 Z3267 64)⟩,⟨Z396,Z1223,Z2339,Z3635⟩,⟨Z565,(R u21 Z1462 21),Z2683,Z3931⟩,⟨Z817,Z1635,(R u121 Z2938 121),Z4064⟩⟩,⟨⟨Z87,(R u85 Z1066 85),(R u57 Z2074 57),Z3322⟩,⟨Z466,(R u121 Z1274 121),Z2427,Z3756⟩,⟨Z622,Z1529,Z2790,Z3961⟩,⟨Z899,(R u37 (R u1 Z1678 1) 37),(R u57 Z2955 57),Z4087⟩⟩,⟨⟨Z152,Z1129,(R Z2165 u108 108),Z3465⟩,⟨Z500,Z1340,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3833⟩,⟨Z709,Z1550,Z2839,Z4001⟩,⟨(R Z934 u81 81),Z1765,(R u57 Z3106 57),Z4120⟩⟩,⟨⟨Z186,Z1180,(R Z2221 u108 108),Z3564⟩,⟨Z542,Z1422,Z2613,Z3907⟩,⟨Z778,Z1586,(R Z2909 u128 128),Z4038⟩,⟨Z981,Z1851,(R Z3208 u128 128),Z4146⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1031,(R u102 Z2048 102),(R u64 (R u60 Z3271 60) 64)⟩,⟨(R u1 Z417 1),Z1228,Z2368,Z3663⟩,⟨Z597,(R u85 Z1482 85),Z2692,Z3936⟩,⟨Z822,Z1644,(R u121 Z2942 121),Z4069⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1080 21),(R u121 Z2100 121),Z3331⟩,⟨Z475,(R Z1309 u28 28),Z2435,Z3780⟩,⟨(R (R Z668 u69 69) u109 109),Z1536,Z2794,Z3971⟩,⟨Z921,Z1732,(R u121 Z2979 121),Z4101⟩⟩,⟨⟨Z163,(R u21 Z1140 21),(R Z2169 u108 108),Z3512⟩,⟨Z506,(R (R Z1365 u28 28) u59 59),(R Z2565 u52 52),Z3854⟩,⟨Z723,Z1560,(R (R Z2858 u103 103) u117 117),Z4015⟩,⟨Z944,Z1799,(R u121 Z3132 121),Z4125⟩⟩,⟨⟨Z190,Z1199,(R u60 (R u44 Z2231 44) 60),Z3570⟩,⟨Z546,Z1428,(R (R Z2619 u52 52) u59 59),Z3917⟩,⟨Z785,Z1591,(R u57 Z2925 57),Z4042⟩,⟨(R Z985 u81 81),(R Z1866 u108 108),(R u64 Z3220 64),Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1036,(R u102 Z2052 102),(R u64 Z3279 64)⟩,⟨(R u65 Z440 65),Z1235,(R u102 Z2372 102),Z3706⟩,⟨Z608,Z1496,(R Z2698 u124 124),Z3944⟩,⟨Z827,(R Z1654 u128 128),Z2946,Z4073⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1103 85),(R u44 Z2130 44),Z3351⟩,⟨Z488,(R Z1314 u28 28),(R (R Z2482 u108 108) u128 128),Z3787⟩,⟨Z692,Z1540,(R u102 Z2799 102),Z3981⟩,⟨Z925,(R u102 Z1751 102),(R Z2998 u124 124),Z4110⟩⟩,⟨⟨Z176,(R u85 Z1157 85),(R Z2196 u59 59),Z3519⟩,⟨Z512,Z1387,Z2583,Z3875⟩,⟨Z747,Z1570,(R u64 Z2874 64),Z4023⟩,⟨Z956,(R (R Z1814 u97 97) u103 103),Z3158,Z4131⟩⟩,⟨⟨(R u102 Z288 102),Z1214,(R u44 Z2238 44),Z3578⟩,⟨Z554,Z1437,Z2639,Z3922⟩,⟨Z806,Z1598,(R u121 Z2930 121),Z4050⟩,⟨(R (R Z1011 u28 28) u52 52),(R (R u37 (R Z1888 u5 5) 37) u38 38),Z3257,(R (R Z1011 u28 28) u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1019,(R u102 (R u101 Z1937 101) 102),(R Z3262 u128 128)⟩,⟨(R (R Z350 u69 69) u103 103),Z1220,(R u44 Z2245 44),Z3617⟩,⟨Z559,(R Z1446 u124 124),Z2676,Z3928⟩,⟨Z814,Z1606,(R u121 Z2935 121),Z4056⟩⟩,⟨⟨(R u65 Z69 65),(R u21 (R Z1059 u5 5) 21),Z2057,Z3317⟩,⟨Z455,(R u121 Z1265 121),Z2414,Z3724⟩,⟨(R Z617 u108 108),Z1517,Z2766,Z3952⟩,⟨Z883,(R u37 (R u1 Z1666 1) 37),(R u57 Z2951 57),Z4081⟩⟩,⟨⟨Z139,(R u85 Z1109 85),Z2161,Z3437⟩,⟨Z497,Z1337,(R (R Z2487 u108 108) u128 128),Z3817⟩,⟨Z701,Z1545,Z2824,Z3995⟩,⟨(R Z931 u81 81),(R u102 Z1756 102),(R u121 Z3040 121),Z4116⟩⟩,⟨⟨Z182,(R u85 Z1169 85),(R Z2218 u108 108),Z3534⟩,⟨Z531,Z1392,Z2592,Z3897⟩,⟨Z770,Z1583,(R Z2906 u128 128),Z4033⟩,⟨Z972,Z1847,(R Z3205 u128 128),Z4137⟩⟩⟩,⟨⟨⟨Z35,Z1027,(R u102 (R u101 Z1941 101) 102),(R u64 Z3268 64)⟩,⟨Z402,Z1224,Z2348,Z3639⟩,⟨(R Z586 u28 28),(R u85 Z1475 85),Z2685,Z3932⟩,⟨Z819,Z1637,(R u121 Z2939 121),Z4065⟩⟩,⟨⟨Z88,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u57 Z2083 57),Z3325⟩,⟨Z471,(R u121 Z1277 121),(R (R Z2430 u103 103) u109 109),Z3763⟩,⟨Z650,Z1530,(R u102 Z2791 102),Z3966⟩,⟨Z901,Z1712,(R u57 Z2956 57),Z4089⟩⟩,⟨⟨Z158,(R u21 Z1130 21),(R Z2166 u108 108),Z3508⟩,⟨Z501,Z1341,Z2541,Z3835⟩,⟨Z719,Z1551,Z2841,Z4003⟩,⟨Z936,Z1782,(R u57 Z3111 57),Z4122⟩⟩,⟨⟨Z187,Z1182,Z2222,Z3566⟩,⟨Z543,Z1423,(R (R Z2615 u52 52) u59 59),Z3908⟩,⟨Z779,Z1587,(R Z2910 u128 128),Z4039⟩,⟨Z982,Z1854,(R Z3210 u128 128),Z4147⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1032,(R u102 Z2049 102),(R u64 (R u60 Z3275 60) 64)⟩,⟨Z429,Z1229,(R u102 Z2369 102),Z3665⟩,⟨Z599,(R u85 Z1487 85),(R Z2694 u124 124),Z3938⟩,⟨Z823,Z1646,(R u121 Z2943 121),Z4070⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1081 21),(R u121 Z2106 121),Z3337⟩,⟨Z476,(R Z1310 u28 28),Z2463,Z3783⟩,⟨(R (R Z669 u69 69) u109 109),Z1537,(R u102 Z2795 102),Z3972⟩,⟨Z922,(R Z1734 u38 38),(R u121 Z2980 121),Z4103⟩⟩,⟨⟨Z172,(R u21 Z1144 21),Z2170,Z3514⟩,⟨Z507,(R (R Z1366 u28 28) u59 59),Z2566,Z3861⟩,⟨Z724,Z1563,Z2859,Z4019⟩,⟨Z945,Z1800,(R u121 Z3138 121),Z4126⟩⟩,⟨⟨Z247,Z1201,(R u60 (R u44 Z2233 44) 60),Z3572⟩,⟨Z547,Z1431,(R Z2620 u59 59),Z3918⟩,⟨Z787,Z1592,(R u57 Z2927 57),Z4046⟩,⟨(R Z986 u81 81),(R Z1868 u108 108),(R Z3237 u59 59),Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1037,(R u102 Z2053 102),(R u64 (R u60 Z3281 60) 64)⟩,⟨(R u65 Z441 65),(R u57 Z1239 57),(R u102 Z2373 102),Z3712⟩,⟨(R Z613 u108 108),Z1500,(R u37 (R u21 Z2710 21) 37),Z3946⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1655 u128 128),(R u60 (R u57 Z2947 57) 60),Z4075⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1104 85),(R u44 Z2132 44),Z3401⟩,⟨Z489,Z1331,(R Z2483 u108 108),Z3789⟩,⟨Z694,Z1541,(R Z2801 u117 117),Z3983⟩,⟨Z926,Z1752,(R u121 Z3036 121),Z4112⟩⟩,⟨⟨Z177,(R u85 Z1159 85),Z2207,Z3521⟩,⟨Z518,Z1388,Z2588,Z3881⟩,⟨Z749,Z1571,Z2886,Z4024⟩,⟨Z967,(R (R Z1817 u97 97) u103 103),(R u64 Z3160 64),Z4132⟩⟩,⟨⟨(R u102 Z291 102),Z1215,(R u60 (R u44 Z2239 44) 60),Z3579⟩,⟨Z555,(R Z1442 u124 124),Z2641,Z3923⟩,⟨Z808,Z1599,(R u121 Z2931 121),Z4051⟩,⟨(R (R Z1013 u28 28) u52 52),(R u102 (R u101 Z1932 101) 102),(R Z3258 u128 128),(R (R Z1013 u28 28) u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1021,(R u102 (R u101 Z1938 101) 102),Z3263⟩,⟨(R (R Z352 u69 69) u103 103),Z1221,Z2299,Z3620⟩,⟨Z560,Z1447,Z2679,Z3929⟩,⟨Z815,(R Z1627 u28 28),(R u121 Z2936 121),Z4061⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1060 85),Z2064,Z3318⟩,⟨Z459,(R u121 Z1268 121),Z2415,Z3725⟩,⟨Z619,Z1519,Z2771,Z3959⟩,⟨Z896,(R u37 (R u1 Z1672 1) 37),(R u57 Z2953 57),Z4083⟩⟩,⟨⟨Z141,(R u85 Z1111 85),Z2162,Z3456⟩,⟨Z498,Z1338,Z2488,Z3820⟩,⟨Z704,Z1546,Z2830,Z3997⟩,⟨(R Z932 u81 81),(R u102 Z1757 102),(R u121 Z3041 121),Z4117⟩⟩,⟨⟨Z183,(R u85 Z1170 85),(R Z2219 u108 108),Z3545⟩,⟨Z539,Z1393,Z2593,Z3898⟩,⟨Z775,Z1584,(R Z2907 u128 128),Z4035⟩,⟨Z979,Z1848,(R Z3206 u128 128),Z4139⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1028,(R u102 Z1957 102),(R u64 (R u60 Z3269 60) 64)⟩,⟨Z405,Z1226,(R u102 Z2366 102),Z3642⟩,⟨Z592,(R u85 Z1478 85),Z2686,Z3933⟩,⟨Z820,Z1638,(R u121 Z2940 121),Z4067⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1077 21),Z2086,Z3327⟩,⟨Z472,(R u121 Z1280 121),(R (R Z2432 u103 103) u109 109),Z3775⟩,⟨(R Z665 u69 69),Z1532,Z2792,Z3967⟩,⟨Z903,Z1726,(R u121 Z2977 121),Z4095⟩⟩,⟨⟨Z159,(R u21 Z1131 21),(R Z2167 u108 108),Z3509⟩,⟨Z503,(R (R Z1363 u28 28) u59 59),(R Z2562 u52 52),Z3839⟩,⟨Z720,Z1553,Z2850,Z4009⟩,⟨Z941,Z1785,(R u57 Z3112 57),Z4123⟩⟩,⟨⟨Z188,Z1188,(R u60 (R u44 Z2226 44) 60),Z3568⟩,⟨Z544,Z1425,(R (R Z2616 u52 52) u59 59),Z3909⟩,⟨Z780,Z1588,(R Z2911 u128 128),Z4040⟩,⟨(R Z983 u81 81),Z1860,Z3211,Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1034,(R u102 Z2050 102),(R u64 (R u60 Z3276 60) 64)⟩,⟨(R u65 Z434 65),Z1231,(R u102 Z2370 102),Z3668⟩,⟨Z602,(R u85 Z1488 85),(R Z2695 u124 124),Z3939⟩,⟨Z824,Z1649,(R u121 Z2944 121),Z4071⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1085 21),Z2117,Z3339⟩,⟨Z478,(R Z1311 u28 28),Z2465,Z3784⟩,⟨(R (R Z670 u69 69) u109 109),Z1538,(R u102 Z2796 102),Z3979⟩,⟨Z923,(R u102 Z1749 102),(R u121 Z2981 121),Z4104⟩⟩,⟨⟨Z174,(R u21 Z1145 21),(R u44 Z2175 44),Z3515⟩,⟨Z508,Z1375,(R Z2567 u52 52),Z3866⟩,⟨Z730,Z1565,(R u64 Z2861 64),Z4020⟩,⟨Z946,Z1801,(R u121 Z3144 121),Z4127⟩⟩,⟨⟨Z258,Z1206,(R u60 (R u44 Z2235 44) 60),Z3574⟩,⟨Z548,Z1432,Z2627,Z3919⟩,⟨Z788,Z1595,(R u57 Z2928 57),Z4048⟩,⟨(R Z988 u81 81),(R Z1869 u108 108),Z3251,Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1039,Z2054,(R u64 (R u60 Z3282 60) 64)⟩,⟨(R u65 Z443 65),(R u57 Z1242 57),Z2374,Z3713⟩,⟨(R Z614 u108 108),Z1506,(R u37 (R u21 Z2716 21) 37),Z3947⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1656 u128 128),(R u60 (R u57 Z2948 57) 60),Z4077⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1106 85),Z2142,Z3432⟩,⟨Z492,Z1334,(R (R Z2484 u108 108) u128 128),Z3791⟩,⟨Z695,Z1542,Z2806,Z3985⟩,⟨Z927,Z1753,(R u121 Z3037 121),Z4113⟩⟩,⟨⟨Z178,(R u85 Z1166 85),Z2209,Z3524⟩,⟨Z522,Z1389,Z2589,Z3883⟩,⟨Z751,Z1572,Z2889,Z4025⟩,⟨Z968,Z1818,(R u64 Z3162 64),Z4133⟩⟩,⟨⟨(R Z294 u69 69),Z1216,(R u60 (R u44 Z2240 44) 60),Z3614⟩,⟨Z556,(R Z1443 u124 124),Z2642,Z3924⟩,⟨Z809,Z1600,(R u121 Z2932 121),Z4053⟩,⟨(R (R Z1014 u28 28) u52 52),(R u102 (R u101 Z1933 101) 102),(R Z3259 u128 128),(R (R Z1014 u28 28) u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1022,(R u102 (R u101 Z1939 101) 102),(R u64 (R u60 Z3265 60) 64)⟩,⟨Z365,Z1222,Z2329,Z3632⟩,⟨Z564,(R u21 Z1449 21),Z2680,Z3930⟩,⟨Z816,Z1634,(R u121 Z2937 121),Z4063⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1062 85),(R u57 Z2070 57),Z3321⟩,⟨Z465,(R u121 Z1271 121),Z2418,Z3735⟩,⟨Z621,Z1527,(R Z2777 u38 38),Z3960⟩,⟨Z898,(R u37 (R u1 Z1677 1) 37),(R u57 Z2954 57),Z4085⟩⟩,⟨⟨Z147,Z1128,(R Z2164 u108 108),Z3458⟩,⟨Z499,Z1339,(R u57 Z2490 57),Z3830⟩,⟨Z707,Z1547,Z2837,Z3999⟩,⟨(R Z933 u81 81),Z1758,Z3105,Z4118⟩⟩,⟨⟨Z185,(R u85 Z1171 85),(R Z2220 u108 108),Z3563⟩,⟨Z541,Z1421,Z2594,Z3903⟩,⟨Z777,Z1585,Z2908,Z4036⟩,⟨Z980,Z1850,(R Z3207 u128 128),Z4140⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1030,(R u37 Z1970 37),(R u64 (R u60 Z3270 60) 64)⟩,⟨(R u1 Z408 1),Z1227,Z2367,Z3661⟩,⟨Z596,(R u85 Z1481 85),Z2689,Z3934⟩,⟨Z821,Z1640,(R u121 Z2941 121),Z4068⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1078 21),(R u121 Z2093 121),Z3328⟩,⟨Z473,Z1288,(R (R Z2434 u103 103) u109 109),Z3776⟩,⟨(R (R Z666 u69 69) u109 109),Z1533,(R u102 Z2793 102),Z3970⟩,⟨Z920,Z1728,(R u121 Z2978 121),Z4099⟩⟩,⟨⟨Z160,(R u21 Z1133 21),Z2168,Z3510⟩,⟨Z505,(R (R Z1364 u28 28) u59 59),(R Z2563 u52 52),Z3841⟩,⟨Z722,Z1559,(R (R Z2855 u103 103) u117 117),Z4013⟩,⟨Z943,Z1787,(R u57 Z3124 57),Z4124⟩⟩,⟨⟨Z189,Z1194,(R u60 (R u44 Z2229 44) 60),Z3569⟩,⟨Z545,Z1426,(R (R Z2618 u52 52) u59 59),Z3916⟩,⟨Z782,Z1589,(R u57 Z2918 57),Z4041⟩,⟨(R Z984 u81 81),(R Z1865 u108 108),(R u64 Z3215 64),Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1035,(R u102 Z2051 102),(R u64 (R u60 Z3277 60) 64)⟩,⟨(R u65 Z437 65),Z1232,Z2371,Z3670⟩,⟨Z603,(R u85 Z1493 85),(R Z2697 u124 124),Z3941⟩,⟨Z825,Z1653,(R u121 Z2945 121),Z4072⟩⟩,⟨⟨(R u65 Z118 65),Z1102,(R u44 Z2119 44),Z3341⟩,⟨Z486,(R Z1312 u28 28),Z2470,Z3786⟩,⟨Z671,Z1539,Z2797,Z3980⟩,⟨Z924,(R u102 Z1750 102),(R u121 Z2982 121),Z4105⟩⟩,⟨⟨Z175,(R u85 Z1156 85),(R u44 Z2179 44),Z3517⟩,⟨Z510,Z1384,Z2580,Z3868⟩,⟨Z736,Z1566,Z2863,Z4022⟩,⟨Z954,Z1811,(R (R Z3155 u109 109) u117 117),Z4129⟩⟩,⟨⟨Z261,Z1213,(R u60 (R u44 Z2237 44) 60),Z3577⟩,⟨Z550,Z1434,Z2630,Z3920⟩,⟨Z797,Z1597,(R (R u57 Z2929 57) u59 59),Z4049⟩,⟨Z989,(R Z1870 u108 108),Z3255,Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1040,Z2055,(R u64 (R u60 Z3283 60) 64)⟩,⟨(R u65 Z449 65),(R u57 Z1245 57),(R u102 Z2375 102),Z3715⟩,⟨(R Z615 u108 108),Z1512,Z2753,Z3950⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1657 u128 128),(R u60 (R u57 Z2949 57) 60),Z4078⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1107 85),Z2150,Z3433⟩,⟨Z495,Z1335,(R Z2485 u128 128),Z3792⟩,⟨Z697,Z1543,Z2811,Z3987⟩,⟨Z929,Z1754,(R u121 Z3038 121),Z4114⟩⟩,⟨⟨Z180,(R u85 Z1167 85),Z2214,Z3525⟩,⟨Z524,Z1390,Z2590,Z3887⟩,⟨Z757,Z1580,Z2892,Z4030⟩,⟨Z970,(R u44 Z1820 44),(R u64 Z3172 64),Z4134⟩⟩,⟨⟨Z305,Z1217,(R u60 (R u44 Z2242 44) 60),Z3615⟩,⟨Z557,(R Z1444 u124 124),Z2644,Z3925⟩,⟨Z810,Z1603,(R u121 Z2933 121),Z4054⟩,⟨(R (R Z1015 u28 28) u52 52),(R u102 (R u101 Z1934 101) 102),(R Z3260 u128 128),(R (R Z1015 u28 28) u52 52)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
