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
private def s1970206 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 138553498501216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1384489) (lf 1044949476249747652) (lf 1148555360443678910)) (node (lf 95118293049477) (lf 106114751783081) (lf 696345) (lf 3522871)) (node (lf 118207768879251) (lf 106115288703145) (lf 9076870068535266394310) (lf 139647641436176)) (node (lf 18144022470673) (lf 105015911309471) (lf 2007267) (lf 109963242962996))) (node (node (lf 11074117765) (lf 8560081976655523119240) (lf 1958031) (lf 14167666970339222224960)) (node (lf 7674638256168252833928) (lf 3691421747) (lf 1826911) (lf 3342675)) (node (lf 7896026205551489900678) (lf 16845856923) (lf 1049465172316979368) (lf 131951596797976)) (node (lf 123708011454609) (lf 106115691323553) (lf 958565) (lf 138550679928886))) (node (node (lf 11208417415) (lf 11879686309) (lf 102157552558725185994768402) (lf 3490073)) (node (lf 46732801155093) (lf 11363716799950764670996) (lf 123709958095056) (lf 3408231)) (node (lf 32437673631771) (lf 106115557138589) (lf 69826438291503) (lf 105563719991326)) (node (lf 99517413531813) (lf 55531042054213) (lf 16577781975) (lf 15033172035))) (node (node (lf 110511187370119) (lf 11879702695) (lf 5839052823) (lf 3244331)) (node (lf 117110136283269) (lf 105015777091735) (lf 13134604257418382180388) (lf 3416479)) (node (lf 121506840682637) (lf 69823350956063) (lf 132507192107185) (lf 15301640227)) (node (lf 56628003282983) (lf 15503794375) (lf 139105067180253) (lf 126458065109076)))) (node (node (node (node (lf 9798992004) (lf 138553901154406) (lf 9798992004) (lf 9798992004)) (lf 1333091880732491784) (lf 1044949476249747592) (lf 9408965512754617893054)) (node (lf 17043571204103) (lf 132503030849681) (lf 12691792315561036808216) (lf 3440961)) (node (lf 118207768879239) (lf 833265998702641304) (lf 9076870068535266164902) (lf 92369177608216)) (node (lf 35736342732817) (lf 140200551833759) (lf 2023651) (lf 125356405981236))) (node (node (lf 13221798021) (lf 10994736881380318609442) (lf 14027399313) (lf 3227907)) (node (lf 10403094675) (lf 3691405331) (lf 123710025162911) (lf 3408215)) (node (lf 88520954929301) (lf 68723570860085) (lf 1941613) (lf 98966515908636)) (node (lf 303139) (lf 106115288670369) (lf 7852564565) (lf 116561118134336))) (node (node (lf 1122313) (lf 11611185293) (lf 1744981) (lf 3408159)) (node (lf 99516071190675) (lf 9002857885867424759972) (lf 123709957996704) (lf 3178861)) (node (lf 102265185861787) (lf 139101174472861) (lf 132507192058031) (lf 123155906297886)) (node (lf 125906229469349) (lf 125908377215173) (lf 8523849851) (lf 16912449603))) (node (node (lf 92919001325701) (lf 12819226791) (lf 1108007568553951430) (lf 3522861)) (node (lf 7822230220957683957892) (lf 7010591510958326464662) (lf 130307497435301) (lf 3539327)) (node (lf 8117414157133615890572) (lf 34638307647519) (lf 1085498367919587536) (lf 17046683683)) (node (lf 88859811084653856798556166) (lf 127007083520135) (lf 1139548161054703836) (lf 139652204838996)))) (node (node (node (node (lf 2483200005) (lf 17046683755) (lf 2483200005) (lf 2483200005)) (lf 97318121808009) (lf 1712327) (lf 1040481)) (node (lf 10671480967) (lf 132504104607917) (lf 139103322218709) (lf 3227973)) (node (lf 118209782145171) (lf 4228358203) (lf 132506789404873) (lf 10201096216)) (node (lf 123705863954585) (lf 9371806279240076607646) (lf 2056403) (lf 105565330604086))) (node (node (lf 4764852231) (lf 12483674284) (lf 132506252353737) (lf 3350935)) (node (lf 12013756563) (lf 12550856883) (lf 17114587351) (lf 3318163)) (node (lf 88520954912905) (lf 33538661785629) (lf 132507057823917) (lf 116558702215196)) (node (lf 1351717) (lf 869299194305052832) (lf 16980549845) (lf 126456722931776))) (node (node (lf 22541666230281) (lf 8707709976289488437388) (lf 1098999269653364932) (lf 3375401)) (node (lf 86321931657349) (lf 9002857885867424645268) (lf 15504023779) (lf 3359091)) (node (lf 33537051025429) (lf 7084401006900703232156) (lf 17114718439) (lf 11274616867)) (node (lf 125906229436549) (lf 125358554284229) (lf 17114833147) (lf 123158724870216))) (node (node (lf 110512261177481) (lf 1450033) (lf 1108007568553853078) (lf 3424565)) (node (lf 47832447000599) (lf 9076653869361651826838) (lf 9003074083391570215076) (lf 83572547584016)) (node (lf 86441664369572614550765582) (lf 106115691405471) (lf 1085498367650955440) (lf 116559507521576)) (node (lf 100616656707719) (lf 1646665) (lf 9335178535360133824700) (lf 14362173526)))) (node (node (node (lf 10000343173) (lf 128104984289417) (lf 1958087) (lf 1024065)) (node (lf 97317584773257) (lf 7084346957107568115856) (lf 138553499295956) (lf 3162443)) (node (lf 118209782145159) (lf 12685107355) (lf 132506789388457) (lf 123155503644696)) (node (lf 123708011454621) (lf 106115691421881) (lf 1728691) (lf 117659958689846))) (node (node (lf 10134560903) (lf 7315267629) (lf 1728595) (lf 3383707)) (node (lf 29139004465171) (lf 11363716799950764785700) (lf 1843297) (lf 3457381)) (node (lf 828746454143238280) (lf 139101174472891) (lf 138554573168812) (lf 138548935098396)) (node (lf 55528894308389) (lf 581699) (lf 16443416757) (lf 139650862661696))) (node (node (lf 79791760533807327459983364) (lf 7449485359) (lf 9003002017000365523092) (lf 3506473)) (node (lf 117108257235077) (lf 1396146124410372118) (lf 13134604257418382426148) (lf 3252619)) (node (lf 103914654638235) (lf 9298023808193998979228) (lf 7584211053) (lf 13422362659)) (node (lf 1026919682362613892) (lf 1630279) (lf 8389615725) (lf 139651399532616))) (node (node (lf 7379454313395251101828) (lf 35737416572945) (lf 712777) (lf 3359031)) (node (lf 47832447049751) (lf 101717107974297) (lf 1612345298024710182) (lf 116557896908816)) (node (lf 8191075032088930599054) (lf 140200686117047) (lf 811059) (lf 138549740404776)) (node (lf 127005875298439) (lf 128106595147973) (lf 8523735135) (lf 125359358771296))))) (node (node (node (node (node (lf 1106053) (lf 139653010145376) (lf 1106053) (lf 1106053)) (lf 1333091880732508196) (lf 936859236700815496) (lf 1148555360443547838)) (node (lf 85771571798148) (lf 132503030849705) (lf 794697) (lf 3359035)) (node (lf 87421443301511) (lf 106115288703129) (lf 9076870068535266394278) (lf 85772107743256)) (node (lf 35736342749213) (lf 140200551866551) (lf 2007251) (lf 116560312827956))) (node (node (lf 13221601413) (lf 8560118005452542083208) (lf 1071978771065127054) (lf 3162371)) (node (lf 1204243) (lf 3959857203) (lf 69825364418591) (lf 3473749)) (node (lf 7896026205551422750854) (lf 9224227824150620029082) (lf 1080992019110232232) (lf 138548666662936)) (node (lf 7084274890716363292816) (lf 106115557171377) (lf 958549) (lf 139650191573046))) (node (node (lf 13355901063) (lf 12685025453) (lf 14430150867) (lf 3522841)) (node (lf 29139004465157) (lf 103915996881045) (lf 1013431976714698912) (lf 3424615)) (node (lf 50029859676187) (lf 139101174472885) (lf 13503584177088541573166) (lf 10603749406)) (node (lf 95119098552453) (lf 55530236715013) (lf 16577781943) (lf 15301640259))) (node (node (lf 110512261111943) (lf 12819243183) (lf 12617996332616565440534) (lf 3309867)) (node (lf 6641530511650192507012) (lf 101717107859607) (lf 130307766132933) (lf 3383707)) (node (lf 6936696433977169445004) (lf 34638576148511) (lf 132507192074417) (lf 15435874339)) (node (lf 30239321546759) (lf 13490512007) (lf 139105067049149) (lf 14227955796)))) (node (node (node (node (lf 1089541) (lf 139653412798566) (lf 1089541) (lf 1089541)) (lf 92919941079177) (lf 1044949476249731208) (lf 1040509)) (node (lf 25840603766799) (lf 106114751766697) (lf 1810525) (lf 3522881)) (node (lf 118209782161559) (lf 864792845495894168) (lf 9076870067985174806694) (lf 98966247473176)) (node (lf 106113677910173) (lf 140200551768223) (lf 2023635) (lf 131953475846196))) (node (node (lf 7231862348606289805445) (lf 1433773) (lf 16175079633) (lf 3252619)) (node (lf 14161191059) (lf 12282405043) (lf 17114603743) (lf 3473751)) (node (lf 88520954929289) (lf 35738221977629) (lf 59930162339885) (lf 105563585773596)) (node (lf 319523) (lf 7121298999747529801888) (lf 7852564533) (lf 117660629778496))) (node (node (lf 13745036271621) (lf 15906218149) (lf 102762974726246480931749908) (lf 3490079)) (node (lf 117108257235091) (lf 9002857885867424759956) (lf 123709823778976) (lf 3211631)) (node (lf 102265051635858) (lf 139100905971885) (lf 17114734831) (lf 125354929586206)) (node (lf 125905424130181) (lf 117111478853765) (lf 8389615707) (lf 17046683715))) (node (node (lf 110511187370117) (lf 16040452263) (lf 999917328870719638) (lf 3178801)) (node (lf 7822230220957885309060) (lf 9076653869361651925158) (lf 9003074085041039229124) (lf 3178881)) (node (lf 1302559) (lf 69823216672815) (lf 1085498367919587504) (lf 105564391079976)) (node (lf 100617059377319) (lf 15503909063) (lf 1139548161054703804) (lf 123159664394326)))) (node (node (node (node (lf 4630683653) (lf 138554572243056) (lf 4630683653) (lf 4630683653)) (lf 128104984289445) (lf 1827025) (lf 1040449)) (node (lf 11745222791) (lf 132504104607913) (lf 123709890928797) (lf 3293509)) (node (lf 100615985488007) (lf 4094124083) (lf 132506789404841) (lf 109961363914776)) (node (lf 123708011454623) (lf 1581121) (lf 2056371) (lf 12214362166))) (node (node (lf 2617434119) (lf 1417261) (lf 123709085524113) (lf 3416479)) (node (lf 14161240211) (lf 12282388627) (lf 14967038111) (lf 3514795)) (node (lf 101715631349909) (lf 68723570810909) (lf 139104396091565) (lf 117658213859356)) (node (lf 29140078370853) (lf 869299194036617376) (lf 16980549813) (lf 12885778496))) (node (node (lf 40133852274697) (lf 1433647) (lf 990909030104334484) (lf 3408169)) (node (lf 99516339658901) (lf 1499191) (lf 15436906723) (lf 3391859)) (node (lf 33537319477269) (lf 9298023808194401697948) (lf 140203773452463) (lf 12080021539)) (node (lf 810742502202318980) (lf 116561655931012) (lf 16980598971) (lf 13422649416))) (node (node (lf 110512261243017) (lf 26941189333009) (lf 9076798001593970114710) (lf 3473717)) (node (lf 30238650327059) (lf 9076653868811560468630) (lf 1892455) (lf 9663963152)) (node (lf 88521357615255) (lf 140200686117051) (lf 1085497268139327664) (lf 117659019165736)) (node (lf 127005875314855) (lf 4899528773) (lf 1139544861982818492) (lf 131955757547606)))) (node (node (node (lf 11074084997) (lf 128105521160329) (lf 1630351) (lf 925793)) (node (lf 7674638247921714299016) (lf 8855234388183685070992) (lf 123160135106716) (lf 3195211)) (node (lf 6715326495144419672198) (lf 16845873339) (lf 128108474212521) (lf 125354526933016)) (node (lf 106113677861009) (lf 106115691421873) (lf 9224480056518695862450) (lf 123157516910646))) (node (node (lf 11208302727) (lf 4094009381) (lf 6107603027) (lf 3178761)) (node (lf 29139004497941) (lf 11363716799950764785684) (lf 123710025212113) (lf 3506533)) (node (lf 828750302635278472) (lf 139100906021045) (lf 138554371768492) (lf 139648446742556)) (node (lf 55528088969221) (lf 680003) (lf 17114783975) (lf 13422362691))) (node (node (lf 84122371432583) (lf 7449468967) (lf 1098999269653250196) (lf 3522857)) (node (lf 117110136316053) (lf 1396149973036613654) (lf 13134568224772871192612) (lf 3449251)) (node (lf 121506840682651) (lf 1564735) (lf 62129856946225) (lf 14227767331)) (node (lf 1026919682631049348) (lf 56630687883271) (lf 8389615677) (lf 117661971955796))) (node (node (lf 24740957921293) (lf 62126769446953) (lf 712729) (lf 3408183)) (node (lf 47832446984199) (lf 106115288719529) (lf 1612349146650951718) (lf 117657408552976)) (node (lf 8191210140627843072142) (lf 106115691307167) (lf 13651140117477859147826) (lf 139649252048936)) (node (lf 819750800968704134) (lf 110514274869385) (lf 8523735103) (lf 126458870415456))))) (node (node (node (node (node (lf 1204357) (lf 138553766936676) (lf 1204357) (lf 1204357)) (lf 1333088032240467976) (lf 8560226109437932765320) (lf 1148555359906676926)) (node (lf 94568470126724) (lf 106114751783057) (lf 794649) (lf 3375425)) (node (lf 118208171548823) (lf 101716973658265) (lf 8781695141208057757862) (lf 86871619387416)) (node (lf 18144022437905) (lf 140200551866527) (lf 2007219) (lf 117659824472116))) (node (node (lf 11074183301) (lf 8560118009301034123400) (lf 15101206729) (lf 3187075)) (node (lf 1543675923) (lf 3557187603) (lf 15101321431) (lf 3490133)) (node (lf 1253401) (lf 1548349) (lf 893035) (lf 139648178307096)) (node (lf 8264866511433774596240) (lf 106115557171361) (lf 958517) (lf 12885450816))) (node (node (lf 13356032135) (lf 15906250925) (lf 14295916691) (lf 3490077)) (node (lf 46732801187861) (lf 134702322458773) (lf 123709958095008) (lf 3457383)) (node (lf 837756402579759250) (lf 106115557073053) (lf 140203907735783) (lf 116558836432926)) (node (lf 125905692598437) (lf 55531042021381) (lf 16577650871) (lf 15435874371))) (node (node (lf 84122371432581) (lf 11879702671) (lf 122609976631447) (lf 3326251)) (node (lf 7822122132367603810436) (lf 105015642742935) (lf 130307766132901) (lf 3408255)) (node (lf 8117288054694580748428) (lf 69823216705591) (lf 132507191877809) (lf 16107044899)) (node (lf 56628540153895) (lf 127008023060679) (lf 139104664527069) (lf 131955623329876)))) (node (node (node (node (lf 1409359877) (lf 16107044971) (lf 1409359877) (lf 1409359877)) (lf 128104447402149) (lf 1486246157188956226) (lf 8523849793)) (node (lf 9731956871) (lf 132503030833321) (lf 51133398294557) (lf 3547567)) (node (lf 100615985488019) (lf 864792845361676440) (lf 132506789404901) (lf 100065759117336)) (node (lf 88521357598865) (lf 7084410014100092207262) (lf 2023603) (lf 138550545711156))) (node (node (lf 1105927) (lf 1532077) (lf 15101206673) (lf 3293443)) (node (lf 10403111059) (lf 12550840499) (lf 15101321375) (lf 3539287)) (node (lf 101715631349911) (lf 68723839311925) (lf 110016824881924623630434348) (lf 10469531676)) (node (lf 417827) (lf 869299194305118384) (lf 7852433461) (lf 123158187999296))) (node (node (lf 22541129293829) (lf 15906349229) (lf 121510330671253) (lf 3522847)) (node (lf 117108525670547) (lf 9002839869819446395028) (lf 1859683) (lf 3342703)) (node (lf 102265185853586) (lf 139100905971869) (lf 140203907735727) (lf 138549069316126)) (node (lf 99517413499013) (lf 125907571875973) (lf 8389615675) (lf 116561655005256))) (node (node (lf 110512261111941) (lf 16040583343) (lf 1108007568553951382) (lf 3375413)) (node (lf 1237015) (lf 9076653869361651925142) (lf 9003074085041039229092) (lf 3211649)) (node (lf 86440483642843358226989070) (lf 69823216672799) (lf 8892402629997261095088) (lf 11274838056)) (node (lf 96218610196615) (lf 14430036103) (lf 1139548161054572732) (lf 125358687682646)))) (node (node (node (node (lf 4630814725) (lf 139654083887216) (lf 4630814725) (lf 4630814725)) (lf 101716168319113) (lf 1958097) (lf 1024113)) (node (lf 11745353871) (lf 132503030800529) (lf 139103322218653) (lf 3162439)) (node (lf 118208171532423) (lf 94905178124558541550665754) (lf 128108608430249) (lf 116558433779736)) (node (lf 106113677893785) (lf 4362592305) (lf 1859795) (lf 109963377180726))) (node (node (lf 4764917767) (lf 3288703013) (lf 132505178546321) (lf 3514795)) (node (lf 7748434236364146507923) (lf 1482805) (lf 140202699579551) (lf 3375461)) (node (lf 720660063086346376) (lf 106115557187765) (lf 139104127590573) (lf 123155772080156)) (node (lf 55528357437477) (lf 869298094524989600) (lf 16443547861) (lf 131954281152576))) (node (node (lf 40134926016521) (lf 3288719399) (lf 1098999269653364884) (lf 3424553)) (node (lf 117108525703317) (lf 1396149973036711974) (lf 1876069) (lf 3473779)) (node (lf 85837127663781805736280084) (lf 9298023808194401632412) (lf 17114718383) (lf 12214255651)) (node (lf 1026919682631073957) (lf 125357748953220) (lf 17114816699) (lf 131954818023496))) (node (node (lf 6198790635083801870468) (lf 35737416605737) (lf 712789) (lf 3506485)) (node (lf 47832446984211) (lf 106115288719541) (lf 1612349146651181126) (lf 98965710602256)) (node (lf 105014166282391) (lf 106115691372719) (lf 958515) (lf 123156577386536)) (node (lf 100617059360903) (lf 40136939708425) (lf 2089087) (lf 138552827412566)))) (node (node (node (lf 13221568645) (lf 6789194545579406164104) (lf 1958111) (lf 925761)) (node (lf 7674638256168252850316) (lf 8855301943827497320592) (lf 138553499295900) (lf 3244363)) (node (lf 7895918115861830975622) (lf 12819325083) (lf 132506789159081) (lf 126454038577176)) (node (lf 123705863905425) (lf 106115691421857) (lf 2007157) (lf 12214689846))) (node (node (lf 13355786375) (lf 7315365933) (lf 5704933395) (lf 3375385)) (node (lf 46731190542357) (lf 11363716796102272647188) (lf 123710025212065) (lf 3539301)) (node (lf 828750302635262088) (lf 139100906021021) (lf 1957999) (lf 10603487262)) (node (lf 55528894341157) (lf 811075) (lf 17114783959) (lf 14227767363))) (node (node (lf 110510650499207) (lf 7449600047) (lf 1761367) (lf 3162411)) (node (lf 117108525670533) (lf 11437260579116744491030) (lf 13134604253569890156580) (lf 3187075)) (node (lf 121508719730843) (lf 35738356211743) (lf 7584194609) (lf 14362001443)) (node (lf 1368103) (lf 12027664485213765386246) (lf 8389501021) (lf 123159530176596))) (node (node (lf 42333143965709) (lf 62125695639569) (lf 794709) (lf 3473719)) (node (lf 87421443301523) (lf 106115288719513) (lf 13208364209366475784230) (lf 123154966773776)) (node (lf 1318945) (lf 140200686117039) (lf 2023669) (lf 105565196386356)) (node (lf 1035923583082487942) (lf 114912455614601) (lf 14093884496544365527102) (lf 15033262176))))) (node (node (node (node (node (lf 1204359) (lf 139653278580836) (lf 1204359) (lf 1204359)) (lf 1333091880732508168) (lf 1044945627757707400) (lf 1148553160883421374)) (node (lf 1171471) (lf 132504104607919) (lf 598041) (lf 3408193)) (node (lf 100615582834823) (lf 106115288604825) (lf 9076843046387410583718) (lf 10200834072)) (node (lf 18143888220177) (lf 140200551833775) (lf 2056439) (lf 123157382692916))) (node (node (lf 13221666949) (lf 8560118009301034107016) (lf 16174948553) (lf 3195139)) (node (lf 10134659219) (lf 3959873587) (lf 140202833862871) (lf 3539285)) (node (lf 10330320810210796666888) (lf 33539064504349) (lf 909419) (lf 10469269532)) (node (lf 8265006124671624773776) (lf 106115557105825) (lf 8389566517) (lf 109964048269376))) (node (node (lf 7305658333200028598407) (lf 12684992677) (lf 14430134419) (lf 3522845)) (node (lf 86321931657363) (lf 6936804533563976614036) (lf 1013431976714698912) (lf 3539303)) (node (lf 86871888846994) (lf 139101174472877) (lf 16175194343) (lf 117658348077086)) (node (lf 99517145063557) (lf 97926090784102505085681668) (lf 2056315) (lf 16107044931))) (node (node (lf 110510650499205) (lf 16040468655) (lf 122609976533143) (lf 3391789)) (node (lf 7822230220957885309074) (lf 135801968320663) (lf 128108474179749) (lf 3441023)) (node (lf 8117414157133615939732) (lf 69823216705567) (lf 132507057660081) (lf 16912449571)) (node (lf 56627600613383) (lf 118210990497927) (lf 139104127525053) (lf 138552693194836)))) (node (node (node (node (lf 4630585349) (lf 16912449643) (lf 4630585349) (lf 4630585349)) (lf 128104984289447) (lf 7315497029) (lf 1040497)) (node (lf 11745239183) (lf 106114751766673) (lf 51132995575837) (lf 3178821)) (node (lf 118208171532435) (lf 1531963) (lf 128108608659657) (lf 105563317338136)) (node (lf 106113677910169) (lf 9371810785588751483038) (lf 2056419) (lf 139650057355316))) (node (node (lf 4764803079) (lf 1532079) (lf 16174948497) (lf 3326211)) (node (lf 12013723795) (lf 12148170899) (lf 140202833862815) (lf 3178841)) (node (lf 101715094462601) (lf 35738221912093) (lf 139104396091621) (lf 109961632350236)) (node (lf 811043) (lf 869299194305118368) (lf 16980549861) (lf 125357211287616))) (node (node (lf 22541666164741) (lf 15906218125) (lf 134704470204565) (lf 3227943)) (node (lf 117110136283283) (lf 9002857884217955877012) (lf 6913040483) (lf 3482023)) (node (lf 1286173) (lf 139100905906333) (lf 16175194287) (lf 139648580960286)) (node (lf 125906229502117) (lf 125908377182341) (lf 8255135803) (lf 117661166649416))) (node (node (lf 110511187435657) (lf 8781505959783715618958) (lf 1108003719927611542) (lf 3391797)) (node (lf 30238650343447) (lf 9076626847213796245654) (lf 9003056068993060733092) (lf 3342721)) (node (lf 86441664369572614550798358) (lf 106115691405495) (lf 1085498367919390896) (lf 109962437656616)) (node (lf 127005338443943) (lf 127008023044231) (lf 1139548160517701820) (lf 126458199326806)))) (node (node (node (node (lf 9463472261) (lf 139654889193596) (lf 9463472261) (lf 9463472261)) (lf 128104447385737) (lf 1827015) (lf 1024097)) (node (lf 783713206245908614) (lf 132504104607889) (lf 139103053717661) (lf 3211591)) (node (lf 118209782210711) (lf 12819341499) (lf 132506789388489) (lf 117657945423896)) (node (lf 123705863938201) (lf 11806208975238779502624) (lf 1859763) (lf 116560447045686))) (node (node (lf 9597689991) (lf 4094042157) (lf 132506252353681) (lf 3547567)) (node (lf 1220629) (lf 11363464594523139899412) (lf 17114587295) (lf 3391845)) (node (lf 828750302635278484) (lf 106115557187741) (lf 131957302001836) (lf 125354795368476)) (node (lf 29139809902597) (lf 565315) (lf 16443547829) (lf 138551351017536))) (node (node (lf 40134926082057) (lf 4228259887) (lf 1098995421161226388) (lf 3457321)) (node (lf 99516071190661) (lf 1396149973036711958) (lf 13134604257418382426180) (lf 3539315)) (node (lf 85837127663781805736230924) (lf 9298010295745849426076) (lf 1974385) (lf 12885426211)) (node (lf 1026915284316102788) (lf 125358554259588) (lf 2072701) (lf 138551887888456))) (node (node (lf 7379382255801213173892) (lf 26941055115281) (lf 794711) (lf 3522869)) (node (lf 30238650327047) (lf 101717107974313) (lf 1612349146651181094) (lf 105562780467216)) (node (lf 122606352326807) (lf 106115691372703) (lf 1007667) (lf 131952670539816)) (node (lf 127005875364007) (lf 114912455614661) (lf 8523833407) (lf 139652339056726)))) (node (node (node (lf 10000375941) (lf 8560118009301034123428) (lf 1826959) (lf 794689)) (node (lf 7674638256168252850312) (lf 1466419) (lf 138553297895580) (lf 3293515)) (node (lf 7896026205551489900690) (lf 16845889723) (lf 1080992019110461608) (lf 10201423896)) (node (lf 123708011454617) (lf 106115691389089) (lf 1024117) (lf 131953610063926))) (node (node (lf 10134610055) (lf 90673421238059478307602444) (lf 6107586579) (lf 3408153)) (node (lf 29138736029701) (lf 93091568025196665124454420) (lf 123709890896033) (lf 3359079)) (node (lf 17044376608787) (lf 106115557138605) (lf 69826572574823) (lf 98966650126366)) (node (lf 55528894275589) (lf 1613893) (lf 17114783927) (lf 14362001475))) (node (node (lf 92919001325703) (lf 7449468943) (lf 6376054855) (lf 3195179)) (node (lf 117110136348821) (lf 101717107957911) (lf 107598678076771388835266596) (lf 3219847)) (node (lf 121506840682645) (lf 69823350956087) (lf 132507192107241) (lf 15033172003)) (node (lf 30239724216359) (lf 14430052551) (lf 8389500989) (lf 125358553464916))) (node (node (lf 42333143932933) (lf 91882494649641645491191824) (lf 696393) (lf 3506487)) (node (lf 100615582834835) (lf 101717107875993) (lf 131407277777063) (lf 138548129792016)) (node (lf 18144022470681) (lf 140200686117023) (lf 2056437) (lf 12080144436)) (node (lf 1035927981531652230) (lf 128106595131529) (lf 1148555360443678942) (lf 131956428636256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f6c40cc4770fb9 0x11f423a87ea9037 0x1634178481b9036 0x161416842e985d2) (w 0xaac17642c7858e 0xdcc1be823085e3 0x1ade37086b686e7 0x17be2f9857f0bdd)) (q (w 0x17ce1a083030595 0x20762de84b108d1 0x140a40fc6e30cf1 0x26a410c58d0b2e) (w 0x17fa411c085011a 0x532412c58b0b22 0x5960b281690632 0x114e22d858308a5))) (q (q (w 0x17a422dc59108a9 0xa8416b48278b62 0x17a2415c0f91053 0x20be2d8882d8ba2) (w 0x414418c5bd08d9 0xb3c10a82ca9067 0x11ac2c58470842b 0x11c625283df08d7)) (q (w 0x38441ac3cb08ad 0x20e62c8857f106f 0x1f943f3852f0fbd 0x1edc0c9874c9077) (w 0x64409d483d9002 0xc14181876a907f 0xdc41bd82309083 0xdee26784f486e3)))) (q (q (q (w 0x115227ac5d10bd9 0x1b84343484381b6 0x67c0c78748908b 0x2126183813b108f) (w 0x13d2425c4310981 0x15ea426c3430b66 0x17b2368c6390da2 0x19c2427c5d10696)) (q (w 0x21243d646718db6 0x6443a048498eea 0x212609d8849033e 0x19b2428c3e7008d) (w 0xe241764853903e 0x14bc27543898b7e 0x215e33c82d490ab 0x19ba42cc6390cd9))) (q (q (w 0xadc422c397108a 0xaf442c885690b7 0x21761f2846e90b3 0x1c3a42fc4a908d9) (w 0x210642087090602 0x210a430c5d10bd5 0xf9c23548638b72 0x112a433c4a710cb)) (q (w 0x207c34248698b46 0x1a2433882c090d7 0x19c642d83970aea 0xb2a42dc1c10461) (w 0xa2c118486d8b1a 0x21c61b987e890df 0x132a439c2930769 0xa8415e48758862))))) (q (q (q (q (w 0xb042ba82b690ef 0xb0629785ee856f 0x19122bac0db0271 0x16c43c146358c6a) (w 0x1e3c06d87e88c8b 0x19162d9864490f3 0x21ee3c580db0fc9 0x103433186b10d3d)) (q (w 0x7c4177469f8452 0x33c15782ca90fb 0x220614983ac90ff 0x17b2441c3e70011) (w 0x221e2d988858686 0x199611486310cc9 0x2162444c44308a9 0x16fc17648598542))) (q (q (w 0x22361b983ac9117 0x17b2447c57909b9 0x8c2448c34d0b66 0x12d441948938ba6) (w 0x1dcc18287849067 0x225e2d88454912b 0x9041184899892e 0x2276370866e9137)) (q (w 0x1a9635286b30ce9 0xba244fc3e708dd 0xe0c11848a183d6 0x1e1c0cf877c9147) (w 0x1fac0cf87aa914b 0x22a61498226914f 0x22ae0cb81950f59 0x1312456c5290bdd)))) (q (q (q (w 0x1afa457c1910922 0x22ce35a88b18dc6 0xbba45ac52f0ad1 0x13e245bc58b0b32) (w 0xa7c17748b99166 0x198e33182289177 0x22f62d8849109e9 0x22fe0c884af0991)) (q (w 0x1322460c4951121 0x16142f448c3882e 0x231e30e8720918b 0x232614581c1044d) (w 0x19bc16b86330cf5 0x169443b86338542 0x10414082249197 0x2bc15681230462))) (q (q (w 0x34c09e48c99192 0x3fc00448cd832a 0x892468c107119f 0x1e8a469c51d0526) (w 0xd241da48d591a2 0x1bc09a48d7832a 0x236e1af82d491b3 0x19be33786e10ca5)) (q (w 0x237632a86db0d11 0x1a0423186370d59 0x237e1e484ee8d5b 0x17fa470c1b10405) (w 0x1b6431448e38ba2 0x239e000866111cb 0x1952474c34b0461 0xcec47446558db6)))))) (q (q (q (q (q (w 0x4472869c91d3 0x216c16648e5881a 0x23b60e682cc91d7 0xb52477c2a10571) (w 0xd3c11848f18542 0x18c4317433d867a 0x18c615780b48c5f 0xb2c1c082470461)) (q (w 0xe0615582f1059a 0x8c2479c1b90405 0xd7c47848f58562 0x23e61b783ae91ef) (w 0x23ee2b882450ad1 0x8c247ec5690a76 0x18dc32148ff8baa 0x2f605e87288c87))) (q (q (w 0x18a631586290001 0xeb2315c63910ad 0xec242bc26904c2 0x15aa480c26904c2) (w 0x23d417649038a76 0xaac164490583ee 0x242618f859a920f 0x1a0232dc6370cb5)) (q (w 0x18dc33b46818c6e 0x19de47382288c6f 0x1032330c6610451 0xcd4118469d8d3a) (w 0x164c18d88ea91cf 0x242e35b865291d7 0xaf2486c2470595 0x2f2487c5ad0182)))) (q (q (q (w 0x14d427640bd8182 0x244e07782da9223 0x188e31286230001 0x195a312c36d1225) (w 0xde430046578d9e 0x6a40d6890e922b 0x245e1588322921f 0x180248cc35d05b5)) (q (w 0xf3c277491b8ba2 0x18e433c82d8923b 0x247e37186508c73 0x125c22a49218cf2) (w 0x2496221846c9247 0x239a493c0730279 0x7dc1658929867e 0x24b612383549257))) (q (q (w 0xd4e1a9822d06b1 0x114a1acc8530575 0x24c626b892f877e 0x80a499c4110985) (w 0x110c22b49358cb6 0x19e437186b4926f 0x136249cc4d70cf3 0x239a49dc2bd0af2)) (q (w 0x24a2473c2cb11da 0x23b61d983af050a 0xebc1da828f06e5 0x164c12082c8927b) (w 0x1a7a49fc2450bd6 0x9424a0c1410286 0x4724a1c2910abe 0x8c24a2c0050006))))) (q (q (q (q (w 0x129423449478aa6 0x252e223846e9293 0xb1a4a6c5c50222 0x180a4a7c3b50482) (w 0x25462e28379094e 0xcde19b83450461 0xb224a9c4af0c05 0x255611682ad03ae)) (q (w 0x255e021804505dd 0x7f24acc02903ad 0xec09d495b84d2 0xbb44ab895a92bb) (w 0x256e085846f05de 0x35c09e801b0599 0x17f42bb82dc92bf 0x1b6c36786e70cfa))) (q (q (w 0xeca2bbc6c30d8a 0xdd419b4961850e 0x23e24b1c3b3076a 0xa441438231066e) (w 0x15dc27b48f992c6 0x1aee35986ba8aef 0xdc24b2c5290bd5 0x259e1d783b50522)) (q (w 0x1322362c6cf0d89 0x12a426449698856 0x25b625284c892d7 0x247c35f496f8856) (w 0x98408381fc8d7f 0x250248fc2eb05da 0x22c33b49718116 0x5c40a0813f0112)))) (q (q (q (w 0xbaa4b9c18102de 0x13fe1bc860109fe 0x4da35cc6cf0d71 0x24b2367c13b0032) (w 0x24b616682cb062e 0x8c24bac2610765 0xed41b783750522 0x7dc1754977875e)) (q (w 0x25ee305872492f3 0x3924bec60b0e45 0x25fe2f68491092a 0xbaa4c0c36f0461) (w 0x25ea4c1c5bf06f2 0xefc26e498586f2 0x26263078720930f 0x262e00c801b058d))) (q (q (w 0x1c924c6c6150e41 0x1040fd498f92fa 0x264e13482e51323 0x1f9a4cac52f0bd5) (w 0x182c3eb49978c16 0x266e30588049333 0x226a4cec60b0f45 0x267e1da889b84c6)) (q (w 0xb4616582d1055a 0xeaa4d0c0db08ad 0x163c30043ab8722 0x16042cb82cc9347) (w 0x16e422189a08b2f 0x269e1338600934b 0x2502317c62f0001 0x6040aa815700f6))))))) (q (q (q (q (q (q (w 0xecc136856e9353 0x129c23549ab850e 0x26be1438928935b 0x26c61ba897505d5) (w 0x245244dc36f1135 0x1fa248ac57f0afa 0x183c40b49b38c16 0xecc1ba8928936b)) (q (w 0xc5c1c749b7876a 0x15342a281fc871f 0x26e62df860105d6 0xd52451c3871145) (w 0x74416649bb845e 0x14f430049bd8b6e 0x180413582ea937f 0x16fc2e883871383))) (q (q (w 0xbc413482ee9387 0x182c3db49c58556 0x272626784f6938f 0xe3a4bcc5c312f1) (w 0x1ed21c7c2f1138a 0x243416649cb8c1e 0x27362538830921b 0x273e00280030245)) (q (w 0xbc2345c68d0d15 0x133c27c49d19146 0x27141c0838e93a7 0x27421c0c2ab0596) (w 0x16fc178438f8b7e 0x24a41d649d186f2 0xaac4e188e893ab 0x276647f860093af)))) (q (q (q (w 0x115c4edc3c903ad 0x22cc26e49dd859a 0x1be413e87e49167 0x10c4288840893bf) (w 0x1aee35d864093c3 0x47e0908007023d 0x4860c983710765 0x1152361c6db0d85)) (q (w 0x183c3c746db8922 0xd1c19c823093c7 0x279e305878c93cb 0xd5a4f1c9e30f15) (w 0x246a1abc22b045e 0x115a4f4c9e504ce 0x1a3432649eb803a 0xfa61f489e08c9b))) (q (q (w 0x181c301854d11fd 0x184c30e881493db 0x186430e881293df 0x14bc4ac82cc93e3) (w 0x114c41385990a66 0x256606d84911086 0xb3448684e90a6d 0x210c22988270b32)) (q (w 0x13a64ac80db0922 0x210e4db89af12ed 0x256619f82910769 0xb461a182d1075d) (w 0x181a4dac6151369 0x48a302c6050b0e 0x75a303c2ab055e 0x2742124c0210492))))) (q (q (q (q (w 0x34c2f949b785ea 0x14b6292852c8be7 0x11020f4c1ab03d1 0xee41ee44418776) (w 0x150e293854287bb 0x21da1e3c3b7078d 0x16cc42748778b4a 0x233618188cc909f)) (q (w 0x244246fc5b511bd 0x16d448e49118b5e 0x26862dc89a0923b 0x246242cc5a510b1) (w 0xd2c49f491981f2 0x24162e18904927f 0x13fa475c57f11d5 0xc0446444ff8b7e))) (q (q (w 0x18b631680009193 0x8a2000c6270001 0x197c11446278cba 0x1976333823e8453) (w 0xc5211fc669047d 0x1a6420643158d06 0x103634d840c8cbf 0x15ea220c6a10881)) (q (w 0x1b5c2bd46678da6 0x15ee36a857a8cd3 0x197218ac6e30629 0x1b84333465d8dc2) (w 0x190635986408ccf 0x191a325c6b30c95 0x1a3411f46478d1a 0x1a0e36e8694847f)))) (q (q (q (w 0x197a313c6dd0c4d 0x1b7c000465f8dba 0x8a636f82288003 0x193a206c6df0819) (w 0x1b64348464f8db2 0x1a4635886928d1b 0x24fa316c6b10c59 0x241417446938b66)) (q (w 0xe6e1cd89e88d2b 0x208a34cc5c512b5 0xaac464469b8006 0x1ac60dc893a8d43) (w 0xe5a359c54b1049 0xd7441586d390d6 0x13860dc84e08dab 0x1b5e0dc888f0571))) (q (q (w 0x124422a84ab0d65 0x1841f446b38b62 0x11141e5800887d3 0x124422a84530db3) (w 0xcb439c46dd8b62 0xa8c33b46df8656 0xadc15d81b7054a 0x145c1e4840a836f)) (q (w 0x1adc36b46e18862 0x102a36bc5ab113a 0x1b8e28b8431079a 0x208e1ae80f905ad) (w 0x14dc435c24d0bd9 0x16c422a8591111f 0x20aa464c491104e 0xd54165490586da)))))) (q (q (q (q (q (w 0x164c2ea890d1277 0x72415782cc927f 0x222e451888a92b7 0x10224e8c3bf08ad) (w 0x1f324f4c4310a3a 0x1a7a4f9c47508f2 0x13742928239081e 0x15142b549f589b2)) (q (w 0x9b41c649f78a26 0x27e62e888e30c06 0xd861b0835d0f45 0xaac4fdc1c70599) (w 0x184c40b49fd8b66 0x24fa500c61913ff 0x223c2f4493f8afe 0x167c2d08804911f))) (q (q (w 0x281621584c09407 0x11140044a078956 0x1e22505c8631413 0x5c23c4c5a10b4a) (w 0x1b524b8c16f12e2 0xd6441546d58656 0x23fa1acc35d0542 0x1804281853103de)) (q (w 0x13442dd854513ee 0x1ae426c41ef8a32 0xdf41d94a0d8ce6 0x26021cdc9e50736) (w 0xed41d78285051e 0x283e1ba83b2851f 0xa3e14789e5050a 0xeba508c3bf08b1)))) (q (q (q (w 0x94164439b8736 0x25564aa82ad1427 0xebc34982630462 0xf1a50ac2d1076a) (w 0x10ec472468f8d1e 0x92c29b48e5887a 0x16342f582c9142f 0x9144494a198b0e)) (q (w 0x19da449c5ef0bda 0x180a0f0c1e103ce 0x16cc50a4a1b8ba2 0x92c0eb4a158686) (w 0x164c16482cb004a 0xb2a50ec5ef0bda 0x11ba4aac2ad12aa 0x7944e44a1f8b22))) (q (q (w 0x6ac0d482029443 0x16f425a8a1a9447 0x28962de8a1a896b 0x1f2c26b852910c1) (w 0x289e1db83bd0f86 0x13e2514c5d30bd9 0x3840044a2b83ca 0xf8c2014a2d819e)) (q (w 0x125c06f8454945f 0xf7c40e4a318b66 0x28d60f182d89467 0x1d8251bc37f0761) (w 0x28e60d481af09b2 0x219251dc0ef05ad 0x2dc22a4865822a 0x227e08a889e947b))))) (q (q (q (q (w 0x20da51fc4b308d5 0x12409348378b72 0x290e29988609483 0x62c51b4a4586e6) (w 0x197c364852c8317 0x189c335465f8a4a 0xf94234427f84fe 0x8e4296466b8b82)) (q (w 0xaac17a82ca8a5b 0xeb419f89ec948f 0x22524c2f506f2 0x812525c1190222) (w 0x13e2526c1ab0352 0x9544e44035806a 0x24a4163425984b2 0x16cc1a18a46949f))) (q (q (w 0xce0198034948f 0x135a01ac5450ae1 0xd0c4834a51899e 0x135a529c2f50b66) (w 0x15143024a558af2 0x29662dc87e694af 0x1f243d2884d0f95 0x29761f2850094b7)) (q (w 0x136252fc5450a22 0xa40044a61899a 0x299629981d694c7 0x812533c611100d) (w 0x13c10440118022 0x110c42e404f8376 0x29662d98a5894d3 0x1422535c6110f71)))) (q (q (q (w 0x1f62536c5bd0a8a 0x18443f44a6f8c22 0x29ce143823094e3 0x29d630f86170f6d) (w 0x238a53bc0ef05b1 0xd2c5214a798a96 0x25541184a7b8b66 0x15240fb850294fb)) (q (w 0x292414889ec94ff 0xeb2524c5bf06f2 0xeb2540c2f506ea 0x1fda541c2f506ee) (w 0x16542804a858c22 0x14441f2854508e6 0x264c2c78608950f 0x15145368a870a02))) (q (q (w 0x2772536c3e50b82 0x16e415780cf121a 0x46423749dd906e 0x812543c5c507ce) (w 0x23a453e4a8983ba 0x2a2e1b989ec94fb 0xa44143837313b1 0x1374485820493b3)) (q (w 0x29b2546c4cf03ca 0x110c3354a6d8a22 0x14441f284088cd7 0x2a461ea8456951f) (w 0x17aa549c005019e 0x14cc2f54a958ba6 0x1b1a54bc23111d2 0x2a6e16a8a998d02)))))))) (q (q (q (q (q (q (q (w 0xe5a315c62b0ca1 0x242c26e48dd91ba 0x242e0d481af149a 0x19fc54ec641024d) (w 0x29ce1488a72953f 0xb32550ca7b06e5 0x29cc1d64aa38b26 0x2a9e2218836954b)) (q (w 0x1002554c3d7080d 0x1002555c409003a 0x33c22b4aad87ae 0x284e50982ca955f) (w 0x2592558c0390805 0x4642354965864a 0x111c0044ab387ce 0x2ade2a588fc956b))) (q (q (w 0x2ae62a6838b0c01 0x2a9255dc599059d 0x29941644aa592aa 0x161c2c685eb1426) (w 0x2af62c5845494cb 0x2afe0f5838705d5 0x297a560c1eb05d5 0x14f427b4a5f8b7a)) (q (w 0x2b16056814c9587 0x27404f80170109 0x2b2621284c8958f 0xf944a64acb895a) (w 0x1ac06b813c959b 0xdcc19f894e959f 0xb462d982d0929f 0x17b2568c5bf1235)))) (q (q (q (w 0x12442294ad3897a 0x2b5e29785e895ab 0x4ec074800700f1 0xde42df839a95b3) (w 0x27945398a0e8737 0x4da4bbc9770672 0x15144ec4adb8216 0x182c3bc49d98b76)) (q (w 0x217e082885e95bb 0x4e256fc6170ef1 0x11b2570c2ef0076 0x15844304ae38216) (w 0x2b962a689e5075a 0x246a573c91b0b62 0x19409e4ae595ca 0x42c45b846e80cb))) (q (q (w 0x2bae030800895d3 0x4ea576c41708d9 0x2bbe02d818d0206 0x2564578c373075d) (w 0x28665328a1895e7 0x299601484e703ad 0x2bd609b80390279 0x75a4edc3cb13b5)) (q (w 0x2be61668af7921a 0xbaa57dc5b90595 0x110c23748219042 0x2bfe20e8a1a95fb) (w 0x16fc1bc8b019236 0x2c165508ae49607 0x13d2583c04103f9 0x1de2584c349092e))))) (q (q (q (q (w 0xf242284b0b8c2a 0x2c3e13081fc961b 0x226c4834b1185d2 0x241e24885ee9137) (w 0xa3a589c4310ae5 0x133c26c428f8342 0x10945588470962b 0x1302558c3e7089a)) (q (w 0x2c662528b17884a 0xb5258dc4310991 0x260258ec1ab035a 0x21ca4c0c3ad1502) (w 0xf2c22848738602 0x114401384549503 0xb2c1578a62963f 0x2a40044b21858e))) (q (q (w 0x2c962a686049647 0x1ef2591c0d91645 0x67c2624b2788fa 0x2cae23d87be9653) (w 0x1cb2596c4810f79 0xd24597c2bb0176 0x2cc63e485ed064a 0x14bc3e185a109ad)) (q (w 0x2cce1de83b70a52 0x1f1a59ac47f0f75 0x2c9454b4b378c3a 0xf842804b398ba2) (w 0x2cf62dd85511677 0x2cfe2dd85450bfd 0x20ca5a0c61f0f49 0x187c3e048338886)))) (q (q (q (w 0x1f225a2c7a51687 0x184c3e54b478c32 0x24ca5a5c5bd1693 0x2d242538469094a) (w 0x27345a449339696 0x24cc0cb8147015a 0x51a499cb4b10be 0x2cda5a5c1970322)) (q (w 0x2d2c25284c30856 0x130a499c933088e 0x2972261c4a5084a 0x11d43de4a5d8b82) (w 0x2d3623c87ba966f 0x1f2c3e486b30f8d 0x2c8c30986190c3a 0x1efc59b87a5168a))) (q (q (w 0x24ce5a287a51266 0x152c5a7c4ab0c09 0x2d4e0a4831d16a3 0x11fc3dd8431117e) (w 0x1f1c24884950f7a 0x186430e87cb0f92 0x2b42364b558c26 0x16f42648b4b0166)) (q (w 0x2d5e23a87bf094e 0x2d5c3de849316a5 0x1a944344b53917e 0xa84062832b0576) (w 0x1a962d183b70776 0x1e945a28b551265 0x24ce1e6840290d3 0x168c3e484910f79)))))) (q (q (q (q (q (w 0x10b42644b458b3e 0x2d662528ac896ab 0x11d423f87bf0f76 0x11d43df4b5b833e) (w 0x1efc23887ba96bb 0x2d8623a847f16bf 0x256a5b1c0c50575 0x2d6c3de495b8b6e)) (q (w 0xc641a0814a96b7 0x2d9e23e87c096cb 0x26825adc7bd16b6 0x2da61658b210b32) (w 0xc0c2dc8b2316ca 0x2dae0c7813696cb 0x17cc18c8b6d8292 0x2d9405680b10596))) (q (q (w 0x2c659185b90606 0x1f243e385bd15cd 0x184430b861b0f96 0x67c3e084770f7e) (w 0x2b45b6831d026e 0x1f0430b87c895cf 0x2b9c249849716cb 0x2db6297886095cf)) (q (w 0x2dbe0ca818f028d 0x4f423c806b0f75 0x2c8c5738b6f0012 0x2d925b8c86916b6) (w 0x115c0a385b10926 0x4f4367801d020a 0x2dbc5b887bf0886 0x2d6c5918ae70012)))) (q (q (q (w 0x17042374ae790d2 0xedc0dc84dc96cb 0x1f2a5b8c5a5077a 0x27343e48b738c16) (w 0x2b424187c10922 0xf3c1e480090f76 0x110c59185b508ae 0x28cc3e54b7596b6)) (q (w 0x1f0424186110f76 0xae42ed87c90922 0x1af435a86370da2 0x2dd43e181b916e2) (w 0xa841de83bb0886 0x2d6c058877f0b4a 0x2b9c183876d0f26 0x10ac5a940b190d2))) (q (q (w 0x182c30a87cb0f8e 0x2b9e12581d28bb7 0x1f0424885db0f91 0x2d6c05887bf08ee) (w 0xd242f740b190d2 0x2d4e03981388bb7 0x2d6e3de819f16cd 0x28aa42ec5c110b9)) (q (w 0x13125b3c3bd0772 0xd242f64b75894e 0x1f0426187ba96ef 0x130e058847d08fe) (w 0x1f1c3e08a070f95 0x1f2430a86170c16 0x110c22a85b116f3 0x1ef2591c0b11646))))) (q (q (q (q (w 0x1f22261cb230986 0x11f430b87bd112e 0x2dbc3e080a90166 0x2c443484c3033e) (w 0x67c21284ca8987 0x11e423b87bb0f82 0x2c443484c30f7e 0xabc0e380088163)) (q (w 0x1f1a261c2cb058e 0x184430d87cb16da 0x2c8e24287c090d3 0x1eec5b6c3c908ad) (w 0x2dee24084870f7a 0x1ef43dd8aa70f7d 0x24240848708f6 0x11ec5af87c096fb))) (q (q (w 0x2df40568485090e 0x1ef422187be96bf 0x2dee240847b16f6 0x2d7e0588b5f0e21) (w 0x182c3e089530f95 0xc742d887c90c2e 0x2a40a5814701ce 0x2cb24a9c57f0afa)) (q (w 0x1c444a980dd81ba 0x2df61f2840692a7 0x28dc1d782930611 0x1f1c3e087cb0326) (w 0x28de30a86170c16 0x2dfe2a584b70c09 0x1f0429b86110f96 0x1f242f685eb0922)))) (q (q (q (w 0xc64190831d146e 0x52c0a380e7045a 0x254c054871101ba 0x2d7c05880a90012) (w 0xd240ae8b7881bb 0x1f2c2498a0682bb 0x185c30587c70f82 0x116c2f643218c2a)) (q (w 0xc843e485b1092e 0x18dc598415d82ba 0x115459985910d7a 0x16941508491104e) (w 0x2c8c3e385b10bae 0x186c46487c08643 0x135a190c3210aae 0x19cc36886b90bb2))) (q (q (w 0x1f2419982bb0cda 0x57439680bb0642 0x1c441de83b70776 0x16943c982a10162) (w 0x3743e18b5f0efe 0x5765558aac81bb 0x2c438880dd1659 0x279455c814881bb)) (q (w 0x16f443483190692 0x1f2c3e385af0ba2 0x185c308861b0f92 0x17441a385ea8643) (w 0x152c2ff48698b5e 0xb5a4a9c4a70b7a 0x1d0c1d880ef06b6 0x28da0c5c18b0332))))))) (q (q (q (q (q (q (w 0x1c440c5814906fe 0x62e3c9877f0542 0x62c1928345165d 0x199c368867b0cda) (w 0x21a43e489530b8e 0x2a2c11682910a62 0xef41dd85bd094e 0x1e4c15080b10e22)) (q (w 0x1f045af877f0b4a 0x2cb20c5c0dd0642 0x5ea4a9c52f120e 0xdc42548193012a) (w 0x27940a58149015a 0x254c18c8349068e 0x62c3e5860b0f92 0xc843e080b10e22))) (q (q (w 0x14d4434409581ba 0x180c434c3730317 0x1f2c2e885bd094e 0x1f1c30a860f0f92) (w 0x37419087c1012a 0x25605887111656 0x25406ecb470f49 0x254e2d886da8643)) (q (w 0x187c3e084810f7a 0x2c438880a90166 0x2a619080950f4a 0x110c2d884911501) (w 0x11ec3de87bb0f7e 0x1c440048481090e 0x2d0c05483210162 0x1af204ac0950f4a)))) (q (q (q (w 0x18dc35e40a9926a 0x2ce20b846e8163 0x67c09b432188da 0x28de1508a3a926b) (w 0x2072540c49d08a9 0xd6c1d94aad87d6 0x2c8e1b68a369573 0x2cbe234804308d9)) (q (w 0x454598c3ed08d5 0x1c24a81471667 0x2d7e325867e9687 0x8925bcc04108dd) (w 0x2db25c0c05f060e 0x174c0a54b6d8b6a 0x16c406a89229707 0x51a5c3c443170b))) (q (q (w 0x1c1f3846b0966 0x36c5b781369713 0x2e145c44b8b8606 0x2c125c4c4430212) (w 0x109c2054b058b66 0x1db43608b66971b 0x4ec2e483070cce 0x1f141508b6f0f96)) (q (w 0x21743bf859f0b7a 0x110c5c587c908de 0x1ef41f380611712 0xeec241847d0f76) (w 0x2d040848007077a 0x1efa5c4c793012a 0xc0c1684b8f88ee 0x2e265c48b8e9723))))) (q (q (q (q (w 0x2e265c484850e21 0x2e0c2f683190295 0x25400385b10922 0x13125c7cb890f82) (w 0x16bc56b4b938326 0x2e3e5c78b36972b 0x2e5e26584130989 0x1f045c78495032e)) (q (w 0x16442f64b8f9712 0x2e3c23d87109733 0x4541f68472971f 0x16442e9814d0952) (w 0x2cb25cdc0070b0e 0x2e6c5cec5ed0b62 0x2e6e38884950692 0x2e725cfc4a9028d))) (q (q (w 0x2e0c5c981450632 0x2e7c5a18007173e 0x2e0e38880071736 0xc743098a250f95) (w 0x1e940038b9f0296 0x16445974b939706 0x5645ce4b9b8b0e 0x1c445cd8495098a)) (q (w 0x1f045c787bf1726 0x2d220acc0951712 0x2e0c3d28159094e 0x1efc5c487c1012a) (w 0x2d7c16b4159971e 0x2d0c2624b4982de 0x56425280071696 0x1f0404a8b8f0f7e)))) (q (q (q (w 0x12a443241599712 0x2d2e15082ba9687 0x15f406a849308a9 0x110c235846f173e) (w 0x2d1e0ac8b4696bf 0x11fc3df8b5f0f79 0x1c01e803908f2 0x15ec3628b669707)) (q (w 0xa843e2876d0b92 0x1dfc1f783070f96 0x2e2c5af813b139a 0x1efc3de81090886) (w 0xef41dd847908fe 0x167c5c1819f000e 0xd6c18c83ae8af7 0x3b408182d7028a))) (q (q (w 0x1f1a0a2c0070276 0x2dc43e186150dc2 0x1ae40a283070eda 0xaec3368673103e) (w 0x1dfc39682a10666 0x167c05b80db01aa 0x15ec3dd8061033e 0x124c25584c4828b)) (q (w 0x40c30587cb028e 0x67c0038145026a 0x5162bd87bb00c2 0x1eec5b9842516ad) (w 0x5160a287bd0af6 0x4ec09a830301d1 0x1efc5cf886481d3 0x1c44003814708f6)))))) (q (q (q (q (q (w 0x1f245a387a5028a 0x2545c487c102b2 0x219c5b9457b8f26 0x514388847b0f7e) (w 0x1f2c2538b1a8b93 0x2d5e30a860b0f8e 0x17240cc8145023e 0x1f245a387a50af6)) (q (w 0x1e4c5c487c102b2 0x15ec0cc8acb012a 0x2e243e08b470f4a 0x15ee24387ba823f) (w 0x1e940a28711023e 0x1f040ac87c9168e 0x2563c980951712 0x47e0cf86190f49))) (q (q (w 0x23a458982670ad1 0x47c3e482c10a5e 0x1efa0a2cb350862 0x114c22183c9169a) (w 0x5143de80db10c6 0x111401e800882b3 0x2c3446f801b0802 0x1eec21886e10792)) (q (w 0x174456b45c9890e 0x1c442e48b2c95af 0x2c320acc5b702b2 0x1eec3df85c98886) (w 0x1204243847b0f7a 0x2d1e21584ca965b 0x1efc5a6c44310c5 0x2d7e23f84790f7a)))) (q (q (q (w 0x2dc606d83c908a5 0x10220acc159168d 0x2d1e004806107ce 0x218c3de81450995) (w 0x2cd40ac84310b2a 0x5642ca88630f7a 0x5145968710828b 0x2d7c38841458b6e)) (q (w 0x51428b87bb090e 0x1f2c2d9882c828b 0x1e9430c86130f92 0x135c29484cb033e) (w 0x1db45b386c10d6e 0xedc288851d0f8a 0x56621885a1077a 0x14a42b4841d0981))) (q (q (w 0x2d9c36086b709ae 0x20b62d083bd076e 0x98413189a30a05 0x151447d85710532) (w 0x1e9430987cb0b76 0x132c4d1c19f033a 0x20b63b6882d0f8a 0x11d43de86d910c5)) (q (w 0x10c41f48a8f0f7e 0x282a36ccb5f0f76 0x36c1e581390086 0xabc22380b49417) (w 0x7fa596c1010192 0x298c11382230506 0x1efc1f38b2d166b 0x1b6450587bd08ea))))) (q (q (q (q (w 0xc14039840b0812 0x2543c98159105a 0x1eec21881450f86 0x129c260414596be) (w 0x1b1c34086250f96 0x1f143b68b6703ca 0x11c401c89e113d2 0x28b41f38b430e86)) (q (w 0x10c42dc844308aa 0x11ec3dd87bd0f7e 0x51438884870902 0x47c38841458f26) (w 0x87c13483b2823f 0x1b662978a9482b3 0x1efc3a180f908c5 0xeec1dc896f095a))) (q (q (w 0x118e21584c90942 0x1f143dd85110ad1 0x135c5b384790a52 0x107435b86c50f7e) (w 0x118c35486ab12de 0x13245a283bd076e 0x1e4c0a284638856 0x1b1c34086248d53)) (q (w 0x20745b381e50f96 0x19ac22183df0f8a 0x11ec3dd87bd0f7e 0x1c443a184870902) (w 0x1aa425e819f0326 0x15ba354c793028a 0xcec2a58b3904c6 0x1f2c2d98a2711d2)))) (q (q (q (w 0x14a430c86130f92 0xedc36086b709ae 0x12fc3e18b45077a 0x19ac3df43b7897a) (w 0x1c44240847b0f7a 0x11a2355c5111346 0x1efc22185c107d6 0x1eec23f84790f7a)) (q (w 0xedc5b387c50d56 0x118c3b684bf097a 0x1aa43d287c30eda 0x1f0c0a287930eda) (w 0x102c56783d6876f 0x12043888073060a 0xc1409e44638f7a 0x11ec388807301b6))) (q (q (w 0x12443e48b570f7e 0x118e218851d08c6 0x269409e806907a9 0x1ef43df80db060a) (w 0x121c23f84790e22 0x1f2a231c4630f76 0x1f2447e854b0c1a 0xf9c59a46a98922)) (q (w 0x2cb44f4840b151e 0x1c443df8073060a 0x12fc04a848108ea 0xedc28e814508c6) (w 0x18c22684c28d57 0xc0449489e90802 0x23f43d2854f0832 0x1ef424885b90d52))))))))) (q (q (q (q (q (q (q (q (w 0x118c25f851d0d56 0x372261c145076e 0x1c443de819f0922 0x130c3dd848708fe) (w 0x3760a283b708c6 0x12940a2c1091661 0x269459683cf0012 0x11e438887bd0f7e)) (q (w 0x221dbc48708fe 0x2db4388844500d6 0x100401e8a2d16f6 0x10c42db86e10792) (w 0x1ac37144638a2e 0x1efc5968b470987 0x1ef424084750e22 0x1eec218851708c6))) (q (q (w 0x37604a80dd076e 0x2d741dbc10908e1 0xf242128a2e88c7 0x18423187bd0d53) (w 0x13c4127853888c7 0x111400481d10056 0x36c24889a10b2a 0xae2db8b710792)) (q (w 0x2d72278c6150f91 0x1ef4212840307be 0x14e606e84630056 0x2d72355c61d0f49) (w 0x14e41e68009165a 0x118c04a802b0f7a 0x11145b6402b81ba 0x2cb43df8b370a73)))) (q (q (q (w 0xac03580090192 0x296a015c09508c6 0x25630e86150c1e 0xac231c4810e21) (w 0x110c55884508dc7 0x2dec3b6ca2d1656 0x1c4437187bd0792 0x1f22015c5b70056)) (q (w 0x1b8e3e386151192 0x1c443b6844d0129 0xac2dc86e301b6 0x22015c0dd0f8e) (w 0x1c4406b80c9076e 0x1efc01587bd0902 0x25601587bd08ea 0x1e92355c19f0d55))) (q (q (w 0x1f24355861d1722 0x37606e87c70c2a 0xac3de8463012a 0x1c4204ac57b0057) (w 0x1ef204ac09501ba 0x121c23f871101b6 0xae01587bb012a 0x59a04ac5af1329)) (q (w 0x2c2206ec197092a 0x105430241678b62 0x2cbc00444638826 0x13c624884f08af7) (w 0xb5c2e386670cf5 0x27341ad85ff01da 0x110c25286050b7a 0x47a1dec3bd0776))))) (q (q (q (q (w 0x12ac26487bf08f6 0x182c3e5854b077a 0x12443e484f10f8e 0x1e9208fc5a50542) (w 0x65c0cf872d0d4a 0x12043df871112da 0x122c08f87bd08ea 0x11fc21287ba823f)) (q (w 0x10ac27887c6877b 0x47e08f83bd0f7a 0x4042be8b1f0011 0x110c23584690212) (w 0x121c23c87110f7e 0x104c21284110f76 0x13c60398408877b 0x1dfc08f83bd0981))) (q (q (w 0x3e43568904877b 0x12943a187cb0f7e 0xef425084ad0956 0xee63bf83bb0772) (w 0xeee22885910bd1 0xee63c9802b0771 0xac3bf811f162d 0x1ef423f87bb0f26)) (q (w 0x11d43df84a50772 0x1322015c3b90f7a 0x32c004411f833e 0xef6223885c8773) (w 0x15c21dcc0d90771 0xf242004667884e 0xf7c352c4270a2e 0x1ab62a7856a8d57)))) (q (q (q (w 0x100a371c2010a41 0x42423580610826 0x1d0e231856e8e5b 0x1efc3b6c4431465) (w 0x1f2c24184770f76 0x2c9c01587c10c22 0x2222015c02b0f82 0xbf45a0477f81b6)) (q (w 0x1eee2ca84ea8f27 0x13aa3e1c5d112a1 0x160c2ca84ef15ce 0x20b6218840a8f8b) (w 0xe6a464c4250815 0x1e943e587c9033e 0xac30e860f0c2a 0xa4c158891e92db))) (q (q (w 0xde41d989d914e6 0x1f2430587cb0b7e 0x14e248fc02b12ee 0x18409d45398196) (w 0x2b824d1c107132b 0x25b43e049e1820e 0x247e48f87c70c36 0x25b6015819f05fa)) (q (w 0x2b92505c5af15ad 0x247c5ad85b10b7e 0x1f243d287cb06f2 0xac30b861f0c22) (w 0xac3c9861b0f8e 0x247e1bc82e88f27 0x1864513c96d0f49 0x238a52dc7930f82)))))) (q (q (q (q (q (w 0x2d843e04a8f8832 0x1ef4015810b0f26 0x184c5134a958886 0x42c54a89cd0f96) (w 0x289e3c987c10056 0x2a5624885b108a1 0x1ef4558c491140d 0x18743e587c708ea)) (q (w 0x1f044b687a50c26 0x1efc52d87c90f26 0x12444174793944e 0x36c2dc82cc8f4b) (w 0x7401381388f8f 0x289e252846c92db 0x171401d803d15d1 0x2b5e2e2892494b7))) (q (q (w 0xb32570c0db148d 0x2b9e2db81c90192 0x246a574c0730275 0x12ac53c4b098a7a) (w 0x2c9e2158ab694f3 0x15ac595c28713c9 0x2ad259ac52f012a 0x1704235846d07de)) (q (w 0x72415682c8956b 0x21be140886e966f 0x100259cc5c305d5 0x11341eb4b418832) (w 0x16ec2804b45804e 0x29a62e08a68968f 0x2d5e2a285bb0a11 0x2b420a5c31d0295)))) (q (q (q (w 0xc5c1184ad19146 0x17b42f4824d16b7 0x8400b821c96bb 0x862da85c8802f) (w 0xb420a5c14b02f1 0x42c23541798192 0x2d7e0e487608b93 0xaac2dc892b05d5)) (q (w 0x22495c5c305ea 0x26f25b0c2cb014e 0x41c07f800901ae 0xdd45604b678556) (w 0x1d8c29f84f696e3 0x6ac28b850f0eca 0x3844fd450f835e 0x46443e453f8b72))) (q (q (w 0x33c486838e90fb 0xaac43e80090222 0x2dce17b85b90b7e 0x243410688a305d5) (w 0xbdc2df82ab059a 0x36c23d8706841b 0x1da45b9875d041a 0x1d5a5b9c5b90c16)) (q (w 0x2e0e4c18b7b8c32 0x2e0c02089b716f5 0x299422b4b838556 0x33c22282cd121a) (w 0x1da41558b830012 0x29965b985b90c16 0x29945b9c2f516f5 0x27044734a658eb6))))) (q (q (q (q (w 0x38448688a30b7e 0x20e45bd82ab0b72 0x1d6c5b9860b0ed2 0x185c3af483994ca) (w 0x14844958b7a91cf 0xaac48689bd1146 0x16e453280e1041a 0x20e430587690eb6)) (q (w 0x129c2e440e196e6 0x24ae0f880089073 0x6bc0d483c109b9 0x299630a87649383) (w 0x2d9c5c1c4810e0d 0x1d5c4db8b7301c2 0x2d9e30587690c32 0x239a5b0ca1316c1))) (q (q (w 0x210c2408707033e 0x38449481f70a3e 0x1d5c1558b731306 0x2d9c30587690c32) (w 0x215c27f81fc81c3 0x3845b0857f1306 0xaac5b989830082 0x1da430c8757136e)) (q (w 0x83c4ea40e18c16 0xde44c180e103d6 0x1da45b986190eae 0x1da2070c2ab0c16) (w 0x84c4c0420f8c22 0x1d9c1a18a530382 0xbba109c2f701c2 0x35c00481f1020e)))) (q (q (q (w 0xaac2df820d0192 0xbdc07087670b66 0x13fe30f8756841b 0x25453e49d58426) (w 0xaac4eb89c314f6 0x1d924e1c5d10b66 0x1d9c4e189d78c36 0x13fa4eac9d501c2)) (q (w 0x275610789d505ea 0x1c1a53ec27d1445 0x1d940288977033e 0x6a40d58a7d040a) (w 0x287253ec28f0de6 0x1d643ad850f0922 0x67c38384870902 0x22c4307876512ee))) (q (q (w 0x84c3a88a7d0ca2 0xbd41a18b030ed2 0x1d7c07087670b66 0x2b0c3b1421393aa) (w 0x29f630987688a1f 0x1d5c07087671386 0x1d924e1c2010426 0x1d5c4e18ac38c3a)) (q (w 0x157c56849c38426 0x1d943b4884f105e 0x1d9c248861d0c26 0x1d5c4ea875f01c2) (w 0x12043ad40e18426 0x1c1c070c0e1109f 0x27f24e1c9c305f2 0x29f24eac2f701ae))))))) (q (q (q (q (q (q (w 0x1d440708707041a 0x38610987571386 0x1d5a106c5291471 0xb0c44d82138c26) (w 0x17c17482250446 0x32406b800903e2 0x1da42be82f701c2 0x18443af49c38b7e)) (q (w 0x1d5c52387669473 0x1da44e186130c16 0x35c4fd49c38b7e 0xaac2be89c311a2) (w 0x24a45bd49c385ee 0xb1c111876703d6 0x35c0e3806913aa 0x275617b80e111a2))) (q (q (w 0xb1c113824316b5 0x1d9a4fdc1c700d2 0x16cc5adc92916f6 0x27544e282cd058e) (w 0x2d8617b89c30556 0xc741c085830169 0x7041c7823106de 0x3844fd800916c2)) (q (w 0xbbc0f882f1138a 0xbdc4e182ab13aa 0x32406b800893f7 0xbbc0f889fb16c3) (w 0xbdc15589c313aa 0x8c426989089387 0x242616281c10392 0xb242d9860d0ecd)))) (q (q (q (w 0xdbc18b87690eae 0xe0e17b82ab0706 0x26dc306c60b0ed1 0x16cc3b386190eae) (w 0xb241a58b5a93ab 0x24241c1823113aa 0x7cc17889c50156 0x2ae17b82ab05de)) (q (w 0x8c412189d51425 0x71c00c82270706 0xbc40f880ab0012 0x38415582ef138a) (w 0x6411140ab85ee 0x29f43ab41f3838e 0x70444d88a30707 0x88c11282c50586))) (q (q (w 0xb940f980090072 0xb1605382f701c2 0x213a44dc6190ecd 0x104484c0090a7e) (w 0x2ac05382c505d6 0x270c38382f70556 0xa4c30787648157 0xe411286130eae)) (q (w 0x29c17381f30012 0x16fc3b482f701c2 0xa4c4c041f38156 0xb0c0e0860f0eca) (w 0x2ac2df876905ee 0x24a41ba88a0858b 0xbdc15582c50592 0x84c0f980ab0afa))))) (q (q (q (q (w 0x2ae05585bf0ed2 0x240f9c9fd1135 0x1da41c4810d0226 0x2ac17b82ab0c26) (w 0x44e474889a821b 0xb160f880ad0239 0x228c11882eb0646 0xb1c2bf81c1071e)) (q (w 0xbdc15581130596 0x1da42df845d0156 0x2afc4e1810d0c26 0xaac30987690b7e) (w 0x71c10f410d85ee 0xbac08882630012 0x21f407081eb138a 0x44e15585c505ee))) (q (q (w 0x270c38381111211 0xaac2e282f710fa 0x7ca173c10d0eba 0x226a0f9c2f70156) (w 0xc74118890d0b66 0x7cc0048447016a 0x21f408982e705e2 0xaac086875d0b8a)) (q (w 0x24aa086c0ab05ee 0xc8c17882eb015a 0x71c0e0823106de 0xb2c163857d0afe) (w 0x2ac17b82ab1252 0x1832089c10d0eae 0x1d9c08981eb1306 0x2ac0868757148e)))) (q (q (q (w 0x1d9a055c2ab05ee 0x1da4523810d8c16 0x16fc3b482130b7e 0xdd41c383828227) (w 0x67c0cb893a83e7 0x1d6c56786dd0b72 0x11e423a875f0eb2 0x2344085875d08ee)) (q (w 0x8ac1558707020e 0x84e08989c5045e 0x4640888aa70011 0x12043ac875d0eb6) (w 0x2714173c48708f6 0x1c1a089c2130226 0x7d400480d705ce 0x29c15581f305d6))) (q (q (w 0x1d720f9c113138a 0x84e0f985c508f6 0x36c178c4750eb5 0x1d7408982130e0e) (w 0x1d5a089c1f30b8a 0x2b420f9c2f50c3a 0x1da43b382138a9a 0x7cc3b286130c32)) (q (w 0x44c17a87570456 0x10dc0ce809e8227 0x7ce26e8760813f 0xf641f289d30ec5) (w 0xefc45982f78356 0x6bc0d4840b0812 0x42c2ba431d8b42 0x11f4383875b05f2)))))) (q (q (q (q (q (w 0xc74219875f090a 0x1afc526438381c2 0x19c004894d05ee 0x1d441c1804900ba) (w 0x2a1c03a43838156 0x12043ad8aa70886 0x7f21c4c0ab0e0e 0x1841778009159a)) (q (w 0xe2417c810b00d6 0x171408980ab0556 0x35c4ab8aa88227 0x42c09c8b6101b6) (w 0x171407082ab05f2 0xe3e1ef84068713 0x1c1c028890b077e 0xe0c37981130712))) (q (q (w 0x1d4407087610b42 0x12ec20543838156 0x110c49283c9161a 0x1204173875f0eb6) (w 0x16dc2e280e1090a 0x11f43af42e78706 0x2d8406d83b70eb6 0x1c1c17c810b0272)) (q (w 0x2abc3ad42e785ce 0x111c4a6848107f6 0x19c03780090e0e 0x16dc173811300ba) (w 0x12f409b40678706 0x110c06d886308da 0x1c1c3ad82f90216 0x120c243847f0ebe)))) (q (q (q (w 0x19e2e280670eb2 0x2784004806b1191 0x276c4d0858b088a 0x16e406d87c7121a) (w 0x1d7c3ad875905f2 0x11dc23a84790e0e 0xaac033875d08f6 0x4ea033c0ab01c2)) (q (w 0x25414d406f94b6 0x17c02d8955063e 0x98c08480e90462 0x36c06980d70d26) (w 0xed40bc83af16c2 0xc0c1a1819f05a2 0x2a3c4d640ab8b66 0x184c3b485bd094e))) (q (q (w 0x34e05587570212 0x1322070c4191359 0x38409680e9882a 0x3862de84a711c6) (w 0x29f2089c27b1445 0x386055875701c2 0x5e62d984910efd 0x4043b084c30011)) (q (w 0x1cc2188139063a 0x129c50d427b8a3a 0x1da41ad82e78b7a 0x6b40d588db163a) (w 0x9ec536850e863b 0x1d642de84a711c6 0x1b14309847f0ed2 0x6bc0d5831d0cfa))))) (q (q (q (q (w 0x1d6c07080d316c2 0x1d54055875702f2 0x2ac3ab8ac300ce 0x34e2cc82cc8157) (w 0x1d742d984e905e1 0x20fc39e40e18156 0x4da13dc0ed01f2 0x1cf402f819116c2)) (q (w 0x1d5407680f904f6 0x136c5af427b80ce 0x16641df85290f8e 0x124436d8ad5104e) (w 0x1adc23a875b01b6 0x6b40d582d90cf6 0x1d542d981af0352 0x1d74070827b00ce))) (q (q (w 0x14dc2f540e18156 0xbc625788ae84f7 0x11d43b4873d0eb6 0x194440f88db1232) (w 0x132218fc1ad0356 0x67421b809f083e 0x12413882790de6 0x44c5268a230eca)) (q (w 0xc0c3a88757063e 0x2ac3ae80e1060a 0x1d7204fc0670eaa 0x6ac18e82d901e2) (w 0x27c5c140ab835a 0x2a542d0898681c3 0x1d6401084430ec2 0x124423d84870eba)))) (q (q (q (w 0x19ec35b80e10eb6 0x1c1c0d781a90156 0x2ae0338755013e 0x12b43408a770e79) (w 0x136c21286bd0982 0x2a5458683bf0ec2 0x241c44285290b22 0x6a40d681ab0922)) (q (w 0x27c38385b3035e 0x1d5c1a180670eaa 0x27c383884f0156 0x19c243875880cf) (w 0xeba033c09f0e0e 0x12143af409f831e 0x38638380670157 0x12d2089c44316d9))) (q (q (w 0x29dc58e873d06b6 0x246a18fc1ad0356 0x13fa1c1c5450b76 0x19c3af80e10606) (w 0x2541498aa481c3 0x3842d98343075a 0x1da427f85d11542 0x22070c0670ebe)) (q (w 0x3821c4c1090202 0x275c033875f0c22 0x1d8a033c0670ebe 0x38629e854509fa) (w 0x1d9a1dbc0671135 0x249a219c0670c2a 0x277225ac19f01b6 0xcd459b44bb888a)))))))) (q (q (q (q (q (q (q (w 0x2baa26dc3010b6e 0x432274c13d159e 0x1db43ad410d80ce 0x1d6408687690902) (w 0x43623d875d090e 0x2564494837312c1 0x1d7c0cf84fd95e6 0x1d9430586170ed2)) (q (w 0xc0c03387670866 0xedc3ab810d0e0e 0x4361df81f280cf 0x10c424981990995) (w 0xede2a5866683e7 0x22fa219c6390ca1 0xb643aa44ff8862 0x10c425584c88a1f))) (q (q (w 0x1c1c3ac819f0aeb 0x11ec23c87690eae 0x185c3af860b0c32 0xc94456460d94ca) (w 0x93e12785368c73 0xc9439384950bd9 0x6b415e82b9018a 0x19c3a985ad0352)) (q (w 0x1dfe05b892e8ccf 0x19be15c866f1445 0xebc1d9832504e2 0x19c3a981a9035a) (w 0x27e183809e907f 0x1d7a427c4970bd9 0x23dc3b4861f05e2 0x11d43ad860d0ece)))) (q (q (q (w 0x3e439e80670ea6 0xbc60d681ab05b2 0x221624884ad0989 0x2cd404a854d13c9) (w 0x186c3b487650ba2 0x11dc3af489b8c22 0x1d5c0c78885115b 0x1d6c306876705e2)) (q (w 0xb6407c873d08ea 0xbc638381ad0356 0x16c42488b990db5 0x2dc19288ad0db7) (w 0x19ec44e88770572 0x1d6c0d481ad05e2 0x1694306876708ea 0x2b92178c0670ea6))) (q (q (w 0x1da43b285bf06f2 0x1d5c308861b05fa 0x1d6c2d888858c3e 0x1c1c306876708ea) (w 0x1d82456c2f10eaa 0x137e1df852909be 0x67c59484130995 0x1c9c1958757115f)) (q (w 0x1d4c19286db01aa 0x22ba459c49100ce 0x2bfc56848c98922 0x20bc12688db9146) (w 0x12442d885bf09ea 0x23243ab8a7d11ef 0x18343b388ad0ebe 0x1d5438384750eb6))))) (q (q (q (q (w 0x1d7a178c47b05e2 0x161434c460d910a 0x2dc4e848ad8b06 0x242e1ba82e89213) (w 0x1da424a819716e9 0x1d7430f86130ebe 0xaf4062872705e2 0x1d6c0d481ad0b4a)) (q (w 0x24ae03387530b62 0x24be18380690279 0x21d40b4824f0bdd 0x11fc3af8759092a) (w 0x24ac3ab819508fa 0x2dc06283250e4e 0x6a40d682bd0572 0x16bc03387530b4a))) (q (q (w 0x27020b4c5b10eb6 0x93e03387530b4a 0x143e076810b0a1d 0x11f43af82f71291) (w 0x22c435c824f0eb2 0x1d740b4866d0ce6 0x1d842c1857d05e2 0x5a62d8875b0b5e)) (q (w 0x143a127c1010779 0xbc43ae81ad0356 0xef647b875a85ef 0x129c0cf80e90bfd) (w 0x1da43ab85bd0ba2 0x186c3af860f0c3a 0x289a074c2f10eba 0x1d6c33385870b22)))) (q (q (q (w 0xae4178875d1166 0x19c3a985a50352 0x3a43b2450f835a 0x15ac20a85728ec3) (w 0x25dc0cf860c9257 0x18363b0816905fa 0x1da40c7836d0e79 0xd6c1c1883f1277)) (q (w 0x20fe03387530b4a 0x4e432b80490409 0x216447880b70cfa 0x1d4c0d481ab107e) (w 0xe7c1c1483f80ce 0x12430881350ed2 0x195c28782050ebe 0x6ac33d867d113a))) (q (q (w 0x143c51c49618352 0x1245268653113a 0xdb439e818f026a 0x2c741ad83830ed2) (w 0x217a41fc83f12c2 0x1d7c368873d0872 0x1da430885f706da 0x2164336835b0706)) (q (w 0x6ac41f80b7057a 0x16940d781a9035a 0x1d840b480670ea6 0x1d742e0860d0eaa) (w 0x24ec1d945f785e2 0x2ad241fc35b0706 0x1d6c03484430166 0x216405b80c50272)))))) (q (q (q (q (q (w 0xa4c46b8727107e 0x17042fb8751060e 0x19c3a981a90356 0x1d543b082f10eba) (w 0x226c1ea45f78c1a 0x67c22184570ebe 0x4dc3ad807300d2 0x1d4c05b80c50272)) (q (w 0x5a4178875d00ce 0x1d8414988d70e4e 0x16f4572483f860e 0x63c39e836d0ed2) (w 0x20fc42c835b0766 0x6a40d583070526 0xbc43ae80670ea6 0x18343aa876102d2))) (q (q (w 0x1da42de891a907f 0x22c427b853d0bf6 0xaf442c866d06b6 0x6bc0d481ad0356) (w 0x1d4c2d282f10eba 0x152c48d485f80ce 0x22c42fd84f69277 0x4d40248a4d0ca2)) (q (w 0x6ac1b6873d031e 0x16f449d473d835e 0x1d741ad873d0ed2 0x1cf642f80b705e2) (w 0x14f444d820d0ad5 0x288c27b875f04e2 0x1adc32b86c50a1e 0x23c433d867d113a)))) (q (q (q (w 0x1d8c41f87510e7a 0x6ac30687550bee 0x19c3a985a5035e 0x1d7a2fbc76102d2) (w 0x19ec44e850f0c3e 0x19c3a981ab11e2 0x17fc45880e08c1b 0x26b4253866d07b2)) (q (w 0x1da43af85d10a1e 0x1d542e28613110a 0x1d740d781ab0c1a 0x1d5c3b0816905e2) (w 0xb9c3af40e18bee 0x1d74309861f0ed2 0x1d5c070835b05e2 0x291449d40e18bee))) (q (q (w 0x18443ab87690b7a 0x143e178875d0c3e 0x174c3938ac501b9 0x22cc3ad8667018a) (w 0x2dc192850f0ebe 0x19ec44e82bd0572 0x1d84070810505ee 0x1d740d481ad02d2)) (q (w 0x19c3a985a505e2 0x74c14186ac81bb 0xcf427684eb0052 0x2e54160858f069e) (w 0x3862d780670a5e 0xc943ad85b1109d 0x6a40d682b9121e 0x5a603387530b4a))))) (q (q (q (q (w 0x121424083bd0ebd 0xd3e06e870705ef 0x12542ed80e10419 0x184c3b2875f0eae) (w 0x1da4070c60f0c22 0x19c3a985a5069e 0x1d4c2d280e0841b 0x214c0b440e180ce)) (q (w 0x3843b485d1063e 0xbc43ae820d0eaa 0x248a070c0dd0e0e 0x2dc3ad857f0b22) (w 0x18dc15e890f02d2 0x6a40d680e10d7a 0x1d4c06e87070b4a 0x153c11840e180ce))) (q (q (w 0x10ac2b985710a66 0x184c3b2875714e6 0x17a20b4c5d30c1e 0x12442288b0d09be) (w 0x1d6c3ac84430b62 0x1d740d78481090e 0xaf433986b905e2 0x5a40d481ad0b4a)) (q (w 0x1c9c05d86110ebe 0x1c1c033875301c2 0xbdc3aa416981ba 0x129c50d835b10b2) (w 0x38439380bb0356 0x19c3a980dd0e0e 0xbc43ae85bd0352 0x1c1c05581690ed2)))) (q (q (q (w 0x8408640ab81ba 0x110c2d8849108a2 0x121c3af875b0eb2 0x19cc35c84850902) (w 0x6bc0d481ad057a 0x1d4c2d282f10eba 0x3a438340dd80ce 0x110c44b40dd81ba)) (q (w 0x1c9c3ad849701c3 0x1d8438380bb0182 0xbc43ae80dd016e 0x3763b280670ea6) (w 0x16c454583470a1d 0x11f4308875b0ed2 0x16f410740e981ba 0x1d7430f875701d2))) (q (q (w 0x19ba074c75f05e2 0x1c9c379832b04f2 0x67c0cb819d0eae 0x6b428e8b1b0ea2) (w 0x19c3a985a50352 0x2ae07480dd0156 0x4360ce84370991 0x1d74074896f01b9)) (q (w 0x11fc3ad416985e2 0x184c3aa876911ee 0x1d74336881f063a 0x1d5c055875905e2) (w 0xae40748169033e 0x65c3ab87270656 0x6b40748169033e 0x19c3a985a50352))))))) (q (q (q (q (q (w 0x3742488a048157 0x12143af84810eb6 0x246a055c0ab0e0e 0xd1c4f283730a9a) (w 0x1d742de80dd01d3 0x11f43ad416985e2 0x1d5c0b4850f0b62 0x374308861f0ed2)) (q (w 0x12943af40dd8ece 0x1d743b380ab01ba 0x37630c80ab85e2 0x25ba0b4c60b0155) (w 0x2ac30b875f033e 0xbc43ae80dd0eae 0xbc44b7875c841b 0x239a107c0ab11ce))) (q (q (w 0x216405d87270332 0x6ac1ad83790eaa 0xbde03387530352 0xae433688b109ed) (w 0x14f42a283330ec6 0x129c0cc86050e4e 0x6bc0d481ad0356 0x1d4c178875d0b4a)) (q (w 0x1c1c10782f700ce 0x5a43b480ab041a 0x2ac47380dd0eae 0x1c42033c0ab14ca) (w 0x16d458640ab8f26 0x5a62d786d881bb 0x2b9a0d4c5c510f9 0x16ac27041ab860a)))) (q (q (q (w 0x6be0c186d4835b 0x2a4a106c5d1127d 0xbd4421420f8b72 0xbde2be8a1885e3) (w 0x56218ec5b31439 0x16ac35841598502 0xd3e2d98a96863f 0x39e073800501d5)) (q (w 0x3ae28285890a11 0x83a0d5c2af0355 0x9c554420f888a 0x29c4a543bd880e) (w 0x137e0e08a52886f 0x133c0dc85ab09b9 0x37c22d889089c3 0x17fa22dc5b1092e))) (q (q (w 0xcc33b44ed8956 0xae412b8311014a 0x23c416c8203057a 0xa84340865b0c6e) (w 0xae212bc06703ca 0x18dc12b8203046e 0x8de0f282a10cb6 0x96412e862b0405)) (q (w 0x18b212bca2103ca 0xb640098033014a 0x1adc40f82bd09ba 0x16ac3298651113a) (w 0x133c169802b0542 0xce03381e50372 0x18dc11b800d0579 0x296169802b0542))))) (q (q (q (q (w 0xf1c2e5843d0cd1 0x103c2ad852d0c5a 0x13644fa800f07ea 0xbc05286bd09ba) (w 0x1b2401982050406 0x16ac33186270d22 0x79427c82d30056 0x6e41508257099e)) (q (w 0xce0338a210a4e 0x8de2e7843f0cd1 0x17341e388e50cd1 0x103c34e865f0d1a) (w 0x10ec347425780ce 0x173c11b86690c46 0x156c11c803304ae 0x137426c83f5081e))) (q (q (w 0xac2d580a50d7a 0x80c510852705a6 0x79427c8205005e 0xaf2017c067099e) (w 0x2c426e4237837e 0xb52058c5ab057a 0xf5212bc3110626 0x9664d0802909ce)) (q (w 0x205212ec05f0011 0xc464da88130c16 0x17ba189ca670ff1 0x205a1a5c5330696) (w 0x186c40a43c78c2e 0x3d415482d887eb 0x19606b806481eb 0xaa608080c9026d)))) (q (q (q (w 0x36c2dc8af70f8d 0x10f60cf813c8877 0xd041a185b91501 0x166406d81c7058e) (w 0xc4221fc3030a7e 0x127422c44e78526 0x185c30d88128a0b 0x143e30888168a13)) (q (w 0x185c287452789fa 0x14161ea85048a1f 0x1644296c5550c01 0xd041a185b90a0a) (w 0x182c40145059252 0x240d5820e8a7f 0x6ae06d8af5124e 0x2a022adc6150ffd))) (q (q (w 0xabc22282cb0686 0x6ac0ca80db0b72 0x156a2e5c303087e 0x200413785cd8a9a) (w 0xd0c494839d074e 0x704437888c8b9f 0x173c16582c7055a 0x10401f81ab0b72)) (q (w 0xc0c06d805f0272 0x173e21f85cb0012 0x234c2edc60f0ffd 0xb1c2cc86a104b2) (w 0x42402085b90596 0x6ac0c785cf1006 0xc0c06d805f0272 0x6ae21f85cb0012)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019703812),(8,10920657160112907026437),(11,6789194545579405975685),(16,1031445275377049801),(21,1491011),(23,59488956659663841706005026728650768388),(25,886396201694690895436865437737),(26,9408924972660920287408),(39,10920927381589449711621),(50,6789217058628868120709),(51,35),(55,64986552030352146263359623),(74,1139548160853319868),(79,7121298999746523029657),(82,589428544812898782149255199876197487247369),(84,1607811458002108452),(85,548888),(88,30528992813381748808515604),(89,1108008118309765270),(94,810733700538114069),(105,9002961468658854166676),(110,1031445275242807497),(112,1139531666433941652),(115,954862087519273109),(116,9408979023553701093565),(117,1071984270166769830),(122,1396163716931960851),(134,1085491220153835665),(137,1031442526463664276),(143,1013431975909269657),(144,8301904129064263057567),(162,122060220342407),(165,549703109554269702298086293646),(172,70124818809619494066225312),(174,8560316187478465257670),(178,66496823748563254385983628),(179,1148557007496159389),(180,1139543212245352635),(188,9335065929424987136153),(197,1148557008569901229),(212,7932928714643804070023),(213,554661520021034830857338298464),(214,13134568224770857803817),(215,26296534901074886576562205),(219,3434472669205577010996348624683282611283591174),(240,17614360195764927671581866039235985412),(244,10847144907794660253702),(247,77077913371533558647488681),(249,8892344070555641061533),(262,77078282130749907755303060),(263,1026937826452086931),(265,9408979020801029562540),(266,73751411787513494880026761),(276,14499618255385133416482),(283,93091568209844249846513669),(287,130870204740245898366582796),(292,125355601207437),(295,1040449724912705683),(299,1396149423549374502),(300,70427788251393434754261145),(302,761192459464155268),(317,76473782561672415852069036),(319,2271892338242268744948661323317264),(327,9335065917328413089937),(340,7932928713543084351635),(347,1387141674136010772),(352,1139543212245614780),(354,529893651406141811864989008023),(355,846777897163456660),(360,9334921797192333394068),(371,1148557008301646014),(372,855785096552431766),(376,1085473625350774944),(379,76473671809121789301661864),(392,17047716080),(393,139653279383652),(394,124826092160020613624643610),(398,76472970796818191319736488),(399,107605761626495690282967060),(400,135254360342678),(411,106115557081245),(414,139100905914525),(421,1139543211641315501),(423,9335178533707510620334),(425,1135012671898681500),(427,1135011022027219100),(428,287228385649131817761157406740),(432,1144014365272825887),(440,106115691282591),(441,140200686117036),(445,1612349146651205702),(448,5152341179578412069757485218709652),(449,1148557009375518910),(452,118207768879236),(455,1044953324540428424),(461,9408978994412817670304),(469,42206903836746260348224330628091609246),(475,1148550411701526704),(476,117108257235078),(477,9335151509363249291460),(478,70126110207819738898407560),(483,139654889193569),(494,1468220762355195910),(500,8892371098750474723463),(506,139654083887201),(518,1769972933713297474),(537,1337599329254555670),(539,1108003719121903763),(541,564565040003244952883033219204),(542,8301904129062719357064),(543,67707705080688879280005253),(544,15052948535398095282194),(553,120960574849172),(557,139102516584605),(561,17114472638),(565,122060220711062),(568,123709488177302),(602,557137400394776016234699104409),(605,7859218300092588294291),(609,8892362091551219982469),(621,1031430430090764457),(623,9334921796642577686697),(624,13134545706772720951337),(627,1144052856770666665),(628,60755311652693744897130642),(630,1148555360443678945),(632,8560226109437932544153),(634,1148557009576755388),(638,9408924951217289207968),(639,9408924968810615922841),(642,2843679888549246321038082540161573217056751748),(644,16913399905),(647,17047715937),(659,623994624701735414256798498913),(662,1148555360443285679),(668,1031441426146336915),(671,139653010137184),(673,1648386740367253550),(685,131956428742752),(698,1148550411231764640),(699,2576138397605860767789380566040598),(701,9076798001593969688708),(715,1022418282630906004),(740,999917328065290393),(742,9408915961059860258912),(743,631417127740624629077833359456),(749,131956428759136),(759,139104060407996),(761,9002880402216092672153),(770,140203706269886),(771,7896021713497137275014),(785,14351864145614343290884),(786,11437553313091718209561),(788,14647012050793696116740),(790,14942159955973048942596),(791,15089733908562725355524),(792,7748447747163028619411),(793,1391646373409366038),(794,3514653),(795,3547445),(796,139102985756733),(800,3514649),(801,3547417),(802,139104663273524),(803,3547421),(805,3514655),(806,3547423),(807,3252519),(810,3449129),(811,3481897),(813,3547433),(814,126034501461787381667758092),(816,14610298719827390726178),(817,14905446625006743552034),(818,15089914065743839068194),(821,1040453574143418569),(824,160950945671151468505186172948),(828,2924855),(832,3547447),(833,3187015),(837,3547457),(841,1139511872942645421),(842,8523251547150365327510),(844,569517405582540486678446145689),(845,62870636648579570393481351),(847,262470491963644316103228096546),(850,1085493418573504710),(852,8449622212786611355783),(853,1085493418707820745),(854,1085497268139065519),(857,9408979020803848446100),(859,3416421),(860,3481957),(861,2924825),(863,2941225),(865,3449191),(866,3481959),(871,828750302635278469),(872,15237560107816880586802),(873,11474167581912007573536),(875,15385039458423552778281),(877,1139534415078588564),(878,9335065928324669931654),(879,1134992872366907445),(880,8892362091552025682056),(881,1049465172316979241),(918,7933005284085014405255),(929,9408924975959790567600),(950,140202162692297),(959,120960573808661),(964,15302295669),(978,1148557009039925461),(989,9003074085041039106244),(993,9408979012007084171447),(994,70126147096801536703266948),(995,7859141737249454194841),(1036,123159530102868),(1037,15034138836),(1038,140202162667718),(1039,3383607),(1040,609138438975003851867372839078),(1041,11437373174605322534943),(1042,140203706269907),(1043,1139540462862508180),(1044,1396149973036736534),(1045,11437373172956055117855),(1046,8892375602350102446216),(1047,1148557009039884501),(1048,1148539965200285846),(1049,1148536116774953113),(1050,9002970490153102114949),(1051,959382182841196677),(1052,9408852905718818726041),(1053,8744711522236567945300),(1054,9297884160865784561694),(1056,833265441161150488),(1058,11400380605617169367072),(1059,869283249036984350),(1060,455608181404255965171851526174),(1061,1085491220154384585),(1062,1148557007965921461),(1064,64987179143083960426365063),(1065,2548021),(1066,76473561187228334476247236),(1067,869298094524981415),(1068,2287643992259098345492),(1069,837769048171552933),(1070,1040449725517078678),(1072,1148557009576886460),(1073,990909030104211609),(1074,999917328266420359),(1075,9408852905719019782279),(1076,1148557008569901247),(1077,9335178535360200933549),(1078,9113790554088039424148),(1079,106115355779241),(1080,7822288786995836600404),(1081,8892199941622327484576),(1082,1085491220020011168),(1083,1387138925356941332),(1084,9371635122109512581172),(1085,8855126288044705611828),(1087,9002970478057333629075),(1088,8892199942722308997289),(1089,968384434159108228),(1091,1139548159443738805),(1092,1098999269787607188),(1093,9408668240540568223894),(1095,9335178535360402325724),(1097,9335151500565008490670),(1098,7896039713597162946600),(1100,1139527817807241364),(1102,3416373),(1103,9076766473647195152519),(1104,7010591510958125162646),(1105,140200551833772),(1106,6641553030194527731764),(1107,7895931627206777421888),(1108,72846340790327503502999688),(1109,725165861937872960),(1110,74055192922045030581207193),(1111,123709823656089),(1112,3383655),(1114,9335137999664684245200),(1115,950360688727212182),(1116,1607841698397339686),(1117,9076626847212990808115),(1118,1148557008301629628),(1119,1148541613997547673),(1120,1139548159779184797),(1121,123709018398880),(1122,1139548160517701811),(1123,131951596412952),(1124,1139534415078629529),(1125,2287643992258964013076),(1126,869294244422164616),(1127,824242854582861956),(1128,100615582834820),(1129,72845197092194933510815880),(1130,9371635123209427206198),(1131,9334921797191997825177),(1132,7416311777694326096017),(1133,1148557009710669996),(1134,10957658747848140128288),(1135,8560320698775009566884),(1136,1333156202632519718),(1137,1148557009711120606),(1140,139100905971886),(1141,75867068878839691840135316),(1142,7121298997548305088657),(1143,11363716799950899028004),(1144,1396149973036736550),(1145,10920927384338698674214),(1146,100617327853740),(1148,8892199939423438373021),(1149,1085498367650955437),(1150,9298244511517265133776),(1151,140204578291884),(1152,869298093920936096),(1153,76171219038349435975631020),(1154,11437553330685045284895),(1155,1139540463198052540),(1156,1098995421160185877),(1157,7121271975400382447766),(1158,9002839869819446468756),(1160,9335097462319832473764),(1161,11437260579115939127321),(1162,1148552611127369911),(1163,9224227824150620070042),(1164,11437373174605322436639),(1165,1148557009711120574),(1166,8560320698775009263749),(1167,9408708773487305867414),(1168,2548009),(1170,1108007568553975958),(1171,7416419872882147139732),(1172,106115557138606),(1173,132506990739632),(1174,5111771392894879038909064716451988),(1175,7121204408760111628421),(1176,881479806750249132256828104802),(1177,8449545644995674964101),(1178,8301904129062719373460),(1179,1098996520874180756),(1180,11474397290784522780740),(1182,9408708775686396182673),(1184,2150123604822021765013433347186715),(1185,596759340850327303037004316812),(1186,963857191877664901),(1187,1148549312122667180),(1188,1108009217821393094),(1190,118210789040275),(1191,77076142303933757819977876),(1192,9408965501208202059959),(1193,1139534415078768788),(1194,73752887558569537844977832),(1195,9076694401758298259591),(1196,8892199939423304261792),(1197,8449437547607555735699),(1198,6789154008234084974727),(1199,73751264213560904599675013),(1201,7121271975400449507485),(1202,1139548161053663293),(1203,8892199941622528737439),(1204,132506252460192),(1205,1013428127618302111),(1206,887310291930628229),(1207,132506252402848),(1208,26125523834744210752942738446213621525698821931025),(1209,3189150858733221330172583010611119795462086660),(1210,7121298997547902492832),(1211,9335137974922451017888),(1212,8523251547150365376687),(1213,139648178298904),(1214,138548666687512),(1215,5132068673496292185481955922559108),(1217,9408708773487305965734),(1218,7121303500596230201368),(1220,131951596920856),(1221,846777897163235461),(1222,131951596904472),(1223,139654889406488),(1224,819750800968704151),(1225,105014636109975),(1226,7416419867933875028103),(1227,138552693219412),(1228,138551887913032),(1229,138553766961252),(1230,139650191564854),(1231,58337718299421011604709536),(1232,959382182505652377),(1233,7416419880578728534151),(1234,968391031027835033),(1235,9408965512751396298927),(1236,3166850113202586542089211301113629525183463441),(1237,72846488431839036399018144),(1238,1148541614467629206),(1239,1085473625753428145),(1240,74356059178275094828277920),(1241,139652204830804),(1242,17047715953),(1243,1148524020133961878),(1244,5172633491795609871536364742574214),(1245,9298023808193663434908),(1246,8449437547608159715461),(1247,1148555360443285615),(1251,138551351042112),(1252,1612349146651205670),(1253,131954281275456),(1254,1148541614467727510),(1255,963870386419851397),(1256,1098995421160833093),(1257,1612345298226036774),(1260,1148550411634352305),(1261,7859218307238809895077),(1263,8855391997672062066729),(1264,74355727132375417971966087),(1265,139654084329524),(1266,139101174472878),(1267,138550545735732),(1268,8892344063958369771656),(1269,9002970490149545255045),(1270,9408947495606255337644),(1271,17047617601),(1272,16913399873),(1273,14228717655),(1275,9408924974859943280809),(1276,631425893670432554441829171358),(1279,139654889177153),(1280,17047715905),(1281,16913301621),(1282,132506252460252),(1283,140203907621084),(1284,117112149426308),(1285,1148557009375502556),(1286,11400610314489684574244),(1287,7121271975400449630368),(1288,9003002017000365129797),(1289,9002857885867424759941),(1290,76472970675218802156044448),(1291,131957302001829),(1295,1130538760830238870),(1296,13208364209366676987945),(1298,1148557008100319422),(1300,1139544860908814523),(1301,13208332681418425950249),(1302,117110136283270),(1303,936859236566106247),(1304,1139527817807437981),(1305,140202162667721),(1306,11437229051169969717255),(1307,11437260579116945760281),(1309,11437260579116744433689),(1310,1098999269653364757),(1311,118210788843670),(1312,10330793692020162609172),(1313,9408979022454189424813),(1314,77078356151944720103760060),(1315,1139516820879220884),(1316,9408924967160811806901),(1317,118209782145156),(1319,7121271974300803694740),(1320,13134604257418516668484),(1321,1139516820879220900),(1322,13134604257418382180403),(1323,1148550411634589886),(1324,134702322122836),(1326,8781695141208057897161),(1327,9408924972110828986569),(1328,13135104161375536848932),(1329,108312969494662),(1332,1040449725718405270),(1333,139650862424128),(1335,139651399295048),(1336,139652204601428),(1337,132504104681649),(1338,16913006689),(1339,11437229051169768464409),(1340,1148557009711145185),(1341,1148557009375109293),(1343,74357830281905344559374511),(1344,76171329655753036881166484),(1345,7121289989799294664863),(1346,139652338819158),(1347,968389382095954055),(1348,1333157301674344456),(1349,9408947495606255362220),(1350,287233222680611878381157646344),(1351,1148557009710989511),(1352,73752887671172173986431108),(1354,1139534415078768836),(1356,2941239),(1357,1616826354777866278),(1358,15827450544176243048456),(1359,11474018942780788867080),(1360,9408979020801700782261),(1361,9261364504478491115668),(1363,968391031363379333),(1364,70126110207819738898301060),(1365,1044949476249747589),(1366,140203236450514),(1367,9002970490152766840979),(1368,1148557009375469781),(1369,999917328266616967),(1370,1040453574142902404),(1371,9408974517204690960592),(1372,869295894964731967),(1373,9002961470857877422228),(1374,1112523263144796308),(1376,74355948497810652570968233),(1379,62870636648581770155008142),(1380,123709957939360),(1381,123708548317343),(1383,7416419879479216906373),(1384,1148557009173799084),(1385,76473782561664169179316385),(1386,1139534415078654100),(1387,999917329071923350),(1388,2364151247513677956551495202796186372716757124),(1389,7932928714642595979412),(1390,138549740429352),(1391,138549740183592),(1392,9335011874132817518745),(1393,9076798001593969991833),(1394,631425893670531660572136030392),(1396,7416419872882147139734),(1397,905307647540011140),(1398,1108003719927619734),(1399,828749752879423623),(1400,9408708775686396280992),(1402,828750302635262087),(1404,604183654732200676539210301572),(1405,7859159753297432559764),(1406,1108003720128938134),(1408,140204713099454),(1409,140204712665271),(1410,77078356160951919358443701),(1411,1035923583082487959),(1412,1148557009710727279),(1413,138549740314664),(1415,1035925232349929606),(1416,569509848836932696514374058118),(1417,8892393620598513279152),(1418,13134604257418516668452),(1419,123709958095049),(1420,123709823836361),(1421,1085491220154228896),(1423,1098999269653364869),(1424,73751743860435318383739014),(1425,11437553313092724842521),(1426,1148550411030347951),(1427,9408974517204690960609),(1429,1139543209829441713),(1430,968373436022988947),(1431,1108007568553951367),(1432,122060220317831),(1433,122060220391559),(1436,8523251547150365376678),(1437,9076870068535266394313),(1438,1148545463832297673),(1439,1148555360108077278),(1440,1076487868250661060),(1441,1013428127148531847),(1442,125359158239381),(1443,9408911461862038323398),(1444,232751467765222564116929134614),(1445,11363716799950899027988),(1446,990910129817165977),(1447,140203706294462),(1448,140203907621054),(1449,7416419872881677353108),(1450,123709957603473),(1451,9408924972660920205478),(1452,123709488177312),(1454,9335178535359059845294),(1456,99516071190662),(1457,93091568137790504300855325),(1458,1040449725517054102),(1460,604179121407964586716624486534),(1461,7121271962204766388372),(1462,1031441426750709908),(1463,869283249171669138),(1464,74356059178275094828277929),(1467,9335178535359059861661),(1468,9076766473646993891463),(1470,8560329699926145007752),(1471,140203907334303),(1472,70124818773587398310961287),(1474,1139527817807241369),(1475,1139528917520195737),(1478,1085495067035598984),(1482,1139548160853319900),(1483,15101296800),(1485,138003609215111)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1970206,get4 s1970206 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1970206 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd0c2e5c60b1001 0x6ae2e788030356 0x173e21f8b810011 0x17de1d382110279) (w 0x8942e78073041d 0x36c18185f70392 0xd042cc8a808b9f 0x16e416382cd0686)) (q (w 0x2a022fbc30301b6 0x16e41a18009088a 0x4e402088cd087e 0xc0c06d85f70416) (w 0x2c844d286068c1b 0x63c020860d0596 0x16e4105813d0272 0x82e2fb830301b6))) (q (q (w 0x2457a81951501 0xc0c16582af0b32 0x17ac2dc80db087e 0xf5402f88d30a6e) (w 0x166415784570012 0x36c2dc82cb0b26 0x7040e4843f0606 0x205a306c20b0bee)) (q (w 0x162c30886170a0a 0x10fc28488d304b2 0xe740e483430356 0x18342e78217027a) (w 0xc0c06d85f70416 0x16ec4a3850a8357 0x11dc24187ce8417 0x96635b831e842f)))) (q (q (q (w 0x83e067895b041d 0x10fe020804508d5 0x141601c803d08d5 0x173e1b680f905b5) (w 0x25022fbc06712e5 0x19c4d4460d80ce 0x6de03381b68c4f 0x188a0f0c06703c1)) (q (w 0x19c000462380ce 0x18ae033862e8003 0x18b2314c0670c51 0x19c331462d80ce) (w 0x197e03389708c5f 0x1982331c0670cc9 0x19c114466180ce 0x1996033869e8453))) (q (q (w 0x101a033c06704fd 0x6e43b9427f8796 0x9042b646678fda 0x188c31d46698496) (w 0x16f425888e28c47 0x1714088846c8c77 0x14bc2b9466f888e 0x1a3624d85ee8cef)) (q (w 0x87a347c1b90579 0x2312348c2250036 0x2ec398469d8b26 0x141442840c18182) (w 0xbb221fc109087e 0x16642c5810b05fa 0x1a860858ad68d3f 0xd42358c303159d))))) (q (q (q (q (w 0x23d2364c22b045e 0x1b56174888b03d6 0x1b6606b82f91379 0x1bce2d6832b16c5) (w 0x1c1e30e86150f6d 0x27cc3e7847f0fb5 0xf2c06c84528e23 0x114c00c84028e4f)) (q (w 0x1434281473d8796 0x36c57a8b688ea3 0x248410347538b72 0x794478475591e2) (w 0x1d660f289128eaf 0x2882103c1e5040d 0x207c45887570bf6 0x6e4101875b8ca2))) (q (q (w 0x8f4019475d83ca 0xa843ab82b906ca 0x1944458881f113a 0x6e432986b709b2) (w 0x2c1c1764033899e 0x2a426c423d85d6 0x1d7e41b843a8153 0x257225ac4b50355)) (q (w 0xbf456d47618082 0x40406581388ec7 0xaac17c843a8ecb 0x1d9e2218a948877) (w 0x12442d88443163d 0x1e4e45b846c8ed3 0x20fe03481c70445 0x782421c58505d5)))) (q (q (q (w 0x162427c2a3054a 0x12445ca40598c46 0x15f42c682c88c47 0x217e0228b7890a3) (w 0x198e2a186630d99 0x1b3647986bf1391 0xae243ec0d5026d 0x16ac15c488590a6)) (q (w 0x16ac442488d8372 0xa8c15c48858372 0x6ec1e284dc9123 0x79c1ed89d2912f) (w 0xddc17d83b283cf 0xf6e06c813886ef 0x18ba43ec19510f9 0x9407241b5836a))) (q (q (w 0x822072ca4714a6 0xd0c18e489b80a2 0x19de28b86769167 0x1df23cfc60f0f3d) (w 0xbf448f48b78c26 0x23961a183b4918b 0x239e17e837905d9 0x23d61b783750461)) (q (w 0x18443c748f785da 0x460068010921f 0x244e39182f90f41 0x271a48fc51116ad) (w 0x9cc33049218c26 0xc0c0cf88e484e7 0x24ee305880e9247 0x21d2473c5bf11cd)))))) (q (q (q (q (q (w 0xbf409b493f832e 0x200c3d1819f1283 0x9ca4a3c7250f72 0x164102427384ee) (w 0x18a4330827304aa 0xca444840598156 0x78402c820284ab 0xc0c16340598156)) (q (w 0xca61818a4e83c3 0xada448c495127d 0x1d420d9c1b30662 0x1d462dd84d10a8a) (w 0x260a27dc1e509f5 0x41c004493f85fa 0x256e0c88b1a9297 0x544aec00f0409))) (q (q (w 0xeba00ac0f50c56 0x2586181819f129e 0x25c62dd855111c5 0x25ce17a83030e19) (w 0x1c1207ec0fd0011 0x260642387190326 0x16fc1bc89b10479 0x67c39a49878556)) (q (w 0x18b40da49a9832a 0x1f644ad8814836b 0x1854400495b8e9e 0xcde14083369363) (w 0xed44e0c33f06e5 0x24a457849c38766 0x270e4e182810516 0x2716039851d1059)))) (q (q (q (w 0x10c44168b450981 0x14c41b9482d8a3a 0xed41458372938f 0x3144d449d5875e) (w 0x277630a878c93af 0x228e2df88a313d9 0xeca4f6c33910dd 0xce41b989f590de)) (q (w 0x67c4eac9d5068e 0x27f624a84f493f7 0x21bc26d85d304f5 0xd0c47288730d26) (w 0xdbc43744db8b66 0x283a439c3b5075e 0x21cc19c89e510de 0x283e1c58b2491cb))) (q (q (w 0x27e62c682ad13f1 0x40c048814b02f5 0x52e2be886c8123 0xc8c17581730589) (w 0x16fc36a82310562 0xe2c1c2823082f7 0xe2e03989e8858b 0x1c2a36ac4cf09b9)) (q (w 0x2f605e8703018a 0x2c4a436c61d0eed 0x18643d64a198a3a 0x31c06880089437) (w 0xa0c1468230943b 0x88628e8221051b 0x2752511cb3f0ff5 0x65c3954a27860e))))) (q (q (q (q (w 0xd244394a39833e 0xdda526c2fb0332 0xa2c0bd437793da 0x5ee1bc83ad0502) (w 0x105c4f6c4190bfd 0x16ec2a9891a949f 0x296e4df89c88aa7 0x2996218851d0ae1)) (q (w 0xeda4a5c94b0f41 0x29b63e88a678a3a 0x13624dfc8ff137d 0x2d045324a7d8a52) (w 0x21ca549c2930a3a 0xdc21bbc19306ee 0x27e04f83b50516 0x2a5e0f6805f0439))) (q (q (w 0x874112851903b5 0x1c8c1bb870e954b 0x2b0e308879a957f 0x29363918a4d0e05) (w 0x87e34881db043d 0xec2562c6110e31 0xcdc4b14acd94e6 0x23dc1c0433790e6)) (q (w 0x24a2439c2ab121a 0x24424b1c2ab16e2 0x153c2b74911838a 0x2b6e29a823095af) (w 0x972573c3d71389 0x295416b4af180d2 0xb1c156885a94ab 0x66419b485b8596)))) (q (q (q (w 0x25b64e7896c866f 0x2142579c3850519 0x40c07e4af78392 0x101c208840a8207) (w 0x15f42c484ee95ff 0x2c364ab8008960f 0x89c111826103fd 0x10c4461838a8447)) (q (w 0xcde17d83369187 0xd1c19c837113e9 0x13d204fc18f013e 0xeb24fac495067a) (w 0xbec149853311ea 0x23942e8817a9627 0x22c4017417b85f6 0x2c433683c5163b))) (q (q (w 0x6e42678033057a 0x224a019c2a10b5a 0x196c58e42bd84c6 0x6e426c86bd0d6a) (w 0xc7a58ec2a1099e 0x1a9c35186370d72 0xbac42b823c8d47 0x18dc0d981b6847b)) (q (w 0x1a9e31b82b6836f 0xc7e15b8639063d 0x21841d7824506e5 0x18e61a4819511ae) (w 0xdca592c54701d5 0x29141c14b298a66 0x2cde2a38570966b 0x15141c18b290ad5))))))) (q (q (q (q (q (q (w 0x7442774b2993b2 0xa041d644ef879a 0x2d6e213857296af 0x2d7e297816914e6) (w 0x195c3628897005d 0x16a433d867d0d6e 0x2d9e15081b9099e 0x16fc11e858515c9)) (q (w 0x1f43134ae586f2 0x174c48b407d82ae 0x189e2888b2882af 0x27941a383730aa5) (w 0x2ca628b8b5e8aa7 0x23d21bbc2fb06ed 0x10c433b4b5f89be 0x2da659487f88cef))) (q (q (w 0x1da5b8c7ff0fa2 0x7ac10f40778072 0x5a4539421f85f6 0x2c961f08b2482d3) (w 0x8c259bc427166d 0x29fc2f78b738a66 0x29fe2f6858f0ba6 0x2dd629982430ad5)) (q (w 0x1d5a59dc5471675 0x283415c4b6796ce 0x1302506c3250a52 0x2b6a5bcc425095a) (w 0xcf42f685ef0ba6 0x2dee18b835095b7 0x2b6a379c2a10de5 0x8c0424adb892a)))) (q (q (q (w 0x1b6615586d8810b 0x12d2592c5111649 0xc1441f44b58606 0x13be2db84ee907f) (w 0x2cea5a5c5a51695 0x16ac11b4b3b8a22 0x1e4e2e28792846f 0x258a2d4c5a9112d)) (q (w 0xc044e148978602 0x136e18084da92c7 0x27a4e1c19911f1 0xbec472409f860e) (w 0x2b6e2d78ada91cb 0x2424fcc2ab13f1 0xbd44c34091800e 0x20b6039882c930f))) (q (q (w 0x197a017c1b9005d 0x166422a41818302 0x37c2d984970596 0xbf41cd465f869a) (w 0x2c762d58b1c8737 0xd361a684950639 0x2dca5c0c1911595 0x2dce2f685ef0ba6)) (q (w 0x2e0e213854f0ae1 0xba5c4c8530ead 0x13ea5c5c8b10cae 0x19ec36082d908c2) (w 0x118427c4b8f83ca 0x2e4633d86c105b6 0xbca369c6d31231 0x18125c9c5870b26))))) (q (q (q (q (w 0x2bce2a583b715e6 0x21525ccc5bf14f1 0x18420448558a2e 0x2e7e54c84f8973b) (w 0x25b6573896d1389 0x2c9459b826103f5 0xbf44bb49c58a22 0xfa61f489c495cf)) (q (w 0x25525d0c4ab1591 0x1d425d1c5b30676 0x1e021c1c38304d2 0xe32397c72f018a) (w 0x1d463648b01062e 0x2e960cf83031429 0xf4a5d3c8e910b5 0x64446143d387ee))) (q (q (w 0x2ea6309878e87ef 0x8c25d3c5b3174d 0x28a62d988e91452 0xfde18283f712d9) (w 0x25b62c785810bd9 0x2eae30e861f0ffd 0x6e444e86b7063d 0x96644e8258863f)) (q (w 0x2eb606684451131 0x114a5d7c5490ae1 0xf3c48e8bb1804a 0x27941d38bae923b) (w 0x10c443a851114fe 0x29fa5d7c4910b86 0x20ba53fc5c30a22 0x21ae2d885d110d6)))) (q (q (q (w 0xed2544ca891725 0x8c215ec3af057a 0x12543984bb384c6 0xcc43174bb58922) (w 0x2ddc0714327864e 0x3742298591088a 0x1a3a317c3c90922 0x2604565468f8b56)) (q (w 0x2e5a5bbc4b90e0a 0x2ede24884b91302 0xaf25dcc3bf0dad 0x1bd25ddc3490332) (w 0x77c4784bbd830e 0x36400441df86d6 0x3ee07d8a3486d7 0x284251ac491172d))) (q (q (w 0x16c418f86d7016e 0x1fe40dc84d89423 0xada5dfc5290a5e 0x6e43bfc6d70efe) (w 0x1a525e0c7750ff2 0x30c3164bc391ea 0xf5454a462d8172 0xc9e3168326978b)) (q (w 0x1a3a316c2a11119 0x2d2433d8151113a 0x2d2607c82a11056 0x2712442c8851055) (w 0x2e421f0c3e1173a 0x223444e8b8f0bf6 0x2e3e0f282a1099e 0x27942f383a715ad)))))) (q (q (q (q (q (w 0x15cc29988f4978f 0x7f41744bc9875a 0xc8c5b7800701fe 0x29cc1d085d30562) (w 0xc8e17e8ae7050e 0x60620784610301 0xf2428d84630815 0x156427b440f90d2)) (q (w 0x19f435b86c509ae 0x8fa5e5c4cf0cf6 0x2f2c16c407b80f6 0x9bc20181dd077e) (w 0x118c302841f082e 0x27941ce83a70aaa 0x8fe07c82a10b56 0x192c26c81bf0bed))) (q (q (w 0xb7433d867f0d6e 0xeb410e835b03ba 0x14dc11982450496 0x3e411f88610a52) (w 0x103c4ea85b10542 0x28ba0dfc4cf0b56 0xe54479424580c2 0x19cc44e86571722)) (q (w 0x75a16ec4cf03ca 0x16641a788370456 0xb1c1658ba30b26 0x6ac1a183031652) (w 0x16343af43958b62 0x1eec5b6440f8b16 0x16c429783c90a2e 0x20dc0eb82ce8ebf)))) (q (q (q (w 0x2a23ddc58b0b1a 0x6e42d586cd0ab2 0x18441fa4559899e 0x1a3c061802e87eb) (w 0x19f444e86570d8a 0x52366c2a10cf6 0x8dc05886730cae 0x3ec07a80010186)) (q (w 0xa840dc84cf0d9a 0x154c59a401583ca 0x154e209856e846f 0xeb23a1c5e70e85) (w 0x9ba59ac293060e 0x7745924ba385c6 0x2dc18f48f391e6 0xb042c8831308aa))) (q (q (w 0x29aa5e5c5b10bda 0xc041d64a6b8c3e 0x7041644bcd8526 0xe145bf4bcf8602) (w 0x8ac1168390870b 0x14cc121856e97a3 0x1c125eac41317a7 0xe32078c0f901e2)) (q (w 0x1a3a5ebc22b045a 0x1af432d86370022 0x16ac0dc8b1d162a 0x18a258ec1e50542) (w 0xd943308067009a 0x3d407d81df0472 0x1b3458e88f1040a 0xa840f2875b0eba))))) (q (q (q (q (w 0xae0dc82d30056 0xa8458e89651119 0x1a7450685ec81eb 0x16ac1798b93053e) (w 0x2c742ae855881f7 0x16fc3cd42f383ca 0x1fe43fd80e9163a 0xe9451a87870eea)) (q (w 0x16c441784f50a52 0x54581879a86cb 0x1dd43fc87fb0e6a 0xd9424887870f82) (w 0x1bb42d8823702ce 0x11ec39243658dde 0x200c51a819f0ab3 0x2b921b2c3650abb))) (q (q (w 0x543cd85bf01d2 0x1dd43fc87fb0e6a 0x1bbc37687870f82 0x16c411b81671562) (w 0x1d0a1b2c3650aba 0x21841cc83a30a96 0xe6629785b11416 0x241c3a1c3a51469)) (q (w 0xe6629783991006 0x21a42318bc71355 0x282c43083390462 0x157429785b10316) (w 0x175c31083650732 0x62e1c9855708ee 0x14a422c83bf0359 0x14445c143658b22)))) (q (q (q (w 0xe8c4f28b8f0ff6 0x1fea1ccc477064a 0x161c2948b1d1676 0xe642f6896d0bde) (w 0x1c643e882fd0f36 0x11dc2d8847b08f2 0xe8e23c87d08733 0x153c2b78459884e)) (q (w 0x109c28883e08abb 0xac3fd84790fa2 0xe4c2ab82fd0f36 0x1c621f0c7750ffa) (w 0x1cd41f0896588f6 0x1dd43fc8399092e 0xe660c584770f0e 0xf86464847b0e11))) (q (q (w 0x16442bc8a7d0bd1 0x12442d88a11111a 0x17b24d5c1b90d6e 0x26ac192890706ca) (w 0x12442d8831f016e 0x13410243658d6e 0xa8c19881e700b2 0x1c7c38186f10e3a)) (q (w 0x18dc23d82b70d1e 0x6b432986c10d7a 0x1c6a026c1b9063e 0x774026833188f6) (w 0x38c05180a71726 0x7cc53f81a1073e 0xefc1ea83f110ea 0x254c54a8b1f016e)))))))) (q (q (q (q (q (q (q (w 0x241c2f685290b22 0x12442d883e10e86 0x1361cc88c90612 0x134051c47b0e15) (w 0x2412026c3991192 0x1d241ccc2b910a6 0xecc3cd83710542 0x29cc1a3832512ee)) (q (w 0xa841cc49ab8672 0x14a4139807a8733 0x79c413862900b2 0x2dc06180b90546) (w 0x2f0415b888d0d82 0x1ff43e0865b0c6e 0x2e63ba87f90372 0xeea139c59108a1))) (q (q (w 0x1af42708bbf077e 0x1dd42d884cf0172 0x144441040b98ff2 0x1fec2e1854903ee) (w 0x1bf41cc879b0172 0x26ac423819b073a 0xc941a489e50e6a 0x1f4423d87190372)) (q (w 0x2e63ba87f908f2 0x1e6c4ab8093008d 0xee4094813110ae 0x211c22a8231120a) (w 0x164c2e9867b0a66 0x17bc15e85870b22 0x1c6405c85ed1796 0x1dd42fa85b108f6)))) (q (q (q (w 0x11645e3409388ee 0x1d2205cc1b91356 0x25dc4b3879b120a 0xeee0a98b48857b) (w 0xe64251889d0d1e 0x1d241ad867b0542 0x259c1d782bd0f36 0xe6215ec1b912ee)) (q (w 0x6e43cd836d1692 0x170c59d44598946 0x2efc58a84cd0ff6 0xc8a314c1b90a52) (w 0xeb432d827111e6 0x14cc31488f50d7a 0x6041bd43238eea 0x1adc3618b1509c2))) (q (q (w 0x1ba437286e70c9a 0x23d429e82330bfa 0x1fec11e856f06b6 0x171c2e98b3b14e6) (w 0x17ac2c3858f0b26 0x11e43e884270646 0x66c25186fd08b2 0x6e43fe87c1108e)) (q (w 0x1fe43c482bd02fa 0x2e44b287870eea 0x1e2404984970e6a 0x16c43c387750ff2) (w 0x24e026818b08ee 0x1b7435e80b70d4d 0x9bc29481f5162a 0x1c742a7841f0ade))))) (q (q (q (q (w 0x212c386839d175e 0x1c4c1cc843110ea 0x6e423d8479176e 0xc9446484910b62) (w 0xcc419c8a7313ca 0x3e446540b99192 0x254c5db870d016e 0xcc446481b908f6)) (q (w 0x29cc1d6835b11ea 0x17b429985910ba6 0x16c43c480b9120e 0x2e61f088c90922) (w 0x24c05c88c90145 0xe8a026c18b009a 0x11e45b840938a2e 0x2794539855c8147))) (q (q (w 0x155c051852f0672 0x10742b740b989aa 0x27945398ad68303 0xaf6215818b8672) (w 0x13429780b9120e 0x16fc46d404d88ee 0xc8e41187488173 0x16fc5688bd511c5)) (q (w 0x12dc51143398a96 0x207c411874905ba 0x1e6c15082b90cda 0x17442d283250672) (w 0x6e43d686131006 0xc8a16ec4770f0e 0x19b459f881f096e 0xa8458e82b90ff6)))) (q (q (q (w 0x2e439a879b0656 0x17b42948533092e 0x1fe40dc82dd10c2 0x1e1c2d287750b62) (w 0x1eb430988030ba2 0x9c40d742b988ee 0x118c5bf856f0e92 0x24c5ba42dd8a96)) (q (w 0xce43cd82dd16f6 0x25424b87350a96 0x174415c852f1416 0x1e1c3d686131006) (w 0x254a049c04d08ee 0x162c1868a350266 0x2a40ee80fb05d2 0x202c3d188d5099e))) (q (q (w 0x15c413c8511035e 0x2dec39d82990e02 0x1074393874f0d92 0x1f640c88197033a) (w 0x11e451a84c10e4a 0x10ac24885b108f6 0x201c3bd81b90f72 0x1e2429485331562)) (q (w 0xd4420e8bd281f7 0x1f640cb84311096 0x11ec23c8a350e4a 0x16c441785e90ba6) (w 0x1ea07dc0fb0922 0xa94061805904ee 0x22c444682b703ce 0x1af435a865b0c6e)))))) (q (q (q (q (q (w 0x14a428887b1162a 0xa64187856f0ae2 0x1bdc20e8bd306a2 0x212c0ce8a390d92) (w 0x1e9c51a84311122 0x6e423d84790e1e 0x184c3b587b30f5e 0x24c248804d01f6)) (q (w 0x1e3a02cc789064a 0x1643be86131562 0xd9202cc093009a 0x6da03dc5ab113a) (w 0x1cec01686bd0656 0xefc5c28009035a 0x2c7c39280b70196 0x94c23d8953152a))) (q (q (w 0x204440387b90462 0x16c43c787cb0ef6 0x1e42061c7890922 0x24482804703ea) (w 0x32c09481310e82 0x1c3c256841f082e 0x13045cb8953163e 0x10ac03d867b08f6)) (q (w 0x1df43b587af0462 0x12442d880c30c26 0x14a429985910ba6 0x16427a89070bda) (w 0x24c248804d0b62 0x1ee23c87d880b3 0x2e542c880dd1416 0x11e43d340c38922)))) (q (q (q (w 0x30c098c61301f7 0x12445ca859101ba 0x136026809300b2 0x2c0417b830312c9) (w 0x259202cc3431542 0x36c498409390c6 0x11ec5c887190d6e 0x82c3fd84cf03ca)) (q (w 0x246c20b835b04d2 0x24c2c58595104a 0xcec2d0882f0a52 0x23a42a68ad10f36) (w 0xd74369409394f6 0x1fec0c4874903ca 0x98c28886fd16fe 0x15bc2b482710512))) (q (q (w 0x179c23c87d1084e 0x1534568879b0126 0x116c39a832511d2 0x2aec4d0409394f6) (w 0x135c26c83bf0362 0x133c0f28b910d6e 0xec20440c381b6 0x1fec48f8511138a)) (q (w 0x238c1ad84170186 0x168406d87bb1236 0x109c2d888610a52 0x2b443cd84790fa2) (w 0x1dd43fc8a7b0a96 0x1643d6809312ca 0xe8a01dc7f90eea 0x1eb44b280db072a))))) (q (q (q (q (w 0x13401d88030c26 0xd0c051403b88ee 0x283a02cc4d50aae 0x10bc37e4093896e) (w 0xe5c13882790ade 0xd7448c881f0d0a 0x79404987490306 0xe0c19c87fb0f36)) (q (w 0x218419288e90a9a 0x1643d686131006 0x1dd439a803b0a5e 0x13422d84770b62) (w 0x16642685588077 0x22cc1c9847b1081 0x7942e78b768127 0x24e2051c71d0a42))) (q (q (w 0x144438e80a3099e 0x11e42288713077e 0x29cc215854f0ae2 0x2e9445989731452) (w 0x14a444385d30b22 0xd0c48380930b42 0x11ec24885b10696 0x12445d280590662)) (q (w 0x1aca02cc03b009a 0x24e3bd870901b6 0x1a1435e881f14a9 0x3e41ae83970d16) (w 0x1c043a785a104f2 0x14a435987b9100e 0x6740c883bf064a 0x2b5436d882702fa)))) (q (q (q (w 0x28e24880db146a 0x24c0518ab10e49 0x135c35b8b908127 0xfa43d884cf03ca) (w 0x1d041b684790f4e 0x209c0c883bf0a52 0x168406d8a3515aa 0x184c3b587af0e1e)) (q (w 0x124402682d30126 0x1f1a049c0590076 0xbe421d80a38052 0x2b542cc86b30f46) (w 0x30e24880db10c6 0x1c9438682131451 0x30e248834b0186 0xbe421d80a315a9))) (q (q (w 0x1c3c3c880db0556 0x13404980c30c26 0x16623d80590076 0x16444318a0b0ab1) (w 0x1c3a049c491172a 0xd0c049861308f6 0x2e542c888630582 0xec248804d00b2)) (q (w 0x13628e8b828077 0x2dca02cc4790fa2 0x109c5e4409393ca 0x15c2051c2930a3a) (w 0x109c20480c38832 0x11e43e8851d00e6 0xdfc5bf41898526 0x11dc0c48964835b))))))) (q (q (q (q (q (q (w 0x6de0d589648313 0x220c4c1890075 0x1b241108bad03da 0x2af20f6c073045e) (w 0xc941ac8b01016e 0x7d62d885d10bda 0x2d740fa8b7f0e91 0x1f4439381db03da)) (q (w 0x1e1c05c879b08f2 0x21ac3d687f90b42 0x7b62d885d10bda 0x7b4514828300b1) (w 0xce4521405990d6 0x102205cc5b10172 0x2bcc3a441ed884e 0x10241388417035e))) (q (q (w 0x14740398427076e 0x2e43cd84790fa2 0x2e640187ad0f0e 0x2e9c141847914d9) (w 0x1cd405c80db060a 0x25944018059092e 0xec0c487ad0c26 0x1ab4118405988ee)) (q (w 0x163c2e98911051a 0x279205cc5190a5e 0x7d614981898d5a 0x15ac23183170519) (w 0x184c401854b0ad2 0x2e404a81f50f5a 0x11dc02c852f0a32 0xdf45a740598076)))) (q (q (q (w 0x7d605d8b4a8173 0x14744a280771549 0x23d410f81eb1142 0xa4c17d8377051e) (w 0x11ec38640778456 0x11ec23c87128417 0x24c2a78a650427 0xec14984910b62)) (q (w 0x1ea110c0591192 0x68a03dc491140e 0xa0c14a8893067a 0x107420b8a650716) (w 0xa0e43a884b16f2 0x1ee24885b100f6 0x12442d88b1f1789 0xa0c098807a8513))) (q (q (w 0xec11084910b62 0xeec446403b80b2 0x3e433d88cb113a 0xdfc25087491056) (w 0x154458088e306b6 0xa8417987fb0b76 0x200c581879b0372 0x36c19440598c1e)) (q (w 0x14dc115824b12ca 0x1643c3834310c2 0x1fe40b387350b62 0x183c4018bab0f5a) (w 0x16623b803b0ffe 0xd6c0ee8b9f1055 0xa2c12583ad043a 0x6fc430845f0a6e))))) (q (q (q (q (w 0x27540cd86fd047e 0x27c18380730e92 0x11ec23c87190fa2 0x1f042d887fb099e) (w 0x1fe40b387350ffa 0x2c0c3cd80590eea 0x183c4018bab0f5a 0x1ee23b803b0ffe)) (q (w 0x11e43e8851509e1 0x104c20b847b0e32 0x1ec2dd855111c6 0xec3ff860f1006) (w 0x1ee23b80590eea 0x1dd403d81b70f0d 0xec5d587ad00b2 0x9141dc405988ee))) (q (q (w 0x1c643e883c916da 0x118c2c5847b08f2 0x1eb440188691602 0xd0c1808af680f7) (w 0x183c03d8058813f 0xec23b87ff1756 0x1ee4c4872480b3 0x272c3dc413188f6)) (q (w 0x155405c416793de 0x13d40dbc9e50173 0x2dea0dfc5b10922 0x1054231882510c6) (w 0x12ac5cb84c1032e 0x22bc0df81308443 0x4c601d80590922 0x11ec0dfc8c70e1d)))) (q (q (q (w 0x21ac2d884f50442 0x124401d813102ce 0x29c071403b80b2 0x2f3c29b890680b3) (w 0x124444785930686 0x164414441318b62 0x12442d887430bda 0x8fe0cf8ae68443)) (q (w 0x2f32122c4ab12e1 0x27ca141c34316be 0xa8444242898076 0xa4c2158572854b) (w 0x27ea15cc52f0a32 0xec40c42dd860e 0x543c142f388ea 0x1c544488ba50e62))) (q (q (w 0x1f7c3b887bd08f6 0x11d414486270fc2 0x188437786ed0076 0x175c2ab83930bea) (w 0x1e5a00ac2f30972 0x11d401d80151606 0xac1f487e0802b 0x11ec38a88910e62)) (q (w 0xe4c17982890fc6 0xb4c00a87e90aae 0xec23a87710fbe 0xae23d8714802b) (w 0xbcc00a8783174a 0xaa00ac03b08ea 0xbcc00a8797047e 0x19da00ac03b08ea)))))) (q (q (q (q (q (w 0x54186cb291656 0x2e8200ac2f30512 0x1fa4015830f833e 0x1f9417982890c1e) (w 0x5601d8475002a 0x1d14195835d0549 0x1dc444888bf0e62 0x1f9421886130fd2)) (q (w 0x11d400a87a90c3a 0xac17982890076 0x1972152c03b08ea 0x6ec19782750a56) (w 0x1034000822900fe 0x50412f85430d96 0x5bc0b88143027e 0x79c51089d308be))) (q (q (w 0x19f433f86c50c96 0x60c0f289190cf6 0xd3a03fc35d01f2 0x1d142578a0f070a) (w 0x1cc412287e100fe 0x174415287831182 0x184c30e87e90fca 0xbcc3b887e30f7a)) (q (w 0xec3ef80150f52 0x2e2407a407f88ea 0x184c5cc87e881eb 0x543d4861d0fca) (w 0xec179807f0f2e 0x152c2b4407f88ea 0x1f9441d84310a2e 0x175c309861d0fd2)))) (q (q (q (w 0x1ea403f818389aa 0xa2401d8475002a 0xa4c1db401585e6 0x6bc3a2407f8a3a) (w 0x79e50382f2835f 0xedc5798271035d 0x14740f38bb50956 0xbcc00a807f0f52)) (q (w 0x1fe01d84750512 0x11d403f8b990f2d 0xaa03fc2f30076 0x1fc3c18b9907ee) (w 0x54179828908ba 0xaa03fc03b08ea 0x18740d7c7a905ba 0x54179807f0fca))) (q (q (w 0x230a03fc03b08ea 0x1f9401581e7833e 0x1fa4309860f0f52 0xa2423a803b00fe) (w 0x1ea2015c01505e6 0x6ba03fc2b90306 0x1f9430787e90306 0x54144802b00fe)) (q (w 0x5623a803b05e6 0x2cda015c4770745 0x23c563403b8a22 0x60e0fc8b3880ff) (w 0x6be2d882730bd9 0x10120fcc3030ea5 0x1c9212fc51b0792 0xe74560427390f2))))) (q (q (q (q (w 0x9d62cc858b13ca 0x4ec12ec0cb04b9 0x9f444d42898d9e 0xae61b78916854b) (w 0xb764058b1d100d 0x11a2179c10b10b9 0x187c3d94323894e 0x2403583da8653)) (q (w 0xca2197c2ed0566 0xca2198c79d05fa 0x2a1c198832f06f2 0x11f43e987e30886) (w 0x121438f810b0906 0x20443ce87f10b8a 0x11fc23887d28653 0x129c08586a10fc6))) (q (q (w 0xf7c191432f8f3a 0x121c3f187d30886 0x1ff4197871f0902 0x1e743f885c50652) (w 0x110c23443299022 0x1ff411f880c865f 0x184c308860f0f66 0x212a198c79d1276)) (q (w 0x1f8c3e98491094a 0x121c40787fd101a 0x182c308860f0902 0x160c23443398e3e) (w 0xca419883388677 0x1140fd43298fe2 0x482022c5030a02 0xcc64ac8967135e)))) (q (q (q (w 0x1c52134c26912e9 0xcf63e68339890e 0xd2e3d5861d0fe5 0x1c5a1a7c60f0fed) (w 0xd6623a83518902 0x11b21b2c4810e15 0x11fc38943838afa 0x543ed43858902)) (q (w 0xe5600a87aa8717 0x1fca1ccc60f0fc9 0x15f442143a38c1e 0xf6e24387ce8777) (w 0x14c3e643e18e2e 0xbd450a40538df2 0x14bc15e43e991ca 0x23d41d742bd812a))) (q (q (w 0x294c17a8343039e 0xa0c03b809287ef 0xeb203bc5b10922 0x29c4bf440590de) (w 0x215c17582e90b0e 0x23d41d681690536 0x941558343039e 0xbd41478a4714a6)) (q (w 0x1f6c33780e485d3 0xd344598491097a 0x296417a82e907d2 0x1f32174c0150bae) (w 0xd3638a848710ba 0xd343b38a6907a9 0x23dc177822b03fa 0x142e284470222))))))))) (q (q (q (q (q (q (q (q (w 0x24a1f4c2b3000e 0x3b43f981dd1216 0x194c09382a5040a 0x2ec0c3831f0c7e) (w 0x1445dd8733081b 0x1bec3f686670922 0x1e143ed87170ee6 0xa3c174801507d2)) (q (w 0x8ac1a681fc87d3 0x1f6c08888f705de 0xfa42be85830b62 0xfa600a80070566) (w 0x8ac1a6885f03f9 0x1f921a6c8f705de 0x2ec30787311386 0x116632c8641024e))) (q (q (w 0x12f422dc3df08d1 0x14cc24385ef0f9a 0x25dc1dd839d11ea 0xa9410287e503ba) (w 0x45c3a2818508b2 0x6e43f4834d01da 0x1dc43ef895100a2 0x19143ed87150df2)) (q (w 0x15fc2c185850b62 0xd3614780150afa 0x1a3c4278b250fc1 0x121c31f87cd113a) (w 0x270c39880bb024e 0xa9410487e504ee 0x1be402887bd08b2 0x8140ee81b9051e)))) (q (q (q (w 0x240c2800b08b2 0x3b408b81190e8a 0x6e414786f900a2 0x1f3213bc7c30fd2) (w 0x1e0c13b848708e2 0x1f6c38a87710fbe 0xba416980150652 0x38c4a9427787d2)) (q (w 0xeee2218769054b 0x1ccc33380510819 0x1c5c3b986fb0fda 0x12445dd83bb0f0a) (w 0xa3c1f4834d04ee 0x2213bc2e9002a 0x2a1c1a6c3df129a 0xfa622187690442))) (q (q (w 0x1bec2f680511511 0x194c0d083a5073e 0x2dc053831f172e 0x1e142d8849112a6) (w 0xa9218fc4450fda 0x17b40d785910796 0x183c3f981f30e86 0x88418f8b030fee)) (q (w 0x1e1438b87730cce 0x88624885b107d2 0xa962438b190f99 0x14a409382590c7d) (w 0x160c37c85eb00a2 0x5f40d083a50b22 0xf7c26480ed08d2 0x121c3e6842508e2))))) (q (q (q (q (w 0xa945da80bb094a 0x1dc43ef87830b8a 0x9dc11087db0e2a 0xe62110c01505d2) (w 0xf7c2348591057a 0x1f0c3f485c5094a 0xa9624387cc84ef 0x543ed871504ee)) (q (w 0x19bc2bd42778442 0x17142218769094a 0x124458b83da857b 0x1f3c39e862e863f) (w 0x1c5c24885af090e 0xc7c15e84170826 0x88413b82bd0e2e 0xf6a110c01505d2))) (q (q (w 0x239417d827501ba 0x23d420240dd8922 0x241c2f685350ba6 0x5415e871701ba) (w 0x16c4248822105f6 0x1fcc0bd834e81bb 0x5406e822100ee 0x11441ff87ce80ef)) (q (w 0x25140ed8487043a 0x9d40f588a1043e 0xd1c1ce83a713ca 0x16c438b82fb00ee) (w 0x88447283770922 0x28a203bc0dd002a 0xd0c26f8b5f16ae 0x124411082fb00ee)))) (q (q (q (w 0x4c6141813080ef 0xcdc1dd84a50cdd 0x88406e80770262 0xf44051839880ef) (w 0x28e17d87c30fd2 0x100c559806d0011 0x1294337842507be 0x28e05182a501bb)) (q (w 0xf34559866f0011 0x28c25282a501ba 0x183c46987e48147 0x1904093804900a6) (w 0x3b414f82bb0cea 0x27940f588a105d6 0x2ec0518325073a 0xa3c2e287830b4a))) (q (q (w 0x23940be83370e62 0x14e17d87c30fd2 0x137c072811111ed 0xcdc02980a38556) (w 0x1dc3ed87150b8a 0x14e00a822105f6 0x1de2e282fb0145 0xbb405a836f0291)) (q (w 0x171415984470222 0xe7445089e48147 0x106413740dd85f6 0x4c625e84690836) (w 0x14a0bdc3c114a1 0xe9c0ab421f8902 0x1e4a0abc3a110de 0x3742c9858515a6)))))) (q (q (q (q (q (w 0xbec08c81a903e2 0x2c4c03d41a991ca 0x70c17d801704a2 0x7c620c856e802f) (w 0x17bc25e84bf08d6 0x28c0a381571626 0x14c224807701ce 0x53c1c982fb157e)) (q (w 0x87c47285d7149a 0x23d400b82e500f6 0x51c0ab87c3075a 0x28c0d4800911ca) (w 0x14c224807701ce 0x29340a78393157e 0x5e17d85d7043e 0x1834332836702d9))) (q (q (w 0x1f40de848f091a 0x193431b8647057e 0x9bc0bd80870d7a 0x157c389871b0e3a) (w 0x1ec28e85190a26 0x1a4434e829f0a52 0x7ac09880ed05d6 0x279413a80dd04a6)) (q (w 0xca400b8325073a 0x2ac2e282d308ea 0x1c142d187c30e4a 0xa3c378817d017a) (w 0x23940a381570e16 0x39c05181a90012 0x2afc029844900ee 0x87c526814f0726)))) (q (q (q (w 0x11d41a882fb0bae 0xd64029401780a6 0x1f6252845a80ef 0x2acc3378aab0011) (w 0x28e252842507be 0x3763ec860f0fa9 0x812073c38500a5 0x6cc3478049109e)) (q (w 0x1af41df86370806 0x1a8c58a86530896 0x17ac38e852904b2 0x6e403d8bc70a22) (w 0x4c624580ab0b46 0x4c438d851700f5 0x1c0c00580bd0e16 0x160c21c800901ca))) (q (q (w 0x2acc33784950b22 0xf7c03e8b590146 0x1c242528b19084a 0x17143e180e7043e) (w 0x11d4194801700ee 0x5e16980530892 0x2d62029c3a30fed 0x11d40294077833e)) (q (w 0x14c1cc87e880a7 0x124403b839b047e 0x67c5cb8017033e 0x22bc00b4077802e) (w 0x8fc1cd80528147 0x2e92029c017033e 0x5c0cf88e507ee 0x5402987da817b))))) (q (q (q (q (w 0x2b62029c0a30922 0x14c08589410d9e 0x1254472828f017a 0xbf403b80a30922) (w 0x142a00bc017033e 0x14e2e084690b2a 0x11a203bc47f01b9 0x16f447140a38b2a)) (q (w 0x3763cf87a2817b 0x3960cf896f00ed 0x81a073c4150179 0x79415089df0866) (w 0x1f843cb896f00aa 0x1f343b886f90f06 0x11ac07680e701ca 0x67c00b84c90822))) (q (q (w 0x11fc39740e5894a 0xb6433d889d1696 0x1e52073c3250542 0x11fc3c0413188fe) (w 0x39e09880e7029f 0x277c1b680550ea9 0x1be43c187970e8a 0x39c3f487cd0ee2)) (q (w 0x14c0ee89911202 0x11ac20a80ed020a 0x12941f582450992 0x5c24a80e512de) (w 0x12945aa88af033e 0x67c5cb819f0922 0x2341f6804681cb 0x24084876100b6)))) (q (q (q (w 0x2362528b5480b7 0x98c06b805b0535 0x1a4c0b483af05a2 0x2e9418183430552) (w 0x16e0cf80e51246 0x1de03b839910e1 0x1da072c57d0675 0x105405e8b970922)) (q (w 0xc1c1da828b075e 0x67c264896f00b6 0x87203bc9e5094a 0x24bc012828104d2) (w 0x404004807700d2 0x1324208846b0212 0x67c02d8307094a 0x1de2de832280b7))) (q (q (w 0x16e0cf8b5900b5 0x1ec24084910731 0x4c624087e881cf 0xf5c28b80e70e4a) (w 0x1414201840901cf 0x109458c84a50922 0x55e02d83df0012 0xf5a0b6c587143d)) (q (w 0x111c08d800310d2 0x129400b8a33144a 0x64c58c849108e2 0xc08d417b96b2) (w 0x5c0d9c1570353 0x7ae5ac819308e2 0x5ec0f5800501cd 0x124421284090806))))))) (q (q (q (q (q (q (w 0x2a7a073c3df1632 0x1d145da8b230176 0x5ee24887830f2e 0x7ae2a883eb168d) (w 0x22220fac33303e9 0x11a206fc5b901be 0x82210fc58d0b32 0x15613c805511ba)) (q (w 0x216a104c2b114e5 0x1e12110c3011252 0x129c05e423f802a 0x42c05986a084b3) (w 0x1322059c4430b8a 0x2e2c3394269894e 0x114a137c2a10cda 0x129c49242758926))) (q (q (w 0xa2e0c9896a84ef 0xeba06fc49301bd 0x16e4228428f933e 0x12b40c880908537) (w 0xa962528b2e8123 0x260a15ec0d908ad 0xaac17a89b70082 0xb9606d8afa857f)) (q (w 0xba63d182a10161 0xbb6120824b1255 0x2a60f284cf0151 0x2ec218fc1931595) (w 0xf243e243238052 0x97409b432996da 0x4f212ec1030276 0x64412e80d90036)))) (q (q (q (w 0x8b412383aa84bb 0x133c05843378456 0x43c08a80088677 0xd6624387d8869f) (w 0x29c2e280390235 0x11c403e8403069e 0xd9e22183df084a 0x11c21bbc6ab07e9)) (q (w 0x200a1b3c3670712 0xf24012836706ee 0x1c921bbc7e90226 0xddc3ec8399890e) (w 0xebe24188028757 0x28021ddc4110991 0x67c3dc81670c46 0x12942358b9b0776))) (q (q (w 0xe2400484831006 0x1fa401283ab0196 0x205a1d5c3770fb2 0x110c1d589530c32) (w 0x47c3dc43c18fd2 0x129423584110782 0x110c22b80290712 0xeae3f485b50756)) (q (w 0xddc1e0c4830fb1 0x200a1d5c3ab1006 0x107423543d18c2e 0xeac1cc43e98832) (w 0x1c921bbc3770fb2 0x9422b43ab890a 0xf1a1fbc1d90052 0x101622b83ff8b62))))) (q (q (q (q (w 0x110c1c48029004a 0x110c202440d8756 0x17041f589488837 0x110c20688030867) (w 0x14404d8700881b 0x2a342128505007e 0x29c1df83d50012 0x201c22184550536)) (q (w 0x292c3d183890e4a 0xd6204dc4a50b72 0x28214dc44d06ce 0x12402887010342) (w 0xefc0a58a8d0616 0x2a4422b807d084a 0x904123809b0536 0x75c39287a30b72))) (q (q (w 0x6c41c48a4b03b2 0x92440385a10886 0x26e206880b0ef6 0x904125856d0621) (w 0x75420884190a42 0x15f42dc80e500fa 0x943b48457094a 0x1034221809b0052)) (q (w 0x26c20d88028137 0xeaa050c0250052 0x26c40180a10712 0x2861818a6a8137) (w 0x202c54680490272 0x2a441df87a310ba 0x9cc39289a50876 0x76415a85b9090a)))) (q (q (q (w 0x201c2d084430362 0x1fa41bb809b0ef6 0x9262be832083ab 0xa414dc44308ae) (w 0xddc04d81d5004a 0x12941c141d58fd2 0xd9e221802508ae 0x33c00484a51661)) (q (w 0xd9c0ec85b908ae 0x15c54643678886 0x202c2e287d90f46 0x11ac55a846d07ce) (w 0x9cc0678009094a 0x201c2d084430362 0x76415a83bf0ef6 0x75440183670052))) (q (q (w 0x15e3f483770136 0x15c1c1c4711521 0xd9c01481d90b72 0x110c04d81d51006) (w 0x92202bc3770fd2 0xa422183830886 0xfd459a87248137 0x91c242839114d6)) (q (w 0x7560ed822b045a 0xeac124c30516a5 0x11ac2e284b303aa 0xa422183df08de) (w 0x2a420eac09b1006 0x26c40181d507fe 0x200a04dc0290886 0xf1c40141d5890a)))))) (q (q (q (q (q (w 0x84429d8a1886cf 0xc4428e89e905da 0xf7c242880312a6 0x26c1c4872506b2) (w 0x1f6204dc0290886 0x2c2176c48707be 0x1c9413982ff1176 0xf6427c81dd05da)) (q (w 0x2dc22185c508de 0x22c43f480570136 0x202c26784dd0d6a 0x201c2d083bf0362) (w 0x11c440142ff86ee 0x9cc24384850fb2 0x1fa41bb80570136 0xbfc26782e886b3))) (q (q (w 0xefc40381b11016 0xddc02b809b016e 0x1c92174c3590fd2 0xfbc17680090196) (w 0xba422185c108de 0xddc02b809b0052 0xcec0f442e98fd2 0x198440f864f14ee)) (q (w 0xd8c1b4866d0466 0x232c43b82a103b6 0x1f20f4c1b1056a 0x14dc18885f10b0e) (w 0x12143ec880313d2 0x11342278443090e 0x1e3c0e082c30136 0xb4021803903d2)))) (q (q (q (w 0x1e8c392874f0012 0x292c1c4834f014e 0x26c05b82e901da 0x1fa440883bf0052) (w 0x15c1008377100e 0x100421881d48137 0x7a620c866883ab 0x76c161c5b9155d)) (q (w 0x240ea83fd03d2 0x6c03980630e4a 0x14741c7851d0886 0x1fa41bb80570136) (w 0x1d9c1fa880280af 0x26c02b81d58622 0x96c33140578fd2 0x7a626784f906f6))) (q (q (w 0x200c4b7819f0731 0x75430c86170f72 0x1fa404d80570fb2 0x205c3b383ae83ab) (w 0x26c02b87d903aa 0x28043dc40578fd2 0x75614489408137 0x96e02b847b0fed)) (q (w 0xb0a057c0af0011 0x541b34289888a 0x2bac37042c38fee 0x2802174c5390986) (w 0xbb602b87f7002a 0x75217fc025125d 0x75618387a311aa 0x19b440f8ab91055))))) (q (q (q (q (w 0x124c39d833311de 0xcdc0ed85b508aa 0x48c222820f0f1e 0x10f44938af50422) (w 0x5440b859f0362 0xc1c12e874f0fee 0x67c17f81d505a6 0xc1c552831086b3)) (q (w 0x67c17f81c509ce 0x9061208336838b 0x67c1838359026d 0x36c0e281da866f) (w 0x32c004805f0ec2 0x7541698241066e 0x540cf825d05fe 0xc1c02b87f70fd2))) (q (q (w 0x96c39282ed0f72 0x1fdc00a881707a2 0x15c16141c580ae 0x10b4142807e83ab) (w 0x240eb853900f2 0x91c49483410036 0xc0c0fc843d15ea 0x1fa40e2878f04e6)) (q (w 0xbb43dc81d5033e 0x1f6203fc25b0e4a 0x185440a847905d2 0x764120c015102e) (w 0xc42161c2b504bb 0xbf44e784ad12d2 0xb0c00d8135087a 0xb0e0cf87f7002a)))) (q (q (q (w 0xad4161802504b9 0x1ee40e281d500fe 0x1fdc12d872505da 0x28ba012c7e900ae) (w 0x1842188875089a 0x185440a84790fb2 0x5440b80cb0012 0xb6202bc19f0fd2)) (q (w 0xa840f2807f8d9a 0x75607688d5038b 0xa840f280f900fd 0x144440581d5128e) (w 0x2e0420e874f11fa 0x11e43ec84311636 0x18541208815100e 0x205c3bd81250972))) (q (q (w 0x1fe0cf8393002a 0x75600a81f30621 0x1f640ea807f0e75 0x1fe02b87e908f2) (w 0x1f1c09b8af5015d 0x15c03f878f0606 0x26c3f48025033e 0x21145a54057802a)) (q (w 0x1a8203fc7a306c2 0x1c0413c807f094a 0x6440ce832b0e9e 0x1e3c39d80b702fa) (w 0x5e45c28953146a 0x1fdc221877b1402 0x1ba03fc7e900ae 0x25bc188406f85fa)))))))) (q (q (q (q (q (q (w 0x1fc3dc805b033e 0xcea02bc0570fee 0xf2c15e407f8372 0x22b41598009015f) (w 0x110c54382f30d32 0x2d4c3b2836a82f3 0x2a1c085817900e6 0x109c5ce41798886)) (q (w 0x1d9428e800907ce 0x2df411141d580e6 0x1cc0ea80030796 0x10120eac1790a3a) (w 0x100a120c3cb01b2 0x1fc403425b884e 0xa8412d83bf0792 0x2405b827307ce))) (q (q (w 0x5e43d187650272 0x110c1c4885d1016 0x205a12ec7250fd2 0x22742d888ef0bbe) (w 0x8141df865308ae 0x201c16e81b9151a 0x12ec29c878f0f12 0x12403080090196)) (q (w 0x217440581e504ba 0x7543bd82410712 0x1fdc22181790f46 0x120c23b87250fb2) (w 0x11f43f48025090a 0x11f435587e88197 0x5e423b87f682f3 0x13840f288b882f3)))) (q (q (q (w 0x4bc13f41d5899e 0xf94288885d0712 0xf2c202412f8886 0x9761c4829a8483) (w 0x1af435a88b10149 0x9741df84e1151a 0x16ac22188110482 0x4bc40584cf0372)) (q (w 0x11f43f484770fee 0x2960bc88070196 0x19cc137865712b9 0x29405b868f00fe) (w 0x32c097880b03ca 0x11dc3fb847d0fd2 0xa840bc88070372 0xad406582d30612))) (q (q (w 0xbf453540a58402 0x2943d184850e4a 0xc1c53540a58196 0xeac052877b0196) (w 0x12140508724814b 0x28606580a50f1e 0x22340ea83c304dd 0x2841e040a58542)) (q (w 0x32e06a82748143 0x16e422280cf08a9 0x115400e8a08825f 0x124c0658af5027a) (w 0x404237401d832e 0x34606881348197 0x11ba0bcc1750991 0x45c22181d587be))))) (q (q (q (q (w 0x90600180e2822f 0x2ef212ec0591521 0x5f424a8729011a 0x1cfc0c286f484e7) (w 0x131426584a9085a 0xd92139c17d04e6 0x118c2644275833e 0x82610483ac84ff)) (q (w 0x5a214dc6170f0d 0x25ba0b4c28713ca 0x1e1a15ec787114a 0x12c441842c38c36) (w 0x1e3c05e878c85bb 0x8fc20a86110c2e 0x25bc4f142e98826 0xba43c384bf017a))) (q (q (w 0xba611f84150826 0x2772176c5c515c5 0xa6c215878b05d2 0x207214dc2e90f1a) (w 0x105420882e9904a 0xc264f28b2885ff 0xcde2de88691601 0xd9219dc06b15d5)) (q (w 0x1e0c30d878700b6 0x18743be823f0886 0x64c240817a86b3 0x2d6458c80ed0f1e) (w 0x39c02484711466 0x5c02d870b04e6 0xd6430e877d047e 0x9d445b40e78586)))) (q (q (q (w 0x25bc58c84910f06 0x8fc3c380e70f16 0x1e3c2de8a7882f7 0x1e2c11f878702f6) (w 0x152c05e417b81ce 0x1e2c0bd823f121e 0x12c448740bd81ce 0x2f60bd823f017a)) (q (w 0x1312073c54b0c75 0x2a2a0bdc4c90536 0xfbc5b242738b7a 0xacc08882ee84eb) (w 0xf8c12f41118b8a 0x2f44f3425f80c6 0xace06c89ea8537 0x185c30a82bd0f15))) (q (q (w 0x39c3c542c38c32 0xd66308861b0f1e 0xb0c3c687690f0e 0x27343c342c38712) (w 0xd8e307861b0f1e 0x1e1c15e89cd1751 0x110c16183630f16 0x184416e878e857b)) (q (w 0xaf61618443057a 0xa6c161c4870f01 0x90214dc2bd0e16 0x1db43c74241800e) (w 0xaf438582c30536 0x281c370849e8537 0x39c3ed42c3964e 0x1f9c3f487e5002a)))))) (q (q (q (q (q (w 0xd8e30c86130c3a 0x15c42ff85d50519 0xc5c1218bb2851b 0x26b4223811a86cb) (w 0xd9e2de84a708d2 0x1e1438b80bb0e65 0xdae00a89f086d3 0x26ca1bbc60b0fed)) (q (w 0xddc3fa438388ea 0xe3e30987b686ef 0xf6a1c8c6150fad 0x27c43da43998426) (w 0x222c1c043ab8e0e 0x1c5a1c0c2ab121a 0x1ffa1d7c71508ea 0xf4628483c19362))) (q (q (w 0x9da046c1a10119 0x16e443f42778b7a 0xe66092839887ab 0x32a1edc19f04d1) (w 0x12c417f40cb888e 0x1be083806e85ff 0xba174c4b105d1 0x1d441a9402f8542)) (q (w 0xfbe218803486a7 0x1e821fec98d0e45 0x67c58d43ff8c16 0x10361818920880b) (w 0x1c9220dc60b1015 0x276401a4439876e 0x23fc13085028877 0x108a225c5bb0b1e)))) (q (q (q (w 0x279c3c7444f8856 0x116e11589ba88b3 0x11b63fc84e10ff5 0x1eaa11ac23509b1) (w 0x1f42237c7a908ea 0x34058448b88fe 0x23bc102826f001e 0x133c15081e50eb6)) (q (w 0x129c597400d8372 0x15c392400f8b7a 0x2c600a877880af 0x12363f384750fe9) (w 0x1322247ca9d0ce9 0x1ac068449585fe 0x128e362802e81a3 0x227434780bf005d))) (q (q (w 0x19f436286570cf6 0x1f5a254c2d9017f 0x120424387e7106e 0x83c154848c895f) (w 0x12de039812b15e2 0x158c2be860113fd 0xab418d829d059a 0x874121836506aa)) (q (w 0x71c163845b107e 0x89a121c39301ae 0xe5c13889f10a26 0xb6c0ff881f0d0a) (w 0xb1c0ee832508b6 0x35c00181c70486 0x90e3db87a106ba 0x27c45008a5f0fad))))) (q (q (q (q (w 0xb6c0f2880908fe 0xc941cb8685103e 0x1de41ae8597058e 0x288435f8202853b) (w 0x17fc404853d03ca 0x8342de84a7167e 0x18743098813102e 0xa740d881d1100a)) (q (w 0x1e84121877904f2 0x3b423a87f50216 0x1d340ce86ff02fa 0x65c0cf87b70322) (w 0x4f2121c0d7027a 0x1424400429d8322 0x132e1498a7486ab 0x7ba26fca751001))) (q (q (w 0x7be14989f7138e 0x252a137c3c504dd 0x10f41d543c581fe 0x11d43f3820f15e2) (w 0xeaa1aac355060a 0x11d43f38355096a 0x1f5c28e82c286ab 0x280440084b708f2)) (q (w 0xd5418287b70c3e 0x6ac25b843c8587 0x11d43f382c3060a 0xc6422d82308587) (w 0xabc31883d5121a 0x2bc409c4355888a 0xc141618a5906aa 0x6aa1aac4750fce)))) (q (q (q (w 0xc141618355126a 0x2002161c4750fce 0x139e49a835588ee 0x13c630d85271025) (w 0x2721aac19f06a9 0x200204ec42d011e 0xa14042809d09e2 0x257c00480790512)) (q (w 0x296422e816b0c0e 0x24a457a82c309ce 0x11d43f381f9067e 0x257a042c355027a) (w 0x40c04ec2b30b32 0x4f4042874d03f3 0x139c23a8a590fce 0xf143d0408586aa))) (q (w 0xf1625d84e8850b 0x11d43f38355010a 0x12ac08640858586 0xdac30f8a011002) (w 0xb0c09e8af500f2 0x6ab 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1769950938648330244),(6,314471832627739589806016340009),(7,1148541614467727495),(8,1333088032240345093),(10,2072663),(11,139103321989303),(14,73752776990693435192320148),(16,1031445275377049801),(18,139649050722388),(21,15034024023),(23,886454532439467932373360123908),(25,314467903544966805623409025044),(26,9408924972660920287408),(29,132506654941360),(34,609138438975003871658447847592),(38,1085478022927474857),(39,10920927381589449711621),(41,8781690632659889864870),(42,180758893067900761519392292881),(43,76775091337039435514150936),(44,6641530511650326749316),(45,1139534415212847257),(50,6789217058628868120709),(51,277330607695589446404865884176),(55,7932969247039242313863),(59,1148541614467727558),(61,139654084100120),(62,1108009217821393097),(63,31133566403653505653219348),(66,5111645120592651229894107722645591),(70,123709488111761),(72,1013397337803006087),(73,9335151512112028197038),(74,1139548160853319868),(77,139654889734270),(78,604179121260377111783193780357),(79,9335165016312028504233),(80,139654150996065),(81,1108010317802823878),(82,255046176163273525740431646761),(84,287234733911821991750637264932),(85,548888),(87,9002970490153102155909),(88,92367298945064),(89,118211795673241),(92,140202833617071),(94,139101711269940),(95,770029838001851637697752670233),(96,954848886466486293),(97,1085495067505385648),(101,1108003719121936531),(104,7416311779893550694533),(105,9002961468658854166676),(110,139654084345910),(111,1013428127954018461),(112,1139531666433941652),(114,134705074331846),(115,140204713058519),(116,9408979023553701093565),(117,1071984270166769830),(120,711652309847171095),(122,5132068673491790788065318878486569),(125,109964048392256),(126,716156463525970052),(129,87421443301508),(134,1085491220153835665),(136,968375087236694163),(137,1031442526463664276),(139,9076766475296462790815),(143,1013431975909269657),(144,8301904129064263057567),(151,120960574726291),(152,139652204838937),(162,122060220342407),(165,1112492474403037332),(167,109963243069492),(171,628950012817067022547109953668),(172,70124818809619494066225312),(174,8560316187478465257670),(178,66496823748563254385983628),(179,17047617728),(180,1139543212245393585),(182,138003139313814),(188,8302034746648602861719),(189,1013431974029951028),(192,1085497267535347888),(193,8523251547150365376647),(196,76473450484245891665862832),(197,9335137998563561709757),(212,6715326495144419672197),(213,8265100717857529208985),(214,140203907358879),(215,1139531666299584700),(217,345768926191114712637431441544867749224594),(218,17614319630945720442027993338986151940),(219,1148557008301465789),(223,131954281480216),(226,31133566345106709893324822),(234,1108003719927636118),(239,11437553313092724973609),(240,7121289988698641997972),(243,8892344063958034227353),(244,7261414632851032050481925510873132),(245,1148545463832297687),(246,1085495067035615368),(247,9408924972111030132905),(248,1085497266528641200),(249,8892344070555641061533),(250,11363757329598631878681),(252,4949435361365009299731223057457289),(259,10920936392637465042952),(260,72844901930781155305906355),(261,100065759387702),(262,77078282130749907755303060),(263,7859213796492960931987),(265,13423018071),(266,73751411787513494880026761),(267,14362935393),(271,122060220711091),(272,9002880402215824334996),(273,574473698252265855907775185030),(276,1769972931565568044),(282,107598678076771388835110957),(283,9408979022454189777089),(286,4990042273254063605149242020479144),(287,139102583685172),(288,810733705035423879),(289,41875245865002315618056618537976299605),(290,140204712976609),(292,7416406362082795241620),(295,1040449724912705683),(298,11363757363134139375652),(299,1396149423549374502),(300,1148557009174143191),(301,1085478024404041864),(302,40546078788255499425032903639398801540),(303,8449568166842304110727),(308,1148541614467711136),(311,765078077844845233383405953065),(313,9408924967162288283820),(314,1040449725516660871),(315,1148541614467752086),(317,76473782561672415852069036),(319,1148541614937325728),(321,9335137974922383892649),(322,9297848146914588983350),(324,117111143178387),(325,1013428127618572447),(326,631423777865852867690364534953),(327,7121289991448763343008),(333,118211795648564),(334,8301863582922177675400),(338,1108009217821393031),(340,7932928713543084351635),(345,9002970490149880799365),(347,1387141674136010772),(348,9224241334949502181530),(350,968391029953863732),(351,1148524020133961863),(352,1139543212245614780),(353,623976489928871363097584959575),(354,140200551743647),(355,846777897163456660),(360,9334921797192333394068),(366,140202162667670),(370,7859159753297432559769),(371,1148557008301646014),(372,140203706212550),(374,999917328870596761),(376,1085473625350774944),(377,8523364151435908800665),(379,76473671809121789301661864),(383,17114521809),(388,9335137994714801250478),(390,9335137994716411928769),(391,1148541613528064153),(392,17047716080),(393,139653279383652),(394,124826092160020613624643610),(398,76472970796818191319736488),(399,123708548587679),(400,135254360342678),(401,120960574595205),(403,262463237855265752723526688774),(404,574473397090807682966138028164),(407,1108007568553976006),(408,72846082535910472374550687),(411,1148557008570081473),(412,116558433779785),(413,110511187443849),(414,116561655562324),(421,131955758202966),(422,968384433085268100),(423,118208171532420),(424,117657945423957),(425,631423776057851244594477645980),(426,2810166151484310681983563554830886184849956929),(427,1135011022027219100),(428,1139528915305111604),(432,1144014365272825887),(433,14227767361),(434,12819341489),(435,631417430045889027577119703174),(436,7896017197252722999317),(437,16106840129),(440,106115691282591),(441,140200686117036),(443,139654889914454),(445,1612349146651205702),(448,609140250887782074883392061588),(449,139652204830807),(450,13423018069),(452,118207768879236),(453,139102583947348),(455,138551351042172),(456,138551887798344),(458,139102583783488),(460,14362935321),(461,9408978994412750373017),(465,131955757670486),(469,16913400000),(471,117661972496408),(475,1148550411701526704),(476,117108257235078),(477,123709957922976),(478,70126110207819738898407560),(480,138554573062240),(482,527423212047224695250440364180),(483,139654889193569),(488,16913400032),(489,954878033323925636),(490,959370087072440467),(493,9408852905719489896601),(494,1468220762355195910),(496,117661167190102),(500,16040779926),(503,77077913376038260135502000),(506,17047617633),(507,73752887671172172644417701),(510,138554572472344),(511,138550679953462),(514,8892344075503443386521),(518,1135008823070892159),(519,611611296037914189755713912985),(525,139653412790374),(537,127008694264018),(539,1108003719121903763),(540,72846340826351901334290456),(541,9408924972660920287425),(542,8301904129062719357064),(543,8191322753158112985223),(544,15052948535398095282194),(549,77078282337941882249027756),(551,8892402623949275971726),(553,120960574849172),(556,139654889635892),(557,1135012671898640540),(561,17114472638),(565,122060220711062),(566,881482829618542753614930550825),(567,117661972824128),(568,123709488177302),(581,123158724870229),(582,138552828133500),(583,11400231966485950660616),(586,1148541614937530528),(593,1052338497703708889209842769924),(596,2089338269688743300257584777469974),(599,9298104868586090627097),(602,7859218305040390627481),(603,623977397066016478633852477564),(605,7859218300092588294291),(609,8892362091551219982469),(613,1135039609128165473),(621,1139516820744904864),(623,138553499058300),(624,13134545706772720951337),(627,623980117259719016748246073431),(630,1148555360443678945),(631,8560320698774204096645),(632,76169447907695937870332001),(634,1148557009576755388),(637,13208364209364596613161),(638,9408924951217289207968),(639,9408924968810615922841),(642,122060220211335),(644,16913399905),(647,17047715937),(662,1148555360443285679),(668,1031441426146336915),(671,139653010137184),(681,1085498367919513776),(685,131956428742752),(698,1148550411231764640),(699,2576138397605860767789380566040598),(715,1022418282630906004),(724,13134536697925339521029),(740,999917328065290393),(741,138553498525792),(742,9408915961059860258912),(749,131956428759136),(759,139104060407996),(761,9002880402216092672153),(763,389300641935207681905832873525591345864708),(770,140203706269886),(771,7896021713497137275014),(786,11437553313091718209561),(789,1842008532686258180),(790,11363649245956488470569),(793,1391646373409366038),(794,3514653),(795,3547445),(796,77078356151918331220435097),(800,3514649),(801,3547417),(805,3514655),(810,3449129),(811,3481897),(813,3547433),(815,1139527816062607517),(821,1040453574143418569),(824,160950945671151468505186172948),(827,9335137994716411928752),(828,2924855),(832,3547447),(833,3187015),(838,9335115473968623485084),(839,11363649242107862130708),(842,8523251547150365327510),(844,569517405582540486678446145689),(845,62870636648579570393481351),(847,7933050317332106633369),(848,999917329071923353),(850,1085493418573504710),(852,8449622212786611355783),(853,1085493418707820745),(856,7416460411875863240837),(859,3416421),(860,3481957),(861,2924825),(866,3481959),(868,864795044384989340),(870,93997782959210404992327709),(871,828750302635278469),(872,15237560107816880586802),(874,13134604254669603110948),(875,15385039458423552778281),(876,1031424932129742981),(879,1134992872366907445),(880,8892362091552025682056),(881,1049465172316979241),(889,11363577191111229612061),(899,16913006705),(904,14363033800),(915,990909029500002437),(918,7933005284085014405255),(939,11437445230550093045801),(940,93695551328666361425813529),(941,89767428043307229095829545),(942,38387195256937462955900969),(943,9335137994715606622356),(945,7932969247039242313876),(946,7933059319581075726472),(948,1139534415213011077),(950,140202162692297),(959,8458527442285725207711897794977828),(964,15302295669),(978,1148557009039925461),(994,70126147096801536703266948),(995,7859141737249454194841),(1037,15034138836),(1038,140202162667718),(1039,3383607),(1042,140203706269907),(1044,1396149973036736534),(1046,596756016009306069163171848341),(1047,1148557009039884501),(1048,1148539965200285846),(1049,1148536116774953113),(1050,9002970490153102114949),(1051,959382182841196677),(1052,9408852905718818726041),(1054,9297884160865784561694),(1058,11400380605617169367072),(1059,869283249036984350),(1060,455608181404255965171851526174),(1061,1085491220154384585),(1062,1148557007965921461),(1064,1112492474403037348),(1065,2548021),(1066,76473561187226685007274180),(1068,2287643992259098345492),(1070,1040449725517078678),(1071,1108003719927357575),(1072,1148557009576886460),(1073,990909030104211609),(1074,999917328266420359),(1075,9408852905719019782279),(1077,1148557007966085293),(1078,131952670154792),(1080,7822288786995836600404),(1081,628947897897719350262158770324),(1082,1085491220020011168),(1083,1387138925356941332),(1085,8855126288044705611828),(1086,7859182271293958594710),(1088,8892199942722308997289),(1089,968384434159108228),(1091,1139548159443738805),(1095,9335178535360402325724),(1098,7896039713597162946600),(1099,9076667382909313130665),(1100,1139527817807241364),(1102,3416373),(1103,9076766473647195152519),(1105,1148550411030290604),(1106,6641553030194527731764),(1107,7895931627206777421888),(1108,72846340790327503502999688),(1109,725165861937872960),(1111,123709823656089),(1112,3383655),(1114,9335137999664684245200),(1118,1148557008301629628),(1119,1148541613997547673),(1122,9408708772936409096342),(1124,1139534415078629529),(1125,2287643992258964013076),(1126,869294244422164616),(1127,824242854582861956),(1128,100615582834820),(1131,9334921797191997825177),(1132,7416311777694326096017),(1135,8560320698775009566884),(1136,1333156202632519718),(1139,9408708772937214402710),(1140,139100905971886),(1141,75867068878839691840135316),(1142,7121298997548305088657),(1143,11363716799950899028004),(1144,1396149973036736550),(1146,106115691372716),(1148,8892199939423438373021),(1149,1085498367650955437),(1150,9298244511517265133776),(1153,76171219038349435975631020),(1156,1098995421160185877),(1158,9002839869819446468756),(1161,9297992278594801811480),(1162,1148552611127369911),(1166,8560320698775479427205),(1168,16913006719),(1169,9335065917328211706009),(1170,1108007568553975958),(1171,7416419872882147139732),(1172,106115557138606),(1174,5111771392894879038909064716451988),(1177,8449545644995674964101),(1179,1098996520874180756),(1182,9408708775686396182673),(1183,9408708772937214509209),(1184,7121267459154894831764),(1185,596759340850327303037004316812),(1186,963857191877664901),(1187,628918880136012480394736091160),(1190,118210789040275),(1191,77076142303933757819977876),(1194,73752887558569537844977832),(1197,628941550225369991286610264094),(1200,77077322904563873509220500),(1201,1148524019999645856),(1204,132506252460192),(1206,139103456428220),(1207,132506252402848),(1208,140204712976606),(1211,9335137974922451017888),(1212,8523251547150365376687),(1213,139648178298904),(1214,138548666687512),(1216,869283245211238424),(1217,9408708773487305965734),(1218,7121303500596230201368),(1219,77077507372001861825790112),(1220,131951596920856),(1221,846777897163235461),(1223,139654889406488),(1224,819750800968704151),(1225,105014636109975),(1226,7416419867933875028103),(1227,138552693219412),(1228,138551887913032),(1229,138553766961252),(1230,139650191564854),(1232,959382182505652377),(1233,7416419880578728534151),(1234,968391031027835033),(1235,9408965512751396298927),(1236,869283249036984348),(1238,1148541614467629206),(1240,138553498411104),(1241,139652204830804),(1242,17047715953),(1243,1148524020133961878),(1244,5172633491795609871536364742574214),(1246,8449437547608159715461),(1247,9408947467565487456367),(1248,1148524020670898357),(1252,1612349146651205670),(1254,1148541614467727510),(1256,1098995421160833093),(1257,1612345298226036774),(1259,58336611337101117405700117),(1260,1148550411634352305),(1261,7859218307238809895077),(1264,74355727132375417971966087),(1266,139101174472878),(1268,8892344063958369771656),(1270,1148555360443547847),(1274,9408979022453115568285),(1276,77078356052838589461323934),(1278,9408979022453115682973),(1280,17047715905),(1281,16913301621),(1282,132506252460252),(1283,140203907621084),(1285,1148557009375502556),(1289,9002857885867424759941),(1291,131957302001829),(1292,8892393616748611764393),(1293,123158188236896),(1294,86321931657350),(1296,13208364209366676987945),(1299,9408978994411810848921),(1301,13208332681418425950249),(1302,117110136283270),(1303,936859236566106247),(1304,1139527817807437981),(1305,140202162667721),(1306,139103322153120),(1307,11437260579116945760281),(1309,11437260579116744433689),(1310,1098999269653364757),(1311,118210788843670),(1312,10330793692020162609172),(1313,9408979022454189424813),(1314,77078356151944720103760060),(1315,1139516820879220884),(1316,9408924967160811806901),(1317,118209782145156),(1319,140204511772871),(1320,13134604257418516668484),(1321,1139516820879220900),(1323,1148550411634589886),(1325,886442146373812736261287092262),(1326,8781695141208057897161),(1328,13135104161375536848932),(1329,108312969494662),(1330,8892402623947866505385),(1331,1148550409620947113),(1332,1040449725718405270),(1335,139651399295048),(1336,139652204601428),(1337,132504104681649),(1338,16913006689),(1340,1148557009711145185),(1341,1148557009375109293),(1344,76171329655753036881166484),(1345,7121289989799294664863),(1346,139652338819158),(1347,968389382095954055),(1351,1148557009710989511),(1352,73752887671172173986431108),(1353,72846082603473813640847529),(1355,55617081744409742328144007),(1356,2941239),(1357,1616826354777866278),(1359,11474018942780788867080),(1360,9408979020801700782261),(1361,9261364504478491115668),(1363,968391031363379333),(1364,70126110207819738898301060),(1365,1044949476249747589),(1366,140203236450514),(1368,1148557009375469781),(1371,9408974517204690960592),(1377,123157517164598),(1378,123155503898648),(1380,123709957939360),(1382,8892199942722309013664),(1383,7416419879479216906373),(1384,1148557009173799084),(1385,76473782561664169179316385),(1389,1139536614907035805),(1390,138549740429352),(1391,138549740183592),(1392,9335011874132817518745),(1395,9335137974922383720601),(1396,7416419872882147139734),(1397,905307647540011140),(1398,1108003719927619734),(1399,828749752879423623),(1402,828750302635262087),(1404,604183654732200676539210301572),(1406,1108003720128938134),(1407,127556839309448),(1408,140204713099454),(1409,140204712665271),(1410,77078356160951919358443701),(1411,1112516666678870180),(1412,1148557009710727279),(1413,138549740314664),(1414,74356280539203979342659716),(1415,1035925232349929606),(1416,569509848836932696514374058118),(1418,13134604257418516668452),(1419,123709958095049),(1420,123709823836361),(1421,1085491220154228896),(1422,3984960646211910934569),(1423,1098999269653364869),(1424,73751743860435318383739014),(1425,11437553313092724842521),(1426,132506654941350),(1427,9408974517204690960609),(1428,9335137994714801250492),(1430,968373436022988947),(1433,122060220391559),(1434,8892199942722308874393),(1437,1108018014988288201),(1438,1148545463832297673),(1439,1148555360108077278),(1440,1076487868250661060),(1441,1013428127148531847),(1442,125359158239381),(1445,1387141674270367764),(1446,990910129817165977),(1448,140203907621054),(1452,123709488177312),(1453,1085497268139270320),(1454,9335178535359059845294),(1456,99516071190662),(1457,93091568137790504300855325),(1459,31133566480219647456485417),(1460,626470505924080875169202864224),(1461,7121271962204766388372),(1462,1031441426750709908),(1463,869283249171669138),(1468,123709823721631),(1472,123708548309145),(1473,1085495067035435183),(1474,1139527817807241369),(1475,1139528917520195737),(1478,1085495067035598984),(1483,15101296800),(1484,1148557009375469751),(1488,140202833682592),(1489,589316889502392268510893105294),(1491,9334881263145949929620),(1492,139650056855604),(1493,16107962433),(1494,139102516387987),(1500,15385471822129722204201),(1505,8523265057949247438998),(1510,8892199942722308972713),(1512,1144019320927789214),(1515,864796144030818462)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1970206 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1694477832710ed 0x26c21588be864f 0xc0c1d583031242 0x13a618183aa885b) (w 0x152281c4790fad 0x1e843a686ff06ba 0x2443eb817d033a 0x276c3bc835513c2)) (q (w 0x6c41918a63064a 0xb9448682c30f6e 0x16e400e80850f8e 0x162c06d8453025e) (w 0x2d343fa88630b32 0xdac5038a00803b 0xc0c3db8b4d0fea 0xa6200ec801003a))) (q (q (w 0x138c29d405584c6 0x115c02a856f0ae2 0x434302882517ae 0x24621584ab0a96) (w 0x10b43db8a0109d2 0x36c17c8303060a 0xeaa191c8010b72 0x16e406d82d30122)) (q (w 0x26e41b5409182d6 0xaac3fa8107125a 0x1e842df86a10702 0x1edc25585b90122) (w 0x7424980db041a 0x4da048c3231002 0x36c0c8829d03f2 0x41e19188010b72)))) (q (q (q (w 0x2440cf894f04fd 0xc8c40080db0956 0x1eda048c1070e9a 0xe243fa808506aa) (w 0x4dc09e83c5013a 0x7424985b901b6 0x2482083c3231002 0x24440b8107033e)) (q (w 0x27b440e40919002 0x23ac1c788170b7a 0x1fd4252819f08b6 0x12dc09e41078586) (w 0x5145908107026e 0x1fd44d28443094a 0x124c19180910586 0x16e406d8801003a))) (q (q (w 0x1edc2f98084803b 0x40c3fa86070c3e 0x2bd409e809d0712 0x742dc80db026e) (w 0xc0c30f87b68123 0x24600e8091013b 0x72081c30314e9 0x110c540409d813a)) (q (w 0x139c0fcc7f5020f 0x7425c85b9032a 0x72106c0db0122 0x274106827f94ea) (w 0x233404281f8813b 0x12e42dc80db04fe 0x274095812d003a 0x6c069401d8122))))) (q (q (q (q (w 0x2162dc80db0566 0xaac06b80c91619 0x67c30e87b68123 0x1474409861b1002) (w 0x2ba403981c9077a 0xc14064800907ce 0x1f9c23a87f50712 0x297204ec0d7003a)) (q (w 0x88c55582270aca 0xf9411140d38a3a 0x165c284851d01a6 0xe2412181c71002) (w 0xc14124810b0212 0x743f384750fea 0x219c18840d380e6 0x32400485091002))) (q (q (w 0x11d43fa80d70712 0x89a0e4c01d0fce 0x27a428e88010996 0xf9c03983050392) (w 0x1fd406b80c90012 0x27400e87e708ea 0x15fc551409d81a6 0x7262788a7481a7)) (q (w 0x1f5c00e847f0fcd 0x1f5a04ec09d03f3 0x4244ca420d88fe 0x11d43fa81f90447) (w 0x205c206801d0fce 0xaa419d820c83f3 0x1fd44908303027a 0x205c00e87e708ea)))) (q (q (q (w 0x7220fcc1f916c2 0xaa400441038206 0x1fd418186b10446 0x72600e87e708ea) (w 0x2732081c1031001 0xeaa124c101088e 0x40c25381c91636 0x1f9c23a87f503f2)) (q (w 0x743f3820d003a 0xe2409582428207 0x743f384750fea 0xfa441241c98206) (w 0x1fd425381c9139a 0x137c00e87e708ea 0xb3c32d88e083f3 0x79427d83170d8e))) (q (q (w 0x202429e854d071a 0x204c59f88250c06 0x16641ec82790c3a 0x27344d686ff0b22) (w 0x28042de819d094e 0x1fd404e87790206 0x1edc00e87e708ea 0x40c09681c8813b)) (q (w 0x27409981f88393 0x7244e6858305a6 0x64450084750fea 0x40c3db8a751002) (w 0xe0204ec01d0fce 0x2743d089130122 0x7244e689ad0b06 0x29d44008a010b7a)))))) (q (q (q (q (q (w 0x11d43fa81250f6e 0x1f9a048c01d0fce 0x67c400801d08fa 0x102200ec1030122) (w 0x2cec1d1409187c6 0xdb43ac8772813b 0x153c3a3879914ca 0x2de400b809314e6)) (q (w 0x183c3f583950fe6 0x1af434086110c26 0x174c04e87ef14a2 0x168429485b30bda) (w 0x185c1ac878c813b 0x5ee255817a8207 0x53e3c680bd029d 0x1e0c15e84870e15))) (q (q (w 0x2f43c0823f029e 0x17fa05ec6150f1a 0x6c46f414f8afe 0x1e2a0e4c5950f8a) (w 0x39c11f40bd817a 0x90e14d878483f3 0x185c3c68103047d 0x5ee0bd81038f0e)) (q (w 0x7e630c81f90f19 0x8fe081896f047d 0x7e63be81f91751 0x1e0a051c0a314b9) (w 0x90e240847b0486 0x22940bd823f08b1 0x7e41c982430e16 0x2f605e81030972)))) (q (q (q (w 0x29ca081c1050269 0x136c0bdc16912aa 0xc0c2d983431246 0x16cc0bd41f9833e) (w 0xc720bdc2930686 0x2a143f5423f8582 0x5ec1d68aa103f2 0x25a20fcc3030686)) (q (w 0x1fdc3f982438956 0x12443fa860b0c2a 0x1c443f5827f915e 0x14a458e4217842e) (w 0xa6e505882f0fda 0x1fb214ec18b0bd5 0xa74294852f163a 0x1e643b987ef084e))) (q (q (w 0xe6c51380bd046e 0x1fcc2e881f90b62 0x185c30d87f70fea 0x85c13f87eb0c22) (w 0xaf618184fc84ff 0x5745b385110fdd 0x2f41b6830d0fda 0x1fd400b81f90f32)) (q (w 0x15d43fb860b082e 0x2c6c0f384310ee6 0x206c5c087470fb6 0x1fda161c21704fe) (w 0xb0c3f9860f1742 0x85e10b827f1036 0x1fac51a85750e21 0x186430f87f70fea))))) (q (q (q (q (w 0x85c3d5834b0c26 0x182c25587f6842f 0x21d426484910fea 0x12143f583990862) (w 0x85c38b84810fb6 0x185451a87f484ff 0x1fac3ed827f0fe6 0x85c38b84850902)) (q (w 0xdfc51d8746842f 0xd942b7427f86b6 0x12ac2a5842b0c0a 0xb0e2e8852f012a) (w 0x2d2a15ec2bd0179 0xd5606283238666 0xd6c1bf87590e8d 0x1344286804486b3))) (q (q (w 0x2f21b5c5bb0a8a 0x121438b43819252 0xd420fcc1f9071f 0x17da1a8c217033e) (w 0x49c250823b0096 0x1904325884b1696 0x19ec33f8399113a 0x3bc05d8b231196)) (q (w 0xefc04e404b86da 0x25b43ed8399035e 0xb042c387ed0bde 0x12c05e8343110e) (w 0x1ccc0be87bf0fe2 0x1d1c0d086fb0332 0x85c0cf87170326 0x1f6c24880170f32)))) (q (q (q (w 0x2e43fb404b86a2 0x16c424880930096 0x2d2a025c3510fb6 0x27635e8637147a) (w 0x27452883bf08a1 0x3a4568858b0f32 0x14a42a687ef064a 0x20bc049823709ea)) (q (w 0x1fb405e85b110d6 0x1fdc4268a0b0f12 0x206c02587eb0c22 0x17942a9409d8096) (w 0x8dc2a289d9167e 0x12c40d41af8ba2 0x179c59a838e846f 0x16c42e88463053a))) (q (q (w 0x18443fb809d046e 0x2f211dc04b0fd6 0x8ec3b98b1d03f2 0xa74294852f0fda) (w 0x6bc3f785d108c6 0x12c3f586110fee 0x27604e82370b62 0x16c404e839d1489)) (q (w 0x18443fb8217046e 0x1f6a04ec04b0fd6 0x2c0c3cc41af8902 0x1fac30887f7013a) (w 0x22f40d7404b8096 0x183c3fb861b0fd6 0x183c0db87f6813b 0x12c3f9861b0fd6))))))) (q (q (q (q (q (q (w 0x186c4538717013a 0xe4c10b804b0fe6 0x10c4288843a8097 0x14454f8358813b) (w 0x29920dbc3790f32 0x1fbc0db87730a96 0x18543f98399013a 0x3bc1d081a10df6)) (q (w 0x182c3fb83790f32 0x1c5c3f581930e8e 0x1fd41c98617114e 0x6de10b817d0096) (w 0x27410281e50fdd 0x9fc33e83990cae 0x1dcc0d8829f00a2 0x16e411082c70596))) (q (q (w 0x1f6c0db80b706d2 0xdf41bc87990902 0x182c3fb839d073e 0x229c38b86150fe6) (w 0x68437d81990726 0x12c3fa86170fd6 0x2d443fb41b7842e 0x6dc30a87f30c16)) (q (w 0x12c3fa86170fd6 0x7e62188a92836f 0xa8419588450575 0x2e9c41687108443) (w 0x98c16180bd112a 0x68c10084ab117a 0x27f452182c5052a 0x2d441b28a790afa)))) (q (q (q (w 0x184c3fb86190fea 0x1eac30f87eb0696 0x88211bc217036e 0x4341854221818a) (w 0x2f411b82f700aa 0x290c3cc87330442 0x29e42be85bf13fa 0xd9445e87db0956)) (q (w 0x5f41388b5106b6 0xb0c3f685a1042e 0x187c3f586130fee 0xd2c3d586190fea) (w 0x4cc1854055836e 0x29e40d882f7059e 0x2b4c29489f90152 0xb0c3f685d110c2))) (q (q (w 0xb4c2d982450fde 0xa9c0da40a98ee6 0x16a410180f301ee 0x1adc32a82db05aa) (w 0x1a143438689103e 0xc94474839704a6 0x1efc3f887470152 0x1fb426787ab02fa)) (q (w 0x1fbc3b981e50586 0xb145a84133848a 0x36c22941b594f6 0x135c3ac83bf0e2e) (w 0x1a1c294881f0d6e 0xe5c24887a50d0a 0x2a409983250fb6 0x133c2d0817d0ee6))))) (q (q (q (q (w 0x1fb410b82450fde 0x6d43a3835d0586 0x18643fa861f0fd6 0x1eac1a586130fee) (w 0x2ac43fb40a9836e 0x1fd430f87eb0c26 0x6dc1a587ab0c32 0x152c53287108267)) (q (w 0x1540548133036b 0x184c3fb861f0fd6 0x2a60db87ab0696 0x1fdc30f81b50fd5) (w 0x6dc1a587ab0c26 0x1f6a099c44900aa 0x1fac09981b59562 0x1fdc30c87f50c3e))) (q (q (w 0x6dc3d5834b0c26 0x1c5c24081b48267 0x1dcc13c86fb033a 0x2f410b80a90266) (w 0x18643fa861f0fd6 0xd2c3d586130fee 0x23a456940a9836e 0x1e6456888a30a9a)) (q (w 0x2f42d98a7b0152 0x187c3f5834b042e 0x1fd430987f70ba2 0x2a60db87ab0c32) (w 0x1fac30c8b990fe9 0x1eac30987f70c3e 0x1dca099c1b70696 0x1d1c1ae8b6714ce)))) (q (q (q (w 0x1c4424087170322 0x9143f782c30fda 0x1fac30c87f5042e 0x1eac30987f70c3e) (w 0x2a402a81b70696 0x2d745a841918892 0x6443ed85b10922 0x1fac1a581330f32)) (q (w 0x184c3fb85d10c3e 0x6dc3d586190fea 0x65c53283e08267 0x22f414d86c90ee6) (w 0x1e640c887db0922 0x4cc115854d15a2 0x1fbc02a80a9056a 0x1fdc3fa87eb048a))) (q (q (w 0xd2c30986190c3e 0x15610b81b70f56 0x1c8a054c3430179 0x100a099c01d08f6) (w 0xa449b4191884a 0x4645258a2d059a 0x6763fa82ab0b72 0xbbc439885f1459)) (q (w 0x110c2e2819d136e 0xbd415581330fea 0x1f5a099c5b90f42 0x1214243880108e2) (w 0x1c8c23d87f5033b 0xf2457c41b5803a 0x121c25789370fae 0x110c00e87230b72)))))) (q (q (q (q (q (w 0x88623d87f50407 0x64211bc01d0e46 0xe745ac423b93b6 0x3c5e8823b0592) (w 0x121424388010fae 0xe402182d30b72 0x11ec3fa81150886 0x6d4516801d0e46)) (q (w 0x1fd2021c133046e 0x121423d8801054a 0x1c8a0dac01d0e46 0x8de004801d095e) (w 0x16342cc82af036a 0xabc11b40438086 0x1c8c51682210b32 0x163415241b5803a))) (q (q (w 0x11ec3fa84430406 0x7439184851002 0x1bfc0d088ec8407 0x19fc320812700a2) (w 0xa942e088090eb2 0x5fc1b68203016e 0x1ce43a6881701de 0x2d0c1f3844300ee)) (q (w 0x20043eb87f501be 0x4cc242848708f6 0x10c00e87230ef2 0x12143914043836a) (w 0x20020dac801003a 0x11ec3fa4203890a 0x1ce40da80df0443 0x1f5a06fc01d0e46)))) (q (q (q (w 0x1c8c5ac81b5890e 0x1c8c1108203003a 0x6743914237803a 0xdb43ac419d803a) (w 0x19ac03b8809102e 0x2dc22a84bd07be 0x5f43408643024e 0x6ec2fb423b8886)) (q (w 0x14ec3258b150466 0x10c42b7867f0a52 0xc441b686250bf2 0xf6429e8077102e) (w 0x203c0f289d31442 0x6ee50188050f92 0x1b1c0dd84331011 0x121c3eb823b0d7a))) (q (q (w 0x3b40d086ff00a2 0x110c0ce8801107a 0xe4c23d87f5090a 0x67600e87230b72) (w 0xf7c25e85050321 0x44c01083c9145a 0x80c00e8723036a 0xea40ce801d0e46)) (q (w 0x4cc06f82370086 0x7439182210ef2 0x17041f280a28043 0x28e18d82308087) (w 0x9d206fc0150f9d 0x5ec1da41338212 0x9bc03f41918686 0x19a0cec2a10d1e))))) (q (q (q (q (w 0x794254405180a2 0x77c12b805080cf 0x3410285250472 0x2c743ae875b017e) (w 0x360f282a10372 0x14615080bf0ead 0x2c62033c2a100cd 0x1ffc3f283110922)) (q (w 0x11ec24284810fe6 0x1db43f240bf8faa 0x2fc23d84810fe6 0x124c26240bf8faa) (w 0x182c40941b58332 0x34457581348377 0x77e1f482e881a3 0xfd43b6847d0fc9))) (q (q (w 0x1f5428480150fe6 0x16c5d083108407 0x1c840cf84750fe6 0x2e843ff42218ffe) (w 0x2e5c24881ba846f 0x1f9411b8815033e 0x80c3ff819f0442 0x2fe3ea80bf0e42)) (q (w 0x24da0ddc3e30801 0xb1a101c5b91642 0x8861a18861142e 0x250211bc5c50641) (w 0x8f211dc9a30772 0xf9455542098412 0xcbc24f423d8a22 0x108a129c4a51632)))) (q (q (q (w 0x14ea12bc3df094a 0x12043f3424d849a 0x6644b7426f8e46 0x94e1ef825284e3) (w 0x9c600b85c504e2 0x6ba13ac47b00a9 0xe0c02a41af88f6 0xa6e1bc8b5084ff)) (q (w 0xa9e1d083a91621 0x10141bb847b131d 0xaee00b829b082e 0x11ec391860b128d) (w 0x12e41698393128a 0xc7c00b80550032 0xf2c15d840300d6 0x9fa15dc29b0862))) (q (q (w 0xb0600b848d0536 0x9c605f82710576 0x1cea15dc27f0919 0xbc405e42c38c16) (w 0x5c0cf897c858b 0xa1417e823a85df 0x15c177860b0e46 0x15e224801705a6)) (q (w 0x14740f3897d0871 0x5c23d80570526 0x2fc02a82c10536 0xf7c4a6405784e2) (w 0xd3408c847083cf 0x202202bc27100ae 0x6bc1d7423b8836 0x9c630587d8835f)))))))) (q (q (q (q (q (q (q (w 0x2d44138428586f2 0x2fc00b87d7050a 0x185c3eb405780ae 0x29ba160c347050b) (w 0xb0417e83ad06f2 0x3a453742c18522 0x1f5c23a87cf0b8a 0x17143e742ef8c2e)) (q (w 0xbbc59a820908ea 0xbbe16088f505fa 0xbc608584750f9d 0xbbc17e82c11785) (w 0x15c3e880bf05e2 0x2cc06f82848583 0x15c16087cd0fa2 0x1c4c24287d081bf))) (q (q (w 0xa0c1a1823e850b 0xbec440423f85ea 0x15c06f82848583 0xa1600e872281bf) (w 0xbbe02b86110b95 0xeb45e689d9161d 0x15bc28b853a85e3 0x1f7217dc4350ae2)) (q (w 0x2a043f5831b88ea 0xbec0d281290216 0x15344dc89150b22 0xcfc4948897074e) (w 0x260c0bb82f10682 0x13f452489b7057e 0xbd440185bf06f2 0x185c00e431f8556)))) (q (q (q (w 0xcac17d81a48657 0x13f452489b702ee 0x29cc19f834105ea 0xf1c494826b066a) (w 0x260c1e34177863e 0xc7c15582f502ee 0x37c1e3831e82ef 0x260a17dc0bf00ae)) (q (w 0xbec1bc82bf05e2 0x15c05f82ef02ee 0x2f415582f501be 0x100c02e800882ef) (w 0xf540d28b0d086a 0x75c299868d15c2 0x2a0c0af8b4505ee 0x5ec11f8a131652))) (q (q (w 0xd0c5298a470322 0xaac0bb85b30506 0x15c05f80bd05ea 0x7c22b415f81be) (w 0x4440db401f8796 0x6da088c1fd0012 0x24940db41198232 0x15bc20e81110232)) (q (w 0x94400f8083086a 0x23d41ba851107ee 0x16442c3836f14e6 0x29cc1ba830916b6) (w 0x125c00a85eb06de 0x7e47a85330bde 0xe7c17081d5042d 0x16442c38015003e))))) (q (q (q (q (w 0x7e47a85330bd6 0x11ca088c4270301 0x5410b411987be 0x4661cf82e10232) (w 0x109c2b784190805 0x9440ec801b0052 0x44408c897702c2 0x161c2c8801f0d1a)) (q (w 0x29cc1ba83090bd6 0x23d429985ef06de 0x4462408718803f 0x44417e82f30d31) (w 0x44600a87dd0fd6 0x126a025c0150095 0x1c5208cc2fd11ae 0x4640b0c48508fa))) (q (q (w 0xdbc53980570222 0x16142d880bf01be 0xad402b801f0b06 0x14cc2f780df02be) (w 0x2d6a00fc0bf11ea 0x29cc299801f0a3a 0xdbc05f80df11ea 0x2200fc37513ca)) (q (w 0x29cc2b741118032 0x166c20e85d30bc2 0xc841ef82df08d2 0x16c42218093084e) (w 0x12043ee41198b8a 0x46638c811902ef 0x134c2e282090c22 0x37c00f82c11652)))) (q (q (q (w 0x46405080bf00ae 0x134c02b85c50412 0x37c594801f0582 0x543f54119817e) (w 0x46608c804a8303 0xa9a08bc5c5022d 0xae45b7800701fe 0xeb41048a730b0e)) (q (w 0xb0408c82fd15ce 0x12a07fc0bf003e 0xeb414886950216 0x1584280411985fa) (w 0x56c1f285ef12da 0x60c0b981a5023a 0x1a5415882b9015a 0xeb414b829114e6))) (q (q (w 0x4762e1851112ee 0x5ce2e1896d1675 0x56c1d8856702b9 0xf942888b290936) (w 0x45c056814682b7 0x2172056ca69092e 0x16042c1850705c6 0xf94056815b0bd6)) (q (w 0x46408e85c30a22 0x2b615c81730096 0x2b60568a730075 0x170c056858f1675) (w 0x37c00f805701fe 0x2e8c19040ad817e 0x1f74221808f0a9e 0x23e2e284850902)))))) (q (q (q (q (q (w 0x3fe38c86110e49 0x7c02b804b011e 0xeb417e80bf050e 0x23e05f801f050e) (w 0x1c6208cc48502ed 0x125c08cc11902c2 0x45c08c411d834a 0x15c047804b023a)) (q (w 0x8bc56683ad05fa 0x37c00f80ad050e 0x10dc004408f817e 0x38458f8a8707be) (w 0x12043ee85b10886 0x121400a87eb0b8a 0x3fc04780df00ae 0x2b414383ad05fa))) (q (q (w 0x23e00f80bf00ae 0x2c5429484270315 0x2ec15b86730d72 0x1dd43fd87350372) (w 0xc942d28313090a 0xf9402540ad8692 0x14442a481f701d6 0x752056c9e5015a)) (q (w 0x12c34f85c50216 0x37c02b80ad01fe 0x57c05f808f003e 0x7c28b8b82803f) (w 0x23c4f2828701be 0x2794143804d017e 0x7e05f80df011e 0x1360dc889d0efd)))) (q (q (q (w 0x58a047c37512f1 0x33c16740ad829a 0x3f409b40cf855e 0x3ac20a840881bf) (w 0x3ae10180bc81c3 0x23b207ec105147d 0x37a07fc93d1382 0x1960c68aef00ca)) (q (w 0x38206fc4251555 0xfa2020c0390082 0x129c12c82ff02f2 0x15fc4f680e481c3) (w 0x24208cc4a7022f 0xf2c57f4091884a 0x51e1a080bc823b 0x28ca0a6c42f0315))) (q (q (w 0x2a3c40e415b8b06 0x110c0b0c5bd0962 0x5ce00a877302c7 0x2daa0bbc77b15be) (w 0x11f43b84179820a 0x12ac3bd417782ee 0x2c2a0c1c1770eea 0x1dd40c184c70922)) (q (w 0x9a43b9418382ee 0x1dd40c1877108ea 0x1dcc17f877b02ee 0x2c2a0c1c77b08ea) (w 0x60c3b8818b82e6 0x120438441838ef6 0x1dd40c1819f031b 0x62c3bd418382ee))))) (q (q (q (q (w 0x1c220c1c1830ee2 0x1dd4121819f090e 0x60c3bb877b02ee 0x67c121418b8ede) (w 0x60c3bb877b03b3 0x6340fbc1770eea 0x8262de82528407 0x5cc104847b0ee5)) (q (w 0x15d40cc82030ee2 0x1ddc0c581f70e12 0x1dec0bb87750306 0x1dcc30580b082e7) (w 0x124456e40b182e6 0x67c0b9818d0ee2 0x2c6058896f1632 0x7d20bbc3df01f9))) (q (q (w 0x1cb20c1ca3710a6 0x14441f7418b87be 0x5cc02d8adc831b 0x1dec073886c83ef) (w 0x80e30c86130ef2 0x1ddc05884870edd 0x5cc0fb860f0e12 0x1daa058c2030ed6)) (q (w 0x1864305817382e6 0x54058877283ef 0x5ca058c1f70ef2 0x2c43ba861f0c22) (w 0x5ce15780bc8163 0xf6a0fbc3030179 0x73405e420385fe 0x7060e080bc839b)))) (q (q (q (w 0x2f210bc2c90179 0xb2c05e422f859a 0x90e19a80bc847f 0x2f2128c33f0179) (w 0xb3c05e40db81b6 0xa0e16380bc84d3 0x2f2071c2b501c5 0x35c05e40c98192)) (q (w 0xa1e2d980bc81af 0x2f2148c5b90179 0xc0405e42978b6e 0xabe18280bc854f) (w 0x2f20e3c1c70179 0xbe405e4215842a 0xaae15580bc8563 0x2f2156c2ad0179))) (q (q (w 0x74405e41cf839e 0x74e15a81d283a3 0x2f20edc2b503b5 0x26dc05e42b9919a) (w 0xb1e4c580bc8583 0x2f2164c9a10179 0x243405e42cb934a 0xb3e49680bc859b)) (q (w 0x2f216fc8e90179 0x23b405e42e1937a 0xbbe15a835685c7 0x2f2178ca310179) (w 0x181c05e42d185a2 0xbd625d80bc85e7 0x2f217bc8370179 0x253c05e42f9909a))))))) (q (q (q (q (q (q (w 0xc0658280bc85f7 0x2f2181c31d0179 0x2c8405e4305959e 0xc4e44380bc8613) (w 0x2f218ecb2d0179 0xad43e2431f8f8e 0xcd655380bc8657 0x2f219fcb4d0179)) (q (w 0xaa405e41ab8356 0x83e10780bc8553 0x2f21a0ca2d0179 0x1ac405e4343896a) (w 0xd2e42880bc868f 0x2f21a6c6d90179 0x261c05e435192c2 0xd664b180bc86af))) (q (q (w 0x2f20a5c14b0179 0x13bc05e43658cbe 0xd4e15a835286d3 0x2f204fc09f0179) (w 0xcc405e436f881e 0x16615a80588663 0x2f20f0c1e10179 0x4bc05e42e585ca)) (q (w 0xdd657c80bc825f 0x2f2144c2890179 0xad412e437787aa 0xafe15f80bc84bb) (w 0x2f2120c2b50481 0x34c05e401d803a 0x72615a81c881a7 0x2f2042c0850179)))) (q (q (q (w 0x64405e4285850a 0x33e06780bc8323 0xca20bdc17b0179 0x8405e42b5856a) (w 0x88611080bc8043 0x2f207fc0ff0179 0xa845b1406580ca 0x79454d8a20817b)) (q (w 0x21841a982de8653 0x100c1eb84e3066e 0xd9c00185050122 0x106421280e1094e) (w 0x9b42de815b13ea 0x2b22048c2e704b2 0x264c30440e1894e 0x2cf42a8851500a6))) (q (q (w 0x11a42ca859108d6 0xb5a029c3e50b82 0x6e415084dd0cf2 0xb5e0cf834682b7) (w 0x75216fc99d0f41 0x220eac2a50236 0x27a403d42a5854a 0x133c1b6815b0e12)) (q (w 0x1c3438287250b4a 0x123c0fa407b8e36 0x182c4f4873b0092 0x19c264817d0162) (w 0x56c05d82c282b7 0x29044f4415b92f6 0x2ec33f87790c82 0x1ce4591817f00ce))))) (q (q (q (q (w 0x56c3a688170e46 0x20141b6818282b7 0x201c3a587370e36 0x28aa0adc2df02b6) (w 0xa4c50c418387ba 0x7d40d184c883eb 0x27a40388215049a 0x43c072815b043e)) (q (w 0x1db421284a501da 0x29c089849307be 0x12440f384710202 0x182c01242159632) (w 0x8426483a5019e 0x112410a82f50616 0x43c08080e502b6 0x1db421284a501da))) (q (q (w 0x44c24981e707be 0x2c642488471014e 0xe940fa8374819f 0x33c11d41138992) (w 0x2c64219876d0922 0x12443b683110886 0x141408840cf9632 0x1ed2088c44d0806)) (q (w 0x1db418840bf817e 0x8ea0adcb190922 0x10cc3b68b190922 0x8449041e78886) (w 0x266c305877900ce 0x44c185402187fe 0x1dec033837504d2 0x10c43d18807004a)))) (q (q (q (w 0xa12010c4490042 0x84392807b0c16 0x102412b83bf0abe 0xfc088840313d2) (w 0x124408d80030072 0x1db421880cf1632 0x11c4076815b0d56 0x16341ef84a501ca)) (q (w 0x79c221807d0b8a 0x44441a80088043 0x1ee1ef80e50886 0x33c58c80211686) (w 0x86252815b0862 0x1294010814500f5 0x56c21880cf1632 0x1ee24087448043))) (q (q (w 0x10cc23884470365 0x8d2067c05b048a 0xa8416c41118472 0x16640b981d48227) (w 0x2da4400415b8b1a 0x8ba0d9c7ad0fa2 0x39410f846b025a 0x15f42c6822e825b)) (q (w 0x79e253849483ab 0x2b207fc1f701fd 0xb62056c22d068a 0x2e5a0f1c1e301ee) (w 0x42409a41f5893e 0x269c1d6421580c2 0x2e3210fc3730462 0x4c017422f8a2e)))))) (q (q (q (q (q (w 0x4e150868f09c2 0x152017c1930661 0x293c1888231802a 0x100c2c585910886) (w 0x14e419d840b0a2e 0x124c40042358792 0x156a11cc32d0dbe 0x10941e8423b8c2e)) (q (w 0x8c211ac235084e 0x1aa2118c2350886 0x2bc29c800900c2 0x28ba11ac5b50462) (w 0x541e842458852 0x2411a818b00aa 0x8c42da80af0a72 0x2bac20542358792))) (q (q (w 0xcb623b80548617 0x2bc28b84270615 0x8c411a85390b6a 0x5424e40af8792) (w 0x1aac02a42318972 0x12440c042318462 0xc2e118849d046b 0x92c0e982110185)) (q (w 0x162458384eb0036 0x10c428b83c90b6a 0x6403a40c38dc2 0x13240e481a116da) (w 0x2bc1e4841703f2 0x74e37084310a2e 0xa3404dc9210135 0x2642b841f98862)))) (q (q (q (w 0x2bc0fc80750992 0x145c2188b41082e 0x8d406181d30792 0x1a9418586e10462) (w 0x640e48b6c8187 0x30c00cc3c900da 0x1aac28b830b0dc2 0x18c370849c80db)) (q (w 0xc120875f056a 0x1b628b80af00da 0x1654222891d01c5 0x16d4036845108a6) (w 0x1b628b80af0792 0xcac004842704bd 0x30e28b83c9088a 0x22071c4270375))) (q (q (w 0x38c0618b6d019a 0x1b61e4851700da 0xf240368019045d 0xa2400440198a2e) (w 0x30e1e4801900db 0x3361b4859505ed 0x3341e480e30185 0x200200cc5170032)) (q (w 0x2202061c50f0a7e 0x60406140cd86e6 0x17602e82448377 0x2c5a0e4c1090641) (w 0x8404841d3894e 0xb4c01081310123 0x11d40db4131824a 0x4c6098804a836f))))) (q (q (q (q (w 0x28d20fcc30f0e29 0x7e400a8717114e 0x7e61c984b9036e 0x2460fc805b0121) (w 0x1fdc23a88c90fd1 0x4c4048872500b6 0x16c4c4809185a6 0xf7c0ae41318096)) (q (w 0xc3421880210a3a 0x164425e846883f3 0x8be2f585ef0b0e 0x1405381d704d1) (w 0x11c412b803f0236 0x14cc0ae815b0abe 0x2a414383df045e 0x1c6c0fc80b116ce))) (q (q (w 0xb4c0988431061a 0xdb40c980210e2a 0x12c02d8b591302 0x1c7201fc0910972) (w 0x2d640c9803f019e 0xfe169804b00b6 0x86429b8bd10759 0x100c03a851d0436)) (q (w 0x2340ab83d7000e 0x57458c85e70516 0x29e010842507be 0x1ea067c0050351) (w 0x49c31e881f1646 0x146c06084090092 0x138c204407b813e 0x1f403d80750806)))) (q (q (q (w 0x55c0538007088e 0x3b40be8199019e 0x11c45ac808d0516 0x17d416983df084a) (w 0x8401f81250122 0xa7430780be800f 0x2c64072822f0bc6 0xf7c21284a516b2)) (q (w 0x1c04883f10726 0xfe1cc80078096 0x1d600384a50731 0x1da402cc05908d5) (w 0x1d42608411007e 0x12445cb8199115e 0x11542218398807f 0x12442d88007007e))) (q (q (w 0x11542088058807f 0x1da422181b50982 0xfc00a8717094a 0xfe24885b1115e) (w 0x1c389847f0e29 0xc1c0584059807e 0x16402d804a80eb 0x1f3203dc48700b3)) (q (w 0xfc02c807b0902 0x11fc19c403f800e 0x1641c287cc80b3 0xb4406d838a80b3) (w 0x16c0cf81b703ee 0x1c19e807b807e 0x1da409782a4811b 0xc4c2c385910096))))))))) (q (q (q (q (q (q (q (q (w 0xe1401f808d0922 0x2b12003c00700f6 0xfe1bc8725002e 0xfe01f89850e45) (w 0x22a2021c5110085 0xf9c57e404b860e 0xbd417b80090712 0x7dc1a180af06de)) (q (w 0x2a424e407b8886 0xc2421e82b9011b 0x7dc54880030566 0xb2c22180db0522) (w 0x1ee02a807b067e 0x51c12181490639 0xb2c14883090012 0x24606d81f702f2))) (q (q (w 0xf457e808d0295 0x2bd409c887d033e 0xcfc06d81f70212 0x2441e7807a807b) (w 0x1ee02a82cb007a 0x200c046c5cd0c01 0xe041ce801d0c16 0x34c0ea80918152)) (q (w 0x7dc09e80290506 0x182c00e409f81ae 0x7dc14180a9014f 0x126c18140c181ae) (w 0x71c305801d0152 0x3060fb82b90182 0x4be14383010441 0x9cc233825b0915)))) (q (q (q (w 0x4c60e686150ffe 0xe041ce85bd0119 0x74098828301a6 0x30440185bd025e) (w 0x4e409e87dd013e 0x2c2046c0d703ee 0x244141409f844e 0xb840e8858d0b26)) (q (w 0x35c0fb813d011a 0x200c1b9852c811b 0x9441c0801d0c16 0xb1c06981d50152) (w 0x35c0fb808d0036 0x24615e855a811b 0x23603d808d00a9 0x30625382fb0c05))) (q (q (w 0x754060847f04e1 0x3044d9801b01a6 0x7400d80d303aa 0x67c16882d7027a) (w 0x1540fb80d7011a 0xaa4004401b80f6 0x8fa046c1f7033e 0x200a060c2870152)) (q (w 0x30400e860b0122 0x7dc00480c902e6 0x24602a801b011a 0x29a06bc2430291) (w 0x2406481730182 0x156a053c01b03ee 0x7840fb81d7019a 0x3341168148819b))))) (q (q (q (q (w 0x8fc14b80a71006 0x244455818f01ae 0x30400e831d0726 0x23400480c902e6) (w 0x6e0fb801b00aa 0x62c204851707ad 0x5b424d8312811b 0x1f4423f87dc8123)) (q (w 0x29c1f38090814f 0x22ac084860b003a 0x4240ef40918726 0x2460488803014f) (w 0x6c04883e70915 0x24603d87dd00aa 0x1802064c6150039 0x183c40140cd81a6))) (q (q (w 0x7dc111848a81a7 0x1ec00d80910fba 0x11fc4d9409180aa 0x11fc3ec40d784e2) (w 0x35a0abc7e90263 0x42409d8505094e 0x67c02d8223003a 0x1ec00d809103ee)) (q (w 0x1ee30b801b80aa 0x4040968a630805 0x11f400d40918212 0x36c01e80ea81af) (w 0x29c400d403d83ee 0x1ec00e80a9007a 0x126a06bc0d700aa 0xf406b82f90c72)))) (q (q (q (w 0x1ec00e82870152 0x6c25c805503ee 0xf630b801c8037 0x2a5a03dca991455) (w 0x164c11f40d78502 0xf418d40eb8afe 0x30417283510036 0x154c2ff40c183ee)) (q (w 0x1e6c19487fa82b7 0x63e30b87f882e7 0x7dc0a583010079 0xa7c29e854502e6) (w 0x63c53983ad06b6 0x87c0e781c10162 0xc0400e80eb055a 0x30415581f70296))) (q (q (w 0x92c0ad81e106a2 0x3ac0a58a73043e 0x30415681e103ee 0x5ce30b87dc82b7) (w 0x7dc075814b043d 0x72060c0c1055a 0x73c097818f8476 0xd440fb814b0182)) (q (w 0x6a060c15b03c2 0x30a097c01d002a 0x304097815b8bae 0xb941c1801a825f) (w 0x7dc168801d0182 0x5400e40c1833e 0xa3c15680c08353 0x7dc0f0812f033e)))))) (q (q (q (q (q (w 0x48c17a81f48183 0x2a400d845d03ee 0x7dc017819f028e 0x2fc05480c8805f) (w 0x4dc017839307e2 0x67c4938af50182 0xc7c438402f83ee 0x94430581f7004a)) (q (w 0xb8c23a80a9003a 0x6c22e82f301fe 0x7dc09b8af50182 0x960fb8065033e) (w 0x1f92032c4750035 0x182c3f482bd0c2a 0x67c06080a9003a 0x21457a80788193))) (q (q (w 0x2160cf81f7087a 0x21400d84750191 0x26ca012c02f004a 0x8440908123041e) (w 0xe02042c25108ba 0x83c1c140c982b2 0x6c22e81f70246 0xecc1b880a9003a)) (q (w 0x4dc04280c90432 0x7dc00d8af5027a 0x67c054801d04a2 0x304017802500ca) (w 0x960cf802506b2 0xdcc2a684630ae1 0x29cc06082510702 0x332017c0c10486)))) (q (q (q (w 0x15bc29d84e503aa 0xe041b9854d08c6 0xbc06080a904a2 0x3041218a7303ee) (w 0xbc054818e805f 0xf2017c0250182 0x56c00e403d8152 0xbc01280c10152)) (q (w 0x1f7400c87d0804b 0x21618d801a805f 0x21401ec03d0181 0xafc46782c0810b) (w 0x7401e855a8193 0x14fa01ec0c10152 0x304054801d127e 0x240a066c0250556))) (q (q (w 0x94429080cd04d6 0x90c53981ab0152 0x2141c0808f07e2 0x57c15581f70182) (w 0xf6012803d0aae 0xf41a680c90185 0x185c01280c10152 0xf606080a9003a)) (q (w 0x23c188835906ad 0xb1415581f70702 0x2a401e8025033e 0x18540d440258182) (w 0x17c058403d8036 0x67c15e827e80bf 0x7422e803d10f6 0x36c032801b002a))))) (q (q (q (q (w 0x5400e8173004a 0x19401280db0036 0x1e6c05287f8803b 0x42411b87a2804b) (w 0x2408482dc807b 0x216298856e80cb 0x23e3b281c90011 0x24c28e8b4501c5)) (q (w 0x8ac0ed80d68127 0x171456140a5803a 0x67c032803d011e 0x1d9400481090276) (w 0x185c24187d6807b 0x18ac0a1844080cb 0x176407981550da2 0x136446583c30bba))) (q (q (w 0x18040d8835b0daa 0x1ffc149853d043a 0x18d430a80b106f6 0x19d401288b10d72) (w 0x133c401866d0ce6 0x1fe430583230666 0x1fec3e889811352 0x49405580651002)) (q (w 0x5f400e82a105a6 0x2bf41ec8883033e 0x16742d885b510be 0x1174224857d0afe) (w 0x4cc016803d0eca 0x42409c80b70276 0x67c25880c2805b 0x2942032c1090276)))) (q (q (q (w 0x1adc36284f907e6 0x1fe433d867d099e 0x774294852f11e2 0x104c2c38047053a) (w 0x1ffc19083ed083e 0x12c4401836d0c1e 0x1fec3e8898100ca 0x4ec0cf8133024a)) (q (w 0x11e00e85a50212 0x11c1fa86110141 0x51401e802d0962 0x2c40528092808f) (w 0xdb430787ff01ea 0x260440187f90186 0x2bc0cf81250ff6 0x16f43088065803a))) (q (q (w 0x1d94441816d15fa 0x23e084813b0272 0x4e4052809307e9 0x220c57e85bd015e) (w 0x62a049c1090eca 0x24c058807f077e 0xa84047880b100e 0x19400e80af016e)) (q (w 0x220c0b68afd0b7a 0x42409d81390eca 0x2bf42de819f0186 0x42409d87651106) (w 0xf4099802d008e 0x1d9401ec009005b 0x7ac2c78b3e808f 0x142a032c5130962))))))) (q (q (q (q (q (q (w 0xde42c784731322 0x295c59f882506fa 0x16ec2a284b107d6 0x11e43f5406580ca) (w 0x1cc025407f80ca 0x1140dc8a608097 0x19ec35b804b0162 0x11ec38c801d1052)) (q (w 0x14442b585290496 0x16ec2a2807f0fa2 0x604400859f13b2 0x3e41be837306b6) (w 0x1943f5837f0e92 0xdaa022c3790f36 0xde402287f903de 0x118c01a404586fa))) (q (q (w 0xaa01ac04513b2 0x1943f580350a22 0x1162a789e4806b 0x2ec26e85790d1d) (w 0x226422b8735077e 0x16ac0dc85b10886 0x1962ca8b3a8097 0x200a03fc4cf0305)) (q (w 0x184c1ec853d05d2 0xb542bc8a2b09ee 0x19ec0f2818106ba 0x1fc0d9408f8d82) (w 0x1bac2de868301d2 0x1d5c1b686211006 0x155c04787ad0036 0x1b0433d81810bae)))) (q (q (q (w 0x54077871901ee 0x200c2de8b00811f 0x6c3ab835b06da 0x6e33d8181002a) (w 0x6c049cbab0f59 0x6e0778719011e 0x200c27b85bd1611 0xb641ad836d0af2)) (q (w 0x7940c0801b05b6 0x200200dc6c10cf6 0x200a047c1810c32 0x16bc42a40a58c26) (w 0x30628e80b08157 0x72064c4b31665 0x169c12a40cd93ae 0x14e258805281af))) (q (q (w 0x45a05ec5ad0179 0x16f408c40e38afa 0xb3405180ea81e7 0x2c2051c5930afe) (w 0xa4c05840eb8386 0x3fe28c80b081ef 0x2c208bc51b0161 0xa540584119854e)) (q (w 0x1c603880b08243 0x2c2039c0730161 0x18c058406980d2 0x48e0e380b080c7) (w 0x2c2097c1cb0161 0x874058413b855e 0x2c611280b08287 0x7f20a3c20103f5))))) (q (q (q (q (w 0x80414c41558402 0x56e100852282b3 0x1e20b9c2010a3d 0x30420340798402) (w 0xac4172418380e6 0xdb4414418b8556 0x1cc0608408831f 0x1bc06380088353)) (q (w 0xbf40ca87630d9e 0x17c016406f8216 0x42c0c7879a818f 0x109c11e418f81da) (w 0x19442e41ab8bb6 0x17042ed81ab0712 0xcec213808c80cb 0xe240658afd0012))) (q (q (w 0x1eb403a802c811b 0x3d40c183d70c26 0x1fec3fc860b1002 0x15f41c4816d00ca) (w 0x17143cd836d0b16 0x6a2016c061011a 0x2f439a408d884e 0x1eb40d983250692)) (q (w 0x2274061860b0c26 0xdb404687570cf6 0x1943fd83f10bea 0x19605787dd09aa) (w 0x1e6c4a6833b03d9 0x1eb2032c51700ca 0x17d40618613003e 0x30a05ec55707e2)))) (q (q (q (w 0x120405b87dd0096 0x19ec35b889d0d1e 0x1cd45d680c28097 0x1f740c281270176) (w 0x1c4240811b0dfa 0x304204804900c6 0x2c8c33f86410096 0x3b438c85f50e92)) (q (w 0x302025c79b0542 0x8f455587fb00ce 0x12c08781150012 0x1fe407680bd0f36) (w 0xd7c028404b8e32 0x2bf40ae400d801a 0x14442e084270096 0x1c642ab800d0ff6))) (q (q (w 0x1fec1f287f90b42 0x1fe42d08557001a 0x1b2006c5db0e32 0x1db43e84051866a) (w 0x11ec24387dd0fd6 0xd43d640678902 0x1b630a86190ffe 0x1eb445580750279)) (q (w 0x35403980bd8c32 0x44a08ac1811002 0x11b40f286bd0d02 0xbf447c411b8ff6) (w 0x44c429862c8307 0x2c740f280f90bbe 0x6b43a481830f36 0x1b43fd86150ffe)))))) (q (q (q (q (q (w 0x45430c87ad1156 0x20043f580af0ff2 0x286a07cc76d0302 0x60440080f9003a) (w 0x3e603387190eda 0x24a08ac01d0125 0x1874455406f80de 0xdcc04080ac8127)) (q (w 0xe2430a88011602 0x2eac3d685bd0202 0x3e440d87ff0126 0x2c02040c0670e32) (w 0x18543ab880106b6 0x9f41038651103e 0x12412786fd0ff6 0x4d406888d900ea))) (q (q (w 0x2b63ff85bd026e 0x1eb405681050101 0x1e6c3ff80931756 0x3e440d811500de) (w 0x29a037c0670e32 0x1c640378a1d07ce 0x1be07c881b00ce 0x206c03783df0119)) (q (w 0x206033871901f2 0x1e6c0b2811b0259 0x145c1df80230052 0x2450e80ed0216) (w 0x51423584090806 0x109c065833b0932 0x3f402980e70962 0x1c6404085bd07be)))) (q (q (q (w 0x1bc07c881b00ce 0xa603480bc8047 0x274c49b83cf0ff1 0xb6c33e86c501c6) (w 0x18141ad802903ca 0x3b41c487fb0f36 0x152c55682ed07b2 0x110c258881d0642)) (q (w 0x2e1c40080d50b7a 0xa63ee87190fd6 0xa43ee8b870781 0xac3f587d108fe) (w 0x8e03387190046 0x28aa014c3df03bd 0x207c45882d908c2 0x584400406f83ca))) (q (q (w 0x23622186190103 0xc82049c3370f59 0x29e54080d90712 0x1fac221808d0126) (w 0x2b62da80230056 0x2f62de802b0fd5 0xfc405e80ad0049 0x24c540402585a6)) (q (w 0x42408d83b90b6a 0xf641f98afd01da 0x1fac221808d004a 0x13cc01180bd0056) (w 0x2cc3cd402587e2 0xfc401587eb004a 0x110c1998080804b 0x9455687fa8103))))) (q (q (q (q (w 0xac3f584430102 0x96011873507e2 0x1db40c0806d1001 0x18b4037866c8127) (w 0x2ada037c4cf0542 0x1bc3cd837908c6 0x185430c87ff0f5a 0x1fec3f580af0ff2)) (q (w 0xccc01287d10126 0x60401187351002 0x9601287d10eda 0x78c33688b100fd) (w 0x24e150862d0d9a 0x24c3cd810b0641 0xfc424486af0d06 0x112409284d50dc6))) (q (q (w 0x24e3fd844308ba 0x24c3fc85b5014d 0x20422185bd004a 0x20cc3a480230e6a) (w 0x2ab2049c80100da 0x39c0ad40a78886 0x9404980a70eda 0x7742c98a5a804b)) (q (w 0xde42df88c511ce 0x1c9c02686c111a2 0x1e6c24e80af0ff2 0x1b43d687fb00de) (w 0x2bc19987f90c32 0x1fac0c0802b1002 0x960118735004a 0xb3c22d815505d5)))) (q (q (q (w 0xac4155818b13c2 0xa4406d801d0b7e 0x1b60738baa809b 0x1eb414880db020e) (w 0x743d6808f003a 0x1f42012c023004a 0x1f7440d847f00a6 0x22741aa4053804a)) (q (w 0xcdc08988010cf6 0x6743fc802901da 0x1f443d6801d018a 0x2002049c7fb03ca) (w 0x1b6049861900da 0x1b43cd810b0051 0x1cd440d847f0fa2 0x14c01287dd0046))) (q (q (w 0x14e01487d0804b 0x112440d847f020a 0x1f74419808e80db 0x23a036c74900da) (w 0xd74319408d811a 0x3b4085879b0de6 0x23c23f8052811f 0x8c39a806d0fba)) (q (w 0x48404f4053811a 0xe241828123034e 0x1f4403980c10052 0x5ac1c9802308fe) (w 0x4ec04687dd00da 0x206c0298bab004a 0x6041e04053811a 0x272454c88f080db)))))))) (q (q (q (q (q (q (w 0xd6c1bc853d0f36 0x91c12583ad0ad6 0x2c404f81db03ba 0x3dc06087fb023a) (w 0x1cc3fc806d006a 0x1fac40d802b015e 0x1eb40128075003a 0x3041db402b80a6)) (q (w 0x217c0ff406d81ee 0x91c4df837a811b 0x22c435c86d507e6 0x23bc3fc866d0ce6) (w 0x50c05881b101fe 0xeb407482ef011a 0x1fec07b85bd0b4a 0x1e6c22187350102))) (q (q (w 0x1f4423f87dd0166 0x9403a802300da 0x1eb400e80350056 0x3ac01e408180a6) (w 0xdcc1be808d0286 0x3dc2de87650102 0x11fc3ee80b30886 0x9403a806d0fa2)) (q (w 0x14c3d680350056 0xe245768afc806b 0x1f74221803500d2 0x9403687d108fe) (w 0xac2de80530f5a 0x242238320806b 0x94034805f0712 0x17fa01ec02b0b7a)))) (q (q (q (w 0x10240148465082a 0xa61ef85910b7a 0x45c24d888f1361 0x1ffc2c885830052) (w 0x1f7423f87d11466 0xf401580250046 0x58c4d84023806a 0xac01a87ff0046)) (q (w 0xf9c01c8afc8047 0xa624387d0804b 0x1c62015c47b0fd5 0x692011c02300ce) (w 0xc4c5a2805d0192 0x241b285870296 0xd619a80a906ee 0x6945e884270d35))) (q (q (w 0x2401a8025113e 0x6440bd8377075a 0x110c01183650152 0x963e88019066a) (w 0x1fac01181250186 0x121c3ff815f08f6 0xd624087dd0f5a 0x2194235810f0011)) (q (w 0x14e01180c2807b 0x8a40008111009d 0x50409f807f0d2e 0x28ac0b8816f0062) (w 0x150432b86c50c96 0x15dc33e867f0d6e 0x3bc0bf86250036 0x1284259874906da))))) (q (q (q (q (w 0x133c3f587fd0f82 0x100a000c1e50b42 0x29441df80510a0a 0x6c29486b7084e) (w 0xf42c387490bd6 0x1cd400083df08d2 0x46402982f10152 0x1e6c3fc85a1006a)) (q (w 0x200c3ff815f0032 0x110c14887ad0046 0x1fac24387d1066a 0x624087dd08f6) (w 0x400dc02301a5 0x10413081468003 0x9408c8b250076 0x1ffc28883e5024a))) (q (q (w 0xcd45348a4b0036 0x1f7423d87eb0f5a 0x1fec24387d10902 0x601180c30002) (w 0x29a41f284270095 0x6409280231006 0x9600084810fba 0x155c011801f0185)) (q (w 0x8c29f401f87e2 0x294435d81268063 0x14a405d818701da 0x15c42b9873507d2) (w 0x1bf40188801175a 0x12403180710012 0x10042048aab077e 0x1fe42d583df084e)))) (q (q (q (w 0x200c00680f70182 0x7c3cd81250046 0x1eb401287fb0032 0x624087dd0002) (w 0x4006c01b0ffd 0x2122000c0290056 0x3200dc07500e6 0xc8200fc7ad003e)) (q (w 0x1f4423f87dd0886 0x1c642e2810b003e 0x16c4061401f8002 0x110c01182b3004b) (w 0x438c847f0fba 0x25418c81488053 0x16345408a91016a 0x21f4190857d0b0e))) (q (q (w 0x3401483890012 0x1f741dc81790886 0x438c87d108fe 0x17e44e440298f5a) (w 0x50c0de81dd0bee 0x1fec23686d501ee 0x1fe42d287fd0f82 0x2240de83268057)) (q (w 0x12840b885f70116 0xac2e083eb065e 0xefc1e78a630ff2 0xdb400e87fd0f82) (w 0x2e3b280090016 0x115c22985b10939 0x7c3cd800d0016 0x26a40be80ed0886)))))) (q (q (q (w 0x4f40cd86fd032a 0x1b1433d86b7113a 0x63c33f864b0cfa 0x5e43a4801d0272) (w 0x1c6423f87dd0772 0x8c40187ad0002 0x5ba005c7d10052 0x5440a984690942)) (q (w 0x18b434785c107d6 0x19fc3fc846d0c96 0x3b41c4818f079e 0x19b41df84430542) (w 0x11b2014c36d0d6a 0x161c2e083a5012a 0x1d400e8321026a 0x41401487488057))) (q (q (w 0x14bc0a680948053 0x1704159846d00f2 0xa4190802b0b0e 0x115c1df800d0d6a) (w 0x2e1439a83b9004a 0x7c3cd88030186 0x8c0058075003a 0x1f4423f87dd0886)) (w 0x9600087190f5a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,123151745286169),(3,139103321989175),(5,67707778899192018427969600),(6,16107962464),(7,1148541614467727495),(8,1333088032240345093),(9,7261984144513478249273217291558953),(10,2072663),(11,139103321989303),(12,132506520821961),(13,497710232108898555647209308190),(14,12953264180),(15,1008924526312685632),(16,123709488275657),(17,17114595424),(18,124527624530035706914668608),(22,22016411002178085537283321577876614477089834704927),(23,8892362090994417172552),(25,314467903544966805623409025044),(31,869299743725125656),(33,8892402627247810994377),(34,1139543212916482237),(35,532378599941109804061609230468),(38,5172638440232069554826180034986025),(42,1753174),(43,1013416031312281672),(44,14228717720),(45,1139534415212847257),(50,328070255406956148186249916932589422551071),(54,1148550409621086248),(55,31133566489225747199598633),(57,110511187370024),(58,106115288473640),(59,1148541614467727558),(61,11474338738489728098345),(62,1108009217821393097),(66,8892402626147359522989),(72,302206469047418984472669723915337593847860),(77,17047716032),(78,9408924972110761763009),(79,8560118009300698333224),(80,139654150996065),(81,1130504673217904692),(82,139653009899585),(85,9335137994716479037636),(87,125908377215129),(88,8560118009300832550952),(92,140202833617071),(95,131948912115776),(96,132506789158952),(97,17047716064),(99,4361245490717571514872702748885032),(100,14429708423),(101,1108003719121936531),(102,7121168376110976245781),(103,819742003801809029),(107,1387177408666705956),(110,139654084345910),(111,1044958822098583685),(112,1148541614467653792),(113,140204176031959),(114,134705074331846),(115,140204713058519),(120,711652309847171095),(121,140204176056535),(122,5132068673491790788065318878486569),(123,132504104607784),(125,109964048392256),(126,118210788843673),(129,7932820615056929751176),(134,1085491220153835665),(139,128108474212392),(143,1013431975909269657),(151,125905155432488),(152,139651399532629),(153,1040449725516685447),(162,122060220342407),(167,1148553161353314526),(171,139652205445246),(172,7084346957107567919145),(174,8560316187478465257670),(176,140204712845522),(179,17047617728),(180,1139543212245393585),(182,138003139313814),(185,1080992019110461481),(187,118210990170265),(196,76473450484245891665862832),(198,9408924972110761762992),(199,6288101639255025869873045133762591),(206,31133566480215799031472148),(212,8892267502764704342056),(215,14363033752),(218,1013431976244813981),(221,139653010866272),(223,131954281480216),(226,31133566345106709893324822),(233,1148541614803312841),(236,1148550411231699097),(243,140202833797280),(244,7261414632851032050481925510873132),(248,1085497266528641200),(249,8892344070555641061533),(257,1148541614467588249),(260,9408974508407456866460),(261,100065759387702),(262,138551887888469),(265,13423018071),(266,7933005263191407755399),(267,9002857885867223318580),(284,76170481055921719178928181),(292,1148541614467260563),(294,138554371768509),(295,1040449724912705683),(297,9298267022367435333788),(300,1148557009174143191),(302,40546078788255499424924815049251389493),(311,138552693424252),(314,1753113),(315,1148541614467752086),(317,76473782561672415852069036),(322,138546787024920),(328,16443416628),(333,1148550411231699127),(347,1387141674136010772),(349,139654889914580),(353,139648446734364),(356,959382182505422900),(367,139654889652278),(371,1148557008301646014),(379,959382182840803380),(383,17114521809),(392,17047716080),(394,124826092160020613624643610),(400,135254360342678),(406,1753185),(407,1108007568553976006),(413,110511187443849),(416,117107988676660),(421,1112492474402897972),(423,118208171532420),(432,1144014365272825887),(433,14227767361),(441,140200686117036),(452,118207768879236),(456,138551887798344),(469,16913400000),(476,117108257235078),(477,123709957922976),(489,954878033323925636),(510,138554572472344),(543,8191322753158112985223),(549,77078282337941882249027756),(551,8892402623949275971726),(565,122060220711062),(567,117661972824128),(568,123709488177302),(582,138552828133500),(593,1052338497703708889209842769924),(609,8892362091551219982469),(630,1148555360443678945),(637,13208364209364596613161),(639,9408924968810615922841),(641,138551887888471),(681,1085498367919513776),(740,999917328065290393),(770,140203706269886),(795,3547445),(811,3481897),(824,160950945671151468505186172948),(827,9335137994716411928752),(848,999917329071923353),(859,3416421),(866,3481959),(870,93997782959210404992327709),(875,15385039458423552778281),(899,16913006705),(904,14363033800),(939,11437445230550093045801),(941,89767428043307229095829545),(950,140202162692297),(1039,3383607),(1042,140203706269907),(1048,1148539965200285846),(1052,9408852905718818726041),(1059,869283249036984350),(1061,1085491220154384585),(1068,2287643992259098345492),(1102,3416373),(1105,1148550411030290604),(1112,3383655),(1114,9335137999664684245200),(1149,1085498367650955437),(1150,9298244511517265133776),(1156,1098995421160185877),(1168,16913006719),(1177,8449545644995674964101),(1179,1098996520874180756),(1185,596759340850327303037004316812),(1197,628941550225369991286610264094),(1208,140204712976606),(1223,139654889406488),(1227,138552693219412),(1228,138551887913032),(1238,1148541614467629206),(1242,17047715953),(1256,1098995421160833093),(1257,1612345298226036774),(1282,132506252460252),(1329,108312969494662),(1356,2941239),(1364,70126110207819738898301060),(1365,1044949476249747589),(1380,123709957939360),(1389,1139536614907035805),(1420,123709823836361),(1427,9408974517204690960609),(1428,9335137994714801250492),(1448,140203907621054),(1452,123709488177312),(1459,31133566480219647456485417),(1472,123708548309145),(1488,140202833682592),(1500,15385471822129722204201),(1515,864796144030818462)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1970206 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x13ec3a483d901f9 0x200c3ab85fb06da 0x438c801d0046 0xa600f879b0f5a) (w 0xc8407e818f0e91 0xa43fd85c107d6 0x200c012881f1162 0x1f74221801d0046)) (q (w 0x1c64005807508fe 0x2e3e887ad0002 0x9600580c90e91 0x5a40a2841d0aa5) (w 0x1d406340298a5e 0x30a015c0030886 0x1b1400987f90052 0x19f444e86b70cae))) (q (q (w 0xdb401587570cf6 0x2c09987fb004a 0x1f4423f87dd0886 0x1e6c00680231006) (w 0x438c801d003e 0x5dc3a4400b8f5a 0x8c40180af005a 0xc3d6801d001a)) (q (w 0x438c800b07ce 0x85405b819c8027 0x1fe401688470036 0x1eb400e80231006) (w 0xc00f879b001a 0x1c64084800b07ce 0x9600987dd0002 0x194014c4b30e91)))) (q (q (q (w 0x1eb400e80231006 0x2c1f3846b001a 0xae00087190212 0x2aa401285110ff5) (w 0x1841f380130056 0x3400087190006 0x109c55540038016 0x93c1f285110012)) (q (w 0x2c00680010e32 0x211c08140138006 0x3dc04f40258e92 0x941b68b6700ea) (w 0x9c53187dd0ff2 0x1ac20383cb079a 0x740118803000a 0x343d680010e32))) (q (q (w 0xc005801f0f36 0x2aa2002c0130ff6 0x3d403a8073008e 0x1943fc860b1002) (w 0x34011880306da 0x1eb400e801f0f36 0x5b400987fb0016 0x32c2be8389088e)) (q (w 0x1c6400180050012 0xe2423580290002 0x160008719000a 0x2dc1dc80330fb9) (w 0x19f400884a2804f 0x941b6875710b2 0x1d6c1028049004e 0x145c0f287f90372))))) (q (q (q (q (w 0x3401188030182 0x1c6400e801f0f36 0xc00587ad0002 0x1d5a008c0130ff6) (w 0x2a644e9402980f6 0x3dc05881dd05aa 0xa84267802900ea 0x33409a402b803a)) (q (w 0x4bc42c8389016e 0x2c404f81dd0362 0xb600e807501ee 0xf341e980450ad1) (w 0x30c0558b290a5e 0xbc0168029099a 0x8c01587f9015e 0x7400f879b001a))) (q (q (w 0xfc43d680010e32 0xf6400987fb0016 0x1fe2015c011000a 0x133426780c30156) (w 0xac03983fb0052 0x7c3cd800d0046 0x1eb40008719003a 0xf6400987fb0016)) (q (w 0x622002c011000a 0x30c594852f02d2 0x2c0118011001a 0x124012400d8f5a) (w 0x6e43ad8027040a 0x6c0f2800d0ff2 0x141b68749020a 0x2c00180130ff6)))) (q (q (q (w 0x8c401801f0f36 0x1eb40008719003a 0x292000c0230376 0x7c2000c0010046) (w 0x39c02a40038822 0xcb40004005802a 0x120c3b687d68017 0x1430b87e70016)) (q (w 0x2e000847d0002 0x282006c3891061 0x2e00086110016 0x186c0058483017d) (w 0x1f52000c0010c3e 0x22005c61d08fe 0x102406f84470072 0x2c03e8471022e))) (q (q (w 0x9642de8419082a 0x15430e8613102a 0x9ea008c001002a 0x4e1c68bd7062e) (w 0x20e400dc481037d 0x26b407281750026 0x440058b5907be 0x174425387e50726)) (q (w 0x2054173825904da 0x5402a861d0c26 0x24cc004400b8002 0x46223843f0676) (w 0x11fc3ea80770036 0xe4c2108419082a 0x184c40a8259094e 0x400a80550c3a)))))) (q (q (q (q (q (w 0x5744b881728037 0x2d640e983df097e 0x2c00d847f0faa 0x440a87e5094e) (w 0x184c30e801500aa 0x55c002c0050017 0x184c098401b8c26 0xe2404c81a2803f)) (q (w 0x11c420480df069e 0x22d4133841915b6 0x10c428b867716b2 0x5402a80010036) (w 0x281200dc00b0726 0x2c6400f4023894a 0x400a80550fd2 0x242012c0050c26))) (q (q (w 0x4ac3d1836116ce 0xfc44ad85c90252 0x9c2408724804f 0x12f4238815d0182) (w 0x1874405802507be 0x7c5ac8431100e 0x184c00587e90036 0x4002801500aa)) (q (w 0x14441f2815c804b 0x6c00f8431004a 0x184c00580050fd2 0x1600a80550002) (w 0x6fc01f80070e19 0x11fc3d3400b8002 0x80c00fc7a90037 0x400a8055000a)))) (q (q (q (w 0x5c3cb402580b2 0x4a013c7a9000e 0x174410188390022 0x10840b082ff04da) (w 0x5d425380e504b2 0x38417383df135a 0x44240800a8023 0xb9c0028027004a)) (q (w 0x39c000801500aa 0x372005c01500aa 0x40b38007002e 0x15402d801a8023) (w 0x40028027002a 0x1204387401380b2 0x5c240870c8037 0x1eba012c00700b6))) (q (q (w 0x2441b684c316ce 0x4a43a087910012 0x5142e481010256 0x12942188b810352) (w 0x6c0008b5908e2 0x4c1ef8011004e 0x2c3dc801500aa 0x10a014c001000a)) (q (w 0x1ec2015c4a50a8e 0x4c01580050052 0x5402a800b0022 0x1401380250002) (w 0x1600a80550002 0x14221816102cd 0x1244011801500aa 0x400a8055000a))))) (q (q (q (q (w 0x1c3424387948017 0x2c003805b002e 0x5402a80050042 0x8341b140058002) (w 0x1e00f80050c32 0x129c4258197093d 0xeac04d800701c2 0x9ba003c001000a)) (q (w 0x2e00380050c32 0x1c005801b0f51 0x123430c846e800f 0xa003c005000e) (w 0x24dc13183cf0a76 0x4a4001cbd7071a 0x5d422186a1001a 0x16f420c85ff0baa))) (q (q (w 0x2c24387228017 0x9dc5a880f30fae 0x8419783ab03ce 0x425385bd000e) (w 0x22005c0050136 0x92435081290006 0x2d440ba8443001e 0x17fc2ea81e704ee)) (q (w 0x129c2de832f0832 0xc243870e8007 0x3cc00586190f4e 0x26c1d580010042) (w 0x53a001c007000a 0x186428140098afa 0x3ec0018055000a 0x1b5a005c00300aa)))) (q (q (q (w 0x19c434380b713a2 0x6e437f8279072e 0x1c8c142810d0472 0x209400480c108f6) (w 0x2d442a58b2706b6 0x12e442584c902fa 0x10c400180550136 0x6430c88050002)) (q (w 0x1c00283ab0016 0x14000809b0956 0x50418a866c801b 0x4619982a301ae) (w 0x18dc36b8909056d 0x4e0dc86c70d82 0x5c42018bb90c91 0x113c0438097006e))) (q (q (w 0x7a41ec845f08c2 0x8cc2e380110026 0x16fc45183870bfe 0xccc0dc806f0f22) (w 0x1edc3d989210e0e 0x13240be87af0f62 0xd6c249872b0862 0x152c004882516a2)) (q (w 0x644258b270182 0x13fc3a08007021a 0xc02a847b0e1e 0x1404d800b0756) (w 0x562004c00d0002 0x14ec227856f04ca 0x1341648bd707f2 0x1c3c27f810d0012))))))) (q (q (q (q (q (w 0x2c9c41280c108f6 0x212c2498b510a96 0x10c400180550136 0xeac00580190002) (w 0x12ac0068007000a 0xe002809b0002 0x13b2003c47900a9 0x14440c688fb0896)) (q (w 0x15142dd800b0862 0x41d5809b0006 0xe4405f4003800a 0x260018393000a) (w 0x1a005c00507f9 0xc4400180010406 0x2a003c009000a 0x1e0048007090e))) (q (q (w 0xd0405c80a30bfd 0x110c197800f0832 0x1812004c4a70b7a 0x36253832f0832) (w 0x4001820300b1 0x974004400f8e22 0xe7c1d080cf010a 0xdfc208854b0406)) (q (w 0x38c0da83bb06e6 0x110c13b832f001a 0xc00084a70b7a 0x84a004c00f000e) (w 0x4001800703b2 0x17fa004c00900aa 0x3604184ab1286 0x4001829b0011)))) (q (q (q (w 0x1415d4009800e 0x144cb87e8801f 0x144cc87d88023 0xdb43ab40138012) (w 0x205c40487a10e9a 0x5e002898e802b 0x10ac08f401b890e 0x8e00282de803f)) (q (w 0xc000801f0035 0x1e0098009000e 0x152004c4790025 0x1c0008009094a) (w 0x1c5d08000800f 0x15c420e8ac88013 0x10c400180c101ee 0x1c00080050622))) (q (q (w 0x45ac800e8027 0x2012007c009000e 0x1ce400a88090d9a 0x202c199806e802b) (w 0x5430582c3100e 0x12b420e88fd0a22 0x2b240f9801900aa 0x8c009800f0042)) (q (w 0xc444da843100ae 0xc00280010012 0x9ba004c00707e2 0xe4c00280bf0c2a) (w 0x240cf800707e2 0x1c03680010006 0x11ec005400f8006 0xc004819f0017))))) (q (q (q (q (w 0x4003802100aa 0xc007806d0027 0x824003400f800e 0xc00080090332) (w 0x240cf81af000a 0x1c6a00ac0010006 0x11ec381871d038a 0x6402b820b01e2)) (q (w 0x4c02a8557013a 0xfc400780150042 0x67c0c98199000e 0x3e00080030012) (w 0x4600b84810021 0xc0008009033e 0x8413a4013801e 0x67c00780170026))) (q (q (w 0x1c00180010012 0x3840cc82528013 0x1c00080050b7a 0x2400e81af0006) (w 0x74008400f8006 0x3e001800f0012 0x154004801d0015 0xc003800f0042)) (q (w 0x164c006400b8002 0xbdc125834b042e 0xa44412853b049a 0x645d081a10332) (w 0x24002856f0956 0x3c00584310006 0x2d42002c001000e 0x2c00180050742)))) (q (q (w 0x23ec00380011742 0x152c5a88373073e 0x1c5d0800b0862 0x5a002c0010006) (w 0x8402a800508f6 0x1c004801d001e 0x10006 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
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
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h60 h64 h81 h103
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u39 := (R u103 Z1958 103)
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
  have good : Claims4 f s1970206 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4139,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z989,(R Z1865 u108 108),(R Z3259 u128 128)⟩,⟨Z290,Z1213,(R u60 (R u44 Z2239 44) 60),Z3579⟩,⟨Z542,Z1431,Z2641,Z3917⟩,⟨Z779,Z1591,(R u121 Z2932 121),Z4038⟩⟩,⟨⟨(R u65 Z67 65),Z1038,(R u103 (R u101 Z2000 101) 103),(R u64 Z3288 64)⟩,⟨Z405,(R u57 Z1239 57),Z2382,Z3706⟩,⟨Z563,(R u85 Z1493 85),(R Z2697 u124 124),Z3936⟩,⟨Z823,Z1640,(R u60 (R u57 Z2948 57) 60),Z4063⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1103 85),Z2086,Z3437⟩,⟨Z475,(R Z1314 u28 28),(R (R Z2482 u108 108) u128 128),Z3786⟩,⟨Z621,Z1538,Z2824,Z3966⟩,⟨Z920,Z1726,(R u121 Z3039 121),Z4085⟩⟩,⟨⟨Z176,(R u85 Z1156 85),(R u44 Z2179 44),Z3521⟩,⟨Z505,Z1373,(R Z2567 u52 52),Z3875⟩,⟨Z712,Z1563,Z2889,Z4001⟩,⟨Z943,(R u103 Z1797 103),Z3192,Z4117⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4152,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R (R Z1015 u28 28) u52 52),(R Z1869 u108 108),Z3263⟩,⟨Z305,Z1218,(R u44 Z2245 44),Z3616⟩,⟨Z547,(R Z1444 u124 124),Z2645,Z3922⟩,⟨Z791,Z1598,(R u121 Z2936 121),Z4042⟩⟩,⟨⟨(R u65 Z71 65),(R u21 (R Z1059 u5 5) 21),(R u103 Z2044 103),Z3321⟩,⟨(R u65 Z437 65),(R u57 Z1251 57),Z2415,Z3718⟩,⟨Z592,Z1507,Z2753,Z3944⟩,⟨(R u21 (R u1 Z836 1) 21),Z1649,(R u57 Z2954 57),Z4068⟩⟩,⟨⟨Z141,(R u85 Z1108 85),Z2117,Z3462⟩,⟨Z488,Z1336,(R (R Z2486 u108 108) u128 128),Z3810⟩,⟨(R (R Z668 u69 69) u109 109),Z1542,Z2839,Z3972⟩,⟨Z924,Z1752,(R u57 Z3106 57),Z4099⟩⟩,⟨⟨Z181,(R u85 Z1166 85),(R Z2217 u108 108),Z3534⟩,⟨Z510,Z1388,Z2586,Z3886⟩,⟨Z723,Z1570,(R Z2906 u128 128),Z4015⟩,⟨Z959,Z1801,(R Z3205 u128 128),Z4123⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4160,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1027,(R u103 (R u101 Z1985 101) 103),(R u64 (R u60 Z3270 60) 64)⟩,⟨(R u103 Z344 103),Z1223,Z2367,Z3635⟩,⟨Z554,(R u21 Z1449 21),Z2679,Z3926⟩,⟨Z810,Z1605,(R u121 Z2940 121),Z4050⟩⟩,⟨⟨(R u1 Z101 1),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2054,Z3328⟩,⟨(R u65 Z449 65),(R u121 Z1274 121),(R u103 Z2425 103),Z3756⟩,⟨Z602,Z1517,Z2792,Z3950⟩,⟨Z883,(R Z1656 u128 128),(R u121 Z2978 121),Z4072⟩⟩,⟨⟨Z158,Z1128,(R Z2164 u108 108),Z3508⟩,⟨Z496,Z1340,(R u121 Z2516 121),Z3833⟩,⟨Z677,Z1547,(R u103 Z2849 103),Z3981⟩,⟨Z929,(R (R Z1759 u97 97) u102 102),(R u121 Z3132 121),Z4105⟩⟩,⟨⟨Z186,Z1182,(R Z2221 u108 108),Z3566⟩,⟨Z522,Z1392,Z2592,Z3895⟩,⟨Z749,Z1582,(R Z2910 u128 128),Z4023⟩,⟨Z970,Z1818,Z3209,Z4127⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1034,(R u103 (R u101 Z1996 101) 103),(R u64 (R u60 Z3277 60) 64)⟩,⟨Z396,Z1229,(R (R Z2376 u102 102) u109 109),Z3661⟩,⟨Z558,(R u85 Z1481 85),Z2686,Z3931⟩,⟨Z819,Z1633,(R u121 Z2944 121),Z4055⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1080 21),Z2064,Z3341⟩,⟨Z465,(R Z1310 u28 28),Z2435,Z3780⟩,⟨(R Z615 u108 108),Z1530,(R (R Z2803 u102 102) u117 117),Z3959⟩,⟨Z898,(R u37 (R u1 Z1672 1) 37),(R u121 Z2982 121),Z4078⟩⟩,⟨⟨Z163,(R u21 Z1133 21),Z2168,Z3514⟩,⟨Z500,(R (R Z1365 u28 28) u59 59),(R Z2563 u52 52),Z3854⟩,⟨Z700,Z1552,(R u64 Z2861 64),Z3993⟩,⟨(R Z933 u81 81),Z1765,(R u64 Z3160 64),Z4113⟩⟩,⟨⟨Z190,Z1199,(R u60 (R u44 Z2231 44) 60),Z3572⟩,⟨Z531,Z1423,(R (R Z2618 u52 52) u59 59),Z3907⟩,⟨Z772,Z1586,(R u57 Z2927 57),Z4032⟩,⟨Z982,Z1847,(R u64 Z3219 64),Z4133⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4140,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1011 u28 28) u52 52),(R Z1866 u108 108),(R Z3260 u128 128)⟩,⟨(R (R Z295 u69 69) u102 102),Z1215,(R u60 (R u44 Z2240 44) 60),Z3589⟩,⟨Z543,Z1432,Z2642,Z3918⟩,⟨Z780,Z1592,(R u121 Z2933 121),Z4039⟩⟩,⟨⟨(R u65 Z68 65),Z1039,(R u103 Z2009 103),Z3317⟩,⟨Z406,(R u57 Z1242 57),Z2401,Z3712⟩,⟨Z564,Z1496,(R Z2698 u124 124),Z3938⟩,⟨Z824,Z1643,(R u60 (R u57 Z2949 57) 60),Z4064⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1104 85),(R u121 Z2093 121),Z3439⟩,⟨Z476,Z1331,(R Z2483 u108 108),Z3787⟩,⟨Z622,Z1539,(R Z2830 u39 39),Z3967⟩,⟨Z921,Z1728,(R u121 Z3040 121),Z4087⟩⟩,⟨⟨Z177,(R u85 Z1157 85),(R Z2196 u59 59),Z3524⟩,⟨Z506,Z1375,Z2579,Z3881⟩,⟨Z718,Z1565,Z2892,Z4003⟩,⟨Z944,(R u103 Z1798 103),Z3194,Z4118⟩⟩⟩,⟨⟨⟨⟨Z35,Z4153,Z35,Z35⟩,Z1018,(R Z1870 u108 108),(R u64 (R u60 Z3265 60) 64)⟩,⟨Z308,Z1219,Z2329,Z3619⟩,⟨Z548,(R Z1445 u124 124),Z2646,Z3923⟩,⟨Z806,Z1599,(R u121 Z2937 121),Z4046⟩⟩,⟨⟨Z87,(R u85 Z1060 85),(R u103 Z2045 103),Z3322⟩,⟨(R u65 Z441 65),(R u121 Z1265 121),(R u103 Z2416 103),Z3721⟩,⟨Z596,Z1512,Z2772,Z3946⟩,⟨(R u21 (R u1 Z842 1) 21),Z1653,(R u57 Z2955 57),Z4069⟩⟩,⟨⟨Z152,(R u85 Z1109 85),Z2142,Z3465⟩,⟨Z489,Z1337,(R (R Z2487 u108 108) u128 128),Z3820⟩,⟨(R (R Z669 u69 69) u109 109),Z1544,(R u103 Z2840 103),Z3973⟩,⟨Z925,Z1753,(R u57 Z3111 57),Z4101⟩⟩,⟨⟨Z182,(R u85 Z1168 85),(R Z2218 u108 108),Z3545⟩,⟨Z511,Z1389,Z2588,Z3887⟩,⟨Z724,Z1571,(R Z2907 u128 128),Z4019⟩,⟨Z967,(R u103 Z1808 103),(R Z3206 u128 128),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4163,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1028,(R u103 (R u101 Z1986 101) 103),(R u64 (R u60 Z3271 60) 64)⟩,⟨(R u103 Z345 103),Z1226,Z2368,Z3639⟩,⟨Z555,(R u21 Z1452 21),Z2680,Z3928⟩,⟨Z813,Z1606,(R u121 Z2941 121),Z4051⟩⟩,⟨⟨(R u1 Z102 1),Z1076,Z2055,Z3331⟩,⟨(R u65 Z450 65),(R u121 Z1277 121),(R u103 Z2426 103),Z3763⟩,⟨Z603,Z1519,Z2794,Z3951⟩,⟨Z894,(R Z1657 u128 128),(R u121 Z2979 121),Z4073⟩⟩,⟨⟨Z159,Z1129,(R Z2165 u108 108),Z3509⟩,⟨Z497,Z1341,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3835⟩,⟨Z683,Z1549,Z2850,Z3983⟩,⟨(R Z930 u81 81),(R (R Z1760 u97 97) u102 102),(R u121 Z3138 121),Z4108⟩⟩,⟨⟨Z187,Z1188,Z2222,Z3568⟩,⟨Z524,Z1393,Z2594,Z3898⟩,⟨Z751,Z1583,(R Z2911 u128 128),Z4024⟩,⟨Z971,(R u44 Z1820 44),(R Z3210 u128 128),Z4129⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1035,(R u103 (R u101 Z1997 101) 103),(R u64 (R u60 Z3281 60) 64)⟩,⟨Z402,Z1231,(R (R Z2377 u102 102) u109 109),Z3663⟩,⟨Z559,(R u85 Z1482 85),Z2689,Z3932⟩,⟨Z820,Z1634,(R u121 Z2945 121),Z4056⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1081 21),(R u57 Z2070 57),Z3351⟩,⟨Z471,(R Z1311 u28 28),Z2463,Z3782⟩,⟨(R Z616 u108 108),Z1533,(R (R Z2804 u102 102) u117 117),Z3960⟩,⟨Z899,(R u37 (R u1 Z1677 1) 37),(R u121 Z3036 121),Z4079⟩⟩,⟨⟨Z172,(R u21 Z1142 21),(R Z2169 u108 108),Z3515⟩,⟨Z501,(R (R Z1366 u28 28) u59 59),(R Z2564 u52 52),Z3861⟩,⟨Z701,Z1553,Z2863,Z3995⟩,⟨(R Z934 u81 81),Z1785,(R u64 Z3162 64),Z4114⟩⟩,⟨⟨Z261,Z1200,(R u60 (R u44 Z2233 44) 60),Z3574⟩,⟨Z532,Z1425,(R (R Z2619 u52 52) u59 59),Z3908⟩,⟨Z775,Z1587,(R (R u57 Z2929 57) u59 59),Z4033⟩,⟨(R Z983 u81 81),Z1848,(R u64 Z3220 64),Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4146,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1013 u28 28) u52 52),Z1867,(R Z3261 u128 128)⟩,⟨(R (R Z298 u69 69) u102 102),Z1216,(R u60 (R u44 Z2242 44) 60),Z3614⟩,⟨Z545,Z1434,Z2643,Z3919⟩,⟨Z782,Z1595,(R u121 Z2934 121),Z4040⟩⟩,⟨⟨(R u65 Z69 65),Z1040,(R u103 Z2042 103),Z3318⟩,⟨(R u1 Z408 1),(R u57 Z1245 57),(R u103 Z2413 103),Z3713⟩,⟨Z565,Z1500,(R u37 (R u21 Z2710 21) 37),Z3939⟩,⟨Z825,Z1644,(R u60 (R u57 Z2950 57) 60),Z4065⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1106 85),(R u121 Z2100 121),Z3456⟩,⟨Z478,Z1334,(R (R Z2484 u108 108) u128 128),Z3789⟩,⟨(R Z665 u69 69),Z1540,Z2837,Z3970⟩,⟨Z922,Z1732,(R u121 Z3041 121),Z4089⟩⟩,⟨⟨Z178,(R u85 Z1158 85),Z2209,Z3525⟩,⟨Z507,Z1384,Z2580,Z3882⟩,⟨Z719,Z1566,Z2895,Z4009⟩,⟨Z945,Z1799,Z3201,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4154,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1019,(R (R u37 (R Z1888 u5 5) 37) u39 39),(R u64 Z3268 64)⟩,⟨(R u103 Z333 103),Z1221,Z2336,Z3620⟩,⟨Z550,(R Z1446 u124 124),Z2674,Z3924⟩,⟨Z808,Z1600,(R u121 Z2938 121),Z4048⟩⟩,⟨⟨Z88,(R u85 Z1062 85),(R u103 Z2046 103),Z3325⟩,⟨(R u65 Z443 65),(R u121 Z1268 121),(R u103 Z2417 103),Z3724⟩,⟨Z597,Z1513,Z2777,Z3947⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1654 u128 128),(R u57 Z2956 57),Z4070⟩⟩,⟨⟨Z153,(R u85 Z1111 85),Z2161,Z3467⟩,⟨Z492,Z1338,Z2488,Z3825⟩,⟨(R (R Z670 u69 69) u109 109),Z1545,Z2841,Z3979⟩,⟨Z926,Z1754,(R u57 Z3112 57),Z4103⟩⟩,⟨⟨Z183,(R u85 Z1170 85),(R Z2219 u108 108),Z3563⟩,⟨Z512,Z1390,Z2589,Z3888⟩,⟨Z745,Z1572,Z2908,Z4020⟩,⟨Z968,(R u103 Z1809 103),(R Z3207 u128 128),Z4125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4164,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1029,(R u103 (R u101 Z1987 101) 103),(R u64 (R u60 Z3275 60) 64)⟩,⟨(R u103 Z346 103),Z1227,Z2371,Z3642⟩,⟨Z556,Z1470,Z2683,Z3929⟩,⟨Z815,(R u64 Z1615 64),(R u121 Z2942 121),Z4053⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1077 21),Z2056,Z3337⟩,⟨Z455,Z1288,Z2427,Z3775⟩,⟨(R Z613 u108 108),Z1527,Z2797,Z3952⟩,⟨Z896,(R Z1658 u128 128),(R u121 Z2980 121),Z4075⟩⟩,⟨⟨Z160,(R u21 Z1130 21),(R Z2166 u108 108),Z3510⟩,⟨Z498,(R (R Z1363 u28 28) u59 59),Z2541,Z3839⟩,⟨Z694,Z1550,(R u103 Z2852 103),Z3985⟩,⟨(R Z931 u81 81),(R (R Z1761 u97 97) u102 102),(R u121 Z3144 121),Z4110⟩⟩,⟨⟨Z188,Z1193,(R u60 (R u44 Z2226 44) 60),Z3569⟩,⟨Z528,Z1421,(R (R Z2615 u52 52) u59 59),Z3901⟩,⟨Z756,Z1584,(R u57 Z2918 57),Z4025⟩,⟨Z979,Z1822,Z3211,Z4131⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1036,(R u103 (R u101 Z1998 101) 103),(R u64 (R u60 Z3282 60) 64)⟩,⟨Z403,Z1232,(R (R Z2379 u102 102) u109 109),Z3665⟩,⟨Z560,(R u85 Z1487 85),Z2692,Z3933⟩,⟨Z821,Z1635,Z2946,Z4059⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1085 21),(R u57 Z2074 57),Z3432⟩,⟨Z472,(R Z1312 u28 28),Z2465,Z3783⟩,⟨(R Z617 u108 108),Z1536,Z2806,Z3961⟩,⟨Z901,(R u37 (R u1 Z1678 1) 37),(R u121 Z3037 121),Z4081⟩⟩,⟨⟨Z174,(R u21 Z1144 21),Z2170,Z3517⟩,⟨Z503,(R Z1367 u59 59),(R Z2565 u52 52),Z3866⟩,⟨Z707,Z1559,(R u64 Z2874 64),Z3997⟩,⟨Z936,(R Z1787 u39 39),(R u64 Z3172 64),Z4115⟩⟩,⟨⟨Z262,Z1201,(R u60 (R u44 Z2235 44) 60),Z3577⟩,⟨Z539,Z1426,(R Z2620 u59 59),Z3909⟩,⟨Z777,Z1588,(R u121 Z2930 121),Z4035⟩,⟨(R Z985 u81 81),Z1851,(R Z3237 u59 59),Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4147,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1014 u28 28) u52 52),(R Z1868 u108 108),(R Z3262 u128 128)⟩,⟨Z300,Z1217,(R u60 (R u44 Z2243 44) 60),Z3615⟩,⟨Z546,Z1437,Z2644,Z3920⟩,⟨Z788,Z1597,(R u121 Z2935 121),Z4041⟩⟩,⟨⟨(R u65 Z70 65),Z1041,(R u103 Z2043 103),Z3319⟩,⟨(R u65 Z434 65),(R u57 Z1248 57),Z2414,Z3715⟩,⟨(R Z586 u28 28),Z1506,(R u37 (R u21 Z2716 21) 37),Z3941⟩,⟨Z827,Z1646,(R u57 Z2953 57),Z4067⟩⟩,⟨⟨Z139,(R u85 Z1107 85),(R u121 Z2106 121),Z3458⟩,⟨Z486,Z1335,(R Z2485 u128 128),Z3792⟩,⟨(R (R Z666 u69 69) u109 109),Z1541,(R u103 Z2838 103),Z3971⟩,⟨Z923,Z1734,Z3105,Z4095⟩⟩,⟨⟨Z180,(R u85 Z1159 85),Z2214,Z3528⟩,⟨Z508,Z1387,Z2583,Z3883⟩,⟨Z720,Z1569,Z2901,Z4013⟩,⟨Z946,Z1800,Z3204,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4158,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1022,(R u37 Z1911 37),(R u64 (R u60 Z3269 60) 64)⟩,⟨(R u103 Z336 103),Z1222,Z2347,Z3632⟩,⟨Z551,Z1447,Z2676,Z3925⟩,⟨Z809,Z1603,(R u121 Z2939 121),Z4049⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1066 85),(R u103 Z2047 103),Z3327⟩,⟨(R u65 Z446 65),(R u121 Z1271 121),Z2418,Z3725⟩,⟨Z599,Z1514,Z2790,Z3949⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1655 u128 128),(R u121 Z2977 121),Z4071⟩⟩,⟨⟨Z155,(R u85 Z1112 85),Z2163,Z3501⟩,⟨Z495,Z1339,(R u57 Z2490 57),Z3830⟩,⟨Z671,Z1546,(R u103 Z2842 103),Z3980⟩,⟨Z927,Z1758,(R u57 Z3124 57),Z4104⟩⟩,⟨⟨Z185,Z1180,(R Z2220 u108 108),Z3564⟩,⟨Z518,Z1391,Z2591,Z3892⟩,⟨Z747,Z1580,(R Z2909 u128 128),Z4022⟩,⟨Z969,Z1811,(R Z3208 u128 128),Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4167,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1031,(R u103 (R u101 Z1995 101) 103),(R u64 (R u60 Z3276 60) 64)⟩,⟨(R Z347 u69 69),Z1228,Z2374,Z3644⟩,⟨Z557,(R u85 Z1475 85),Z2685,Z3930⟩,⟨Z816,(R Z1627 u28 28),(R u121 Z2943 121),Z4054⟩⟩,⟨⟨(R u65 Z115 65),(R u21 Z1078 21),Z2057,Z3339⟩,⟨Z459,(R Z1309 u28 28),(R u103 Z2428 103),Z3776⟩,⟨(R Z614 u108 108),Z1529,(R (R Z2802 u102 102) u117 117),Z3953⟩,⟨Z897,(R u37 (R u1 Z1666 1) 37),(R u121 Z2981 121),Z4077⟩⟩,⟨⟨Z161,(R u21 Z1131 21),(R Z2167 u108 108),Z3512⟩,⟨Z499,(R (R Z1364 u28 28) u59 59),(R Z2562 u52 52),Z3841⟩,⟨Z697,Z1551,Z2859,Z3987⟩,⟨(R Z932 u81 81),(R (R Z1763 u97 97) u102 102),Z3158,Z4112⟩⟩,⟨⟨Z189,Z1194,(R u60 (R u44 Z2229 44) 60),Z3570⟩,⟨Z529,Z1422,(R (R Z2616 u52 52) u59 59),Z3903⟩,⟨Z757,Z1585,(R u57 Z2925 57),Z4030⟩,⟨Z980,Z1845,(R u64 Z3215 64),Z4132⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1037,(R u103 (R u101 Z1999 101) 103),(R u64 (R u60 Z3283 60) 64)⟩,⟨Z404,Z1235,(R (R Z2380 u102 102) u109 109),Z3668⟩,⟨Z561,(R u85 Z1488 85),(R Z2695 u124 124),Z3934⟩,⟨Z822,Z1638,(R u60 (R u57 Z2947 57) 60),Z4061⟩⟩,⟨⟨(R u65 Z125 65),Z1102,(R u57 Z2083 57),Z3433⟩,⟨Z473,Z1313,Z2476,Z3784⟩,⟨Z619,Z1537,Z2811,Z3964⟩,⟨Z903,Z1712,(R u121 Z3038 121),Z4083⟩⟩,⟨⟨Z175,(R u21 Z1145 21),(R u44 Z2175 44),Z3519⟩,⟨Z504,Z1370,Z2566,Z3868⟩,⟨Z710,Z1560,Z2886,Z3999⟩,⟨Z941,(R u103 Z1796 103),(R u64 Z3173 64),Z4116⟩⟩,⟨⟨Z265,Z1206,(R u60 (R u44 Z2237 44) 60),Z3578⟩,⟨Z541,Z1428,Z2627,Z3916⟩,⟨Z778,Z1589,(R u121 Z2931 121),Z4036⟩,⟨(R Z988 u81 81),Z1860,(R Z3258 u128 128),Z4137⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
