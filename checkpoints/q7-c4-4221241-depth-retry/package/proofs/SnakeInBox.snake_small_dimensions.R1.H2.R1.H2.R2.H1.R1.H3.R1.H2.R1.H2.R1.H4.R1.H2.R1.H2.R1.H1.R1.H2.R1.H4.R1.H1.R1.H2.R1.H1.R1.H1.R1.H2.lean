import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2350228 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 4094074909) (lf 3547567) (lf 9518817198302440767492)) (node (lf 99516339626117) (lf 15906513101) (lf 3375485) (lf 99516339626117)) (node (lf 88255274378863047984037892) (lf 9076870068535266394278) (lf 786499) (lf 88255274378863047984037892)) (node (lf 132503030833321) (lf 2056437) (lf 132503030833321) (lf 132503030833321))) (node (node (lf 13221568645) (lf 105015642808479) (lf 3375413) (lf 13221568645)) (node (lf 88520954929301) (lf 132505178546321) (lf 10939990040) (lf 88520954929301)) (node (lf 127004935774343) (lf 128108608430249) (lf 15435874400) (lf 127004935774343)) (node (lf 11363464596172608782356) (lf 7986798647) (lf 11363464596172608782356) (lf 11363464596172608782356))) (node (node (lf 84122371432583) (lf 1859779) (lf 3547567) (lf 84122371432583)) (node (lf 121508719763613) (lf 712729) (lf 12215148598) (lf 121508719763613)) (node (lf 8560118009301034107016) (lf 1957999) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 9076653869361651925158) (lf 1040507) (lf 9076653869361651925158) (lf 9076653869361651925158))) (node (node (lf 7674638256168252850312) (lf 5436416009) (lf 3457383) (lf 7674638256168252850312)) (node (lf 53330676293649) (lf 1585320401457250336) (lf 11274993704) (lf 53330676293649)) (node (lf 4228259887) (lf 13577312604388730732592) (lf 4228259887) (lf 4228259887)) (node (lf 101716973658265) (lf 141304358985951) (lf 101716973658265) (lf 101716973658265)))) (node (node (node (lf 1597573) (lf 1564735) (lf 3522847) (lf 1597573)) (node (lf 47832446984211) (lf 14027448519) (lf 3473789) (lf 47832446984211)) (node (lf 774711505958748292) (lf 62129454243941) (lf 1597547) (lf 774711505958748292)) (node (lf 3691421747) (lf 2056439) (lf 3691421747) (lf 3691421747))) (node (node (lf 13221798021) (lf 1144019321196232862) (lf 3522869) (lf 13221798021)) (node (lf 720660063086346376) (lf 679955) (lf 10201071640) (lf 720660063086346376)) (node (lf 8486285992611741450374) (lf 15638012073) (lf 17046683744) (lf 8486285992611741450374)) (node (lf 6936804533563976614036) (lf 2023607) (lf 6936804533563976614036) (lf 6936804533563976614036))) (node (node (lf 84122371432581) (lf 6778560517) (lf 3424597) (lf 84122371432581)) (node (lf 7010483411371519295630) (lf 794697) (lf 704547) (lf 7010483411371519295630)) (node (lf 1532077) (lf 69826438291535) (lf 1532077) (lf 1532077)) (node (lf 1515577) (lf 25502367852) (lf 1515577) (lf 1515577))) (node (node (lf 7748434236364146507923) (lf 1044949476249747592) (lf 3408241) (lf 7748434236364146507923)) (node (lf 303139) (lf 59930430971941) (lf 12080382004) (lf 303139)) (node (lf 12819226791) (lf 141303419314353) (lf 12819226791) (lf 12819226791)) (node (lf 4228358203) (lf 9445881521099734106334) (lf 4228358203) (lf 4228358203)))) (node (node (node (lf 1335443) (lf 69823350956087) (lf 3375401) (lf 1335443)) (node (lf 84023517438318590189256710) (lf 16040714383) (lf 3408255) (lf 84023517438318590189256710)) (node (lf 30239321546759) (lf 62129454243881) (lf 13422559304) (lf 30239321546759)) (node (lf 12282405043) (lf 2056371) (lf 12282405043) (lf 12282405043))) (node (node (lf 10134560903) (lf 11806208975238779568160) (lf 3473719) (lf 10134560903)) (node (lf 828750302635262088) (lf 6376054867) (lf 139648178307096) (lf 828750302635262088)) (node (lf 89462576903014139050622984) (lf 1007723) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 9002857885867424645268) (lf 17248985273) (lf 9002857885867424645268) (lf 9002857885867424645268))) (node (node (lf 110511187435657) (lf 127007486189767) (lf 3375461) (lf 110511187435657)) (node (lf 1318945) (lf 14832730268) (lf 1335396) (lf 1318945)) (node (lf 1417261) (lf 132507192058031) (lf 1417261) (lf 1417261)) (node (lf 35737953558553) (lf 25502253116) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 3557007381) (lf 1679555) (lf 3539313) (lf 3557007381)) (node (lf 1466531) (lf 13134568224772871192612) (lf 126456051843126) (lf 1466531)) (node (lf 16040452239) (lf 9445818464106941382832) (lf 16040452239) (lf 16040452239)) (node (lf 1548349) (lf 17249067249) (lf 1548349) (lf 1548349)))) (node (node (node (lf 4630585349) (lf 69823216672799) (lf 3162411) (lf 4630585349)) (node (lf 100615985504407) (lf 62128917192721) (lf 10939924496) (lf 100615985504407)) (node (lf 88859811084653856798556166) (lf 16175145191) (lf 1925206) (lf 88859811084653856798556166)) (node (lf 12282388627) (lf 8523800679) (lf 12282388627) (lf 12282388627))) (node (node (lf 13355901063) (lf 1597507) (lf 3440961) (lf 13355901063)) (node (lf 981886983818403986) (lf 5839052823) (lf 10603986974) (lf 981886983818403986)) (node (lf 89464347826477860678582280) (lf 7584194661) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 93696104730989123407855638) (lf 135256306679992) (lf 93696104730989123407855638) (lf 93696104730989123407855638))) (node (node (lf 1171471) (lf 1035941177349128326) (lf 3539301) (lf 1171471)) (node (lf 35736342732817) (lf 69825498701855) (lf 17046986878) (lf 35736342732817)) (node (lf 11879686309) (lf 9372022478413690945710) (lf 11879686309) (lf 11879686309)) (node (lf 12416639157) (lf 14093884496544902398014) (lf 12416639157) (lf 12416639157))) (node (node (lf 99516339626131) (lf 1794243) (lf 3252619) (lf 99516339626131)) (node (lf 55528894308389) (lf 108203214755541699262988326) (lf 1925184) (lf 55528894308389)) (node (lf 35737416572945) (lf 1007667) (lf 35737416572945) (lf 35737416572945)) (node (lf 35738221977629) (lf 3260675) (lf 35738221977629) (lf 35738221977629))))) (node (node (node (node (lf 1106053) (lf 103916399665309) (lf 3383707) (lf 1106053)) (node (lf 810733704834072708) (lf 15906480325) (lf 3391869) (lf 810733704834072708)) (node (lf 99517413531813) (lf 9076843046387410583718) (lf 1597536) (lf 99517413531813)) (node (lf 132503030800529) (lf 2007267) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 11074117765) (lf 140200551833775) (lf 3391797) (lf 11074117765)) (node (lf 101715094462613) (lf 1080978823360118928) (lf 92369177608216) (lf 101715094462613)) (node (lf 127005875364007) (lf 16175145161) (lf 876640) (lf 127005875364007)) (node (lf 11363446580124630417428) (lf 7986667575) (lf 11363446580124630417428) (lf 11363446580124630417428))) (node (node (lf 92919001325703) (lf 1613893) (lf 3244363) (lf 92919001325703)) (node (lf 1302559) (lf 6510272585) (lf 1335360) (lf 1302559)) (node (lf 10994736881380318609442) (lf 69826572574823) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 9076653869361651925142) (lf 1007707) (lf 9076653869361651925142) (lf 9076653869361651925142))) (node (node (lf 1543675923) (lf 1044949476249747652) (lf 3539303) (lf 1543675923)) (node (lf 88521357631641) (lf 6913040483) (lf 11275075624) (lf 88521357631641)) (node (lf 7449485359) (lf 141303419363537) (lf 7449485359) (lf 7449485359)) (node (lf 12416622761) (lf 141304358985919) (lf 12416622761) (lf 12416622761)))) (node (node (node (lf 1204359) (lf 35738356244535) (lf 3309861) (lf 1204359)) (node (lf 30238650327047) (lf 14966989007) (lf 3539325) (lf 30238650327047)) (node (lf 810742502000967812) (lf 57731273498697) (lf 16107724912) (lf 810742502000967812)) (node (lf 3959857203) (lf 2023635) (lf 3959857203) (lf 3959857203))) (node (node (lf 4764803079) (lf 35738356260913) (lf 3359031) (lf 4764803079)) (node (lf 828750302635278484) (lf 680005) (lf 10201251864) (lf 828750302635278484)) (node (lf 8486322024707295297670) (lf 1080992019110232232) (lf 1925220) (lf 8486322024707295297670)) (node (lf 9002857885867424759972) (lf 17114783975) (lf 9002857885867424759972) (lf 9002857885867424759972))) (node (node (lf 92919001325701) (lf 112163408068740) (lf 3318163) (lf 92919001325701)) (node (lf 8191210140627843104910) (lf 794649) (lf 1335382) (lf 8191210140627843104910)) (node (lf 1433763) (lf 69826438291503) (lf 1433763) (lf 1433763)) (node (lf 35737953558581) (lf 208915397443644) (lf 35737953558581) (lf 35737953558581))) (node (node (lf 1220629) (lf 1044949476249731208) (lf 3441009) (lf 1220629)) (node (lf 319523) (lf 13134568226422340206660) (lf 13087719478) (lf 319523)) (node (lf 11745419407) (lf 141303419117745) (lf 11745419407) (lf 11745419407)) (node (lf 8254906427) (lf 9445881521099734106302) (lf 8254906427) (lf 8254906427)))) (node (node (node (lf 1597587) (lf 69823350956079) (lf 3408169) (lf 1597587)) (node (lf 87421443301523) (lf 1712209) (lf 3441023) (lf 87421443301523)) (node (lf 56628540153895) (lf 62129454227529) (lf 786518) (lf 56628540153895)) (node (lf 12550840499) (lf 1859763) (lf 12550840499) (lf 12550840499))) (node (node (lf 11208302727) (lf 11806208975238779502624) (lf 3522871) (lf 11208302727)) (node (lf 1269787) (lf 5839151127) (lf 10469687324) (lf 1269787)) (node (lf 89464347826477860678582308) (lf 1958123) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1499191) (lf 140753999134952) (lf 1499191) (lf 1499191))) (node (node (lf 110512261177481) (lf 113812943986823) (lf 3391845) (lf 110512261177481)) (node (lf 35736342749213) (lf 1826911) (lf 15436374118) (lf 35736342749213)) (node (lf 4094042157) (lf 140203773452463) (lf 4094042157) (lf 4094042157)) (node (lf 35737953542185) (lf 2089087) (lf 35737953542185) (lf 35737953542185))) (node (node (lf 3556941829) (lf 1794253) (lf 3359091) (lf 3556941829)) (node (lf 1859747) (lf 1892455) (lf 1597504) (lf 1859747)) (node (lf 1450033) (lf 1007735) (lf 1450033) (lf 1450033)) (node (lf 35738222026805) (lf 17249059056) (lf 35738222026805) (lf 35738222026805)))) (node (node (node (lf 2483200005) (lf 105015911309471) (lf 3195179) (lf 2483200005)) (node (lf 100615582834823) (lf 101553310987325458780586000) (lf 13087408144) (lf 100615582834823)) (node (lf 100617059377319) (lf 132506789404873) (lf 16107044950) (lf 100617059377319)) (node (lf 1482805) (lf 8523800663) (lf 1482805) (lf 1482805))) (node (node (lf 13356032135) (lf 1614019) (lf 3473729) (lf 13356032135)) (node (lf 10478020867438799962132) (lf 47834326425623) (lf 139648580960286) (lf 10478020867438799962132)) (node (lf 8560118009301034123428) (lf 7584194605) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 93696104703966975552176150) (lf 140753999036600) (lf 93696104703966975552176150) (lf 93696104703966975552176150))) (node (node (lf 927837191354310790) (lf 1646665) (lf 3359079) (lf 927837191354310790)) (node (lf 53328528777233) (lf 69825364451415) (lf 98967321215016) (lf 53328528777233)) (node (lf 12684992677) (lf 1974385) (lf 12684992677) (lf 12684992677)) (node (lf 101717107875993) (lf 14093884496544365527102) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 86321931657349) (lf 1053962173398220994) (lf 3449251) (lf 86321931657349)) (node (lf 55528088969221) (lf 128108608413863) (lf 13423370312) (lf 55528088969221)) (node (lf 62126769446953) (lf 811059) (lf 62126769446953) (lf 62126769446953)) (node (lf 4362575925) (lf 3293443) (lf 4362575925) (lf 4362575925))))) (node (node (node (node (lf 1204357) (lf 103915996946589) (lf 3277079) (lf 1204357)) (node (lf 1237015) (lf 7449747535) (lf 3416479) (lf 1237015)) (node (lf 99517145063557) (lf 9076870067985174806694) (lf 1597540) (lf 99517145063557)) (node (lf 1080961229026328720) (lf 2007251) (lf 1080961229026328720) (lf 1080961229026328720))) (node (node (lf 11074183301) (lf 140200551833759) (lf 3424565) (lf 11074183301)) (node (lf 88520954929289) (lf 712787) (lf 98966247473176) (lf 88520954929289)) (node (lf 127005875298439) (lf 16175145129) (lf 1925216) (lf 127005875298439)) (node (lf 11363464594523139899412) (lf 2089207) (lf 11363464594523139899412) (lf 11363464594523139899412))) (node (node (lf 110511187370119) (lf 6778593349) (lf 3293515) (lf 110511187370119)) (node (lf 86441664369572614550765582) (lf 6510272537) (lf 1335363) (lf 86441664369572614550765582)) (node (lf 1433773) (lf 62129856897103) (lf 1433773) (lf 1433773)) (node (lf 9076626847213796245654) (lf 1007675) (lf 9076626847213796245654) (lf 9076626847213796245654))) (node (node (lf 10134659219) (lf 936859236700815496) (lf 3285391) (lf 10134659219)) (node (lf 88521357598865) (lf 59930430972003) (lf 13087703092) (lf 88521357598865)) (node (lf 7449600047) (lf 141303419363505) (lf 7449600047) (lf 7449600047)) (node (lf 12416622745) (lf 141304358953199) (lf 12416622745) (lf 12416622745)))) (node (node (node (lf 1335431) (lf 35738356211759) (lf 3211559) (lf 1335431)) (node (lf 47832447049751) (lf 14966972615) (lf 3359103) (lf 47832447049751)) (node (lf 1368103) (lf 57731273498665) (lf 17047249022) (lf 1368103)) (node (lf 3959873587) (lf 2023603) (lf 3959873587) (lf 3959873587))) (node (node (lf 2617434119) (lf 35738356228145) (lf 3408183) (lf 2617434119)) (node (lf 828746454143238280) (lf 565269) (lf 10201333784) (lf 828746454143238280)) (node (lf 1384489) (lf 893035) (lf 1384489) (lf 1384489)) (node (lf 9002857885867424759956) (lf 17114783927) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 110511187370117) (lf 1630279) (lf 3490145) (lf 110511187370117)) (node (lf 8191210140627843072142) (lf 9224371956933029675162) (lf 786467) (lf 8191210140627843072142)) (node (lf 1532067) (lf 140203907735783) (lf 1532067) (lf 1532067)) (node (lf 31339772813353) (lf 25502367804) (lf 31339772813353) (lf 31339772813353))) (node (node (lf 3556941843) (lf 12175328519692063703106) (lf 3457393) (lf 3556941843)) (node (lf 1351843) (lf 13134568226422340206628) (lf 12214517814) (lf 1351843)) (node (lf 16040452263) (lf 9445818464107210014896) (lf 16040452263) (lf 16040452263)) (node (lf 12819341499) (lf 9445881521099733975230) (lf 12819341499) (lf 12819341499)))) (node (node (node (lf 873787397950718084) (lf 69823350956063) (lf 3457321) (lf 873787397950718084)) (node (lf 100615582834835) (lf 62128917192777) (lf 3473791) (lf 100615582834835)) (node (lf 56628540203047) (lf 62129454227497) (lf 819286) (lf 56628540203047)) (node (lf 12148170899) (lf 9224480056518695862450) (lf 12148170899) (lf 12148170899))) (node (node (lf 13355786375) (lf 11806208975238511067168) (lf 3375425) (lf 13355786375)) (node (lf 32437673631771) (lf 6376054855) (lf 10469769244) (lf 32437673631771)) (node (lf 89464347790445215167578120) (lf 2056427) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 93694038668630720082395158) (lf 1153056760913526968) (lf 93694038668630720082395158) (lf 93694038668630720082395158))) (node (node (lf 110512261243017) (lf 127007083520135) (lf 3424613) (lf 110512261243017)) (node (lf 35736342749201) (lf 69825498701911) (lf 1335403) (lf 35736342749201)) (node (lf 7315267629) (lf 8855513644349823500462) (lf 7315267629) (lf 7315267629)) (node (lf 35737953443865) (lf 14093884496544902529118) (lf 35737953443865) (lf 35737953443865))) (node (node (lf 86321931657363) (lf 1695939) (lf 3391859) (lf 86321931657363)) (node (lf 1351717) (lf 108203214782563847118798918) (lf 704576) (lf 1351717)) (node (lf 35737416605737) (lf 974899) (lf 35737416605737) (lf 35737416605737)) (node (lf 4362575931) (lf 3227907) (lf 4362575931) (lf 4362575931)))) (node (node (node (lf 4630683653) (lf 140200551866551) (lf 3244331) (lf 4630683653)) (node (lf 711652314142883974) (lf 132505178595529) (lf 9664380944) (lf 711652314142883974)) (node (lf 100616656707719) (lf 15638257865) (lf 17046683734) (lf 100616656707719)) (node (lf 31339638579221) (lf 8523800631) (lf 31339638579221) (lf 31339638579221))) (node (node (lf 1122313) (lf 1630403) (lf 3506497) (lf 1122313)) (node (lf 103914386186389) (lf 794711) (lf 11275624488) (lf 103914386186389)) (node (lf 8560118005452542083208) (lf 7315693645) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 93696104730989123407757334) (lf 140753864818872) (lf 93696104730989123407757334) (lf 93696104730989123407757334))) (node (node (lf 6493974569610265067656) (lf 4899528773) (lf 3408231) (lf 6493974569610265067656)) (node (lf 53330676293661) (lf 69825364418591) (lf 13087604776) (lf 53330676293661)) (node (lf 11611185293) (lf 13577312605488510992464) (lf 11611185293) (lf 11611185293)) (node (lf 12416639145) (lf 14093884494345342271550) (lf 12416639145) (lf 12416639145))) (node (node (lf 99516339658901) (lf 7315497029) (lf 3187075) (lf 99516339658901)) (node (lf 55528894341157) (lf 131407143297191) (lf 704579) (lf 55528894341157)) (node (lf 62126769446929) (lf 13651140118577370775602) (lf 62126769446929) (lf 62126769446929)) (node (lf 4362575917) (lf 3416479) (lf 4362575917) (lf 4362575917))))) (node (node (node (node (lf 1335429) (lf 103916332482716) (lf 3522845) (lf 1335429)) (node (lf 47832447000599) (lf 7449731143) (lf 3441021) (lf 47832447000599)) (node (lf 99517413499013) (lf 1908841) (lf 15436636262) (lf 99517413499013)) (node (lf 1466419) (lf 2007219) (lf 1466419) (lf 1466419))) (node (node (lf 13221666949) (lf 140200551768223) (lf 3473717) (lf 13221666949)) (node (lf 101715631349909) (lf 745555) (lf 100065759117336) (lf 101715631349909)) (node (lf 6715398561535624495238) (lf 132506789159081) (lf 16107044960) (lf 6715398561535624495238)) (node (lf 11363464596172608667668) (lf 2023655) (lf 11363464596172608667668) (lf 11363464596172608667668))) (node (node (lf 110512261111943) (lf 6778626117) (lf 3178833) (lf 110512261111943)) (node (lf 105014166282395) (lf 5839069209) (lf 13423108168) (lf 105014166282395)) (node (lf 1417379) (lf 62129856897071) (lf 1417379) (lf 1417379)) (node (lf 9076653869361651826838) (lf 1144052309766652090) (lf 9076653869361651826838) (lf 9076653869361651826838))) (node (node (lf 10403094675) (lf 1044945627757707400) (lf 3375473) (lf 10403094675)) (node (lf 88521223381137) (lf 57731139264549) (lf 12080300084) (lf 88521223381137)) (node (lf 11879702695) (lf 141303419314385) (lf 11879702695) (lf 11879702695)) (node (lf 12416524441) (lf 141304358887615) (lf 12416524441) (lf 12416524441)))) (node (node (node (lf 1597575) (lf 35738356211743) (lf 3309863) (lf 1597575)) (node (lf 47832446984199) (lf 16040714439) (lf 3383707) (lf 47832446984199)) (node (lf 30239724216359) (lf 62129454243913) (lf 13422477384) (lf 30239724216359)) (node (lf 3691405331) (lf 2056419) (lf 3691405331) (lf 3691405331))) (node (node (lf 4764917767) (lf 11806208975238779568176) (lf 3424567) (lf 4764917767)) (node (lf 828750302635278472) (lf 186922480205844) (lf 10201366552) (lf 828750302635278472)) (node (lf 26940786663461) (lf 909419) (lf 26940786663461) (lf 26940786663461)) (node (lf 9002839869819446395028) (lf 16577781943) (lf 9002839869819446395028) (lf 9002839869819446395028))) (node (node (lf 92919001391241) (lf 56630687883271) (lf 3514795) (lf 92919001391241)) (node (lf 8191210140077751713934) (lf 14832844956) (lf 1335392) (lf 8191210140077751713934)) (node (lf 1053944579064430754) (lf 132507192058063) (lf 1053944579064430754) (lf 1053944579064430754)) (node (lf 35737953558569) (lf 208915397443644) (lf 35737953558569) (lf 35737953558569))) (node (node (lf 3556974613) (lf 1695949) (lf 3482023) (lf 3556974613)) (node (lf 1368227) (lf 13134550210374361710628) (lf 12214599734) (lf 1368227)) (node (lf 16040583343) (lf 8892402629997261095088) (lf 16040583343) (lf 16040583343)) (node (lf 16845873339) (lf 9408965512754617893054) (lf 16845873339) (lf 16845873339)))) (node (node (node (lf 1409359877) (lf 69823216705591) (lf 3522857) (lf 1409359877)) (node (lf 87421443301511) (lf 62127843385361) (lf 3539327) (lf 87421443301511)) (node (lf 56628540137479) (lf 57731139051561) (lf 15435874390) (lf 56628540137479)) (node (lf 12550856883) (lf 2007221) (lf 12550856883) (lf 12550856883))) (node (node (lf 11208417415) (lf 11806208974138999439392) (lf 3408193) (lf 11208417415)) (node (lf 50029859676187) (lf 6376054807) (lf 10603905054) (lf 50029859676187)) (node (lf 89464347826474012186542088) (lf 1941613) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 93696104730989123407855654) (lf 140753999134904) (lf 93696104730989123407855654) (lf 93696104730989123407855654))) (node (node (lf 86321394720901) (lf 927851487757353094) (lf 3457381) (lf 86321394720901)) (node (lf 53330676293663) (lf 53332690001951) (lf 16107462768) (lf 53330676293663)) (node (lf 7315365933) (lf 9372026984762365821102) (lf 7315365933) (lf 7315365933)) (node (lf 101717107974297) (lf 14093884496544902529086) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 99516071190675) (lf 1794255) (lf 3539315) (lf 99516071190675)) (node (lf 55528357437477) (lf 108203214782563847118798886) (lf 786496) (lf 55528357437477)) (node (lf 62126769446957) (lf 1007715) (lf 62126769446957) (lf 62126769446957)) (node (lf 35738221977645) (lf 3252619) (lf 35738221977645) (lf 35738221977645)))) (node (node (node (lf 11074084997) (lf 140200551866527) (lf 3309867) (lf 11074084997)) (node (lf 1253401) (lf 132505178579145) (lf 9664462864) (lf 1253401)) (node (lf 127005875314855) (lf 15638257833) (lf 819296) (lf 127005875314855)) (node (lf 11363464596172608782372) (lf 7986798679) (lf 11363464596172608782372) (lf 11363464596172608782372))) (node (node (lf 40134926016521) (lf 1728707) (lf 3522881) (lf 40134926016521)) (node (lf 103914654638229) (lf 712777) (lf 12080930868) (lf 103914654638229)) (node (lf 8560118009301034123400) (lf 7315693613) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 7010591510958326464662) (lf 2056315) (lf 7010591510958326464662) (lf 7010591510958326464662))) (node (node (lf 7674638247921714299016) (lf 5436416071) (lf 3424615) (lf 7674638247921714299016)) (node (lf 35736342700049) (lf 140202699612319) (lf 109962437656616) (lf 35736342700049)) (node (lf 3288719399) (lf 13577312605488510992432) (lf 3288719399) (lf 3288719399)) (node (lf 12416639129) (lf 141304358985967) (lf 12416639129) (lf 12416639129))) (node (node (lf 99516071190661) (lf 14027432133) (lf 3219847) (lf 99516071190661)) (node (lf 55528894275589) (lf 9076870068535266394310) (lf 1597526) (lf 55528894275589)) (node (lf 132503030849705) (lf 2023669) (lf 132503030849705) (lf 132503030849705)) (node (lf 4362575901) (lf 3449251) (lf 4362575901) (lf 4362575901))))))
set_option maxRecDepth 65536 in
private def p2350228 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14b6069820f0461 0x6fe0df838d038d 0x6a60d483870361 0x2060408107040a) (w 0xf62083c1910385 0xe7410c81b18782 0x1140268014838f 0x114e24284528433)) (q (w 0x1bc0d0452f88d2 0x123c21545318312 0x14d616c81c68a67 0xf5a29bc4850905) (w 0x6240dc45398686 0x123c246453b811a 0xf6429fc4810a7b 0xf041cd82dd079a))) (q (q (w 0x24c04b80148a83 0x151629b84688a87 0xeea2a3c485086d 0xdf21dec3bd06fe) (w 0x1092239c40308e6 0x14cc210454988f6 0x153611281be8a97 0x70a2a7c3290779)) (q (w 0x10822a8c3ad044a 0x113c22645538806 0x113e2a38422889b 0x136a224c47b0891) (w 0xf6226dc1e503ce 0x123c21a45558422 0x156629984348aaf 0x10e621c8549034d)))) (q (q (q (w 0x14722adc42b036d 0x112c222455d874a 0x11160a1826d083e 0x6b22afc11d0389) (w 0xca41dc4561832a 0x15961d681c28ac7 0x159e133827f04d1 0x53a2b4c4850845)) (q (w 0x155c246421d843a 0x8da2b5c2350aaf 0x38c25c456d889e 0x3b4077813c8adf) (w 0x15ce247845a8ae3 0x138a20fc41f0285 0x48409f457583ce 0x150c25b45778642))) (q (q (w 0x1a22a1c4cb09fe 0x15641184069818e 0x15262a48486818f 0x69a2bcc47b090d) (w 0x15b607c817b0ada 0x146c2bdc33907a1 0x8c4108851d07e2 0xff41ff8437090e)) (q (w 0x6240d08423084a 0x72408f84ed09ea 0x15fe1e083cc8afb 0x13d22c0c3f10a3a) (w 0x121c2c0851b0ada 0x3e40d3842507fe 0x7e40e4857d09c2 0x1ec259851501ba))))) (q (q (q (q (w 0x1ac0f284e709ea 0x14b422781a08adb 0x32425984b703f2 0x15b400a806700ea) (w 0x72403580a3014e 0x139c276818909ea 0x49c0b4816b03ca 0x19e07781e703be)) (q (w 0x2a2051c1790939 0x35c24e854300a2 0x1472053c0d101c2 0x844054c51b07e2) (w 0x32611b823102f6 0x67c296c0f90a29 0x32421b83fd0846 0x1405381890193))) (q (q (w 0x13d427081c903f6 0x79c0ef806709da 0xee41d981e509ce 0xbec16584ab074e) (w 0x322002c23d0076 0x172033c18903f6 0x37424e84b300ae 0x5403380d101c2)) (q (w 0x5ac0b380050432 0x13b409384f509ce 0x79c0ef81e509c2 0x8f41dc83b30392) (w 0xbec01d80ef074e 0xf32002c2cb0956 0x14741ff83c1090e 0x7ec0cf83eb084a)))) (q (q (q (w 0x13d407c818902d2 0xec427084ed024e 0x3bc0e481e703be 0x14541cb84e70702) (w 0xf0419c80a880af 0x8da02ec3cd07a2 0x504058817301a2 0x3d407c84e100aa)) (q (w 0x19e0d0819f00d6 0x5e41b782a10939 0xf405840a782e6 0x29c11b813101a2) (w 0xbc418a83370a36 0x69c03582ad05de 0x13b408f84e101f2 0x434033837b0312))) (q (q (w 0x13b408f84e080cf 0x115403381cb03a6 0xffc2098437084a 0x174241848707fa) (w 0xb8202ec3bd03f6 0x17427a406781b6 0xe5c273851500ae 0xec1d384ab000a)) (q (w 0x1616582fd05f6 0x120202bc2c90a1d 0xe741e681b70a66 0x6da02ec3c10422) (w 0x29e1ce8211018e 0x120a054c2c909bd 0x36e11880c98a8e 0x172002c00500ad)))))) (q (q (q (q (q (w 0x1214209413183f6 0xc540cf81330846 0x1210cc0f902f6 0x10042454005857a) (w 0x11ec21742e1879a 0x11e41fa42f18926 0xffe000841d066f 0x9b400083370885)) (q (w 0xff424183cc84db 0xff60c4819e866f 0x6ba217c37705d9 0x6240db44438322) (w 0xbba241c1cb08f3 0x56c0a7449381f2 0x41c0d781ad0436 0x1e42b044df8322))) (q (q (w 0xc5407c813280f3 0x15860cb814e8a8f 0x8c22b6c0db0799 0x16060d0857d889e) (w 0xf2a29dc3a30a75 0x112424345838192 0xfdc1fa80008b0b 0xfde201855a87eb)) (q (w 0x105a201c1910355 0x100421944178802 0x10a620084288867 0x110a1ffc3ff0285) (w 0x10740a1444383b2 0x156e1bb82ea883b 0x80e1028203029d 0x11b2064c0c907a1)))) (q (q (q (w 0x5ec2a3420588de 0xd84200847088db 0x151e14c8401887e 0x6b22c3c0250359) (w 0x764201415b82b6 0x162e0ec81068b13 0x10522c6c37907b1 0x7fc118458f88de)) (q (w 0x6f41ba81b48b23 0x6f6170843e836b 0xb861e082110ad9 0x15b61c383b10385) (w 0xf322c9c0c70905 0x13d22cac1a106f2 0x10422cbc4e103a6 0x3440584599891e))) (q (q (w 0x15f62be819e8b37 0xf2216bc2d70a39 0x624098459d8672 0x79c02a80b08263) (w 0x16860bc82368b3f 0x10541e5846f0911 0x7ec10c846d06f2 0xe5c1dc42198672)) (q (w 0x14b4270441583ca 0xfac1c083b288db 0x77c0f381268703 0x14a41c081690776) (w 0x139a1c0c03b01de 0x6821ddc4a50582 0x15640da44a58a96 0x144a2acc2350a5b))))) (q (q (q (q (w 0x169625685a38582 0x86428f45a7800a 0xe5c0ec83b48433 0xe9c1c085a68b53) (w 0xbf600282fd05f6 0x13a21c0c0050a51 0x72c2d3c4ad082a 0xe9c08f84ef03a2)) (q (w 0x74600284f705f6 0x138c0ea81d30b4d 0x13dc17d83a703a2 0xe9c20a41d1800a) (w 0x13a22d5c2fb0b4f 0x74408685ab0432 0x1427b83f10a4e 0x4ca10cc2fd0702))) (q (q (w 0x8642d245ab882e 0x15d41dc4219800a 0xbec1d382c1095a 0x12b217dc219000a) (w 0xbec28942c7858e 0x34411842fb800a 0x16be071859e8b5b 0xf422d8c48107a1)) (q (w 0x1ac0d084250af2 0x10ac0dd8085015a 0x43402a85b1091e 0xafc288442b8312) (w 0x74428983a30856 0x864271811f09de 0x149c28f83390762 0xe5c27481fb07e2)))) (q (q (q (w 0xbf41c084f705f6 0x21c289442b800a 0x121c1e583730376 0x1094242847b085a) (w 0x10ac25685310846 0x13a419c81fb0312 0x13bc17d83970a3e 0x74410c84e3023e)) (q (w 0xe041f8852709ee 0x21e002810d05fa 0x74616e821507b1 0x8660ef80990385) (w 0xdb217dc37b05d9 0x1112140c3710502 0x8a205ac0b5016e 0x53a05bc1450292))) (q (q (w 0x15e422a42fd86a6 0x6442c3858886a7 0x64c08481aa86db 0xd2c22241498292) (w 0x11ec23543498692 0xd2e17b845f06be 0xf3a0e3c2dd038d 0x91c19e82af0b0a)) (q (w 0xdee23d8454867b 0x11821c0c5530919 0x166422d43cf88de 0x109619c83ca8847) (w 0xbe2215c46f08ad 0xe3c1f54455849a 0x115e09281c487d7 0x15020f6c1ed0451))))))) (q (q (q (q (q (q (w 0x88c10e445b842a 0x88e0b681c0843b 0x64408381690389 0x8cc2ab83dc88bf) (w 0xb8c17b44618686 0x41c22f81ec88d7 0x56e0ad81ae83db 0x116a230c17b08c1)) (q (w 0x6f4119446f83fe 0x10fe220843e837b 0xd8223dc4970466 0x137c0f6448d852e) (w 0x117e0c881ad08be 0x123e19c80c90465 0x8541e0847b03a1 0x110420444df8736))) (q (q (w 0x14c61e083d68813 0x15aa0e8c3c103a1 0x15422a0c1d1042a 0x4222a9c1910132) (w 0x8e076802302ba 0xd620aec335078d 0x8f412c43358666 0xd56199835484b3)) (q (w 0x92a12bc23d04ad 0x3bc093424b8476 0x4ae077812a824f 0xd5a094c0ef0251) (w 0x3b408443578666 0x42e076810a8213 0x162a1acc3970b11 0xe5c22143c78752)))) (q (q (q (w 0x15ae1d485a88887 0x4620ebc1d70aa5 0x3a408040eb81d6 0x406023857681d3) (w 0x86208cc1d906d9 0xea42b642198752 0x154e1cc853886db 0x7422aac39d0aa9)) (q (w 0x5340a441d18736 0x11861cc84608293 0xd222a0c39b0a81 0xfec0004349865e) (w 0x61fc800087f7 0x50a1fcc4190285 0x11d41be41438836 0xdf623b837c8833))) (q (q (w 0x101a20cc4850831 0x11f41fc44078882 0x50e23f814287f3 0xfea000c4650001) (w 0x9d400a43fb8896 0x8fe11f801484eb 0x5211dc23b0029 0x8e400a441b8a12)) (q (w 0x8f611e80148473 0x52120c2410029 0x9e400a427184e2 0x110626e801484f3) (w 0x52225c5050029 0x13cc00a446589f6 0x11de286801488eb 0x5223ec50b0029))))) (q (q (q (q (w 0x13ac00a447f89fe 0x13762838014890b 0x52275c5030029 0x126c00a44e589ca) (w 0x4e009827a802b 0x9ea004c00904f5 0x135420d400f801e 0x8e6262823884f7)) (q (w 0x462120c0f30481 0x12f42204119872e 0x1106268844a8837 0x11d2225c4c708c9) (w 0x136423b44658986 0x11de26b847c88eb 0x121223ec4cb08fd 0x134c26e447f8982))) (q (q (w 0x126e26784ea890b 0x5225fc4bf09c9 0x7c08440158932 0x8ea24cc1af02b6) (w 0x67a260c09b012a 0x121c214837b05f6 0xc5419c83cb0916 0x2340dc42fb81f2)) (q (w 0xebc18144c3841e 0x56408544c5823e 0x4841908101027a 0x48610e85648203) (w 0xc860be83390919 0xcb40aa827d0889 0x99a246c2ed05de 0x25404d84c1047a)))) (q (q (q (w 0x624252853a8983 0xbb2252c20f0396 0x67c1bb84270856 0xce407c831505f6) (w 0x6aa17dc2fb06f2 0x5260a48193004a 0x8da26ac53707a1 0x5ec19c84dd8192)) (q (w 0xbb41bb83c889cb 0x9b2275c4530a6e 0x6b2136c2a9054e 0xbda0a4c1930292) (w 0xa9e17183430226 0x6e217bc11308d5 0x44c17c44f3831e 0xa9e1ce82a689f7))) (q (q (w 0x24007801308c9 0xb8c1a182f489ff 0xcb419883ca85eb 0x5840b183d6865b) (w 0xbe01782f88663 0x57e0b1815f08d5 0xbaa017c02d005d 0x156c1e5416385c6)) (q (w 0xa6014823a8a07 0x1102282c01b026d 0x141e0048013001e 0x13fa014c0ed0051) (w 0x48c18044f989f2 0x3c23e412386a2 0xd4628c80130012 0xf6e1ee837307b5)))))) (q (q (q (q (q (w 0x15521eec2350aae 0x14cc29e81b906f2 0x14261d082f689ff 0xbaa211c4230271) (w 0xa1c17c450b86a6 0xe84171830d05ee 0x7bc0a442878226 0x36e06d857e8293)) (q (w 0xe5c20181190211 0xf1c0f680b703b2 0xfa41c78300816f 0x7b618c83f1069a) (w 0x141f4838f05fd 0xfc418c81ed069a 0x7be2c1823083db 0xf5a17bc3f70821))) (q (q (w 0x108c17c438f873a 0xc3417183a10226 0xfa614783ee878f 0x6e21fbc3a109f5) (w 0x13fa201c4350a66 0xf0c1e44423873a 0x7f419d84dc8793 0x159c125826683fb)) (q (w 0x108e108842289bb 0xc0c17f816d024d 0x9a40108262824f 0x13fe125826289f7) (w 0xbb4235812f06bd 0xfc41d9446b840a 0x4540db450d874a 0x6ea08ac3a1041a)))) (q (q (q (w 0x21c1804117822e 0x21e1d283d305fe 0xb3a29dc1fb0795 0x6b2139c2d104e6) (w 0x1fc05842cf80fa 0xebc22b42d1809a 0x71401980ac88af 0xce428583d08067)) (q (w 0x124058450b83f6 0x159e15e84e08093 0xfc41de456d89c6 0x15e614c83608aef) (w 0x3942c1c097015d 0xd4c1e840418082 0x2ac01880b086a7 0x6bc0ad81088063))) (q (q (w 0x16161d383b48213 0x161e17f80050601 0x128a2c4c2210431 0x5bc111458b8596) (w 0xde01b81288447 0xbb22ccc397076d 0xbea2d4c2e30612 0x1c40d045b183f6)) (q (w 0x13fe27d84fe8b67 0x11622b1c1e70ac5 0x10a422c45ab8b56 0x16de0f281ac8b6b) (w 0x682286c3230a19 0x8c22dcc4730842 0x5e411a44038806 0x16de1cb85b68b77))))) (q (q (q (q (w 0xeca2dec3c10aa9 0xd721d9c3a70632 0x9aa2dfc2eb0a5e 0x10622e0c24b053a) (w 0x8440dc44198312 0x171618f83b88b87 0x13f628082bd09f9 0x2ba2e3c3d307e5)) (q (w 0xca2e4c09b008a 0x15413540338136 0x173608f81c48b97 0x8601080270159) (w 0x7022e7c055015d 0x1fc0ad45d1875e 0x5c414883548ba7 0x7641d4859882e3))) (q (q (w 0x47404d81c48523 0xf0416a83d48b33 0x133415e84c887ab 0xc0414782568993) (w 0x17561c18300899b 0xee22ebc34d010d 0x118a2ecc3a903ba 0xe0c04344638852)) (q (w 0xfc418c834d076a 0xed618c85d6810f 0x7b2043c3ab010d 0xe9c2c341ed8756) (w 0xa9e18882a68b0f 0x130a17ac30905e9 0xc4c19044c38746 0x40600181008643)))) (q (q (q (w 0x2da0bbc17703f9 0xc3428440b783b2 0xbd61cc82f483fb 0x4021eac39b07a9) (w 0xea405b4047808e 0x99c01384dc816f 0x124e17184928203 0x7a4031802f07fd)) (q (w 0x4cc0d1819f02c2 0x105c21484790376 0x44c1d081890866 0x54c0cf41618992) (w 0x105c21481610266 0x4ca0a9c1130312 0xc340af816505ee 0x57e0fe81130742))) (q (q (w 0x74017806307f5 0x14cc0d182ef0376 0x104c208856908a6 0xe8417184fd0312) (w 0x1324089830d01f2 0x54c00b81a2803b 0xbe27e81890852 0xfec1e182a906f9)) (q (w 0x1164177848d0032 0x4dc099802b005e 0xa1c27e841f003a 0xe84089830d05f2) (w 0x3e40c4815f05c6 0x6626481fd065e 0x9f41e2826d06f9 0xbb40aa80190992)))))))) (q (q (q (q (q (q (q (w 0x13f4017845905de 0x4cc0fe832f050e 0xc3417c81370056 0x7617183a10226) (w 0xae0d185b505dd 0xb3a017c52b0a0d 0x47409e413783c2 0xc04140438086)) (q (w 0x38c05c40038016 0x6ea005c0cd019e 0x122041c089031e 0xb6416b404980fe) (w 0x12dc16a84ba8173 0xf7c1ca40b98172 0x10bc21240cd87ca 0x54e1a985a8819f))) (q (q (w 0xeac182833305f9 0xdfc0ed85cc82ab 0xb4048415f870e 0x8ba048c1b9036e) (w 0x2d20b0c48b087e 0x13241a440b58992 0x6264800082cb 0xfea0c7c4c907e9)) (q (w 0x132420f41e18992 0x9b6264841c83d3 0x50a13ec4c907f1 0x132422241438992) (w 0xaa61ba858c850f 0x17641dc83a709e1 0x78420780ea859f 0xb5e0e9856c85ab)))) (q (q (q (w 0xbde16c82150361 0x129a17ec2950a1d 0x7240f3858100de 0x161c1c185d9059e) (w 0xe641ce8517063e 0xf6c1a082f70736 0x85406b82d90552 0xb5c236857c859f)) (q (w 0xaa417b839b059e 0xb3e06b82d9042a 0xbde19480550281 0x1244182c5370afd) (w 0xcd41b742cf859e 0x3a40f0840a8667 0x24007849a81d3 0x68a19ac5250026))) (q (q (w 0x7c09d41a381f2 0x6c074401f827e 0x1582074c19f0342 0xea40df81c30236) (w 0x1c42ca411b83ba 0x16ca0dfc5370ad2 0xebc2e6434983f2 0x2bc03280b086a7)) (q (w 0xdbe089847880cb 0x621bac3c10a71 0xdbc0cf821702ae 0x14cc2b483990312) (w 0x114c17684110ae6 0xc3417180f90826 0x70401b81c282af 0x85e2d582ec806f))))) (q (q (q (q (w 0xa6a099c1570265 0xe412c4157888e 0xeae227822e8537 0x8bc1edc305086d) (w 0xf7e0fd82110396 0x6ac0d7807d040d 0x146415e85248357 0xfd61c381c087cb)) (q (w 0xc3408980f90265 0xfe612284928267 0xa1a1fdc03b04b1 0xdec23543ff868e) (w 0x120424384890ae6 0x8ac2a9440b85c6 0x119c24a842506be 0x11742b983cf0a6e))) (q (q (w 0x8ae1e083430672 0x1092207c0f9033d 0x924177416182c2 0x4440c742ef81f6) (w 0x23c0c7411184da 0x11e4097819e831f 0x10fc2198429045e 0x2440008404825f)) (q (w 0x90c14982648003 0x101607085ba8123 0x4e21e5c3c50795 0x7e40d3441d82f6) (w 0x75c25c441f81f2 0x7d41e5442f89de 0x496092830283eb 0x11ca00bc0170a09)))) (q (q (q (w 0x7020f5c1b703d6 0x12b21e5c0f101de 0x224279442f885e 0x53e1f2814e888b) (w 0x872101c3e50405 0xf9422f421d87ca 0x4861f28120888f 0x3a004c3e50011)) (q (w 0xf94009400f87ca 0x46e1f2811a8027 0x7aa1f2c18d08e5 0xf141f241eb831a) (w 0x13a4217852887cb 0x117e0bd8360885f 0xfb2233c20d03d1 0x26411285510722))) (q (q (w 0xb8c17643ad875a 0x89e113814e87db 0x67a235c1fb07a1 0x6ba23cc3cd06f2) (w 0x12d2246c0f101da 0x1ec24d44938ade 0x9dc005407580ea 0x86c0a7400b86aa)) (q (w 0x3f40cf407b8442 0x6641a940fd83ee 0x86e198822e83ef 0xc0a0a8c15102c9) (w 0x17120b2c31f099a 0xca428842218752 0xaf41d483970772 0x77415e84e9057e)))))) (q (q (q (q (q (w 0xcc62a2842484ef 0x11fa048c24d0121 0x156c2ce424d8126 0x1256125826a86ab) (w 0xec12c826f0b81 0x4140bf84dd027e 0x4dc0d783f30406 0x4de02a857100fa)) (q (w 0x59c080803b0255 0xca417b813d035e 0x158c1d3838d00aa 0xa2424a44a7872e) (w 0x11c224ac4dd04de 0xaf428844bb887e 0x8440de44c9857e 0x12d427b83c103fe))) (q (q (w 0x2bc06884ef0a52 0xe409f817300aa 0x137424a82590076 0xe9c09b84a7020a) (w 0x1542a7838d074a 0xe5c26483290ac6 0x171209bc277057a 0x40c0a741bd874e)) (q (w 0x80c0d681a90326 0xb0415e84ac8207 0x13a209bc1370353 0xd7a09bc137057a) (w 0x4da101c361050a 0x4dc26d83bb03c6 0x84c10d4137825a 0x6e415b85bc8427)))) (q (q (q (w 0x84419b842d0922 0xa2412c421b8312 0x90c13bc26704d6 0x8841c38352850b) (w 0x90c0218276856f 0x1542d482eb01ea 0x72c10d433785c6 0x86e1e0839b03f6)) (q (w 0x5921ddc48b0afd 0x1ec08d44a7823e 0x93604b824c8237 0x1d219bc3370a41) (w 0x158c05683870abe 0x13360f3851100aa 0x1254144802104d5 0x59c095425984b2))) (q (q (w 0xd5a095c141027a 0xa3c111836507ce 0x1314180801f0ba2 0x7ec22d401f823e) (w 0x10ac244846a8283 0xfc42938339066e 0x12e400f81410a52 0x79c26780990982)) (q (w 0xe0c1d48055026e 0x12b428f85d9070e 0xafc28883290582 0xc12c401f857a) (w 0x57c26680ad0202 0x66c1d485d9003e 0x15419481e7026e 0xb0425682bf0a22))))) (q (q (q (q (w 0x15242354003857a 0x31c261401f8692 0x2c425c80d1041e 0x31e02a81e70b5e) (w 0x129401c8493015d 0x31c035810100ea 0x147c19c801f096a 0x86c29483f10a4e)) (q (w 0xc27781cb0312 0x79c0fd832900aa 0xaf415f84ad0a22 0x13da001c1370582) (w 0x129a001c003057a 0x89410c40c78752 0x5060f3854e826f 0x14420afc3a702c9))) (q (q (w 0xafc15e80030a9e 0xb040f384ac8007 0x8ba001c003057a 0x72c2e141658802) (w 0x5f42bc41678312 0x88e10584668437 0x7212cc1dd056d 0x116422884170ae6)) (q (w 0x62417180f905da 0x7ae29981ea8513 0x131c15bc0550ae1 0xf3c177801c866f) (w 0x10b421884530b1e 0xbbe0c480f905c6 0x4c004800f0895 0x4e177836e8013)))) (q (q (q (w 0xaa2177c30d07d9 0x84405382310aae 0x87e10f8226814f 0x89e0ef8099015d) (w 0x862154c1890691 0x1ee03d814f032e 0xffa0a7c52f08bd 0xeac0d34365868a)) (q (w 0x93604c824c87db 0x20a021c1db0085 0x79c17b40838746 0xffe1d1844485ef) (w 0x173a0b3c39d02cd 0xebc091440183ce 0x11160e581308247 0xdd2115c3090455))) (q (q (w 0xc5c1fc43758732 0xdbe1d0836e862f 0x40a099c1cd0265 0x73400c4103891a) (w 0xcbe19783648033 0xa221b2c48d088d 0x3e400e4289861a 0xfe6188840a803b)) (q (w 0xdba205c1d30b61 0x8040df436f839a 0x760e6801c837f 0xee2100c0e70161) (w 0x2aa223c3a903be 0x15bc04c85c900ea 0x8241f644518972 0x116e2a5836e87db))))))) (q (q (q (q (q (q (w 0x762b9858f0039 0x11740da82b905f1 0x1d2233c39f085a 0x38c2d78401012e) (w 0xbc617881b48803 0xa6e24a829b09b9 0x712081c07d0205 0x882252c0f101de)) (q (w 0xe4262422183ba 0x1312063c31f018e 0x7da253c241047a 0x103a0fbc1db012a) (w 0x62420743ab8756 0x10a400b81a28987 0xa241778459082e 0x44c0c4830d01f2))) (q (q (w 0x3cc1da84d2802f 0x226044818e8513 0xd6135803504c5 0x9b40f08089022d) (w 0x1152044c20b0446 0x16a208bc265021a 0x103a0a7c30d029e 0x3740fc8237089e)) (q (w 0x50c0f9819e831f 0x3ac16a840d01fe 0xffc0dc808f01fa 0x62421984290906) (w 0xc7417f40eb8396 0x43e08781108287 0x15da088c4290775 0xc541af41f9864a)))) (q (q (q (w 0xdfc1fa426d8672 0xcec19c80e885ab 0xbfe1c083d681d3 0x58610883c102c1) (w 0x168219dc1fb059d 0x9fc19940df81be 0x12c253427f84de 0x76c08f813d0086)) (q (w 0x444207404383ee 0xef2025c18903f6 0xe5c0d543338646 0x53407680f1028e) (w 0x6ae1f8833281e3 0x4ec095804f0309 0x3bc076800d028e 0x102c268404f8296))) (q (q (w 0x116c1fe40ed89ae 0xb0c267413b8422 0x12941268228828f 0x11fc1d481df0796) (w 0x52c00680070022 0x12c20d414b829a 0x340038011066e 0x12e26383230396)) (q (w 0x5d40f983cf0031 0xdbc099813b0862 0x12c0f3841b01f2 0x1c00881cb028e) (w 0x3c2099c211001a 0x4cc0a540f183ca 0x12fc265846509b2 0x44003800d01e2))))) (q (q (q (q (w 0x6ac15f844a8267 0x4ee0088007001a 0xcfc1fe84630031 0xe7c009820b03f6) (w 0x12fc00b830d01f2 0x11fc0088007001a 0x7240f381df0836 0x132c23281330276)) (q (w 0x44003800d01e2 0xf0417f83fc8027 0x79c20d80f903f6 0xd3c12b825b0096) (w 0xe6c10881cb0682 0x13640a583030602 0x134c14483a70632 0x119407980ef0026))) (q (q (w 0x3407884bf0996 0x4e2688011000e 0x128407884bf01da 0x34003801108ca) (w 0xca40a3844a8097 0x12c25e81e7009e 0xbcc00984cb0366 0x1c00680110942)) (q (w 0x12f419483368097 0xb0c26384410816 0x12c23f81df099e 0x3c425f84cb08ca) (w 0x135c0088007001a 0xada025c4a10026 0x340af81e7063e 0x106a027c0f301de)))) (q (q (q (w 0x12c269804f01da 0x128407884bf0026 0x34003801108ca 0x1b40398000800f) (w 0x7421340018312 0x1a006c1890842 0xcc41af40118596 0xce418483430782)) (q (w 0x4600884ce8027 0x760c481fb0805 0x13e2025c31d024d 0x9c413a84410816) (w 0xa8a027c01104f2 0x14e131826700a6 0xd6c027841b0652 0x9e4004823d0476))) (q (q (w 0x13e008827104ea 0x8f411d835b00a5 0x9d413c80090652 0xc0a029c01104e2) (w 0x4340898485063a 0x91c197406d8482 0xf3c17580f703fa 0x10b4218845309d6)) (q (w 0x222076c3390472 0x83410b80f701f6 0x20c0db846502f6 0xd441d1823904f6) (w 0x12c242841b00da 0x2402981b3074a 0x8f4138827504f2 0x13e2077c2410022)))))) (q (q (q (q (q (w 0x3b407780f1839e 0xde41bb83c3078a 0x121420d84410672 0x14c0d983a50096) (w 0x9c413a82790012 0x3b61208011047a 0x6341f282bb0375 0x3c404181e103d2)) (q (w 0xbb412780f701f6 0x15cc1bd834705f2 0x120424383f90866 0x3b4171859d0916) (w 0xe94036804b090a 0x106c11e823904f6 0x24220833900a6 0xd441d181b30482))) (q (q (w 0x4413c827104ea 0x12141d3804a80db 0x16742408573054e 0x6cc03684750782) (w 0x1104029841b047a 0x9c413a82790012 0x1612025c2410022 0x1b60a1831d019a)) (q (w 0x2fc05e80cb0139 0x5ac132820700a2 0xdc00a8293028a 0x86c22f85650382) (w 0xedc23283e107c6 0x57403683350836 0xe54029823b0292 0x13c25f81d90322)))) (q (q (q (w 0x9d413c80090752 0x4411e823f04e2 0x3d422183590482 0x57403684850b52) (w 0x12241bd82050292 0xe541df859d090e 0x11fc1d481d90322 0x90422083390096)) (q (w 0x9e4004823f047a 0x12fc008827104ea 0x12fc1cb8053009e 0xc540174009809e) (w 0x9e4029841b0012 0x26008827104ea 0x9e400482bf06a1 0x26008827504e2))) (q (q (w 0x76c1c3837f0b31 0xbe06a8540802b 0xde03b807f08f9 0x12e04a809b08f9) (w 0x13e18e825109fd 0x11e2029c0e10b41 0x15f2036c5690a6e 0xde4212409d83f6)) (q (w 0x10a4244819f017b 0xce42d484590856 0x32e171802a817f 0x3360ff80d9046d) (w 0x692065c0f90195 0x10ac2148489017a 0x2f619c85a908b2 0x16ea06cc2bd0a39))))) (q (q (q (q (w 0xc8425d80d581aa 0x32606480cc81db 0xbd2017c179005d 0xe0c1da40ef8456) (w 0xc240b140f18766 0xfac2c340f38672 0xe0c1dc4127874a 0x6c2099c3a70b0e)) (q (w 0x8441c7413b88f6 0x51615e84e68287 0x172a033c29900cd 0x8442024147864e) (w 0x114c29b85028293 0xce4189835d08d2 0x5360b783568297 0xfa20aec5570461))) (q (q (w 0x4920afc257051a 0x11da092c3af04aa 0x107428d41638012 0x26c22b416b89c2) (w 0x56c090836482df 0xc6c13341218322 0x5d611e823b02c6 0x5a078c3f101e1)) (q (w 0x74c20f4017839a 0x37e0ea80de830b 0x13a0c6c28304fd 0xc34065404f84de) (w 0x5260e781488197 0xeaa090c48d0241 0x74c0c741a583a6 0x3260ff80c8831f)))) (q (q (q (w 0x3aa000c4fd0001 0xe7c04440eb8746 0x7561e084248113 0xd220edc1e30379) (w 0xeda0f4c48b0852 0x57c0aa41f383ca 0x57e0cc821882ab 0x2220fec2490019)) (q (w 0xc741dc4089822a 0x49a103c3a7022b 0xee2093c3f1069a 0x3d40a9420d83b2) (w 0xce40d681af03e2 0x8a6165851282a7 0x13a20bec17d0199 0x47c2ea4145828a))) (q (q (w 0x42a115c31f0bb2 0x4fc09e8159004a 0x961948101000a 0xfdc175809108bd) (w 0xf418882e30672 0x10ac1e7820502d6 0xc44096835b0b1e 0xde42ce40918226)) (q (w 0x2442188489036e 0x24628a83a10226 0x4f4095803b04cd 0x2fc28580f50486) (w 0xca420a814503f6 0x24418484e100aa 0x14540d982f305c6 0x10fc2d640918aba))))))))) (q (q (q (q (q (q (q (q (w 0xf44012848b0b3e 0xbec28984e100aa 0x81c1cb814503f6 0x145419c80910a2e) (w 0xf440f484b28123 0x144c25b80250b5e 0x72c0c48091041e 0x5140f381fb00aa)) (q (w 0x171c1d3831d082a 0xd6c0f3854f0672 0x8d42a3849c804b 0x1452048c0d101ce) (w 0x1142c140bf857a 0x42403b81628217 0x68c0fe80ca8213 0x94c13140cb8312))) (q (q (w 0x5662a4853a8257 0xa3c2a783e70299 0xe0c16a84c50602 0x77418f83a70442) (w 0x31c1a9411f823e 0x8840ee8383070e 0xaf4276411f823e 0x47c0b1c4ef029b)) (q (w 0x5ae0ef84a8823f 0x1dc02584570011 0x149a004c19100fe 0x5aa0d1c51b057a) (w 0x162a0d9c4af0816 0x7a60b181df023e 0x68c162840b0a29 0x7a40b181d9028a)))) (q (q (q (w 0x7f416284f483fb 0x77c0d181e90366 0x6ce0b181d9028a 0xaf40f4c40b09e9) (w 0x47c2b381a3017e 0xe5c10380a8817f 0x7f610380568153 0xa5422f84eb08d1)) (q (w 0x81c221850f01ea 0xc5419c84ab0012 0xaf427a85150596 0x2fc0a283970152) (w 0x68c0b1811f0366 0x114c29b80ce8013 0x98422f40a98672 0x2a42098469026a))) (q (q (w 0x110c0e080f5021a 0x174c03f81f1043a 0xe9c0b781090232 0xce41cb83150022) (w 0x138c0bd81910a3e 0x4542884011858e 0xe5c1d384f70022 0xfcc14840118a26)) (q (w 0x102c27b40118022 0x147c00880bf828a 0x240d1816309c6 0x76405f4011823e) (w 0x2428f84e30022 0x2608f81630346 0xb5c037843901bd 0x1c41f64011825a))))) (q (q (q (q (w 0x114404c84b506da 0xfc4294802f0972 0x12b40ef817905ae 0xbe09681fb0022) (w 0x12b40ef82070666 0xa8424f81fb0022 0x3442a040118a22 0x9c04c80b10972)) (q (w 0x137c25c406f8042 0x5d403280d101ca 0x19602884cf00de 0x1be02880e5044d) (w 0x11bc03080e70969 0x5cc03784b900b6 0x127c028826b00ca 0xbc29481250246))) (q (q (w 0x81c078804f0706 0xc6425681df0666 0x3e4008851105ae 0x240fd84ef0a3e) (w 0x144c1608513025a 0x4627b8513057e 0xa41158363028d 0x6a402181f70282)) (q (w 0xc641d38511008e 0x2428981dd0336 0x4427184cf09de 0x31c1c185d8805f) (w 0xc6412c802f04b6 0x24277801109c6 0x5141cb820c8023 0xe9c2778011005f)))) (q (q (q (w 0xb24008c0090632 0x13e0a680108087 0xc6402781dd0779 0x1b4248405b8012) (w 0x18607c83d503f6 0x19600483190779 0x12bc255806102d5 0x12c40ef81c90946)) (q (w 0x51403281df0596 0xed402d804f0ad6 0x441c185870682 0x241d980090632) (w 0x4415e84f480b7 0x10e021850e80c3 0x10a032c4810afd 0x12aa021c011057a))) (q (q (w 0xc6416582bd088e 0x1b6004804f0022 0x12c055806902bd 0x1a6255847d096e) (w 0x1ac16b846d034d 0x12ac23e806903ee 0x1204214853d07aa 0xcec0fd83cd0916)) (q (w 0xec41c380610782 0xd041cb8145024a 0x16c00883830b0e 0x13c021806d070a) (w 0x12da034c0090632 0xaf40e284ab0132 0x1a427d80050676 0x10c030804f074e)))))) (q (q (q (q (q (w 0xe5c0a283b1070e 0x1b41c1858706c6 0x16c00483190022 0x42002c0110596) (w 0x16c1f8800501b2 0xaf429440058012 0x5ec13640098a3a 0x10e1cb81da8023)) (q (w 0x13e0ff80d3091d 0xce4229853706a9 0x186021814480b7 0x14f418083410285) (w 0x15fc02e8481021a 0x6c0f0405d8782 0x68407e8223011e 0x120c0dd8083033e))) (q (q (w 0x62427e84330852 0x3aa034c3a30396 0xdf421b84910426 0xe8c0c484fd0832) (w 0xf040fd81cb054a 0x5641fe406d8422 0xf0403682e705ca 0xc28f81fb0396)) (q (w 0x14291812d05e6 0x149c0f380870012 0x12b428984f700c2 0x83c06884028007) (w 0x1d425c859f011a 0xce400f84b50802 0x147c0c481cb03f6 0x13240218145008e)))) (q (q (q (w 0x144c27b81e70746 0xe0018005095a 0x143c14a82450295 0x24043851b004a) (w 0x14540e581fb00ba 0x4cc1a083a709ea 0x5140c48383063e 0x79c0de80050086)) (q (w 0x2001c003057a 0x6a42554001805a 0x40b340038006 0xb3c2bf848b0866) (w 0x72c1ce8211088a 0x84427b400183f6 0xc82012c0050012 0x7ca016c17d0976))) (q (q (w 0x102c0a24043872e 0x3c402185270a3e 0x147a023c4e3074e 0x13da02ec5270816) (w 0xc2568025008e 0x7ec17d851e808f 0x1427184f7039e 0x422030c3f10a4e)) (q (w 0x127a036c49b032a 0x12e424980e5005a 0xe4c0c9815480eb 0x126408680810722) (w 0xc4058813900da 0x12d4238807d082e 0x5ec01f802d0642 0x144428f84e30a4e))))) (q (q (q (q (w 0x124020806c807f 0xfe01f849f0083 0xc1c28f851100ea 0xe5c0f28415040e) (w 0xfc42938061028a 0x73c10784b9008e 0x82401284f709c6 0x1c0018005074e)) (q (w 0xc424d4025895a 0x7c403e808100f2 0xa5c0168165096a 0xfc10f8041093e) (w 0x51418a833902f6 0x138c293851f0816 0x13c25a402d8a22 0x124036803100fa))) (q (q (w 0xb425c80ed093e 0x5ec00281cf074e 0x5141cb82070a22 0x3c4293851f0816) (w 0x7fc247402d89c6 0x3b424f80e7096a 0x144401680d100ea 0x102c0a28397040e)) (q (w 0x5ec00281cf0a3e 0xb627180f10a4e 0x51427180f100b9 0x1c27b802d03ca) (w 0x1e0018025095a 0x7ec016c0430289 0xfcc27b84ad074e 0x147a018c00706b6)))) (q (q (q (w 0x73c0bd803102c2 0x13dc002800309c6 0x4ba018c0070012 0xfe1dd8189039e) (w 0x12b41d38415028a 0xe7400184e3004a 0x1c00484f7000a 0x1e01885270632)) (q (w 0x7ec012c4150289 0xc42938319000e 0x1e27b84ad074e 0xc60fd839d007d) (w 0x120c0dc8063021d 0x62427e8373078a 0x10615e8006807f 0x7fc272404389ea))) (q (q (w 0x12602084aa808f 0x7b2027c5b70289 0x10428a405d85be 0x81c17e836080c3) (w 0x10ec1cb81e5040a 0xc5419c8235028a 0x184024817b0816 0x83c00184e1039e)) (q (w 0x1c02180d7000a 0x1d618c85a680db 0x5140c480f90139 0x35c036851b00ea) (w 0x1840248007041e 0x10c00184e1039e 0xa2c1a8406d800a 0x1741a6828106e2))))))) (q (q (q (q (q (q (w 0x240b983f103da 0x1840038031034a 0x1b425b800309c2 0x7ec00281890632) (w 0x49c00440318086 0x1c00282090422 0x92002c3190086 0xe9c18c80050062)) (q (w 0x7940fe40058092 0x146c2058145072e 0x1c00184e1000a 0x10403080490086) (w 0x160e7856c8007 0x11ac1e6803f01d1 0x27400d84fd02ee 0x10d429981890b02))) (q (q (w 0x10dc29b832d0ad2 0x18c04581fb0462 0x6240fd820f0b02 0xb2c001400781ae) (w 0x12ca001c0030b46 0x752004c4f503fe 0xc24285401b8a7e 0xce426a403185c6)) (q (w 0x12541fd84dc807f 0xc17b813f020a 0x10602a81e30652 0xae12480ff0055) (w 0x512021c1530289 0x6540a2404980fa 0xce0ef803280bb 0x512030c1190289)))) (q (q (q (w 0x6bc0a2406383ca 0x1d6083814480db 0x51203cc1ad0289 0x1fc0a2407780ee) (w 0x1fe1cb814480fb 0x512040c1050289 0x110c0a240878322 0x2360eb81448117)) (q (w 0x512047c15b0289 0xb440a240b7816e 0x31e1488144817f 0x512067c1210289) (w 0x40c0a24037806e 0x106020814481b3 0x2ac0578045006d 0x2ae03581a0806f))) (q (q (w 0xf24143824700b5 0x11a02dc3390a6e 0xba404e404781ba 0x8440c481cb03de) (w 0x1b204ec1fb0782 0x111206ec37f071a 0xc5c28a40df8226 0x14c24e806f0a1e)) (q (w 0x122c243843f06f6 0x7ec16584ab079a 0x13b419d84b70782 0x14e27082d701be) (w 0x14e02980030a2d 0x68200dc01b06e9 0x6240fd80010222 0x27c01280018396))))) (q (q (q (q (w 0x8ca037c3250a26 0x38400480df87b6 0x60c0bf849d01b2 0x15a06cc4f502e6) (w 0x1bc1bf80d90082 0x13d410883d307e6 0x27c000851303ce 0x15a000c4f50a26)) (q (w 0x628980010282 0x144c03f856300ad 0x15405582008083 0x86c2878429093a) (w 0x11a412284b30916 0xfc285801f07a2 0x145c17183390612 0x144c0fd81e70006))) (q (q (w 0x1040c481cb0a2a 0x7e428d401f8aba 0x79c000851d003e 0x634125400189ea) (w 0x162408d80210302 0x147419d84b70132 0x90c018851b03f2 0xbc1c3801504ee)) (q (w 0xca42b180550a2a 0xc28b84cb0a1e 0xea427a81e70a26 0x144c164800109da) (w 0x5616485128003 0x165c030804b016d 0x11840bd81f107ba 0xf4c06184f5042a)))) (q (q (q (w 0xd0c00084e105b2 0x7e28980030a2e 0x1452010c50d0a1d 0x10603f803f83d2) (w 0xfe000803f09c1 0x1424780910011 0xc4428980d1041e 0x13840bd80030a2e)) (q (w 0x1be19c84f50002 0x70c0048209091d 0x21c02180a10092 0xc28b806f09da) (w 0x138402084f502f6 0x3441d2803f0002 0x1c00e403f8a2a 0x18c27683a1041e))) (q (q (w 0x145c01f81c903be 0x144c27a80d10006 0xb40fd8592800f 0xe84089820f000a) (w 0x427080030a2e 0x15a00ec3f1074a 0x1060ef803f8356 0x1c28d801d09da)) (q (w 0x1e068851309ea 0x1474000805309e9 0x28a00ec513000e 0x7c4011813b00be) (w 0x314030808b00b2 0x21402580a1014a 0x941b38369016e 0x6c424b8409005a)))))) (q (q (q (q (q (w 0x427084f5042a 0xe6406180b901a2 0x1c28e80030a2e 0x761d4801d0a26) (w 0x34400e801f0a35 0x2200ec0070a3a 0x524053849d01ce 0x125c21f84f5000a)) (q (w 0x7427681130a6a 0x30c003851d0172 0x138428980030a2e 0xb2003c0d10002) (w 0x19c28d83f10552 0x10dc21e8569089a 0x29c066851d0aba 0xc28b8113000a))) (q (q (w 0x39424e817901a2 0x13d4004800109c2 0x1c25b80e30966 0x63c28a401d8a26) (w 0x5e40468137030e 0x427080e5093a 0x12dc07184b309ea 0x742768513000e)) (q (w 0x4ec1048074803f 0x7c28e839900a6 0x13b40ef83a90132 0x144c0018517003a) (w 0x39424e817901a2 0x2427a800109c2 0x7600384b701c6 0x14c03a820901bd)))) (q (q (q (w 0x39424e817901a2 0x13d4004800109c2 0xea40ef851301c6 0x7e00384b70132) (w 0xfc40b8816d0015 0xe440cb819907de 0x4dc112854d075a 0xea404c801f0a3a)) (q (w 0x1c25b800303be 0x1452005c01d05a6 0xfc28d401d808e 0x344170851d003a) (w 0x2c27680050012 0x427080e30966 0x144c00384b709ea 0x240df80628013))) (q (q (w 0x13b400280cd086e 0x5e407184b30016 0x427080e5093a 0x1e00384b709ea) (w 0x62004c0410a25 0x14cc2b984830416 0x5c261833f0842 0x2427683a10226)) (q (w 0x145c28a81e90a36 0x7ec16b84e10006 0x428980530a3a 0xe941f8802c8013) (w 0x44c00282f08017 0x150c27682150a6a 0x2fc28e80850096 0x542878021006e))))) (q (q (q (q (w 0x144c00185170a36 0x18c003800109c2 0x156200ac00900fe 0x35c1078113000a) (w 0x214025854309da 0x145c2878037017e 0x2403180070006 0x138400a817b0a26)) (q (w 0x13d428982c90002 0x1602e80788003 0x1e007829d0255 0x1e003829f0069) (w 0x260e8821502b9 0x149a007c3a9005d 0x1dc00240158672 0x5e09e856c800b))) (q (q (w 0x130a00cc3270ad9 0x734065401d839a 0x861d48032803f 0x15b2011c0730055) (w 0xbe1de802b83ce 0x15b2019c3250ad9 0x1542b640358652 0xfe040856c806f)) (q (w 0x15b2020c11d0ad9 0x4b40944043827e 0x12e096832a808f 0x14e24d82bd08f9) (w 0x9a2006c0230019 0x16a00cc0370032 0x8e19c853703ea 0x10b423380830111)))) (q (q (q (w 0xd1403681870046 0x3d407d80f7068e 0x44c0e782170696 0x5ec19c82e3073e) (w 0x117414981168047 0x53c014804d0382 0x14c0f8821d0152 0x13c04780f5012a)) (q (w 0x21c04580cf0042 0xd419c802309de 0x2c0128527060e 0x1404031804900fe) (w 0xe7c1d28523099e 0xb8c2d284f70a26 0xc2010c0030a42 0x1041424023855a))) (q (q (w 0x1a41bd84ef01e6 0x4342bd848b090e 0x8c05e80f5002e 0x102c0158037006a) (w 0x144c00185210a46 0x72011c4f703f6 0x13bc1868189001a 0x6ac0e481df0056)) (q (w 0x840fd80230a4e 0x13dc001852105c6 0x144c264851f0b4a 0x6ac00a82ee801b) (w 0x13bc21381df0856 0x147c07c801f030a 0x5625a807109ee 0x5400ec4c90a25)))))))) (q (q (q (q (q (q (w 0x560018521001a 0x9400580030095 0x2ea00fc015074a 0x55a010c0d3016a) (w 0x73c0f580c904fa 0x8421783a10226 0xaac15680f7068e 0x44101845f048e)) (q (w 0xdec10280f305da 0x12042438489080e 0xb8c19c83d10916 0x5ec00f825b0a3e) (w 0x94293830703fe 0xe9427b80150016 0x148c28080030a42 0x27c00684b507a6))) (q (q (w 0x3601a80248017 0x3429380230a3d 0x13242ba81ab074a 0x2e2d2800b0a26) (w 0x39c10a80d5093d 0x2c29484b50926 0xfc06e401189ee 0x624029800d00fa)) (q (w 0x12e41be8093012e 0xf042ba81c70562 0x14841cc84970362 0x14a427b82110006) (w 0x1644249400d8016 0x71c00680af01a2 0x10cc21a84970a26 0x8442ba85110a66)))) (q (q (q (w 0x5627b800b0a52 0x12425a81ff05c1 0x2b405780d1013a 0x15d427b800b0a52) (w 0x7e0018521061a 0x7c401c800500a5 0x10fc002c22f0032 0x340b9836b007e)) (q (w 0x4342898043002e 0x2140b381b500fe 0x14a41088015003e 0x144417184f70016) (w 0xc3401785750616 0x14841848527060e 0x9c2cd40198006 0x144c25c82770012))) (q (q (w 0x133c04c809b0982 0x7ec001800b0a52 0x36a004c4f7001e 0x70c00fc0d10412) (w 0xe1c0fd8009015e 0x13bc1d48447001e 0xc3428885750032 0x13dc00585290616)) (q (w 0x6618380030a42 0x13dc00582e10a51 0x6428f402181a2 0x97412f85be8033) (w 0x147c17180ef0672 0xfcc01780350a22 0xc290835b0686 0x8e27b800b0a52))))) (q (q (q (q (w 0x9e08681730085 0x12d2014c25b0039 0x2bc024802103fe 0x12010c4f7015a) (w 0x5c0b9836b007e 0x6d421f810d0086 0xef40108085001a 0x15d428982110a22)) (q (w 0xc29082e3002a 0x2c294844709de 0xcc014851f09ee 0x1600c80230a4e) (w 0xacc056806b0b71 0x7ec0c48167010a 0x147c1718015000a 0xe6422384ef0a26))) (q (q (w 0xf0427b80030a42 0xcc2ba800b0a52 0xa400c80230a4e 0x5401381b6800b) (w 0xe64108818907be 0x15d427b800b0a52 0x6401185270066 0x147c171807f0052)) (q (w 0x360018521000a 0x241b6801f015d 0x1fc0fd800d09de 0xef40148511000a) (w 0x15d401185270066 0x6427b800b0a52 0x40401d8046800b 0xdb405681c502d2)))) (q (q (q (w 0xea400280030012 0x111c1c381df077a 0xc8c2884009803a 0x147c20580290a4e) (w 0x2600284f70012 0xfcc006c3230039 0xea4004802d001e 0x34417040098016)) (q (w 0x13dc0058529015e 0x56031800909de 0x2140da83050859 0x2c2948211002a) (w 0x24277811309ee 0x5600280030a42 0x2c4042852d0021 0x84425a8049015a))) (q (q (w 0x44c27b800b0a52 0xc290800909de 0x52008c063000a 0x4c427b801103fe) (w 0x1400484ef0226 0x14a4001852109ee 0xcf40a840058016 0x62c0ce858900f6)) (q (w 0xb7416d84730972 0x14c41ec8513054a 0xe6426785010a7a 0x111c1c383c105c6) (w 0x147c00d85270066 0xc290800b0a52 0x72c27781d303f6 0x2c294806509ee)))))) (q (q (q (q (w 0x2627b81fb000a 0x149c1c38033088d 0x8b425c80130432 0x7ec0048209042a) (w 0xc290800b0a52 0x74c0e584ef0a3e 0x31a004c00509ee 0x461ad800b07e6)) (q (w 0x4427781cf0045 0xc3c00284f70012 0xba009c0030a42 0x13bc0e7803507e6) (w 0xd6c00985110022 0x2400284f70016 0x2c4060804e8023 0xa6a009c2730092))) (q (q (w 0x56056806d007e 0xb4c12182cd000d 0x2ec2aa82af0166 0x344203853d0892) (w 0x42c2458481090e 0x7fc23784b9079a 0x12403e8053096a 0x4c00a806b00ee)) (q (w 0x1fc0e48003054a 0x941c6838b0712 0xf0400480330a26 0x149c00284f7039e) (w 0x132400585290022 0x3400740058a26 0x44293800509de 0x11a002c5a50012)))) (q (q (w 0x6640e281c302d2 0x114026849b012a 0x13240ef83a90006 0x168c2568513000a) (w 0xae42118410800f 0x73c1e38139056a 0x1322004c113061a 0x240bc849f00a2)) (q (w 0x1c27780030a42 0x14a42d184ad0a3e 0x1401e84f70016 0xdc26440038a26) (w 0x16940018513000a 0x600084aa8007 0x2002c2c10451 0x18005057a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2350228 : (runProg 5 (evenMask 217) (s2350228,get4 s2350228 0) p2350228).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  intro h42 h44 h46 h62 h64 h96 h107 h112 h114 h124
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u57 (R u42 Z2952 42) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2350228 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u62 Z1519 62),Z3339,(R (R u1 Z18 1) u5 5)⟩,⟨Z502,(R u101 Z1934 101),Z3873,Z502⟩,⟨Z906,Z2642,(R Z4085 u112 112),Z906⟩,⟨Z1221,(R u121 Z2931 121),Z1221,Z1221⟩⟩,⟨⟨(R u65 Z65 65),Z1596,Z3563,(R u65 Z65 65)⟩,⟨Z592,Z2056,Z3921,Z592⟩,⟨Z972,Z2683,(R Z4134 u112 112),Z972⟩,⟨(R Z1311 u58 58),(R u57 Z3014 57),(R Z1311 u58 58),(R Z1311 u58 58)⟩⟩,⟨⟨Z172,(R u101 (R u65 Z1704 65) 101),Z3620,Z172⟩,⟨Z713,(R u44 (R u42 Z2227 42) 44),Z3986,Z713⟩,⟨Z1041,Z2806,Z1041,Z1041⟩,⟨Z1389,(R u62 (R u57 Z3106 57) 62),Z1389,Z1389⟩⟩,⟨⟨Z404,(R u44 Z1836 44),Z3789,Z404⟩,⟨Z797,(R (R Z2459 u46 46) u64 64),(R Z4024 u107 107),Z797⟩,⟨(R u21 Z1131 21),(R Z2885 u64 64),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨Z1434,Z3240,Z1434,Z1434⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1553,Z3467,(R u65 Z23 65)⟩,⟨Z528,(R u101 Z1985 101),Z3877,Z528⟩,⟨(R Z932 u114 114),Z2648,Z4093,(R Z932 u114 114)⟩,⟨(R u57 Z1239 57),(R u121 Z2935 121),(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1603 u96 96),Z3570,(R u65 Z71 65)⟩,⟨(R Z613 u108 108),(R u57 (R u42 Z2074 42) 57),(R Z3925 u96 96),(R Z613 u108 108)⟩,⟨Z985,(R u124 Z2693 124),(R Z4140 u112 112),Z985⟩,⟨Z1335,(R u124 (R u121 Z3029 121) 124),Z1335,Z1335⟩⟩,⟨⟨Z178,(R u42 Z1732 42),Z3710,Z178⟩,⟨Z771,(R u44 (R u42 Z2234 42) 44),(R Z3997 u107 107),Z771⟩,⟨(R u85 Z1062 85),Z2823,(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1394,(R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64),Z1394,Z1394⟩⟩,⟨⟨Z455,(R Z1869 u108 108),Z3827,Z455⟩,⟨(R u21 (R u1 Z836 1) 21),Z2554,(R Z4041 u112 112),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1166 85),Z2903,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R u21 Z1449 21),Z3258,(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1560,Z3508,(R u65 Z31 65)⟩,⟨Z534,(R u101 Z2000 101),Z3882,Z534⟩,⟨Z944,Z2654,(R Z4105 u112 112),Z944⟩,⟨(R u121 Z1265 121),(R u121 Z2941 121),(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩,⟨⟨(R u65 Z116 65),(R Z1629 u64 64),Z3577,(R u65 Z116 65)⟩,⟨(R Z617 u108 108),(R u44 Z2171 44),Z3939,(R Z617 u108 108)⟩,⟨Z1010,(R u37 (R u21 Z2720 21) 37),Z1010,Z1010⟩,⟨Z1340,(R u124 Z3091 124),Z1340,Z1340⟩⟩,⟨⟨Z185,Z1797,Z3775,Z185⟩,⟨Z777,(R (R (R Z2381 u106 106) u112 112) u126 126),(R Z4002 u114 114),Z777⟩,⟨Z1076,Z2839,Z1076,Z1076⟩,⟨Z1400,(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64),Z1400,Z1400⟩⟩,⟨⟨(R u42 Z478 42),(R u101 Z1890 101),Z3832,(R u42 Z478 42)⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z2566 u58 58),Z4058,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1171 85),Z2910,(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨Z1500,(R u124 Z3295 124),Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1572,Z3517,(R u1 Z39 1)⟩,⟨Z544,Z2031,Z3899,Z544⟩,⟨Z959,(R u124 Z2678 124),(R Z4128 u107 107),Z959⟩,⟨(R u121 Z1277 121),(R u57 Z3010 57),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨(R u65 Z129 65),Z1659,Z3616,(R u65 Z129 65)⟩,⟨(R Z669 u69 69),(R u44 Z2179 44),(R Z3972 u112 112),(R Z669 u69 69)⟩,⟨Z1014,(R u62 Z2764 62),Z1014,Z1014⟩,⟨Z1364,(R u124 (R Z3102 u108 108) 124),Z1364,Z1364⟩⟩,⟨⟨Z300,(R Z1817 u107 107),Z3783,Z300⟩,⟨Z791,Z2392,Z4016,Z791⟩,⟨(R u85 Z1103 85),Z2858,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u124 Z1424 124),(R Z3234 u64 64),(R u124 Z1424 124),(R u124 Z1424 124)⟩⟩,⟨⟨Z491,(R u101 Z1898 101),Z3854,Z491⟩,⟨Z898,Z2618,(R Z4074 u96 96),Z898⟩,⟨Z1199,(R u57 Z2925 57),Z1199,Z1199⟩,⟨Z1512,Z3323,Z1512,Z1512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1532,Z3341,(R u65 Z19 65)⟩,⟨(R Z510 u106 106),(R u101 Z1937 101),Z3874,(R Z510 u106 106)⟩,⟨Z920,Z2644,(R Z4086 u112 112),Z920⟩,⟨Z1227,(R u121 Z2932 121),Z1227,Z1227⟩⟩,⟨⟨(R u65 Z67 65),Z1597,Z3564,(R u65 Z67 65)⟩,⟨Z594,(R Z2061 u112 112),Z3922,Z594⟩,⟨Z980,(R u124 Z2690 124),(R Z4135 u112 112),Z980⟩,⟨(R Z1312 u58 58),(R u57 Z3015 57),(R Z1312 u58 58),(R Z1312 u58 58)⟩⟩,⟨⟨Z175,Z1712,Z3665,Z175⟩,⟨Z724,(R u44 Z2228 44),(R Z3988 u96 96),Z724⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2811,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1390,(R u62 (R u57 Z3111 57) 62),Z1390,Z1390⟩⟩,⟨⟨(R u1 Z408 1),(R Z1865 u108 108),Z3792,(R u1 Z408 1)⟩,⟨Z804,(R u57 Z2490 57),(R Z4025 u112 112),Z804⟩,⟨(R u21 Z1133 21),Z2893,(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R u124 Z1435 124),Z3241,(R u124 Z1435 124),(R u124 Z1435 124)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1554,Z3495,(R u65 Z25 65)⟩,⟨Z529,(R u101 Z1986 101),Z3879,Z529⟩,⟨(R Z934 u114 114),Z2650,Z4096,(R Z934 u114 114)⟩,⟨(R u57 Z1242 57),(R u121 Z2937 121),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨(R u1 Z92 1),Z1608,Z3572,(R u1 Z92 1)⟩,⟨(R Z614 u108 108),(R u44 (R u42 Z2119 42) 44),(R Z3930 u107 107),(R Z614 u108 108)⟩,⟨Z988,(R Z2696 u114 114),(R Z4143 u114 114),Z988⟩,⟨Z1336,(R u121 Z3036 121),Z1336,Z1336⟩⟩,⟨⟨Z181,(R (R Z1763 u106 106) u114 114),Z3756,Z181⟩,⟨Z774,(R u44 (R u42 Z2236 42) 44),(R Z3998 u107 107),Z774⟩,⟨(R u85 Z1065 85),Z2824,(R u85 Z1065 85),(R u85 Z1065 85)⟩,⟨Z1395,(R (R u62 (R Z3180 u58 58) 62) u64 64),Z1395,Z1395⟩⟩,⟨⟨Z459,(R Z1870 u108 108),Z3828,Z459⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z2562 u58 58),Z4052,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1167 85),Z2905,(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨(R u21 Z1462 21),Z3259,(R u21 Z1462 21),(R u21 Z1462 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1562,Z3509,(R u65 Z32 65)⟩,⟨Z539,Z2011,Z3883,Z539⟩,⟨Z945,Z2659,(R (R Z4124 u107 107) u112 112),Z945⟩,⟨(R u121 Z1268 121),(R u121 Z2943 121),(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1630 u64 64),Z3579,(R u65 Z117 65)⟩,⟨Z618,(R u44 Z2174 44),(R Z3951 u107 107),Z618⟩,⟨Z1011,(R u101 (R u85 Z2742 85) 101),Z1011,Z1011⟩,⟨Z1341,(R u124 (R Z3099 u108 108) 124),Z1341,Z1341⟩⟩,⟨⟨Z186,Z1798,Z3776,Z186⟩,⟨Z780,Z2382,Z4004,Z780⟩,⟨(R u21 Z1078 21),Z2850,(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨Z1405,Z3211,Z1405,Z1405⟩⟩,⟨⟨(R u42 Z479 42),(R u101 Z1891 101),Z3833,(R u42 Z479 42)⟩,⟨(R u85 (R u65 Z875 65) 85),Z2594,(R Z4066 u96 96),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1182,(R u57 Z2919 57),Z1182,Z1182⟩,⟨Z1501,(R (R (R Z3314 u96 96) u112 112) u126 126),Z1501,Z1501⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1591,Z3519,(R u1 Z43 1)⟩,⟨Z546,Z2033,Z3905,Z546⟩,⟨Z967,Z2679,(R Z4129 u107 107),Z967⟩,⟨Z1288,(R u57 Z3011 57),Z1288,Z1288⟩⟩,⟨⟨(R u65 Z130 65),(R u101 (R u65 Z1692 65) 101),Z3617,(R u65 Z130 65)⟩,⟨(R Z694 u46 46),Z2185,Z3980,(R Z694 u46 46)⟩,⟨Z1037,(R u62 Z2768 62),Z1037,Z1037⟩,⟨Z1365,(R u124 (R Z3103 u108 108) 124),Z1365,Z1365⟩⟩,⟨⟨(R Z352 u69 69),Z1818,Z3784,(R Z352 u69 69)⟩,⟨Z792,Z2394,Z4017,Z792⟩,⟨(R u85 Z1107 85),Z2859,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1428,(R Z3235 u64 64),Z1428,Z1428⟩⟩,⟨⟨Z496,(R u101 (R Z1904 u69 69) 101),Z3861,Z496⟩,⟨Z899,Z2630,Z4080,Z899⟩,⟨Z1200,(R u57 Z2927 57),Z1200,Z1200⟩,⟨(R u62 Z1513 62),Z3325,(R u62 Z1513 62),(R u62 Z1513 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1543,Z3427,(R u65 Z21 65)⟩,⟨Z512,(R u37 Z1961 37),Z3875,Z512⟩,⟨Z923,Z2646,(R Z4088 u114 114),Z923⟩,⟨(R Z1232 u96 96),(R u121 Z2933 121),(R Z1232 u96 96),(R Z1232 u96 96)⟩⟩,⟨⟨(R u65 Z69 65),Z1598,Z3566,(R u65 Z69 65)⟩,⟨Z596,(R u57 (R u42 Z2067 42) 57),Z3923,Z596⟩,⟨Z982,(R u124 Z2691 124),(R Z4136 u112 112),Z982⟩,⟨(R Z1313 u58 58),(R u124 (R u121 Z3026 121) 124),(R Z1313 u58 58),(R Z1313 u58 58)⟩⟩,⟨⟨Z176,(R u42 Z1726 42),Z3668,Z176⟩,⟨Z749,(R u44 Z2230 44),Z3991,Z749⟩,⟨(R u85 Z1060 85),Z2812,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1391,(R u62 (R u57 Z3112 57) 62),Z1391,Z1391⟩⟩,⟨⟨(R u65 Z434 65),(R Z1866 u108 108),Z3823,(R u65 Z434 65)⟩,⟨Z808,Z2542,Z4037,Z808⟩,⟨(R u21 Z1144 21),Z2894,(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R u124 Z1436 124),Z3242,(R u124 Z1436 124),(R u124 Z1436 124)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1558,Z3500,(R u65 Z26 65)⟩,⟨Z531,(R u101 Z1995 101),Z3880,Z531⟩,⟨Z936,Z2651,Z4102,Z936⟩,⟨(R u57 Z1248 57),(R u121 Z2938 121),(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨(R u1 Z102 1),Z1611,Z3574,(R u1 Z102 1)⟩,⟨(R Z615 u108 108),(R u44 (R u42 Z2132 42) 44),(R Z3931 u112 112),(R Z615 u108 108)⟩,⟨Z989,(R u37 (R u21 Z2710 21) 37),Z989,Z989⟩,⟨Z1337,(R u121 Z3038 121),Z1337,Z1337⟩⟩,⟨⟨Z182,Z1765,Z3762,Z182⟩,⟨Z775,Z2325,(R Z3999 u112 112),Z775⟩,⟨(R u85 Z1069 85),Z2837,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1396,(R (R u62 (R (R Z3181 u46 46) u58 58) 62) u64 64),Z1396,Z1396⟩⟩,⟨⟨(R u42 Z469 42),(R u37 (R Z1888 u5 5) 37),Z3829,(R u42 Z469 42)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z2563 u58 58),(R Z4055 u107 107),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1168 85),Z2907,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R u85 Z1475 85),Z3260,(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1563,Z3512,(R (R u65 Z34 65) u69 69)⟩,⟨Z541,Z2028,Z3884,Z541⟩,⟨Z954,Z2660,(R (R Z4125 u107 107) u114 114),Z954⟩,⟨(R u121 Z1271 121),(R u121 Z2945 121),(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1631 u64 64),Z3614,(R u65 Z118 65)⟩,⟨Z621,(R u44 Z2175 44),(R Z3952 u112 112),Z621⟩,⟨Z1012,(R u101 (R u85 Z2746 85) 101),Z1012,Z1012⟩,⟨Z1362,(R u124 Z3100 124),Z1362,Z1362⟩⟩,⟨⟨Z187,Z1801,Z3778,Z187⟩,⟨Z785,Z2388,Z4007,Z785⟩,⟨(R u21 Z1080 21),Z2855,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨Z1411,(R Z3232 u64 64),Z1411,Z1411⟩⟩,⟨⟨Z486,(R u101 Z1894 101),Z3835,Z486⟩,⟨Z883,Z2615,(R (R Z4069 u96 96) u107 107),Z883⟩,⟨Z1193,(R u57 Z2922 57),Z1193,Z1193⟩,⟨(R u62 Z1504 62),Z3321,(R u62 Z1504 62),(R u62 Z1504 62)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1592,Z3521,(R u1 Z44 1)⟩,⟨(R Z560 u107 107),Z2043,(R Z3908 u107 107),(R Z560 u107 107)⟩,⟨Z970,(R u124 Z2681 124),(R Z4132 u107 107),Z970⟩,⟨Z1291,(R u57 Z3012 57),Z1291,Z1291⟩⟩,⟨⟨Z141,(R u101 (R u65 Z1698 65) 101),Z3618,Z141⟩,⟨Z703,(R u44 (R u42 Z2224 42) 44),Z3982,Z703⟩,⟨Z1039,(R u62 Z2770 62),Z1039,Z1039⟩,⟨Z1366,(R u124 (R Z3104 u108 108) 124),Z1366,Z1366⟩⟩,⟨⟨Z400,(R u44 Z1820 44),Z3786,Z400⟩,⟨Z793,Z2401,Z4021,Z793⟩,⟨(R u85 Z1108 85),(R Z2880 u64 64),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u124 Z1429 124),(R Z3236 u64 64),(R u124 Z1429 124),(R u124 Z1429 124)⟩⟩,⟨⟨Z497,(R u37 Z1911 37),Z3866,Z497⟩,⟨Z901,Z2639,(R Z4083 u107 107),Z901⟩,⟨Z1202,(R (R u57 Z2929 57) u58 58),Z1202,Z1202⟩,⟨(R u62 Z1515 62),Z3331,(R u62 Z1515 62),(R u62 Z1515 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z1550 u96 96) u126 126),Z3458,(R u65 Z22 65)⟩,⟨Z522,(R u37 Z1970 37),Z3876,Z522⟩,⟨Z926,Z2647,Z4090,Z926⟩,⟨Z1235,(R u121 Z2934 121),Z1235,Z1235⟩⟩,⟨⟨(R u65 Z70 65),Z1599,Z3568,(R u65 Z70 65)⟩,⟨Z603,(R u57 (R u42 Z2070 42) 57),Z3924,Z603⟩,⟨Z983,Z2692,(R Z4137 u112 112),Z983⟩,⟨(R Z1314 u58 58),(R u124 (R u121 Z3027 121) 124),(R Z1314 u58 58),(R Z1314 u58 58)⟩⟩,⟨⟨Z177,(R u42 Z1729 42),Z3689,Z177⟩,⟨Z753,(R u44 Z2232 44),Z3994,Z753⟩,⟨(R u85 Z1061 85),Z2813,(R u85 Z1061 85),(R u85 Z1061 85)⟩,⟨Z1392,(R Z3155 u126 126),Z1392,Z1392⟩⟩,⟨⟨(R u65 Z437 65),(R Z1868 u108 108),Z3826,(R u65 Z437 65)⟩,⟨Z814,Z2545,(R Z4040 u107 107),Z814⟩,⟨(R u85 Z1156 85),Z2902,(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨(R u124 Z1440 124),Z3246,(R u124 Z1440 124),(R u124 Z1440 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1559,Z3505,(R u65 Z27 65)⟩,⟨Z532,(R u101 Z1996 101),Z3881,Z532⟩,⟨Z941,Z2653,(R Z4104 u107 107),Z941⟩,⟨(R u57 Z1251 57),(R u121 Z2939 121),(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩,⟨⟨(R u1 Z103 1),(R Z1628 u64 64),Z3575,(R u1 Z103 1)⟩,⟨(R Z616 u108 108),(R (R (R u42 Z2142 42) u46 46) u58 58),(R Z3932 u114 114),(R Z616 u108 108)⟩,⟨Z990,(R u37 (R u21 Z2716 21) 37),Z990,Z990⟩,⟨Z1338,(R u121 Z3040 121),Z1338,Z1338⟩⟩,⟨⟨Z184,Z1785,Z3763,Z184⟩,⟨Z776,(R (R (R Z2378 u106 106) u112 112) u126 126),(R Z4000 u112 112),Z776⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2838,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1399,(R u62 (R (R Z3183 u46 46) u58 58) 62),Z1399,Z1399⟩⟩,⟨⟨(R u42 Z475 42),(R u101 Z1889 101),Z3830,(R u42 Z475 42)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z2565 u58 58),(R Z4056 u112 112),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1170 85),Z2908,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R u85 Z1482 85),Z3263,(R u85 Z1482 85),(R u85 Z1482 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1566,Z3515,(R u1 Z37 1)⟩,⟨Z543,Z2030,Z3886,Z543⟩,⟨Z956,Z2663,(R Z4126 u107 107),Z956⟩,⟨(R u121 Z1274 121),(R u124 (R u121 Z2976 121) 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1632 u64 64),Z3615,(R u65 Z128 65)⟩,⟨Z622,(R u44 Z2177 44),(R Z3971 u107 107),Z622⟩,⟨Z1013,Z2753,Z1013,Z1013⟩,⟨Z1363,(R u124 (R Z3101 u108 108) 124),Z1363,Z1363⟩⟩,⟨⟨Z284,(R Z1813 u107 107),Z3780,Z284⟩,⟨Z787,Z2389,Z4010,Z787⟩,⟨(R u21 Z1085 21),Z2856,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨Z1423,(R Z3233 u64 64),Z1423,Z1423⟩⟩,⟨⟨Z488,(R u101 Z1895 101),Z3841,Z488⟩,⟨Z896,Z2616,(R (R Z4070 u96 96) u112 112),Z896⟩,⟨Z1197,(R u57 Z2923 57),Z1197,Z1197⟩,⟨Z1511,Z3322,Z1511,Z1511⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1595,Z3524,(R u65 Z64 65)⟩,⟨Z565,Z2049,(R Z3909 u112 112),Z565⟩,⟨Z971,(R u124 Z2682 124),(R (R Z4133 u112 112) u114 114),Z971⟩,⟨(R Z1310 u58 58),(R u57 Z3013 57),(R Z1310 u58 58),(R Z1310 u58 58)⟩⟩,⟨⟨Z160,(R u101 (R u65 Z1703 65) 101),Z3619,Z160⟩,⟨Z709,(R u44 (R u42 Z2225 42) 44),Z3984,Z709⟩,⟨Z1040,(R u62 Z2771 62),Z1040,Z1040⟩,⟨Z1388,Z3105,Z1388,Z1388⟩⟩,⟨⟨Z402,(R u44 Z1823 44),Z3787,Z402⟩,⟨Z794,Z2424,Z4022,Z794⟩,⟨(R u21 Z1130 21),(R Z2881 u64 64),(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨(R u124 Z1430 124),Z3239,(R u124 Z1430 124),(R u124 Z1430 124)⟩⟩,⟨⟨Z499,(R u101 Z1932 101),Z3868,Z499⟩,⟨Z903,Z2641,(R Z4084 u107 107),Z903⟩,⟨Z1215,(R u121 Z2930 121),Z1215,Z1215⟩,⟨(R u62 Z1516 62),Z3333,(R u62 Z1516 62),(R u62 Z1516 62)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2350228 ok2350228)
