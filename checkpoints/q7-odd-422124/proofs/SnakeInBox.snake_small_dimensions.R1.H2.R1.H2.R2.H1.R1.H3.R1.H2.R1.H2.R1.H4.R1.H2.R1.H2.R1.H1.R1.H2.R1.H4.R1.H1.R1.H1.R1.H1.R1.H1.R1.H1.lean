import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2751070 : Store4 := (node (node (node (node (node (node (lf 141838207991812) (lf 1277980) (lf 141838207991812) (lf 141838207991812)) (lf 56628540137479) (lf 7449731143) (lf 811091)) (node (lf 112711552966797) (lf 7583703057) (lf 14564352151) (lf 141304358887615)) (node (lf 10256632915856606773254) (lf 12685107355) (lf 53332689936415) (lf 3522857)) (node (lf 8117414155484147122316) (lf 112713432342661) (lf 16175145191) (lf 3260777))) (node (node (node (lf 11074117765) (lf 1474612) (lf 11074117765) (lf 11074117765)) (lf 1333122667527831560) (lf 53331750395977) (lf 7986798647)) (node (lf 7674638247921714299016) (lf 12148170899) (lf 53332287234073) (lf 141304224686305)) (node (lf 12282159239) (lf 103916399665309) (lf 14966972575) (lf 3522871)) (node (lf 7010483411371519295630) (lf 1035941177416278150) (lf 138554371571884) (lf 3391859))) (node (node (node (lf 13355786375) (lf 139651399532616) (lf 13355786375) (lf 13355786375)) (lf 12685025453) (lf 132505178579145) (lf 16980598971)) (node (lf 29138736029715) (lf 103916265447589) (lf 16846135515) (lf 3547567)) (node (lf 7969714099905612644488) (lf 4228309039) (lf 141302345490593) (lf 3424585)) (node (lf 2214797329) (lf 8560262142083443769480) (lf 140203773452495) (lf 3441023))) (node (node (lf 4899151881) (lf 11745419407) (lf 1794259) (lf 1153060609606910140)) (node (lf 99516339626131) (lf 105015777091735) (lf 8389369933) (lf 3277083)) (node (lf 1286173) (lf 860289795624386718) (lf 128108608643239) (lf 3318163)) (node (lf 1351717) (lf 7315628109) (lf 141303419347121) (lf 85772107743256)))) (node (node (node (node (lf 9798992004) (lf 139648446742556) (lf 9798992004) (lf 9798992004)) (lf 127005875298439) (lf 16040730831) (lf 2056419)) (node (lf 96217938927759) (lf 97318457409680) (lf 14967005383) (lf 1153061709118554302)) (node (lf 87421443301511) (lf 9224227824150620029082) (lf 15101321435) (lf 3260715)) (node (lf 86441664369572614550798358) (lf 56630151028807) (lf 131957033582792) (lf 3342701))) (node (node (node (lf 13221798021) (lf 109963377180726) (lf 13221798021) (lf 13221798021)) (lf 163831125229612) (lf 62128917192777) (lf 17181769912)) (node (lf 1543675923) (lf 837769598330101906) (lf 1777865) (lf 3187075)) (node (lf 18143619768329) (lf 139100905971885) (lf 1843297) (lf 3408193)) (node (lf 8191210140627843072142) (lf 57729796874309) (lf 62129856897071) (lf 3187075))) (node (node (node (lf 13355901063) (lf 139653010145376) (lf 13355901063) (lf 13355901063)) (lf 15906218149) (lf 132505178579089) (lf 1144052860663316666)) (node (lf 15944596496389) (lf 846776247694688404) (lf 14698569883) (lf 3244301)) (node (lf 7969822190145161560200) (lf 8523341871) (lf 9445746397716005191840) (lf 3162443)) (node (lf 87046200935750735069642768) (lf 1695949) (lf 1144046262788145326) (lf 83572547584016))) (node (node (lf 110511187370119) (lf 16040452239) (lf 5570600981) (lf 2089087)) (node (lf 99516339626117) (lf 828762948696850582) (lf 123709890977949) (lf 3490077)) (node (lf 103914654638235) (lf 1144019320927797406) (lf 131407143297191) (lf 3473761)) (node (lf 1315079681447600132) (lf 15906513101) (lf 9445818464107209818288) (lf 109961363914776)))) (node (node (node (node (lf 2483101701) (lf 123155906297886) (lf 2483101701) (lf 2483101701)) (lf 126456052375686) (lf 16040845519) (lf 1859763)) (node (lf 927828394321764486) (lf 1466419) (lf 122060287918230) (lf 17249067261)) (node (lf 10268893319) (lf 68723570860085) (lf 17114603743) (lf 3391797)) (node (lf 122606352326811) (lf 13893181639) (lf 1639371844329504812) (lf 3342703))) (node (node (node (lf 4764803079) (lf 131953610063926) (lf 4764803079) (lf 4764803079)) (lf 12483674284) (lf 101553901283135817486237712) (lf 2056315)) (node (lf 10134659219) (lf 11363464594523139899412) (lf 123709622395033) (lf 3252619)) (node (lf 10330573015638421454868) (lf 1135011022429913260) (lf 53332555735073) (lf 3522881)) (node (lf 2214846489) (lf 99135754527523827993837576) (lf 69826438291503) (lf 3416479))) (node (node (node (lf 1677795335) (lf 2080894) (lf 1677795335) (lf 1677795335)) (lf 1433647) (lf 132506252353681) (lf 14020088513050675216444)) (node (lf 1677893637) (lf 34638307581975) (lf 6510321755) (lf 3277079)) (node (lf 87421711769747) (lf 69823216672799) (lf 23757373539) (lf 3342667)) (node (lf 88521357598865) (lf 1679437) (lf 62129856946225) (lf 100065222246416))) (node (node (lf 110511187435657) (lf 7583703087) (lf 12544308438262711205956) (lf 14093884496544902529086)) (node (lf 17044108140563) (lf 12416639157) (lf 139103322218653) (lf 3178789)) (node (lf 121506840682637) (lf 175926021685280) (lf 1071984270166769830) (lf 3309923)) (node (lf 12080947332) (lf 14832738445) (lf 958547) (lf 131951596797976)))) (node (node (node (node (lf 9463472261) (lf 138549069316126) (lf 9463472261) (lf 9463472261)) (lf 1333091880531165192) (lf 53331750412361) (lf 8389566517)) (node (lf 114908697043081) (lf 3959873587) (lf 1777753) (lf 17249067233)) (node (lf 12282159251) (lf 8389107757) (lf 140202833862815) (lf 3359031)) (node (lf 122606218076311) (lf 127007083520135) (lf 132507057627309) (lf 3457393))) (node (node (node (lf 4764917767) (lf 1638472) (lf 4764917767) (lf 4764917767)) (lf 7315234853) (lf 132506252353743) (lf 8523833435)) (node (lf 12013756563) (lf 93091568025196665124454420) (lf 6241869851) (lf 3350935)) (node (lf 101715631349911) (lf 1564735) (lf 12986944728738600452128) (lf 3293509)) (node (lf 2214830105) (lf 119310502109321) (lf 140203907735783) (lf 3539325))) (node (node (node (lf 40133852209157) (lf 138554572243056) (lf 40133852209157) (lf 40133852209157)) (lf 11879702695) (lf 8855446076609772716176) (lf 141304224768189)) (node (lf 3556941829) (lf 11437512780695877238806) (lf 8389402717) (lf 3424537)) (node (lf 120409073885339) (lf 105015642808479) (lf 108203214782563847118798918) (lf 3424597)) (node (lf 123705863938201) (lf 5436448781) (lf 13577312604388730732592) (lf 126453501706256))) (node (node (lf 86321394720901) (lf 3288702993) (lf 12544308438262308438036) (lf 115457101795695841518534718)) (node (lf 30238247673863) (lf 4094124059) (lf 1826911) (lf 3408169)) (node (lf 6936696433977169445004) (lf 1613893) (lf 7584161895) (lf 3424615)) (node (lf 3691307015) (lf 6376005711) (lf 974899) (lf 98966515908636))))) (node (node (node (node (node (lf 1106053) (lf 126454307012636) (lf 1106053) (lf 1106053)) (lf 10847144912193109417990) (lf 7449862223) (lf 811059)) (node (lf 9961593105863934074886) (lf 7583703057) (lf 14967054535) (lf 141304358756543)) (node (lf 87421443301523) (lf 12819325107) (lf 69825498701855) (lf 3162411)) (node (lf 8117414157133615890572) (lf 13423386756) (lf 132506789404873) (lf 3309929))) (node (node (node (lf 13221601413) (lf 131953475846196) (lf 13221601413) (lf 13221601413)) (lf 385069) (lf 62127843418185) (lf 17248886969)) (node (lf 7674638256168252850316) (lf 12550856883) (lf 15101272265) (lf 17248952545)) (node (lf 6715326495144419672198) (lf 139100906021045) (lf 17114587295) (lf 3359035)) (node (lf 8191075032088930599054) (lf 1646665) (lf 1957999) (lf 3539315))) (node (node (node (lf 11208351879) (lf 1835104) (lf 11208351879) (lf 11208351879)) (lf 15906250925) (lf 114912724066449) (lf 17114816731)) (node (lf 1677893651) (lf 846777897163571364) (lf 14832853147) (lf 3383707)) (node (lf 7969822190145161576596) (lf 4228309023) (lf 123709890896033) (lf 3457353)) (node (lf 53328528744465) (lf 8560262142083443753096) (lf 140203773452463) (lf 3473791))) (node (node (lf 79791760533807327459983364) (lf 16040452263) (lf 1728659) (lf 1153060609606779068)) (node (lf 86321931657349) (lf 101717107859607) (lf 6241755165) (lf 3326235)) (node (lf 51129237069845) (lf 1144019321196298414) (lf 131407277777095) (lf 3375457)) (node (lf 3557138469) (lf 7315496973) (lf 9445818464107210014928) (lf 86871619387416)))) (node (node (node (node (lf 1089541) (lf 98966650126366) (lf 1089541) (lf 1089541)) (lf 100067236438150) (lf 14966972615) (lf 2056403)) (node (lf 113810124972175) (lf 131953275027628) (lf 14161600663) (lf 1153061709118423230)) (node (lf 100615985504407) (lf 1548349) (lf 140202833862875) (lf 3309867)) (node (lf 86441664369572614550798350) (lf 56629748359175) (lf 1941613) (lf 3211631))) (node (node (node (lf 7231862348606289805445) (lf 123157516910646) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1433773) (lf 53331750363153) (lf 17181638840)) (node (lf 1812111379) (lf 1482805) (lf 14564270233) (lf 3195139)) (node (lf 48930482233367) (lf 139100905971869) (lf 53332690051153) (lf 3440961)) (node (lf 8191210140077751713934) (lf 44535120437257) (lf 69826572574799) (lf 3219847))) (node (node (node (lf 13356032135) (lf 1884262) (lf 13356032135) (lf 13356032135)) (lf 15906349229) (lf 132506252353737) (lf 2072701)) (node (lf 29139004497941) (lf 846777897163456660) (lf 16846119067) (lf 3293455)) (node (lf 10404368998033204142098) (lf 8523341855) (lf 9445746397716005126304) (lf 3195211)) (node (lf 88521357631641) (lf 1794253) (lf 1144045712428351662) (lf 85771570872336))) (node (node (lf 84122371432581) (lf 8781505959783715618958) (lf 6241853461) (lf 69827243663455)) (node (lf 702645114753925252) (lf 855785096552431766) (lf 139103053766813) (lf 3522845)) (node (lf 121508719730843) (lf 4228358177) (lf 1071984270166999238) (lf 3490145)) (node (lf 99517413499013) (lf 14027432077) (lf 9445818464106941382832) (lf 123155503644696)))) (node (node (node (node (lf 4630585349) (lf 1294366) (lf 4630585349) (lf 4630585349)) (lf 3288653861) (lf 16040714383) (lf 1728691)) (node (lf 927837190414786694) (lf 3691421747) (lf 118761350283414) (lf 141304359002353)) (node (lf 12282175639) (lf 4094074925) (lf 15101321375) (lf 3424565)) (node (lf 105014166282391) (lf 127007486189767) (lf 1639378441399271468) (lf 3375473))) (node (node (node (lf 1543626759) (lf 138550679928886) (lf 1543626759) (lf 1543626759)) (lf 1417261) (lf 123709085573321) (lf 8523849851)) (node (lf 10403094675) (lf 11363716799950764785700) (lf 15101272217) (lf 3260675)) (node (lf 10330573015638421454856) (lf 1135011022429913244) (lf 12986944728738600517712) (lf 3547567)) (node (lf 53328528793625) (lf 99135754527527676485877768) (lf 69826438094895) (lf 3441021))) (node (node (node (lf 40133852209159) (lf 131956831289446) (lf 40133852209159) (lf 40133852209159)) (lf 7449485359) (lf 8855446076609906966728) (lf 14020088513050138345532)) (node (lf 3556974613) (lf 11437260579116744491030) (lf 8389369947) (lf 3326231)) (node (lf 102815008792731) (lf 105015911309471) (lf 1884387) (lf 3178833)) (node (lf 123705863954585) (lf 5436448837) (lf 13577312605488510992464) (lf 109960827043856))) (node (node (lf 684626317392527492) (lf 3288719377) (lf 12544200349672228290580) (lf 14093884496544902398014)) (node (lf 30238247673875) (lf 12416639129) (lf 139103053652125) (lf 3227941)) (node (lf 121506572181645) (lf 1441185969645944864) (lf 1071983720075411622) (lf 3342691)) (node (lf 1368103) (lf 8707854109071898083468) (lf 958515) (lf 138548666662936)))) (node (node (node (node (lf 10000343173) (lf 139648580960286) (lf 10000343173) (lf 10000343173)) (lf 1333122667527847972) (lf 62127843434569) (lf 958517)) (node (lf 114910844559497) (lf 3691405331) (lf 6510288969) (lf 141304358904033)) (node (lf 100615985488007) (lf 8389107741) (lf 17114587355) (lf 3408183)) (node (lf 105014032031887) (lf 15503843527) (lf 139104127393965) (lf 3482023))) (node (node (node (lf 4765048839) (lf 126457259802696) (lf 4765048839) (lf 4765048839)) (lf 7315365933) (lf 123709085573265) (lf 8523833403)) (node (lf 14161240211) (lf 11363716799950764670996) (lf 6376087579) (lf 3416479)) (node (lf 101715094462601) (lf 4228341815) (lf 12986944728738332016672) (lf 3227975)) (node (lf 53328528777241) (lf 8560262142083443769540) (lf 132507192058063) (lf 3359103))) (node (node (node (lf 1677860873) (lf 139654083887216) (lf 1677860873) (lf 1677860873)) (lf 12819243183) (lf 1728595) (lf 139105067180221)) (node (lf 83417800140907063963435012) (lf 11437512784544503480342) (lf 6510321693) (lf 3473689)) (node (lf 837756402579759250) (lf 140200551833775) (lf 108203214782563847118798886) (lf 3490133)) (node (lf 123705863938193) (lf 6241755205) (lf 132507192107241) (lf 131951059927056))) (node (node (lf 95118293082253) (lf 7583703085) (lf 12544308438262711091220) (lf 141304358985951)) (node (lf 30238650327059) (lf 8254873627) (lf 69825498701915) (lf 3424553)) (node (lf 8117288054694580748428) (lf 5167980613) (lf 7047274569) (lf 3457383)) (node (lf 6912663591) (lf 7449747535) (lf 1007715) (lf 100066027552796))))) (node (node (node (node (node (lf 1204357) (lf 131951865233436) (lf 1204357) (lf 1204357)) (lf 100617059360903) (lf 14027448519) (lf 679987)) (node (lf 87420906365063) (lf 132503030849681) (lf 14967054487) (lf 140204578693311)) (node (lf 100615582834835) (lf 12819325083) (lf 69825364353055) (lf 3195179)) (node (lf 1302559) (lf 13691822212) (lf 15638257865) (lf 3178861))) (node (node (node (lf 11074183301) (lf 138550545711156) (lf 11074183301) (lf 11074183301)) (lf 483373) (lf 62128917192781) (lf 17248755897)) (node (lf 7674638256168252850312) (lf 12282388627) (lf 1843417) (lf 1157564759124345056)) (node (lf 1253401) (lf 139100906021021) (lf 140202699514015) (lf 3350935)) (node (lf 8191210140627843104918) (lf 44535120453701) (lf 69826572574823) (lf 3252619))) (node (node (node (lf 13355835527) (lf 126458870415456) (lf 13355835527) (lf 13355835527)) (lf 12684992677) (lf 132506252353741) (lf 17114816699)) (node (lf 29139004465171) (lf 846777897163571348) (lf 16846151899) (lf 3211529)) (node (lf 7969822186296669536392) (lf 8523341879) (lf 9445746397716005191888) (lf 3490121)) (node (lf 6509830169) (lf 647245) (lf 1144046262788341966) (lf 3506559))) (node (node (lf 84122371432583) (lf 12819226767) (lf 14698569875) (lf 1139548160517701820)) (node (lf 99516339658901) (lf 855785096552530086) (lf 8389369885) (lf 3391773)) (node (lf 85837127663781805736280084) (lf 1144019321196298398) (lf 128108608413863) (lf 3408225)) (node (lf 3557072901) (lf 14027432133) (lf 9445818464107210014896) (lf 98966247473176)))) (node (node (node (node (lf 872488965) (lf 100066161770526) (lf 872488965) (lf 872488965)) (lf 126456052433063) (lf 16040714439) (lf 2056371)) (node (lf 113811198713999) (lf 131953275027600) (lf 14966907031) (lf 1153061708313116862)) (node (lf 10671562903) (lf 4094124085) (lf 123710025195679) (lf 3326251)) (node (lf 86441664369572614550765582) (lf 1468216364308684806) (lf 68727060930637) (lf 3285391))) (node (node (node (lf 1105927) (lf 1490998) (lf 1105927) (lf 1105927)) (lf 1532077) (lf 62127843385361) (lf 15571026104)) (node (lf 1812127763) (lf 33538661720085) (lf 1777817) (lf 3219847)) (node (lf 48930482233353) (lf 139100905906333) (lf 53332690051105) (lf 3473729)) (node (lf 1318945) (lf 99135754527527676485877828) (lf 69826572574767) (lf 3375485))) (node (node (node (lf 7305658333200028598407) (lf 1966192) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906218125) (lf 123709085524113) (lf 14020088513050675347548)) (node (lf 1946361877) (lf 1499191) (lf 9224371956933029675162) (lf 3178773)) (node (lf 10404369013426366930962) (lf 69823216705591) (lf 9445746397715736690848) (lf 3244363)) (node (lf 88521357631633) (lf 1794255) (lf 1974385) (lf 86871082516496))) (node (node (lf 110510650499205) (lf 1450033) (lf 6241689621) (lf 69826438225983)) (node (lf 810731505810817156) (lf 855784546461073558) (lf 139103322218701) (lf 3359007)) (node (lf 103914654638229) (lf 1441185969645944864) (lf 1071984270166999206) (lf 3514795)) (node (lf 12081004709) (lf 13758931085) (lf 974965) (lf 1245208)))) (node (node (node (node (lf 2483200005) (lf 126454441230366) (lf 2483200005) (lf 2483200005)) (lf 3288653833) (lf 8781650092566125265038) (lf 137454121795762)) (node (lf 927837191354310790) (lf 3959857203) (lf 122060287819926) (lf 141304359002337)) (node (lf 100615985488019) (lf 4094074909) (lf 140202833862863) (lf 3506485)) (node (lf 122608365609119) (lf 15503794375) (lf 139104396091597) (lf 3408241))) (node (node (node (lf 2617368583) (lf 139650191573046) (lf 2617368583) (lf 2617368583)) (lf 3288703013) (lf 132505178595529) (lf 8389615707)) (node (lf 14161191059) (lf 11363716799950764785684) (lf 14564270233) (lf 3293443)) (node (lf 10330573015638421438472) (lf 1135011022429847708) (lf 106389051217826615441096736) (lf 3178821)) (node (lf 2214846481) (lf 99135754527527676485861384) (lf 13503521126143398363182) (lf 3473789))) (node (node (node (lf 4899020807) (lf 138553901154406) (lf 4899020807) (lf 4899020807)) (lf 7449468967) (lf 8855446076609906966672) (lf 114852565098911132447113276)) (node (lf 29139004465157) (lf 11437512784544503578662) (lf 6241869853) (lf 3375385)) (node (lf 120407194837147) (lf 140200551866551) (lf 1892455) (lf 3375445)) (node (lf 123705863954577) (lf 6241787981) (lf 13577312605488510992432) (lf 123154966773776))) (node (node (lf 900803497552822404) (lf 7583703087) (lf 12544308438262711205908) (lf 14093884496544365527102)) (node (lf 17044108140551) (lf 12416622745) (lf 1008927827197264028) (lf 3227943)) (node (lf 121508719730837) (lf 175926021586976) (lf 1908841) (lf 3359079)) (node (lf 3691372583) (lf 1695823) (lf 1007735) (lf 139648178307096)))) (node (node (node (node (lf 11074084997) (lf 100067638165556) (lf 11074084997) (lf 11074084997)) (lf 1333122666856742920) (lf 62128917192783) (lf 8523800679)) (node (lf 6493974569610265067656) (lf 12282405043) (lf 6510288921) (lf 17249050865)) (node (lf 10671546503) (lf 68723570810925) (lf 14967070879) (lf 3424567)) (node (lf 105014031999119) (lf 13893165191) (lf 138554573168812) (lf 3506545))) (node (node (node (lf 10134560903) (lf 131954818023496) (lf 10134560903) (lf 10134560903)) (lf 7315234829) (lf 132505178595473) (lf 17114833147)) (node (lf 7748434236364146507923) (lf 103916265447603) (lf 8255135771) (lf 3449251)) (node (lf 119307817394325) (lf 4228341791) (lf 12986944727638820388896) (lf 3342663)) (node (lf 2214830097) (lf 7969930299079227113608) (lf 140203907735759) (lf 3383707))) (node (node (node (lf 40133852274697) (lf 139654889193596) (lf 40133852274697) (lf 40133852274697)) (lf 16040468655) (lf 745555) (lf 141304224653501)) (node (lf 86321931657363) (lf 101717107957927) (lf 68725987057741) (lf 3490073)) (node (lf 981886983818403986) (lf 140200551833759) (lf 108203214755541699262988326) (lf 3539285)) (node (lf 123705863905425) (lf 7315497029) (lf 132507192074417) (lf 138548129792016))) (node (node (lf 112710479126669) (lf 401425) (lf 14967054547) (lf 141304358985919)) (node (lf 30238650327047) (lf 94905178124558541550665754) (lf 53332690034719) (lf 3457321)) (node (lf 8117414157133615939732) (lf 4899512325) (lf 7584161865) (lf 3506535)) (node (lf 6912532487) (lf 5436465167) (lf 1007699) (lf 109961632350236))))) (node (node (node (node (node (lf 1204359) (lf 138548935098396) (lf 1204359) (lf 1204359)) (lf 127005875364007) (lf 14966989007) (lf 111830139851395718072385586)) (node (lf 113809185431687) (lf 132503030833297) (lf 14564253847) (lf 1153061709118554334)) (node (lf 10268893331) (lf 16845889723) (lf 12913153249393756454942) (lf 3244331)) (node (lf 52231030431767) (lf 1630279) (lf 16175145161) (lf 3309933))) (node (node (node (lf 13221666949) (lf 139650057355316) (lf 13221666949) (lf 13221666949)) (lf 483375) (lf 53331750395921) (lf 17181769944)) (node (lf 7674638256168252833928) (lf 12550824083) (lf 15101272217) (lf 3162371)) (node (lf 48929945346069) (lf 103915996946589) (lf 9371954918371161129118) (lf 3375425)) (node (lf 8191210140627843104910) (lf 48933166964805) (lf 62129856897103) (lf 3449251))) (node (node (node (lf 11208417415) (lf 131956428636256) (lf 11208417415) (lf 11208417415)) (lf 11611185293) (lf 123709085556881) (lf 16846119099)) (node (lf 3556941843) (lf 828761849185206420) (lf 14967070875) (lf 3178765)) (node (lf 7969822190145161576584) (lf 4228243487) (lf 8302034753247350751392) (lf 3539273)) (node (lf 6509830161) (lf 181425459019852) (lf 1080995317645164718) (lf 3539327))) (node (node (lf 110510650499207) (lf 16040583343) (lf 6241804309) (lf 1153060608667254972)) (node (lf 99516071190661) (lf 855785096552530070) (lf 139103322218715) (lf 3440925)) (node (lf 85837127663781805736230924) (lf 1144019321196232862) (lf 127008828350631) (lf 3440993)) (node (lf 29140078338053) (lf 14832771277) (lf 8892402629997261095088) (lf 100065759117336)))) (node (node (node (node (lf 1409359877) (lf 109961766567966) (lf 1409359877) (lf 1409359877)) (lf 126455515504774) (lf 13893165199) (lf 1859795)) (node (lf 113810124955783) (lf 131953275011216) (lf 122060287918278) (lf 1148555359906676926)) (node (lf 100615582834823) (lf 8389107771) (lf 15101321423) (lf 3375413)) (node (lf 88521357615255) (lf 1468229558850871302) (lf 68727060930605) (lf 3309935))) (node (node (node (lf 1543577607) (lf 126456051843126) (lf 1543577607) (lf 1543577607)) (lf 1532079) (lf 62128917192721) (lf 140753059381432)) (node (lf 5570224147) (lf 64325524299813) (lf 15101272265) (lf 3227907)) (node (lf 10330320810210796666888) (lf 851282596235411612) (lf 53332689952801) (lf 3506497)) (node (lf 2214846493) (lf 99135164195684672269221896) (lf 69826438291535) (lf 3391869))) (node (node (node (lf 1122313) (lf 2064508) (lf 1122313) (lf 1122313)) (lf 8707709976289488437388) (lf 132505178546321) (lf 14020088513050675347516)) (node (lf 29138736029701) (lf 30239992635415) (lf 1810525) (lf 3211543)) (node (lf 10404369013426501148690) (lf 69823216672815) (lf 9445746396616225063072) (lf 3293515)) (node (lf 123705863954589) (lf 14631420108) (lf 62129856946257) (lf 98965710602256))) (node (node (lf 110511187370117) (lf 401455) (lf 7852302357) (lf 14093884496544902529118)) (node (lf 1237015) (lf 101717107974297) (lf 123709890863261) (lf 3293473)) (node (lf 103914654638221) (lf 175926021685296) (lf 1044962122311188646) (lf 3539297)) (node (lf 11544076420) (lf 15906611405) (lf 1007733) (lf 126454038577176)))) (node (node (node (node (lf 4630814725) (lf 131951999451166) (lf 4630814725) (lf 4630814725)) (lf 7046832167) (lf 1712209) (lf 1024117)) (node (lf 1187857) (lf 3557187603) (lf 122059885166742) (lf 17249067249)) (node (lf 10671546515) (lf 8389107765) (lf 123710025097375) (lf 3522869)) (node (lf 105014032031895) (lf 13490512007) (lf 139104396091565) (lf 3441009))) (node (node (node (lf 2617434119) (lf 123158724870216) (lf 2617434119) (lf 2617434119)) (lf 7315267629) (lf 114912858284177) (lf 8389615675)) (node (lf 10403111059) (lf 11363716796102272647188) (lf 6376104027) (lf 3326211)) (node (lf 88520954929301) (lf 1135011022027194524) (lf 12986944728738600517664) (lf 3227973)) (node (lf 6509830175) (lf 128106595147913) (lf 13503584176538181550126) (lf 3506557))) (node (node (node (lf 1677795333) (lf 139653412798566) (lf 1677795333) (lf 1677795333)) (lf 7449468943) (lf 8855446076609906933904) (lf 14020088509751603462204)) (node (lf 3557007381) (lf 11437512784544503578646) (lf 6510321741) (lf 3408153)) (node (lf 120407060603027) (lf 140200551866527) (lf 61029808136231) (lf 3391829)) (node (lf 88521223381137) (lf 7315529805) (lf 13577312605488242360368) (lf 1179664))) (node (node (lf 9887797121270329483268) (lf 401453) (lf 12544308436063285182484) (lf 14093884494345342271550)) (node (lf 30238650343447) (lf 101717040857240) (lf 1135028616763637916) (lf 3375401)) (node (lf 121508719730829) (lf 175925887369248) (lf 62129454243913) (lf 3408231)) (node (lf 6912598055) (lf 5436465223) (lf 974931) (lf 86871887822876)))) (node (node (node (node (lf 13221568645) (lf 109963242962996) (lf 13221568645) (lf 13221568645)) (lf 1333122667527847944) (lf 53331750412305) (lf 8523800631)) (node (lf 7674566190327676371080) (lf 12550840499) (lf 5973286937) (lf 17249050849)) (node (lf 12282224791) (lf 68723570810909) (lf 17114587343) (lf 3473719)) (node (lf 122608365592719) (lf 15503777927) (lf 131957301805228) (lf 3539313))) (node (node (node (lf 11208302727) (lf 138551887888456) (lf 11208302727) (lf 11208302727)) (lf 11879686309) (lf 123709085556937) (lf 16980599003)) (node (lf 1220629) (lf 101716973740197) (lf 14967087323) (lf 3514795)) (node (lf 6789122479188201341064) (lf 8523341883) (lf 141302345490641) (lf 3408201)) (node (lf 6509830173) (lf 8560262138234951729288) (lf 140203907735727) (lf 3408255))) (node (node (lf 4899086345) (lf 12819226791) (lf 679955) (lf 1153060609606910172)) (node (lf 99516071190675) (lf 105015777091751) (lf 68725987057693) (lf 3522841)) (node (lf 981886983952621714) (lf 140200551768223) (lf 108203214782563847118569510) (lf 3211615)) (node (lf 725166411895472272) (lf 5167947789) (lf 141303419363537) (lf 139647641436176))) (node (node (lf 112710479093893) (lf 925745) (lf 14564352199) (lf 141304358887647)) (node (lf 10256524826167014998022) (lf 12819341499) (lf 69825498701903) (lf 3506473)) (node (lf 8117414157133615939724) (lf 1459208065542299652) (lf 1621357445551800392) (lf 3539303)) (node (lf 56628540203047) (lf 6375989319) (lf 1007667) (lf 123155772080156))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x217e032806b0011 0x1b64430c7a70ecd 0x219614e82e690c7 0xd44433c6330ce5) (w 0x17f423848698c3e 0x17f4339486b8c9a 0x34c15a486d8bee 0x21c6149861b10df)) (q (w 0x1c62439c51f091d 0x21de36a88758f7a 0x21e6149813105ae 0x140c434487b81a6) (w 0x21f63d887ae90d3 0x9a4049487f8eca 0xfc425f83ce9103 0x19c2441c17902fa))) (q (q (w 0x182c34348858b4a 0x60c180815e910f 0x17fc16b488982f6 0x18f432f488b8ce6) (w 0x223e0868490911b 0x1eb4448c7bd0f75 0x54407081789127 0x143c1c88494912b)) (q (w 0x6e4066812e912f 0x193443e87949133 0x32c15a489b8ba6 0x2236348888c913b) (w 0x1b9a372c7b10dc9 0x1ca244fc7130f4e 0x1eac3a548a18f62 0x229631e86629147)))) (q (q (q (w 0x1eec453c7bd0ec5 0x189a455c53b1153 0x1e9c38948ad8d22 0x22c643a870e915f) (w 0x1d5a459c35d05cd 0x22de3b288b58f62 0x22e60b3889f0571 0x1cbc45dc76d0ed5)) (q (w 0xdcc45fc53b117b 0x230e45087109183 0x231e15888c586da 0xbee25e82fb029d) (w 0x1d6225ec3950925 0x11e437388c98f4e 0x144c24848cb82ce 0x233e31e8660919b))) (q (q (w 0x148c468c3970929 0x23561a2867291a7 0x1c9a46bc7bd0e4d 0x72c0d048d990ea) (w 0x1cac45782ba91b7 0x231e463836d0be6 0x14d2317c5870c5d 0xac225cc4bb0972)) (q (w 0x1e4a158c2bb0be6 0x23763ba82bb8f7a 0x1ba246fc8d906e9 0x1d843a746e98d7e) (w 0x238611483c70e16 0x22471c2a10589 0x17c423d48e5872e 0x1ae4386447388e6))))) (q (q (q (q (w 0xcac33145f18452 0x239e19c83748e1b 0xb12447c523111d 0x22f41ba48e9853a) (w 0xf941e048eb8a76 0x1ae436943e5877e 0x23b611f82308da7 0x199a477c7b10e21)) (q (w 0x23ce27988f18b2a 0x23d63ad876d0e29 0x14f247bc477056e 0xe5c24948f9916e) (w 0x23f619582c491f7 0x1eea47fc3550461 0x24061ba88d791ae 0x1d6a481c8f908f5))) (q (q (w 0x186c47b49058eda 0x7640e5881091ef 0x24262c58666920f 0x1dd2485c5130929) (w 0x18e433947758f7a 0x243e30982e8921b 0x1512488c63f0999 0x13ac1e7491389da)) (q (w 0x245e3028476922b 0x1eea385c70b0451 0x55c26642bb8576 0x41c004415788ca) (w 0x137c0b349198222 0x23f614e88fc9237 0x1eca48ec8d906e1 0x194415a891f915e)))) (q (q (q (w 0x186406584df063e 0xac448f86509243 0x249646182b49247 0x20fa493c49b1071) (w 0x19ec32449298936 0x217a262c22f098a 0x126c3f4485f82a2 0x24b643a87ac9257)) (q (w 0x148c447860b0d1d 0x194449682d4925f 0x24b631983450c3e 0x24c63f282f10fcd) (w 0x24c417982f51039 0x24c624d8828903b 0x17fc24884f911a9 0x1eec16d82d501de))) (q (q (w 0xdd439386c30e32 0xb52499c3450c3e 0x3740044935868a 0x249a49cc0e3126f) (w 0x247416a493b872a 0x1eba49ec61f068a 0x24fe1b888a19142 0x1be24a0c3171259)) (q (w 0x1caa4a1c7110f62 0x24f24a2c6fb0f4e 0xad24a3c315037e 0x6dc3f149498c0a) (w 0xf1c451878a9297 0x78410d494d8b6a 0x25461a58374929f 0x1e9c3a04953836e)))))) (q (q (q (q (q (w 0xecc4abc76712ab 0x1a1a4adc53b12b3 0x1e9c38e495d8c7a 0x19cc16a895f8f82) (w 0x258e02f87c892c3 0x1c1c4b2c7a50d5d 0xca411849678002 0x25ae3d386fa92d3)) (q (w 0x1d324b4c32312d1 0x25961e3800112ca 0x14f443fc87f0ca1 0x229e453871892db) (w 0xb1a4b7c7a50e99 0x1ec439f4971853a 0x13ac266473f8eae 0xd141ba497382aa))) (q (q (w 0x25de14982d492eb 0x25da4bcc07d013d 0xcb4118497b8c3e 0x13cc48a4325864a) (w 0x25f64548672922b 0x6a40d1830506c5 0x1ade35c86b692ff 0x8c235cc30b0595)) (q (w 0xb1c1628353048a 0x224c0c29d10ca 0x18524c1c0e901c2 0x16d433849858546) (w 0x13fc38e86bd0f82 0x261e30f896105aa 0x11c423a837d01b5 0x1e2c4c386050536)))) (q (q (q (w 0x1c1435486ad0d9a 0xc3c18d82290e06 0x1ebc32686510476 0x18cc26c86170eae) (w 0x22ec29940db868a 0xb7417b423b8f8a 0x38447142bf857e 0x132626486148d5b)) (q (w 0x23f2366c2a30461 0xd144bd47c581d2 0x1f9440e886491c7 0xd144b0497b8fce) (w 0x262e16682f69313 0x186c26d80d708e9 0x263e15582f6931b 0x1a3412f82df0415))) (q (q (w 0x12c31386290906 0x264e12f820a9323 0x15944cac4830c4d 0x266649f8650932f) (w 0xad44cdc8c306e1 0x267e214853c933b 0x17942028599079d 0x264c34649a18bd6)) (q (w 0x264e2b4804b132e 0x1a324cbc87f0a6d 0x178a16fc2df132a 0x18a2121c5eb0486) (w 0x15a42b2899305be 0x264e12c820a85bf 0x1d124cac6450461 0x87c1d986ff0eda))))) (q (q (q (q (w 0x268e13f857d0852 0x4d436fc6c10dbd 0x269e06687f8934b 0x11d24d4c8c90f65) (w 0x1ecc3ad86510bfa 0x1c4c38a86bd0d7e 0x1ac435780008e27 0x1c4e30b87128eb7)) (q (w 0x181435e875908e9 0x1c4c32882b50f66 0x1b5c09a49ab8c2e 0xb7e16f8850935b) (w 0x24ec4d7c3171355 0x18cc3f680d309b2 0xfa42d049b185be 0x268a2d0c5e50bd6))) (q (q (w 0x26d642689b380c2 0x26d411582590b41 0x7cc41082f10416 0x159402583870c96) (w 0x26c43f6893b0ad2 0x20e22d0c5650c52 0x12422d0c5a1072a 0x11c407784f908b6)) (q (w 0x1d943ac81330a6e 0x1ecc35d86bd0dae 0x34c4d749b18f5e 0x26de26c8821135f) (w 0xc3c3c8c5f10f21 0xd144c383191373 0x1844d8882d0ca2 0x71426c86170c66)))) (q (q (q (w 0x162c2f349b18b9a 0x26ee29e864d082e 0x1aec35e87650f66 0x136430b87570eb2) (w 0x261c13b89b8937b 0x20a41a28933127a 0x11c422d86051362 0x26f42e684d90c2e)) (q (w 0x4c2499c633038a 0x1b0c24886d501de 0xb544b0871909f2 0x1814234882d068a) (w 0x26ea234c45b0bee 0x136430b87630f5a 0x1e2c3d586aa930f 0x3e427f85b50002))) (q (q (w 0x187c16d88d50ce2 0x1eec41683451363 0x3444c386c30e32 0x24cc23484750186) (w 0x82c1288259137a 0x7cc2aa89b705e2 0x24ec2b485650096 0x136430b83950c66)) (q (w 0x1a942e687ed038a 0x189429486690c96 0xf7432644698b42 0x1d3435d83c70f5e) (w 0x13ec1ba86b10e52 0x19cc12985b30d5e 0x1eec4d880010ce2 0x261c23a86c301a2))))))) (q (q (q (q (q (q (w 0x136430b8633137a 0x3cc07c85cd038a 0x187c16a860505b6 0x192c35281f31326) (w 0x1abe16685290cd2 0x1c9c4c3826d06e9 0x1aa43c285908d63 0x13fc499c3c70e92)) (q (w 0x14dc18c83dd09f6 0x1ebc3b586510c9a 0x1ca439786bb0d7e 0x136430b863306ea) (w 0x1ebc3b589ba936f 0x1ca439786bb0d7e 0x1ff24dcc4d90c2e 0x4d400480e100c2))) (q (q (w 0xb1416180bf004a 0x26ee410882d053a 0x14f43b386bd0db2 0x26ea4dfc5e7082e) (w 0x19343d786bb0dae 0xc2c18d89bf0b16 0x26dc13689b906e2 0x1ac436187190d5e)) (q (w 0x17340e286170aaa 0x14a4334864b0d4a 0x1abe31984d9135e 0x1ac610386cd05cd) (w 0x20b443284870c59 0x1abc19c83451042 0x15a42b2804b135e 0x13641ca86331276)))) (q (q (q (w 0xc2c47488208d5f 0x1d9435d87af0ca2 0x11cc20b80d30a7a 0x136430b89bd0bce) (w 0x219418382308d9b 0x23a60f6829d0c2a 0x26f436680bf08e5 0x8fc47446cd89b2)) (q (w 0x26de14e82c291d3 0xc5c40f842b0f9d 0x1d6435e87b30ca2 0x136430b890308f6) (w 0x14f443086fa88f7 0x20823acc21f0df7 0x9044db847b01a6 0x185223dc1c5050e))) (q (q (w 0x8c435882a3060e 0x1b34474847b040e 0x15a42b2848708fe 0x7141ca893b0ace) (w 0x1b04380447b840e 0x1b3636087208d63 0x24d44148061075d 0x14f43b386bd0e82)) (q (w 0x105c2fb86050e32 0x261c2f384710d86 0x11ec1058259137a 0x12c0f983870c5a) (w 0x18cc49d85690aca 0x71426c8617072a 0x14a4334864b0d4a 0xc1c1b343af8d5e))))) (q (q (q (q (w 0xa7443289810c2a 0x18b4243882d040e 0x24d441085670aca 0x17dc30280bf0e32) (w 0x11c423986c308b6 0xebc2f089bd130e 0x1a9423486af135e 0x15940f98529038a)) (q (w 0x192c3f6893b0ad2 0x185c31986690b42 0x15f41d943af89b2 0x11ee03084698852) (w 0x17860698293056d 0x20e22f3c6c10e2d 0x259c11446af86fa 0x1c5e17889708e03))) (q (q (w 0x8623d9c9570a79 0x1f6c13e842b0df6 0x1bee0e280611346 0x17fc389c7130569) (w 0x34c30b89af062e 0x23a630b871290c3 0x11ea383c7070451 0x14f43b386bd0e82)) (q (w 0x1d060e284d90852 0x4d24abc60305a9 0x1d04426496780c2 0xb5419c868e8e83) (w 0xe1c3a0883892e3 0x21423a0c3951276 0xf1a3a0c7410d2e 0xebc3a0474d8e9a)))) (q (q (q (w 0x8c21d7c5a10fda 0x195a190c3270642 0x17f432845a19142 0x1aec3ab87af08e2) (w 0x1e663cd87988e83 0x14f42ec89878ed2 0x26ee27c868e935f 0x21424dec6971099)) (q (w 0x21624dfc84f0d22 0x216a4e0c6910d2e 0x27064e0885d0d3a 0x8c410586411309) (w 0x90e2f5824304b2 0x17ae4df899110a1 0xcac386860d0591 0x26460308132930b))) (q (q (w 0x270e0f983871365 0x17ae2b485650bd5 0x271638887b10dad 0x133c1f380a10df5) (w 0x213237dc6670bca 0x7401086fb0b2a 0x9644d981e103de 0x166c32d823104c2)) (q (w 0x26d232dc64103e6 0x178e1c383e70bc6 0x199c160824503d9 0x18fc1e7865b0bc6) (w 0x7cc1c382bf0c2a 0x189c23f88390c52 0x24ec2b385690aca 0xafe3f6839b072a)))))) (q (q (q (q (q (w 0xe541c389b51071 0x1a743f681f31276 0x1b043cf42bf857e 0xb12160c7310bb2) (w 0x7403a45e3804a 0xe544e188388cb7 0xb1237dc93b0fda 0x34c15b49b3848a)) (q (w 0x187c49a42b78c36 0x3dc1a8887a9387 0x189424849c78c3e 0x14ec26784f90cc6) (w 0x2726309860d0a7a 0xdc4148830b0585 0x1af438c872b126a 0x187c36a86d90d86))) (q (q (w 0x196430a46bd868a 0x237c49a49cb8586 0x1d0a4e6c61f068a 0x273e36d87438f36) (w 0xaa24d3c0d3134d 0x273c09a40b98172 0x24d42ff88d48553 0x1d8c36187190f76)) (q (w 0x274630f81c50a76 0x274e214842f0fa5 0x26da47cc8f908e5 0x1cac1ba49d585e2) (w 0x184154846893af 0x6cc0d4880e8553 0x218c29e41b3835a 0x21924edc13513b3)))) (q (q (q (w 0x3dc16d49dd85e2 0x1b043b749df8c3e 0x24d418587211392 0x1b06148861f127a) (w 0x16541e7863f0c2a 0x97c12c81b30bca 0x7cc105882904c2 0x1a743148243082e)) (q (w 0x268412086668367 0x8c42ca872187ce 0x185431f8641079e 0x90c0d9820705ba) (w 0x18a4241848708fe 0x12c41e869d0c4e 0x24ec2b385690aca 0x90a0d9c39b072a))) (q (q (w 0x26d42cd804b0e42 0x18fc32083cf0462 0xe1c31282dd0c2a 0x1a744da42dd83e6) (w 0x124416e86290e43 0x15a42b281f3070e 0x81c1cd893b0ace 0x1c86390862685bb)) (q (w 0x26861c3847f88fe 0xb72390c1f30e41 0x26843908483090e 0x24ec2b281f3070e) (w 0x25dc43b813485bb 0x1ae449e472181a6 0x272c09a8291017e 0x18439088230d7a))))) (q (q (q (q (w 0x20c40e283450c3e 0x1ae60f986290d3a 0x33440289151309 0xdf44d846bd817e) (w 0x17fc302829b08ee 0x1eec3ab89350be6 0x1b5c36186bb0e32 0xd1435e81350daa)) (q (w 0x20c430f82f7038a 0x1b0441646bd80c2 0xf3c31f8615038a 0x90c2f284170b2a) (w 0x155424386250d7a 0x9441cd856903e6 0x1ae4025820b04b2 0xafc37d81b305ba))) (q (q (w 0x24ec3f683af0bd6 0x19ca121c5650ace 0x121e49a82bf8bfe 0xd1430f87190f76) (w 0x3e426889648c4b 0x4cc29b80c301a2 0x1b0c36a8763026a 0x274421084190c4a)) (q (w 0x21dc0994625838a 0x124407782db0d73 0xd14030862509f2 0x1a7441881c50c3e) (w 0x15940f982430c4e 0x17ac0d982dd1276 0x11fc3f686fb075e 0x7cc1c386fb0366)))) (q (q (q (w 0xebc2f5893b0aca 0x22d436b41b38fda 0xb7626b84708487 0x11fe35486a70001) (w 0x17ae1d4846d0a79 0x213a312c35113bd 0x1bf20d9c3af0366 0x1a9e36d83af8f36)) (q (w 0x194429b86311375 0x1aec35f87af0ed6 0x1aa61bb87290e5e 0x1b6235ec0f90265) (w 0x1b0639586bf8f4e 0x1b661ba86c38262 0xb4a37dc63d0d11 0xb62169c2db0bf2))) (q (q (w 0x105c1e142db8526 0x1c8636081328dfb 0x266210cc9450431 0x18cc49e83450be6) (w 0x1d5e06781348be7 0x19423b5c91d12ed 0x1ebc3ddc2b50bfe 0x4ca35dc6bb0e22)) (q (w 0xa1c0514711939e 0x26164d2876e922b 0x18643db87150f75 0x29403e84528f77) (w 0x14f24d0c1d7013a 0x26961ba88bd917a 0x26843fc81bf09b6 0x268c027805f0f9e)))))))) (q (q (q (q (q (q (q (w 0xe541cd881f0852 0x208c413827f068a 0x82c34e869104c2 0x207417a8993104a) (w 0x12c1c381f305e6 0x6cc092893b0a52 0x26d6256862c9363 0x26c60d985651362)) (q (w 0x26c44ddc4ad0c4d 0x26d24d8c1b30aca 0x15944da49c985e6 0x268a4e5c1b305e6) (w 0x187c4c449cf80be 0xfac22949898526 0x17c3eb80a5013a 0x20e442689a3009e))) (q (q (w 0x264c1c381f30a52 0x82c31382610d3a 0x237a1f5c4ad0096 0x21341a288e304fe) (w 0xfac4df81ad105a 0x12b4313869d03e6 0x6cc49d85650736 0xfae1ca89cb1362)) (q (w 0x4340d0885f0281 0x71c40c87dd08a7 0xfec2da485f836e 0x206428186770a76) (w 0x1c143d5878b08a6 0x9dc18687dd0452 0x217c1ba893d04fa 0x187c149804b1272)))) (q (q (q (w 0x1ef43b18727068a 0x1c743d387c10e32 0x251a229c1f311c6 0x9f43ee47058526) (w 0x114c0d681d706ea 0x98412f8705100e 0x1ef4393820b04a2 0x238c2e68719095a)) (q (w 0x7cc33486a5068a 0x114e41985290096 0x13c02f89a10fb9 0x264c10582611346) (w 0x7cc1ca839b107e 0x2704294804b070e 0x6cc229885d0d2e 0x272c1f585551276))) (q (q (w 0x35c49247059362 0xa4c13f83770c36 0x6fc18a88331382 0xfac2298705100e) (w 0x24ec0d989b11396 0x2ec30a43eb8aaa 0xfac4dd40bb82ba 0x1c4a1f5c1b30aca)) (q (w 0x114e30c831f01ae 0x25da059c0b30345 0x2fc23a47058686 0x1c664cd82b28e27) (w 0x1244230846302b9 0x97c0d481ab0396 0x12b4105822f04c2 0xa4c4a0471d8096))))) (q (q (q (q (w 0x272c38e885f901a 0x18640d981f309f2 0x203246fc3eb09b2 0x26243fd49259312) (w 0xa4405c845311b6 0x1c7424484c50c2a 0x8bc130825f124a 0x192c02581f30416)) (q (w 0x272c26c86330556 0x6cc49d856711be 0x192405d471d87d6 0x2ec26584c88177) (w 0x186442f40bb8396 0x26d40f982f3021a 0xfac0d9856509b2 0x12d431644c98e3a))) (q (q (w 0x6dc4dc83708c93 0x264c35283170696 0x1324256862d05e6 0x15a42b2804b0c66) (w 0x192c0d9893b0a52 0x131430a44c987d6 0x6840d480b90912 0x2142262c22f021a)) (q (w 0x228c3af44c98992 0xc04198471d878e 0x82c1aa868e8ebf 0x24a42fc22f0c8a) (w 0x9f41bb409384c2 0x1aa40db880c9147 0x82c13f825f125e 0x1364256862d05e6)))) (q (q (q (w 0x237e179862c91b7 0x5e246dc8db1061 0xb4c1a187f700fe 0x1ebc0af87b10e36) (w 0x3bc09c81071232 0x190c2488651079e 0x24bc347860b0c62 0x82c115825f0662)) (q (w 0x12b432581f310be 0x23a422980bf0c5a 0xaac4e488db0526 0x136418b84ad0c32) (w 0x1c1413f88168f5f 0x186435489970bea 0x220c3fb485f862e 0x217a441c1ad036e))) (q (q (w 0xcc44418537114e 0x1854115822f0172 0x23a422980bf0416 0x192c0f982cd0526) (w 0x136418b86970556 0x2e6341867b09f2 0x122405c88df1059 0x1a5c02587af0a46)) (q (w 0x1594264839b095a 0x6cc49d85690ace 0xbd431640b987d6 0x6dc18d86a88663) (w 0x24bc4d0880b0ff2 0x98412f87cf009e 0x82c13f89cf1346 0x208c31682f31326)))))) (q (q (q (q (q (w 0x207c29481f30d2e 0x185c26c84ad0662 0x6ac05d84c48913 0xa44077880b09f2) (w 0x24d416988690ce6 0x36c3d8871b0f7e 0x8bc128826104be 0x207430f83450416)) (q (w 0x49402581f305e6 0x1a942e688270c66 0x207c31685290c96 0xe1c24484ad0662) (w 0x15541ca839b0096 0x24ec2b485670aca 0x2e605c83eb0366 0xcda05dc2450669))) (q (q (w 0x26ea06dc333045a 0x2e62b281b30172 0x6ae1ba88d905a5 0x18a20d9c4a50c4d) (w 0x10142a3433385e2 0xfae2c585d4866f 0x210a198c4ad0661 0xb7c42886990172)) (q (w 0x1226361837685bf 0x131618d81b906ed 0xb9a229c4e508a5 0x277a264c2f30216) (w 0x159e1a280f70d72 0x15f410f86a70269 0x18410f46a980c2 0x129431546b98afa)))) (q (q (q (w 0x1efe30085588f5f 0x11d23e7c5a50cdd 0xaec2eb47f989ca 0x8ac11683668577) (w 0x207e39f83b4903b 0x3a44db82ff0669 0x143c2474827804a 0xa742f189d490bf)) (q (w 0x1184284848e8bc7 0x464231849290d3 0x18402d87d29107 0x1d143b6877c914f) (w 0xa7c0f782c28e8b 0x12c174477d845a 0x13dc2a248db8092 0x16bc2d888e09233))) (q (q (w 0x24be2c2862c924b 0x12943164935895e 0x250612f820e9277 0x184c487898985ce) (w 0x26c608684949337 0x25024dac03f028d 0x124c17482e711b6 0x7416349418226)) (q (w 0x15624dcc0e70292 0x1e6c3bd49bb8bf6 0x1e6e289854c8ef7 0x270621c850f0a99) (w 0x272e28484e90a91 0xb9c12c810f041d 0x6c0a149cf85ca 0xbfc05d49df828e))))) (q (q (q (q (w 0xb2a05dc2c7058a 0x81c17249e181ca 0x27960a9830893c7 0x279e00d801d0595) (w 0x1a22476c25b11d9 0xfa42a749e98c12 0x1ade35b800093d7 0xba24f6c5110929)) (q (w 0xbfc1b349ef8412 0x23fe1ad88fe93e3 0xba24f9c4e50ca1 0x27d614e886504be) (w 0x16941b988d70ced 0x21944fa89f086e7 0x26ce4d982c693e3 0xdca4fbc5110921))) (q (q (w 0xce4175437384fe 0x16942ea49f983e6 0x9fc13e87da93f7 0x1cc6399873093fb) (w 0xb144fa898113e1 0x18cc32849ff853a 0xfc021809c9403 0x281634c87ae9407)) (q (w 0x3aa503c6a30f5d 0xb92504c0070006 0x1e9c3bc4a0b808e 0x186c06b87f88ef3) (w 0x283631986708f4f 0x1fea317c4af0c5d 0x2652507c8330636 0x2846346868b0b7e)))) (q (q (q (w 0xdfc1e3896f0e6d 0x42c459496f8b1a 0xd5c3454a13853a 0x7ba50ac9950462) (w 0x2202010c021048e 0x10c04942478826 0x220625188968127 0x18ba44bc2ef1425)) (q (w 0x474469462f8d46 0x178630d85e091a7 0x22122f1c2f10bc5 0x187c46a4a138c3a) (w 0x11ee250847a91ab 0x159a3fcc6170ff1 0x187c4b04a178362 0xdce30e837292c3))) (q (q (w 0x24c0c9f51301 0x1aac00046b58d6a 0x635980008d57 0x8a2359c7030451) (w 0x1c8c17e42298e12 0x1c0e3a483c685fb 0xf1a384c74b078d 0x1d441e347238e9e)) (q (w 0x1d263b98550878f 0x181a2a8c7710aa1 0x1e8c303474b8f42 0x1bb63de86ec8c0f) (w 0x1d2a17ec7bd05f9 0x1db436e474b8f62 0x1bae39986ea8dbb 0x1c0a359c7a90d65))))))) (q (q (q (q (q (q (w 0x1eac35547038f52 0x1c263d587088d57 0x1bd2379c7a50de5 0x1e9439b46f58f4a) (w 0x1cde3d2873a8e67 0x239dc78d0f01 0x1e3411440018f1a 0x1b2e3b086ca8453)) (q (w 0x1ce2377c7610ddd 0x1d8435a47398ec2 0x1c8e3b087228d6b 0x201a371c7250dc5) (w 0x1c02392c315062e 0x7ba3a7c297052a 0x1d4616389b3003a 0x13941bb86bb0e51))) (q (q (w 0x1d8606b861b062a 0x1db62858515079d 0x1dc62cf824b0cc5 0xd823b9c8ff05cd) (w 0x18f44ae868b04ce 0x1dc63b8865e8f03 0x267a3c6ca0305d1 0x1e8e0e287a18942)) (q (w 0x1e9612d82650139 0xa7c012c0250585 0x11744b242c38efa 0x13643d1477d88be) (w 0x4d412184728f53 0x1eae26d80cd0487 0xad23d8c7b30769 0x1ece47788b5122e)))) (q (q (q (w 0x1ef64d585ff11d1 0x23a60fb81fd0e01 0x1d6a48bc63d0d15 0x13cc0bf499f81e6) (w 0x243627d890c9357 0x286620e8425078d 0xb242cf860d0cc9 0x60c010807b00fa)) (q (w 0x287630584929437 0x14da064c0c90269 0xa7c4f24a1f89fa 0x4cc168821e9443) (w 0x175c336853a85a3 0x288e13f83768cdb 0x18fc28e846112e5 0x118c08b80bc92e7))) (q (q (w 0x289607081510542 0xb4635886df05a1 0x19b63b7879f0cd9 0x404368c0010da1) (w 0x34406180370203 0x1b7c09a8133043e 0x1e1c2c94a278d62 0x3e435b4a298e46)) (q (w 0x4d409980d10186 0x3cc06181309457 0x15c02886b6945b 0xf1a517ca2d1456) (w 0x14f429d84d709fe 0x28c624e8a2f1432 0x2434519c8a90a6d 0xb5a51ac4d109f6))))) (q (q (q (q (w 0x14da14dc0f30536 0x245a51bc4d109f6 0x28ee4098a398a46 0x4c250fc4d1143d) (w 0x1adc51ec0c301e2 0x29061f7859e947f 0x22d4448886d08e9 0x21b629b87650ec6)) (q (w 0x11d430285f705ad 0x1b5c36a88b510ea 0x2862521c0f70262 0x28fe24e8a1f147e) (w 0x1572522c523091d 0x140c33b4a4783f6 0xfbc3314a4986a2 0x292e1c8887287df))) (q (q (w 0x18ec526c4d711c1 0x19dc33985330b56 0x1b40534a4f921a 0x109429e4a5180f2) (w 0x14407a813294a7 0x267e07c899e94ab 0x222a468c11d11a1 0x1d8c366888b9122)) (q (w 0x12ec50c4a578ede 0x3340b285370a7a 0x47447d44bb89b6 0x2966290849491f7) (w 0x1d4a52dc6370ca1 0x2572218c4310e06 0xc3c52d47038d26 0xe601c855c8ea7)))) (q (q (q (w 0x296e02b80d10269 0xffe1ff84030ab1 0x1a2a01cc0370071 0x297631e835d0a46) (w 0x19ba52fc0610765 0x298627f853b07f6 0x14ea531c33f06e1 0xa400443fd87fa)) (q (w 0xc3c19e83708053 0x1af602886bc94cb 0x2be06180af08e9 0x299e36d83af043d) (w 0xbb2534c5fb14c1 0x13e424a4a6b823e 0x19c2537c38714db 0x16f44ae4a718c76))) (q (q (w 0xca42cb88ce94e7 0xf4c1eb886a8653 0x295451e870090d7 0x1cc436f8a6514b6) (w 0x238253ac27704de 0x287c3a9886b07f2 0x1dbc3dc853d0a6e 0x9dc1378a750eba)) (q (w 0xc6438043f989b2 0x296c52a8a3d068e 0x1b7c1ba837714ca 0x136429b876f0e62) (w 0x14f41eb88e090d7 0x136418c8a610c9a 0x4ca326ca370c66 0x13e4077853710c6)))))) (q (q (q (q (q (w 0x298a530c48f0926 0x9dc3854a63861e 0x18742da4a6584de 0x15aa53ac6730cea) (w 0x298a53bc4970c1e 0x87a53cc7531142 0xd044a2c375128a 0x3cc0a54a7b83ea)) (q (w 0xbf435f813301ee 0xa641b887270e56 0x52e18786370676 0xbf61cb81210925) (w 0x1a4c19488ff0d15 0x256429e4a7d8c7a 0x29fe0fe855c92b3 0x1e2c19f863b14e9))) (q (q (w 0x28ba384c70911c2 0x1c241e387c70dbe 0x4d23c5c27704de 0x17d433a4a758d82) (w 0x19de44886758cee 0x2a061ba88d70ce9 0x1c9c445c8751115 0x22443394a8386ea)) (q (w 0x1b2c3c785b4950b 0x7d42ff80830cf2 0x189416b803503f6 0x1bb443a8891031a) (w 0xd4407b81330daa 0x34412140358c3e 0x16d622d84708107 0x8c233cc3870929)))) (q (q (q (w 0x19042b7856b04c6 0x199c33185970c12 0x140c1fc886a8d97 0x24fe49f8a008f1f) (w 0x1b341ba82150c49 0x28cc43342158e62 0x25741338a148c4b 0xa6a194c329122e)) (q (w 0x1d6c5178a3390ee 0xf3a543c74d078e 0x18441c4a8992e6 0x16fc090820e9517) (w 0xa74346886505ca 0x2fc35f8134951b 0x23fc1ba89b30e56 0x1d043944a8f8672))) (q (q (w 0x2064281885c9523 0x27c416183669527 0xb0e4ee89f513fe 0x213c42886170f1d) (w 0xdd23c7c69d0d2e 0x185c1fc80bf14ea 0x23fc19c884f1366 0xfe614e8a8d14fa)) (q (w 0x185436a86311509 0xb0c07784810266 0x2144281834b0c3a 0x1604425855307f2) (w 0x204c3c783330c56 0x8721fcc2f1053a 0x118c24b44818d4e 0x212c10480b90012))))) (q (q (q (q (w 0x178c0f0821d0af6 0x1cac1b8830b136e 0x4d436d86bf075e 0xce40f98981017e) (w 0xfe408f89dd05d2 0x1d6a1fcc29d05e2 0x27c652a8a3d14b6 0x2a2c41c83f91059)) (q (w 0x2774342861487f3 0x160423e84850aa6 0xa7434b83330c56 0x1214161447d85e2) (w 0xbc4409878f0c56 0x1084384448588fa 0x14ec51b83fb04de 0x1cac3b3867506ea))) (q (q (w 0x4d436a86bf1122 0x260411880bf0466 0x27d419c835310a2 0x1734242811f13ba) (w 0x20e423e82f109f2 0xfe654583f9105a 0x16e434386090ad9 0x15aa23ec5810d2e)) (q (w 0x16e405c86870c12 0x11f634b858108fa 0x2842242c6cd0efd 0xc6c4cc460986be) (w 0x13ec391468589be 0x9bc53d498189fe 0x4cc43b82d29333 0x13fc27d874c90ef)))) (q (q (q (w 0x1d6c5198132947b 0xe6c53b4a33933e 0xf445434a778b76 0x16ec1cd857094f7) (w 0x1d9c1fe818c8b77 0x4cc36a86bf0dda 0x23cc54443fd81ee 0x9f44eb4a7d8656)) (q (w 0xff409980350d7e 0x344543403581ee 0x1ec412184190842 0x19c23d8c61f146a) (w 0x12040994a8d8c3e 0x1206379899f03d2 0x1c1c240837d0105 0x2844427823309b2))) (q (q (w 0xcec4288697122e 0x212a041c339068a 0xb54428862108fa 0x87437b88751386) (w 0x1bc438381e90532 0x3e4079847f133e 0xca43c58850843b 0x213c20c852b0d3a)) (q (w 0x134426c84d7076a 0x34436d82430e86 0x204c10e837d14b6 0x21dc4a280f704ee) (w 0x173415589990106 0x87607b88768107 0xdec4e884ff150d 0xd1430f83a90d5e))))))))) (q (q (q (q (q (q (q (q (w 0x7a410c83748467 0x11fc35a86f114ca 0x29e4121831901a2 0x3cc30b84d90be6) (w 0x8661a2887701f2 0xcac4798a77079d 0x864427869d12e6 0x3e411987ab1002)) (q (w 0x28d443b881301de 0x214430f83450ace 0x15d42bd884b08fa 0x20e41c82ab0106) (w 0x100410cc6770ec5 0x28f420c895b0a76 0x1abc1bd8a33150e 0xf3a119c61f146a))) (q (q (w 0x23cc365863f0736 0x213c34e832b0e1a 0x1ec440084cf09b2 0x160441c82330f56) (w 0x19343a04233868a 0x28d430b84d90296 0x52e43e861f068a 0x25cc47985bb079d)) (q (w 0x52c427869d0656 0x1b8440988010bd6 0x296c00080f7019a 0x22ec14d8133026a) (w 0x1cbc43a88910d7e 0xdd439387290e56 0x187c1a28233042e 0x212c2c0847d10a2)))) (q (q (q (w 0x7cc0fd81f503f2 0xfe454588390106 0x21d444884868107 0x148c407414b8c3e) (w 0x148c40943299082 0xea61a2834310a2 0x293210ec3430439 0x14dc50f827705f2)) (q (w 0x1d9c0c4837506e2 0x1afc0fa86ed0e56 0xff409988770daa 0x2144291881301ee) (w 0x14d217cc4f90752 0x29f21fec4d70842 0x20fc3fe85210d3a 0x1064543447d901e))) (q (q (w 0x136426b847d090f 0x4d452d8537019a 0x52c07c86d50ec6 0x187c51a89d110ee) (w 0x173427c8345006a 0x14ec1fe848688fb 0x1cbc35f88bb14b6 0x8cc10b83750e56)) (q (w 0x7ec0fc88391096 0x187c1a28a3508fa 0xfe404184f905f2 0x22ca041c49d1516) (w 0x1a444674217823e 0xbe62be884c8467 0x87c1fcc6a70265 0x21940f980ef07fb))))) (q (q (q (q (w 0xba223ec29d05ca 0x85a243c94503e6 0x2144409829d05e2 0x19b42434567905a) (w 0x289c14e82f1023e 0x9fc214882d1026 0x121e17c8567109a 0xa741788a8f08f9)) (q (w 0x213413f882d10a2 0x10a4475447d85f2 0x140c1a5884d04fe 0x2a2c41c848708fa) (w 0x1a4448b447d8106 0x159e1688374890f 0x121c3b787a9109d 0xb4613f833905a2))) (q (q (w 0x4d41da846d0f45 0x1cbc35f89551176 0x21422ddc4290e56 0x16ec1ba834505a2) (w 0x2a2c17c884d04fe 0xb46041847d1072 0x159a2ddc0831099 0x9fc29d876f0e62)) (q (w 0xb4427c85bb0852 0x11f4545883905f2 0x2a1a041c49d0106 0xb4651b853709ae) (w 0x11f609a88630a75 0x20a2b3c39f0925 0xe441e74083838a 0x17ae3108a468b77)))) (q (q (q (w 0x17ce164802102f1 0x1936409849d0f1d 0x22ec52a8a3f0a79 0x12743dc87b70dbe) (w 0x28bc50c853c8cdb 0x1cbc27e86bf1176 0x13641ba886b0e56 0x26fc13f8343093a)) (q (w 0x19de334882d109a 0xb4429d83fb1491 0x14410a876f0f8e 0x140c24e803500ae) (w 0x2a0a01ac61f06a2 0x3dc281803504fe 0x2144416861f06a2 0x204c178864d0cee))) (q (q (w 0x1c9c43a82d6806b 0xb4630f888a842b 0xf0a1a8c61f14ad 0x1a9e221864d8702) (w 0xe542b785c30415 0x14f41bc86fc8d97 0x1b74516447188e2 0x14410d86b50dfe)) (q (w 0x1c2c379848103d2 0x16841bb41e98e0e 0x7a2240c3190b1e 0x6ac0f4c33b0682) (w 0xe54425857903f6 0x9fc248848f01de 0x15e40fd81e88b43 0xce434786cb1096)))))) (q (q (q (q (q (w 0x22ec23846cb84fe 0xdd4394872f116a 0x182c22d860f0d96 0x2c03684810b42) (w 0x136430b8a250012 0x26fc40087d7093a 0x188c17882ab04fe 0x12a446985230cd2)) (q (w 0xd4178882d137a 0x28bc25d44718106 0x1cbc37286bf1176 0xc6c1bb87290e56) (w 0x12ee13f89bf093a 0x26f2365c3950929 0x19a441684710976 0x19c1e0447185e2))) (q (q (w 0xe4421b83c08977 0x3a450d84f3079e 0xefa378c32b00da 0x20b2379c3e5070a) (w 0x45c00446fd85e2 0xb42386c4930dff 0x1b41e042d1868a 0x98c1054767889e)) (q (w 0x1f5a3c5c56f0ad6 0x5e23b3c0090ece 0x29440aa82850642 0x275a3c7c3cf039a) (w 0x1e3c40047a38d7e 0xf0c1c080270046 0x243eb844f00da 0x2002011c7670722)))) (q (q (q (w 0x1a940118381944a 0x25cc37840238a52 0x1bc640487df039a 0x13e407783510a75) (w 0xf3a1a8c48f0926 0x10dc1a8878f88c2 0x1b41e083e5082e 0xd4624e83450fae)) (q (w 0x200221bc06d0d4d 0xe443eb84371512 0xe0400486f106a2 0x188c25480230d3a) (w 0x1bcc03387d68047 0xd462548003072e 0x141c0c4630e19 0x1a9e1a884a90ece))) (q (q (w 0xf0c378c441079d 0x4d4239804f06f2 0x1dbc3b286df116a 0x124427c851d0a6e) (w 0x1c3624e8463022e 0x3bc27c878f0921 0x1b7c3b281310a6e 0xde4239875d116a)) (q (w 0x113c03684370786 0x1c3400487d7093a 0x1a9c1c884db019a 0x22353c3510952) (w 0x33447c43818702 0x105c1bc849d09b6 0xe0403683c1077e 0x110c1e743818952))))) (q (q (q (q (w 0x11cc02783790786 0x1d9436f88b5026a 0x136c06685370ede 0x124427c851d093a) (w 0xefe0048463022e 0x7ec30a82911399 0x154c13f84610c7e 0xe5442683cf1096)) (q (w 0xefc21b88510722 0x1a943eb83810722 0x1bf41a880230d4e 0x12a4294803508e2) (w 0x1152011c6230106 0xf021a8c3c107ca 0x1bca1a8c351080e 0x7c1dd438180e6))) (q (q (w 0xe141dd43bf8782 0x11c633b88128787 0xb4433bc72706e9 0x127453046a7868a) (w 0x3bc353885d09b2 0x1e3c247849309f2 0x10d4220805b04fa 0x25c0928381077e)) (q (w 0x219c0fd88548883 0xdd439388910296 0x9f4428861f068a 0xfc27c856f0297) (w 0x23ec37984950c1e 0x11062208003023a 0x12442308a7b079d 0x4cc35e8a5b01de)))) (q (q (q (w 0x13ec1ba872b0d7e 0x214430f834509fe 0x9f40a584f9093a 0x11041ca839100b6) (w 0x52e254869d0d2e 0x127426c89d90265 0x3bc1df8417137e 0x12a409284950702)) (q (w 0x25e334805b012e 0x13642bc81fb0eb1 0x26fc425842f093a 0x25c1ca805b109a) (w 0x12a4334852311a6 0x22ec518409784fa 0x28d4395872f0d7e 0x127430f834506ea))) (q (q (w 0x9f442688510703 0xd437e814b012e 0x8e04186230046 0x6aa01ac8830011) (w 0x52e1a1809783f6 0x2132220c81910aa 0x1a0c4ee46a784fe 0x25bc54846f3892a)) (q (w 0x19b4185865706ee 0x2c2f184fd0a02 0x127430b84d910d6 0x21344df88130012) (w 0x19a42c383a30d4e 0x18b414e8883042e 0x20c25486f30242 0x25ac4a742178046))))))) (q (q (q (q (q (q (w 0xddc074872b0e2e 0x8ac2f1830b066a 0x4640f9820f0012 0x191433e849105ca) (w 0x18b42ba86150cf6 0x266a19ac691053a 0x1a9c19a44fd8916 0x85c1cb84fd0aa6)) (q (w 0x8c31685850b0e 0x2210bc0830952 0xcd630a86590bc6 0x12a4441829d05fa) (w 0x140c1a5837289fb 0x33440487f71006 0x213413f849d0912 0x1f142f180ef0616))) (q (q (w 0x11d2322c0091336 0x13f232cc537116e 0x16142a988830c8a 0x18b42c385290d4a) (w 0x13f616181210952 0x13f408c848b0669 0x16142a982c30242 0x161c29486a5053a)) (q (w 0x3aa19ac4a90c5a 0x122e38b89b70656 0xf3c07584f30cc9 0x7bc12289b30492) (w 0x182c23085210916 0x1c00182fd092a 0x27d4174820f0096 0x85c3528335023e)))) (q (q (q (w 0x161c2948125053a 0x12a4011862d0b0a 0x161c23842178106 0x20c25480230c5a) (w 0x941624245842e 0x7ec0f482d2804b 0x127430b84d90902 0x21d44df882d1096)) (q (w 0x213413f83770e4e 0x2400580250616 0x1254309846301de 0x161c2ba82ab091e) (w 0x148c334862d0b0a 0x7a604184a911a6 0x185c26c84810b41 0x26fc4168249893a))) (q (q (w 0x24005884d04fe 0x161c1558491022e 0x91446985230cd2 0x12a4011862d042e) (w 0x173c2af42fd8106 0x195c31081fb0a7a 0x212c24e861709b2 0x21f445d89bf105a)) (q (w 0x1c9c394872f0eea 0x2134185827f06ee 0x184c2318009004a 0x15d40f4838705fa) (w 0x8c31685850b0e 0x9144698669042e 0x2132012c0830952 0x8c31681e98b0e))))) (q (q (q (q (w 0x19c2122c0830952 0x273439385ff1122 0xd142d281fb06ea 0x2144416884b0c3e) (w 0x18b42c2824504fe 0x85c04184a90046 0x3dc2204023804a 0x3dc0a540259032)) (q (w 0x8c37e862a8297 0x171a10bc0830952 0x245c4ae824584ce 0xcd61f7823285fb) (w 0x148c46986ff0921 0x204c24e886a87df 0x3442d04441804a 0x13641a184811486))) (q (q (w 0x13e4409849d0c2e 0x9613f80250882 0x12a4155884d07de 0x189c04185850b0e) (w 0x85c04180230952 0x148c124884e87df 0xaac426827f004a 0x12a431385850b0e)) (q (w 0x2c10b80830046 0x7ec425402587de 0x125443a80ef05a6 0x171c1ba83910e4e) (w 0x221c34582670672 0x182c22084f90493 0x9221f7c84d04fe 0x213413f83ef0a46)))) (q (q (q (w 0x16142c380250c16 0x20c01184a90c4e 0xcd41e74025842e 0x185417e82bd0a36) (w 0x16142c3862b1496 0x92631e84a90c4e 0x12a40f4c1e90c4d 0x167c11942bd8106)) (q (w 0x1e041e4822d0646 0x3dc04b432385fa 0xc8c409884b0752 0x16142c3862b05e2) (w 0xaf413f84a90c4e 0x8c0418217004a 0x1e641f582328647 0x1dc427a872d0656))) (q (q (w 0xce42d183c906ea 0x148c48b895d05fa 0x14a415e827f0646 0x118431e85870aea) (w 0x16142a980250492 0x20c01184a90c4e 0x12a401181e8804b 0x9fc1c040238106)) (q (w 0x9410b802310a2 0xe5c09084948047 0x20e2318008804b 0x7a629b88a90cdd) (w 0x8a10bc3850779 0x2240514023838a 0xd7c3444249850a 0x1a9431542bd8b7e)))))) (q (q (q (q (q (w 0xd2c54043238b0e 0x1a5c31343818a06 0xe3e39e838e870b 0x14ea1cbc387091d) (w 0x80416c43a987fe 0xfec1fb855887d7 0x6405143a98752 0x146c24743ef814a)) (q (w 0x3dc1a182d287ef 0x15ac16f856c87ff 0xc5c32742df8cd2 0x11c620683a08883) (w 0x12b4315448b8ac6 0x154e219854c89fb 0x16862d286331135 0xda22e7c69f0c55))) (q (q (w 0x18aa1b2c365045e 0x39c0a443698d32 0x1a8432f461580de 0x19b625985ce8c8b) (w 0x1a1a33dc7510291 0x1041d0467d8916 0x1bce03581488d4f 0x124a37ec69d0c55)) (q (w 0x171a386c113121e 0xe823acc40d0ac6 0x118c24984910816 0x74408481468ecf) (w 0xe242ac478180ca 0x169433a47a98b4e 0x175c4c3853c8f57 0x19408881468f63)))) (q (q (q (w 0x50c01e81488f6f 0x21ae08681428f8b 0x220e23f873506fd 0x18a2445c8dd0abd) (w 0x2e42b6489b8b02 0xd64264456d8ad6 0x22412c809c9153 0xa7450589dc9167)) (q (w 0x234e4be8536919f 0x1f3a337c5ab0cdd 0xe541dd47cf8c3a 0x12a449743bb8952) (w 0x23ae14185d691bb 0x48424a85130585 0x23e614e88db094a 0x24be251844b0a99))) (q (q (w 0xb2c16282a10051 0x253e0e281308053 0x25be06684db08e5 0x151247ac8f50569) (w 0x152a225c44b0946 0x143c19b497d88a2 0x1fe03f8888866f 0x16f4444c5150d19)) (q (w 0x266e06b82b49333 0x8ca1e1c3bf0785 0x640a049bd8b2e 0xaf24e6c0e30306) (w 0xbd427e42bd8c7a 0x275e21d854c93a3 0x102e248840b0925 0xe124ecc2f50589))))) (q (q (q (q (w 0x12944664a0b8b0e 0x286e2c28626919b 0xdd24b7c49d12dd 0x16141f24a2584fa) (w 0x24743824a27872a 0x235248ec343062e 0x1a643134a2d8c66 0x28c62598368945f)) (q (w 0x6ca519c5810c4d 0x7542a641b38d46 0x123c0248490947f 0x4741ce84949487) (w 0xd0c0db8374873b 0x1254203878e948f 0x12a41e083e50926 0x15221f2c03f008e))) (q (q (w 0x914345478f839e 0x1b344e14a498d0e 0x7ec4b04a4b8efe 0x29463058a42949b) (w 0x1d2a4f5c9eb0ccd 0x10fc2a3474b8526 0x295e0d8837094ab 0x2442530c5110a89)) (q (w 0x73c2a34a778a12 0xd1416b4a7989de 0x28fe28c8a3e94f7 0x1caa53ec4611485) (w 0x9fc2eb4a8392aa 0x2a263ba855c950f 0x15ba547c4630979 0x16141ca878b07ca)))) (q (q (q (w 0x22ae455867487cb 0xaf2548c49d10c1 0x6fc1b842bd8d26 0x2a5e2308490952b) (w 0x43c54cc069028d 0x239e47382ec9537 0x18a254ec6910c55 0x9c0a246298d3a)) (q (w 0x1043864027803e 0xf2c2934a9f807e 0x18a62c086289543 0x29ca551c7510289) (w 0x1bd41014a738a2a 0x1bd61ae82ec8407 0x20a510c3571441 0x20e24a8491073e))) (q (q (w 0x2a96277807d02f5 0x24f4496852d12c1 0x1722496c3450c66 0x12dc1e3493d84ba) (w 0x15dc3d44aa787c2 0x252e0e2894a8f53 0x2aa606380d90d6d 0x2ca3a0c4d90e81)) (q (w 0x118453b40b38162 0xc140ae4a7789ce 0x2aae21f83ce860b 0x23fc37d4aad8866) (w 0x92c17f8230955f 0x2a9a558c6630cbe 0xad432780150d6e 0xad2559c2b30ca2)))))))) (q (q (q (q (q (q (q (w 0x11841fb474f8e9e 0xc1618281a287ef 0x2ad608984a70929 0x171a55bc2390cad) (w 0xaca55cc2690826 0x21f4477831d156e 0x21d4393836e956f 0x2af634f87ae9577)) (q (w 0x2ad255fc4af06d1 0x6bc1b84ac18a22 0x2b1602d81349587 0x189a563c2f50cd9) (w 0x16e437d4ac9895e 0x257e4af86709597 0x2b36347860b092d 0x14f2567c4f90f9d))) (q (q (w 0xc2c4844ad18856 0x294e26b8a529213 0x153a336c2f30cd9 0x1ee43284ad3880e) (w 0x14442a44ad58c66 0x2a3e0838a8e95af 0x199a56cc4510f35 0x13b44f54adb8b2e)) (q (w 0x774228854c93d7 0x233e17888ce95bb 0x2a3a565c6931595 0x12a45134a8f8956) (w 0x2a960ed8aa4944f 0x1d9a324c5850c91 0x18f419a4767800e 0x1ece30d87b2866b)))) (q (q (q (w 0xe02342c1bf0d09 0x9ec2404381836e 0xb0e17882c28903 0xa36146822b051d) (w 0xa3e22c83c908ad 0x23e222bc6910669 0x135c1e3445985e2 0x258c3f448f989a2)) (q (w 0x1a544ae48a7914e 0x25f634d897c92c7 0x1fe256fc2f10c55 0x17fc30286511352) (w 0x255c2ad47f98c2e 0x14442538adc92af 0x1bce07386f29353 0x2b7608380df0285))) (q (q (w 0xa4c18b86191259 0x2b4e5698548925b 0x2b8622284ef0a95 0x19be2fe85f70cdd) (w 0x174c2eb82371451 0x85610a836e846f 0x2b8e1a2861f0526 0xb5c16a803701fd)) (q (w 0xf4020849495cb 0xaee15d867495cf 0x85a574c39510d1 0x21ba10bc00300ce) (w 0x10ec1e7486f852a 0x14da576c44715d7 0x189a1eac53b07aa 0xd2c52b4aef8d3a))))) (q (q (q (q (w 0xafe2fc82be94af 0x17bc15f81b71339 0x2bc61a585030ce6 0x6240c580330d6d) (w 0x31606a8163018a 0xce0c480330315 0x31c06acaa9029a 0xfec1e386e3018a)) (q (w 0x1bb429b853b07aa 0x31639788bb0e4e 0x95c37081e30451 0x49c0c4818d029a) (w 0x140c1a580c10196 0x2ac0c440c1836e 0x15fc10f40ab8152 0x632093c5b104a6))) (q (q (w 0x95412b8127005e 0x534370873b0452 0x18c09340338066 0x1c1c3c186c504aa) (w 0xcc3ad86b50d56 0x140c212842703c6 0xf1c37180d48067 0x35c29c83fb0066)) (q (w 0x30400a849b08d6 0x19d448686730c76 0x140c0db86ed0156 0x1cbc4b588bb0696) (w 0x6dc1b887270e56 0x6dc38c8af10696 0x140c33985ef057e 0xe2c2ae40338696)))) (q (q (q (w 0x10c413c88e080c7 0xcc06283708157 0x2434339863b15e2 0x140c1a58675036e) (w 0x306069899c8067 0x20e43f682f30c91 0x1c24214884b105a 0xfec0628225044e)) (q (w 0x22ec50f853b07aa 0x19d41b8899d0e5e 0x17b4060861f0c3a 0x6dc28182bf0066) (w 0xb8c25e40c58696 0x15b42b8860f0c5a 0x12644938585072a 0x187c062884b105a))) (q (q (w 0x19d42d180330c3a 0xdc2019c5030696 0xd2c01987c70e62 0x10a415d4033836e) (w 0x35621485d6818b 0x16c41a7895f12ed 0x464248412783fe 0x6440c1414d88c6)) (q (w 0x92c0c141638302 0xbbc4fa4181849a 0x44457381408313 0x20c1d084948317) (w 0x8ac117832e831b 0x89e47f868e8323 0x8a630d83151335 0x1f02126c37b12c9)))))) (q (q (q (q (q (w 0x7cc2b9425392d6 0x51c058814884ab 0x9e60fd897684af 0xb8e0fd80f705a5) (w 0x157a1eac6331109 0x11c10543fb8cf2 0x109e02389b48417 0x17c2235c90f0921)) (q (w 0xdba2b9c30d0626 0x2aa4553457f9186 0x193c50082010b5e 0x25dc33888d5056a) (w 0x21d444888ef10fa 0xa4c1b787270e52 0x18cc30d861d068a 0x1c41e04201862e))) (q (q (w 0xa5414b88e88bdb 0x1b163ad8a3c8cf3 0x10041c686b70e79 0x17b625585ec8dc7) (w 0xdd2376c2f309f9 0x1841104709838a 0x124c35381408e77 0x1cf62d488e08d4f)) (q (w 0x2a423c1c2ad06ed 0x34c3d9488589b2 0x29d41bb490d893e 0x4344ef8082924f) (w 0x26143d0495f83a6 0xf5412986b88f43 0x187413f834503f6 0xf5446b836e84a7)))) (q (q (q (w 0x1141d049658c3a 0x26160798130808b 0x157214cc29905a9 0xcfc53849b591d2) (w 0x1c1c0fc875a94e3 0x2a9e13f836e9523 0x2bc631b83110c9d 0x14f2579c6330f9d)) (q (w 0xcfc3854af589ae 0x26ec5094af78692 0x2be60f9855e9377 0x156a169c1f305a5) (w 0x16943e78afb8bf6 0x25dc10982b28f9f 0x1cc436685e706de 0x1b463688ae48427))) (q (q (w 0x289257ec37d08e5 0x3643ad4aff838e 0x2c0e34a89169603 0x2c160218261041d) (w 0x1bd41ae8b078352 0x1bd43fb4b09839e 0x2c2237ac7fb1012 0xbbc1744b098a32)) (q (w 0x3c00a82209617 0x2c2e14e8b0a961b 0x2c3e0f183130561 0x1d32588c0850099) (w 0x2002589c4e109a6 0x1fea58ac84309e2 0xd1c3834b1789e2 0xf6c4414b19867a))))) (q (q (q (q (w 0x83a1edc47508ee 0x74c3fb4b1b8086 0xa54474855a963b 0x157a58fc603052e) (w 0x225c4044b2183f6 0x1762591c7fb0fee 0xd043854b2584fe 0xd7e1af82308683)) (q (w 0x42404783050351 0x1f8c069880a811f 0x2c9e18b86569017 0x2ca618683130e15) (w 0x208a595c1c10f95 0x1f92411c7f101a6 0x1f964d387e101ae 0x2084596c0d30fd9))) (q (q (w 0x241c58e87fe965f 0x72c0e887ca920f 0x1fdc0eb87cc963b 0xc4c4704b31963a) (w 0x1a5419288a49667 0x1ec0a98230966b 0x5f6192818302fa 0x2cde1ac83530461)) (q (w 0xf6a59cc9830fc1 0x10b447543db802e 0x2cee26d880891d7 0x932258c4b11535) (w 0x46c004424d86fa 0x34435b4a9b822a 0x16b43384b3d8186 0x1a8421c854a967f)))) (q (q (q (w 0x42c0e981428a97 0x76425981429683 0x261e4c385d69687 0x2c4001810f01d5) (w 0x229634888a4968b 0x288611889951441 0x2782568c1c715a1 0x96c0d449e18656)) (q (w 0x39419082ca968f 0x2d26398879e8597 0x13a45a5c4ef079d 0x2d265a48374969b) (w 0x17414187a30265 0x13c43c747a38382 0x18263048a14969f 0x216a50ac5c112c5))) (q (q (w 0xf3a5a8c8471462 0x2d562738b5389da 0x2d5e0d48ab90d1d 0x2aa655487490c0d) (w 0x14f246dc8db0011 0xbb25acc1c3085e 0x22dc299435986b2 0x14643c748b788ea)) (q (w 0x6c41a1887a8f1f 0x71c141837496b7 0xb06160836e96bb 0xd0253dc29314f5) (w 0x13c459a433b8676 0x1ecc1ed82b08683 0xf6e30d88ef116a 0x2cd6417866d1089))))))) (q (q (q (q (q (q (w 0x189a5afc4b30a99 0x212a5b0c585096a 0x180c2ac4b638b02 0x1a24208891696cb) (w 0x1e6406a46898c7a 0x70e0e18ac4922f 0x1d2a564c5851591 0x18fc331474b8c36)) (q (w 0x11e023856e96cf 0x8c25b4c9c50561 0x9042f24b6b8b2e 0x16fc55745e58b2e) (w 0xafa2dfc325065a 0xa544da4b6d91ae 0x204a4dac603052e 0xd7a5b7c3390992))) (q (q (w 0x2cdc0d4435786ae 0x2dc6179862a86bf 0xcb455785c30649 0x1bee2e386fa865b) (w 0x2abe179810b028d 0x2dce0e2806108f9 0x1dc2154c1c50551 0x76c052477187d2)) (q (w 0x12cc0ec854e96eb 0x1a2634486fa96ef 0x197a197c2ff065d 0x6e449346fb8ee2) (w 0xa4c114477180c2 0x11a602a8468924f 0x2c625bcc2751651 0x80e1a183470406)))) (q (q (q (w 0xaca39ec5a70e79 0x2db44ce4b7b83c6 0x131e263815e96db 0x224447782bf0569) (w 0xafe1b787270e52 0xa4c1a2857f0569 0x2ba62518ae88aff 0x26a2539c69514e5)) (q (w 0x187c53d49a98d36 0x21be30d886e94f7 0x9e21eac61d07a9 0x188459042798c42) (w 0x28861908a209643 0x2c9a220c6190881 0x1a4c2df4b278c32 0x1d0630b87408b7f))) (q (q (w 0x1fe255bc619156d 0x187c09347f989ca 0x257e289895e824f 0x2d6a047c007011d) (w 0x186c0604b5b81ee 0x1f3e30e87ce8183 0x1ab2559c6191565 0x129c4af4b7d8656)) (q (w 0x23e1e6808e92bf 0x214a5bfc69f1591 0x2daa5c0c57d0af6 0xc9433186670c82) (w 0x70402e81348ccf 0x22c6458827880bb 0xbb25b5c3150afd 0x7cc4734b838c1a))))) (q (q (q (q (w 0x2e162bc821a91cf 0x16da5c3c1b90261 0x14542a945b78f22 0x2db65b683708f23) (w 0x2e260df81c50fc1 0x71c21788bd16b9 0x2e2e035814096bb 0x200a5c6c0d70ff5)) (q (w 0x35c4004b8f81ae 0x2a025c9c8211723 0x2d1c4bf4b958b5a 0x2e5e3cc871e968f) (w 0x17c25ccc69d1465 0x19825cdc27b04ea 0x16e447f85970bca 0x179631e86931596))) (q (q (w 0x23f63f08b3911f9 0xc4c57b8b950e15 0xf3a565cb79061a 0x261c29d49eb93d6) (w 0xdc45bc8374930f 0x6a25cacaf716f3 0x8c25cec5170116 0x9ec57b4b9f84b6)) (q (w 0x2ca25d0c37106ee 0x2e565ca8ba10446 0xad25b6c34b16d9 0x8d41bb4ba1852a) (w 0x15fa11ac3130562 0x1c225d1c31304f6 0x1e0c1104ba595ee 0x2e9e17c88388f07)))) (q (q (q (w 0xddc1b8833f14c9 0x2eae2df88f29753 0x1e0e39886b10f05 0x25da0bec1cd02f9) (w 0x27a1a7c34f03ea 0x250c1584bad810a 0x9042f449438442 0xc543fd45978b2e)) (q (w 0x8ac1168360975f 0x2da65b481348457 0xeca4a7c9c5129d 0x229c11047118e22) (w 0x15e441d49c593fa 0x28525c0cb81107a 0x9bc1ba45158a2a 0xa14118426f8692))) (q (q (w 0x32602b80c8850b 0x2b0a50ac0570ead 0x10d43784ac3862a 0x6fc0e387ca886b) (w 0x1cbc47386b88de3 0x9fc36d86dd075e 0x18ec1a686728d73 0x15a420685c6869b)) (q (w 0x182c5c1849704c6 0x12522b4c68b0d1a 0x16041c24673895a 0x2ec62528a2e91cf) (w 0x2a725d9c2f31409 0x13e433a4bb5895a 0x2ede175846b0672 0x4c25dcc94908e9)))))) (q (q (q (q (q (w 0x15aa5ddc49d01a6 0xbd44104bbd8b0a 0x7d60fa8a90977f 0x1ee433885d10881) (w 0x15fc38785e71122 0x18cc30c8293056a 0x15f406a44418c3e 0xf8e1f180768ba3)) (q (w 0x19521eec3dd0b21 0x35c27282b5123e 0x1e9a32ac31f0c32 0x1c3e30b80d711ea) (w 0x56a17ec69505f9 0x63c05b830102d2 0x152431f8a970cc6 0xf6a0adca7709ce))) (q (q (w 0xd8a0b4c605052e 0x6c43e6418f84ce 0x12c17643018382 0x128c287855286c7) (w 0x154e20283ce87b7 0x56a3d3c50f13ad 0x17bc32b48f58a12 0x16ac33a45ef8ca6)) (q (w 0x464004465389fe 0x85233ac1210caf 0x144458142158676 0xc7618e8b7a93af) (w 0x11d401780130ef9 0x29de098813508e6 0x9ce13982750861 0x118c15281190179)))) (q (q (q (w 0x2a46309848e8863 0x28ca56cc1d515b1 0x2dee2528b038d46 0x2f062f887890b25) (w 0x1c9a460c27f1181 0xc5c0194a85950a 0x15e444585d09787 0x2f1613f89649117)) (q (w 0x24b25e3c1c11145 0xc5c1b74bc983f6 0x29e62238a789797 0x258a283c71d0a0d) (w 0x13bc52a471d8a22 0x31c06c86d092c7 0x104c56646d18526 0x2c0252ac1a9081e))) (q (q (w 0x5740d14acd818e 0xe5e27c839682bb 0x352580c4050741 0x2a0c1ba4b499692) (w 0xe1c0e2827f08f6 0x2a0e3cc823688f7 0x15221c0c5a50701 0x190c5244bcd87ce)) (q (w 0x19e60f28678979f 0x2f4614181c106ed 0x123a562c1c11589 0x4344854bd3894a) (w 0x134c328490b894e 0x2f4e2888bd297ab 0x30e06180d10d69 0x15bc2b582630b91))))) (q (q (q (q (w 0x145c0e9808e8adf 0x290e2848a42811f 0x1e3a5ebc69502b5 0x142c555478f8d32) (w 0x1a642a48ad30a9e 0x19c5d64aab895e 0x16141c983c280cf 0x228e0e388a28727)) (q (w 0x882387c31f0e1d 0x7ec16d422187f2 0xfe613f8b8485b7 0x1c625c2c51d152d) (w 0x2d2238cc619062e 0x228a5a4c27f0afa 0x2f2a5ecc42b117a 0x10442474bcb84fe))) (q (q (w 0x104424a456b8ad6 0x11c3c54411881a 0x1e2e1cd885e808f 0x217e05880b702f1) (w 0x60a261c4c302bd 0xdda3afc17b0ebe 0x2a5a5edc31b037a 0x1a8c2a24bdd8a12)) (q (w 0x24ec3524bdf8872 0x264249dc33305e2 0xf7c44149918942 0x11cc057805100c2) (w 0x4c4064813502ce 0x33436e86e9120a 0x12a42c38aee8193 0x6e4065899c97c3)))) (q (q (q (w 0x144c0c64be38526 0x28960da8a2497cb 0x1a1c170856313d9 0x1a325f3c5110d16) (w 0x27dc5e9848b05c2 0x2b245f3860b14a2 0x281428884a50d32 0x2b2658c83748917)) (q (w 0x2c6613789810e15 0x11525e9c1070925 0x10241c94455880e 0x15be5de856f0792) (w 0x264629d88631321 0x28025dec34512c9 0x1fa449ca2d1126 0x25203fc3cb09de))) (q (q (w 0x1a7c313409584d2 0x24fe1a5893e8797 0x2d0a56bc69915ad 0x64c2a64be781ba) (w 0x2fae307856e97d3 0x2fb62c28395097a 0x1bfa5f7c42f150d 0x255a37fc083023a)) (q (w 0xf3a3bcc6cd0ef2 0x2fc621c8957888a 0x157a4a8c1b112a1 0x21fc299455f8e8a) (w 0x15b23a2c61709b2 0x12a4505456d93d2 0x189c3ac848e90ff 0x1f023acc68b0c16)))))))))) (w 0x187c33887c70ef2 0x1f0620f85328ef3 0x27a61fb8a7d0741 0x5f9c11f092d))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289377796),(16,1351821),(17,12147499033),(18,999917878022430855),(19,7969880750134456926341),(20,7268863942938726662278),(25,572010483016966175),(26,972886383445196932),(28,108203214755541699262603271),(34,1035941177416278159),(35,8560329705973257519255),(46,10330573038178409807889),(49,886400735277397600362601693191),(51,62871558931741709610090631),(63,557134981030346132099586736261),(65,1040453574210011268),(71,8301967165713808564359),(73,113260906021007),(74,1076473571243581574),(75,3800308532600855855126),(85,2271852729299684337516471455719470),(87,102762974726248126373617683),(89,8191075032088595030158),(92,127006949040225),(93,76169374120719644240347284),(96,2287666510258040471577),(97,222652782518278),(98,2576145827361938038853907807453232),(100,1062187615950222359426777718809),(106,111225344864159682557190192),(109,138551150149788),(128,1992383480595044417540),(147,4686022490505305563183),(165,3800277003554099814425),(166,122060287697043),(171,9224371956933029240979),(173,9445872500154973249752),(174,4503234730088753546258102210412686),(177,67405731857672160349945996),(180,1032468591788640062840011653126),(190,76472675441731484377055377),(192,8744747577974843482260),(196,824258249356419222),(197,8191327234217752035463),(198,67103352909903246191018116),(199,1144045709810942134),(200,103915929854108),(213,2287643989510319243286),(217,16175136993),(225,10330613578821393350673),(244,2576168112700718175857000131002400),(250,2140070034721686568964),(256,4686036001304187674672),(257,3763419542005146181638),(261,100067236438167),(265,1072091741612741830889848610866),(266,1000291217268122907994810056726),(267,65289669023569476798521479),(268,1589840494832894014),(270,26598397344524330000916488),(272,257518126310440197277427613704),(275,9408965508355497320620),(276,169328347856925),(277,105015575683230),(281,140204713017532),(282,11807303344999421444116),(283,7464233777429770646554098381996108),(285,14130642861308592717904),(289,27808540784355812424450056),(290,1080995317645164735),(291,131401304367238),(292,72845455265533977341075596),(294,3320765254175459262470),(297,38388006967746291325919257),(298,1071983720075411495),(299,7969822190145161552008),(311,175930383654944),(313,27203819665191654587244591),(316,1396172513494884405),(322,1085469776657350801),(326,16107577488),(327,1080987069898621072),(332,11437512784544772055078),(333,11437512784544503373843),(340,34155733468820477919305748),(344,1387141674136010772),(347,1387137825643986969),(349,314470926191642825358326612016),(350,1148557009375060127),(351,314471832295522556093642702868),(352,34156139369251541321482288),(353,1144014922814046358),(357,6789217066326187810969),(360,1860056471401062422),(361,1396207697866973206),(365,11437512807084491972630),(366,102762974748766128336117828),(367,1148548762434330850),(369,11437445230550092865561),(380,16106987593),(381,1270082716897075218),(382,77078356133924276428062926),(384,86871082541081),(386,4503234731599910820776388678795406),(398,11363757363133736697901),(400,103915996954781),(401,76776087754003975184654520),(402,139100905914525),(404,1004412676522704926),(406,77380661434351571055337629),(407,860291444757594268),(408,15570739353),(409,140753059111093),(410,1153061709319610556),(411,8302025743848468701344),(413,222105577119788),(416,1148557008301310109),(422,14093884494344268242999),(423,11437553347727475515439),(424,4868352776762703437359035465203848),(427,140200551743647),(428,6752310067929776644246),(431,67102135271650004401569934),(433,7342659925882862485639),(434,139650796011678),(436,140202833805496),(441,38387564200847577482493984),(448,4685981958111477760031),(450,140203907678424),(455,1837524728295251974),(457,8523368653936427368649),(459,118761349439559),(462,999917878424887431),(468,59490092511740755843565005894603890720),(471,3481897),(477,1044962121103253700),(479,8560262142083443769477),(481,8560262142083645120710),(483,224306412503116),(485,139103792013528),(490,14093884498193834369086),(493,1153045213558153376),(494,1639371844329447468),(497,9887945740058032709636),(498,127008761258166),(501,93696104915636158038458375),(503,7674638256168252850309),(507,140202431152326),(508,1333127619021160484),(509,7261652348772269534512495620579366),(510,257518126310449204476682354696),(511,1396146123605008409),(517,118761350357142),(520,131406136729750),(531,7969822193993922060423),(536,100615649919123),(538,132505782591689),(539,8560262140434175893637),(544,314474553079592963810383011860),(549,9445818456959444811977),(553,562998335490113565),(554,8855446084306689687696),(555,140204712763580),(556,1144038012692635783),(564,99136086609457797950652423),(565,8191327247413904982166),(568,1076486768202145926),(569,1531274456746983444),(573,7342313101425507811353),(574,240188780625111979652970348552),(575,213856219611140),(576,4612208498112744235040),(578,2941239),(579,140204712902846),(580,26598581857001062967459860),(581,1148546013588103351),(600,68009493773203469805756551),(604,106389051204313616998465563),(605,70125667467947571359654023),(606,1040450275272892566),(609,995397782834733202),(610,1441220603456757785),(611,1004404982089474194),(612,855784546461016217),(638,17181376665),(643,3542202753600092471326),(650,1148557008704381135),(677,76473450434700800018735264),(680,27112816739),(681,119860794851527),(687,99438502590357785601949734),(691,1040450275272474759),(692,77380661375799828164305046),(693,70126220951342823081894086),(694,77380661366798129219223649),(695,628946084066479763373703110854),(697,224854221955118),(703,38387674687635794682052628),(715,77380587593335930254500013),(720,2576175539736601708340871393149008),(730,12544736293421719420996),(731,38085258954455229361668140),(733,119860459282631),(735,9408979020801432281245),(743,139103322177720),(744,13577312605487772540976),(752,1387138925356941337),(753,103366375415941),(754,9408979020804318355639),(755,3547445),(757,13208337187768711561271),(758,8560226109437932413073),(759,1711436585126035516),(760,224854020571180),(761,56826192044970959208398996),(771,130568490055422470280331314),(772,9445881516150320627871),(778,65289410679069454651039877),(786,2576175540340474259280834415018016),(788,139104396042424),(791,132506252288184),(802,9335178533710866424028),(804,127007083397273),(806,70125667467949770584162437),(809,14093884491595690663998),(810,4612235516959112183837),(811,100615448477828),(812,287231409033736143941212045332),(813,900810645385060486),(819,9445872508950931685533),(822,139103321907353),(823,14093884491595489370191),(825,122059079491734),(826,12282159236),(827,226503556464672),(828,3800267998004917887013),(829,65288783476258500376731796),(830,633902378359536630985406341254),(834,4612235521360111583261),(836,77380661434356521609183406),(851,4665489062413061970920920897994900),(852,279801047939968292405622546452),(853,216055242866692),(854,846777897163399315),(855,13422338053),(856,3547433),(857,213858904293420),(858,222652312633348),(859,224851335888900),(860,695777617002347576090062749721),(861,126035128903311657187844116),(862,10330573028283274960903),(863,3449113),(864,2629913),(865,11843206029682604687380),(866,38386973868998523199995908),(869,1040453574210429078),(870,3547447),(872,6287839149721668765750658886443014),(873,3350807),(876,26598655643977357805666324),(878,3514649),(879,3547417),(881,4095501482570561929220),(882,3416349),(884,3514653),(885,3547421),(886,17181368473),(887,3318049),(888,85771571437601),(889,65288783476248604302254213),(890,440756830163169145189180882972),(893,9445872513900076564689),(894,139104395919544),(895,1040453574210084996),(896,2140029502323630850052),(897,1148557009375576286),(898,11437512780696078565407),(899,217707194990636),(900,1441205211233648665),(901,222105241501740),(902,7969885253736097693849),(903,4612082380278130425885),(904,2109588500407897883215809248149512),(905,12544457070244822450258),(907,100617461989524),(908,4611965270744698748960),(910,140204713033953),(912,11843206029682604687368),(913,222657145061452),(914,138548934582325),(920,3547457),(921,3252549),(923,3252551),(924,3318085),(925,10920940906132697022489),(926,34156250045217882449068076),(927,2793801),(928,15385147560759407444028),(929,3481929),(930,37783433305411993647841340),(932,27381252195),(933,126035018231857714196570165),(934,217709342736460),(935,6247269378149671555080554283057156),(936,828761849185075337),(937,1711436585662906427),(939,84628054238689389224984581),(940,633902377990628771110053200046),(941,218254266122244),(943,623988277361513036796581281932),(944,562979093700935709),(947,1035946674974015635),(949,35665599345142918407307296),(950,140202833862860),(952,26599061526398971305730068),(953,9408668240540568223894),(954,3383655),(956,314473646274736963220564008998),(957,3481959),(958,373841655125557252),(960,7969822189595405721735),(961,130870057134768110426038280),(965,1040455223477944527),(966,3732416506929978754610264835981447),(967,9408852908468805558429),(968,77380661308242536359862432),(972,3481969),(973,9445746394416664543391),(976,2292152473388800928553180386721800),(977,34155401359867106402942993),(978,7047444454062500708488),(979,9445746394416597434513),(980,108203214796074095909396553),(981,14093884491596093440062),(983,17181712568),(984,2292184663456931934276724996833312),(985,15384980911628396961812),(987,7969822190145161535623),(989,15790975927630359339028),(990,4612100397975644577812),(991,108203214782563847118676038),(992,106389051217826615441088529),(994,7969822190145161560199),(999,945894393560867997995703713830),(1010,98966516727829),(1020,4612082368183368130580),(1029,810734804546076693),(1038,139650795937950),(1039,103064763441275221303656456),(1041,1080962876816883733),(1043,623979512796944334466520883333),(1071,6936696433976968110220),(1072,563000536862203929),(1073,2892057),(1074,855785096552554646),(1075,14093884498194169839678),(1076,123709756735686),(1077,7969822190145564254356),(1078,2576153251072795879985240783192084),(1079,1387141674538803225),(1080,1387141674270367769),(1081,1148536666329833670),(1082,3383607),(1083,217896187293743957622208512008),(1084,2393542229418190921537392270819348),(1085,292180447927025258976732454934),(1086,3416445),(1087,17114734793),(1088,123708951306390),(1089,2804229396311381688324),(1090,68725986730009),(1091,1153061708313116883),(1092,9445881514501254799550),(1093,2393604140929036111538690053242918),(1094,140204713017564),(1095,1148536666329440409),(1096,3383679),(1097,38388006981252143680815159),(1098,56826191963905616159858828),(1099,1148518522441425049),(1100,1261023840260243464),(1101,140753663484088),(1102,93091568025196665124397081),(1103,2531613),(1104,3121473),(1105,175928370495505),(1106,140204712886460),(1107,109961364504585),(1108,824256600089026713),(1109,314470019017617729175188652064),(1110,140204712984792),(1111,3449141),(1112,1391668913867513909),(1113,52896666541324006669254792),(1114,3416405),(1115,287231409033736143941212438548),(1116,19275672069133640936976286897315938316),(1117,3514721),(1118,11843246595068828188704),(1119,11843246596168339816480),(1120,279803768798005843493919359008),(1121,2629941),(1122,1391646373744869408),(1123,18740564052032768300023828),(1124,3449173),(1125,2352987319776310608675956943126540),(1126,123709152288918),(1127,104465887043719),(1128,999917878022234247),(1129,2576168112700238546999185020272672),(1130,1720444884831944759),(1131,3137857),(1132,2629943),(1133,7342632904285098229892),(1134,15503794360),(1135,127557845835929),(1136,3320765255823988736044),(1137,1396185707164639270),(1138,110514274451588),(1139,140203907670232),(1140,3800290512154428325892),(1141,13577312605488242302993),(1142,105015844151461),(1143,3416373),(1144,9445872508950931939516),(1145,9445872508949925167261),(1146,1153060607929049304),(1147,26599393603823845285068820),(1148,224306882388046),(1149,972892981723127943),(1150,626453277218428258123119820824),(1151,140200551833772),(1152,210560637861920),(1153,287231408959931148848878321684),(1154,3514709),(1155,725163659088871452),(1156,1153060607592603709),(1157,123708346982553),(1158,15384913357633986404377),(1159,950360688727212182),(1160,9335052421375286984858),(1161,77380587521269540660576461),(1162,72845455256526777146785932),(1163,128452537793668148296753200),(1164,5192920848324896149784143588851868),(1165,703187724824897537175839735820),(1166,37783285542285676277661727),(1167,3121461),(1168,37783433305389451108917273),(1169,309521886338902304169849552916),(1170,38387490413869084560539692),(1171,169328482099229),(1172,1135017065582436441),(1173,900803494868099096),(1174,4686035998005652791334),(1175,9445818456959444656288),(1176,900819987542515766),(1177,4132561614353581309996),(1178,127008694149304),(1179,707149264137011332),(1180,86321931657350),(1181,9372081028507515674805),(1182,1144046262788145329),(1183,38388006981251042021474335),(1184,69521204567138109171843225),(1185,31434285157986374634340360),(1186,3837202016899313172488),(1187,38386973688841895869202461),(1188,11363716812595618291732),(1189,86871619936289),(1190,33854018585810625662386222),(1191,11400524735096547360788),(1192,1441221702968401945),(1193,1441221706256875551),(1194,3449161),(1195,1085491219885859022),(1196,2109610786955935926285395525107720),(1197,2109610787560398836092710112460808),(1198,1153061709319880926),(1199,1040455221330043033),(1200,38387896201690914952200230),(1201,68010268680581851062206621),(1202,38388006967746290587762736),(1203,10330573038178879610900),(1204,139100905971886),(1205,3449129),(1206,2535603292888472287334577115463712),(1207,1531277204183556121),(1208,6288178402118698751321247771410470),(1209,139102919057565),(1210,1441221703438303264),(1211,11437512784544503603238),(1212,62871706505693199774892168),(1213,7010447377619986317336),(1214,77077913344508114605703313),(1215,628940642055360348704992313486),(1216,1824027674583752780),(1217,99516339626118),(1218,84628054247696588479823891),(1219,2292184663456931943283924251574304),(1220,69520023853916902212681862),(1221,101716906410039),(1222,12544222867670365020189),(1223,101717040627765),(1224,240188780625112002193428520982),(1225,100067437764742),(1226,140204578291884),(1227,2535603292888472296343975930331168),(1228,9445881516150522241214),(1229,11363716799950764785693),(1230,35061136435334504106950676),(1231,1787959290313760772),(1232,39881383643390443131807643919503704200),(1233,34155733468820477919412232),(1234,29319845722925071878979616),(1235,98966515687445),(1236,1148550411231371409),(1237,76472122102460217629556876),(1238,15348087403687419478024),(1239,2292179711696774792755625400336416),(1240,999917877820907673),(1241,828761849185280148),(1242,7261394823392441016058649260687364),(1243,846777897297813668),(1244,65288783476258500376731781),(1245,63477898215840277688793395428265082942),(1246,1148557009375166637),(1247,17248010364),(1248,9445818456959042052256),(1249,1396185707164614694),(1250,89469365989441437535371300),(1251,38386641647448567889256473),(1252,15570755737),(1253,9445746396066468855965),(1254,544758906216522944908151144581),(1255,69520245219352135872159897),(1256,17181352089),(1257,900799097895395409),(1258,103366375415972),(1259,140204712927422),(1260,846776247694598292),(1261,240188176162202172338382995464),(1262,104465887043734),(1263,7969822190145161576581),(1264,9334881263145278742681),(1265,8523251547150365376687),(1266,75564874335441879278280861),(1267,846777897163235461),(1268,77077507502626044577956040),(1269,633901772974222062692798529696),(1270,1148541614534738070),(1271,8523224525002509566087),(1272,14647975850801707081753),(1273,14020088513050674954269),(1274,828762948898250902),(1275,1148541614534836374),(1276,828762946816958503),(1277,111225861386506744800010288),(1278,16107307057),(1279,9371774752393350267028),(1280,14020097521899197399100),(1281,6494006103054195196039),(1282,17114603704),(1283,16175079608),(1284,85772108734599),(1285,140203907547337),(1286,14093884498194169970750),(1287,1135007172124975158),(1288,9445881516150320775340),(1289,14093884496544566927422),(1290,10330573027183763333125),(1291,38386641647440321484890120),(1292,1837530776884428881),(1293,140752992272585),(1294,138003206422678),(1295,12986944727089064181791),(1296,9408654724793481027741),(1297,175929444237344),(1298,175926021447697),(1299,127007351971976),(1300,4575283472122610548780),(1301,123622995628624116388667400),(1302,1720444885033271351),(1303,140203303641304),(1304,140202833543321),(1305,140753663484120),(1306,38387748641265069291192352),(1307,12987079838376621965344),(1308,1153061709319487647),(1309,1153061709319487518),(1310,1783495277937418316),(1311,77380661308242536426627217),(1312,131957301944492),(1313,1013430327178838151),(1314,1148536666329759903),(1315,1441205210763886623),(1316,77380661420845722727334094),(1317,1616862088905768998),(1318,38387896242240904254382130),(1319,4259921471595861738612417798986907328805453868),(1320,138003609223303),(1321,12987016787981637361696),(1322,77077212287150924137488534),(1323,1441221703773708313),(1324,972891332254359702),(1325,1261056276323049477),(1326,1153061709319430303),(1327,99135754527527676485877785),(1328,9445881507354093748432),(1329,1441221708136013856),(1330,27112456241),(1331,1265568673117290504),(1332,7748752016770343659936946055667744),(1333,855784546461073567),(1334,118760544583775),(1335,118757322907719),(1336,1720444884563640379),(1337,1148557009375469775),(1338,11843206029682604670984),(1339,56497869182777844721168145067295318036),(1340,68010268680581848243609745),(1341,1396185707164639254),(1342,122060489293959),(1343,108203214755541699262988295),(1344,4685968442362444513312),(1345,8620331124837915860719091705299020),(1346,11843381719552337100862),(1347,1657386792662138960),(1348,124825944775242850415198246),(1349,13421977609),(1350,14093884496544365264951),(1351,127007083143315),(1352,122060287819955),(1353,9372080983420290474079),(1354,1441205211233746973),(1355,122060489293974),(1356,65289410679057909309161607),(1357,100615985488004),(1358,140204712853688),(1359,7969822202789545189511),(1360,9371954918370355814558),(1361,65288783476258499906945172),(1362,8301958157414907936913),(1363,175929444253756),(1364,71780786518546014524220987288661958662),(1365,1148541614803198112),(1366,123709689569481),(1367,7969817686545936883848),(1368,9445872513898734149806),(1369,517280375533267470266346813816649917022214),(1370,1013431975238099097),(1371,15385147558008279416877),(1372,131957436235919),(1373,170978219360304),(1374,16980385976),(1375,140202833682616),(1376,1148541613326655641),(1377,1441185969176043549),(1378,1261056275853246481),(1379,139103321890969),(1380,14611262484649955557407),(1381,122106193763030707904880672),(1382,218256615055366),(1383,14094316844858177626215),(1384,12986944727638820331537),(1385,9445746396616225054880),(1386,15938558905564990767164),(1387,1148541614803320992),(1388,9445818456959041659025),(1389,9445872508950931800237),(1390,7969822201690503454867),(1391,140751985369269),(1392,77380144799411770892746909),(1393,4685743240939995267094),(1394,6288235307459459825478661759500306),(1395,122060287320199),(1396,127008694296777),(1397,1013429776953213073),(1398,123709689569425),(1399,139104396050648),(1400,14020088509751603191861),(1401,14093884498193834369118),(1402,12986944725439260237856),(1403,222109872152620),(1404,108205022599515166275854406),(1405,108203399286036679835312166),(1406,12544200349671623917573),(1407,175928370511889),(1408,1035942826683719814),(1409,132506655138008),(1410,15436406927),(1411,69521425837985653746557078),(1412,631418941572030871144412455062),(1413,824258248752439446),(1414,1333122667527708677),(1415,169328347815956),(1416,59847953106111429574983815),(1417,217711691669582),(1418,139103052759068),(1419,9335065932721440604188),(1420,792320012116512374461324165152),(1421,126455515504783),(1422,725166961448943632),(1423,7261394825205866787587528145076228),(1424,13208364209916567142455),(1425,54709649410832983379918876),(1426,1657386792527921232),(1427,1711436585126035509),(1428,222105442885678),(1429,702640708921819161),(1430,10200981525),(1431,12080840725),(1432,725163654659670032),(1433,27203708975711765798494254),(1434,9335088413330813747254),(1435,105015642783903),(1436,6678405983748827086872),(1437,1144000075715584093),(1438,224851805773830),(1439,115457101795695841719599151),(1440,68010047175525681025196180),(1441,8301863581822666064020),(1442,824244503850426503),(1443,628940642055373859503874424974),(1444,4169459609948582821920),(1445,1013431426824650909),(1446,123709890871453),(1447,77380587521269540660175005),(1448,8855265901833117106272),(1449,1139534415615705294),(1450,139103322218702),(1451,5172633491494854327299237135769750),(1452,106389641527147773028409361),(1453,4353827948402789572633),(1454,4169401060405654568977),(1455,9445746397715199426713),(1456,140752992149657),(1457,16175145062),(1458,108203214782563847118569523),(1459,1153060607593504956),(1460,217895582757038166813528195080),(1461,38387674665116696697872404),(1462,314471832295513545044687839252),(1463,824256598611845150),(1464,140751985369241),(1465,29319919509901367455195156),(1466,68009751991577410062631048),(1467,9445746396615687774361),(1468,14906410425564644417568),(1469,16175128801),(1470,1139511872942481555),(1471,139103724904649),(1472,131956832010345),(1473,1130507972356915350),(1474,120411020058774),(1475,10330573013989154013204),(1476,85772108308513),(1477,65287897906426778783719557),(1478,819740897712709653),(1479,1035913683047718933),(1480,10469416981),(1481,12080873493),(1482,14906410433264648364064),(1483,3023159),(1484,139104396042456),(1485,224857711657009),(1486,68009715161141307633746065),(1487,105015844151468),(1488,11363716799951167463444),(1489,38387674926326574932664340),(1490,122113314269295202969944089),(1491,16107765865),(1492,1819630179841441824),(1493,77380661434357069687218333),(1494,62870046294216368882516103),(1495,819740898182479925),(1496,17114661089),(1497,140202833535129),(1498,140204712591513),(1499,945851478797515789124821311598),(1500,841892318282227918026729496596),(1501,10330613559580409667606),(1502,38388006967746290453504048),(1503,12416393268),(1504,4575283464424686731308),(1505,572025878662783007),(1506,4686036006804967112764),(1507,175925887180817),(1508,4686036001307006263349),(1509,1441220607819104309),(1510,77379554490087315038904480),(1511,77380661375804228358594766),(1512,1441214007192264721),(1513,972892981521752211),(1514,14020088513050675208252),(1515,9408979012007554146520),(1516,29319845722921223453933585),(1517,1441220603456757777),(1518,123709756735638),(1519,8892344075504718643407),(1520,16980517065),(1521,35061136435335603819880473),(1522,557138307273639679395091234948),(1523,8301863581822666064019),(1524,633893310382795284248010154135),(1525,628946084066479757875809427654),(1526,9372026980363111309462),(1527,13577312605488242499601),(1528,132506252427473),(1529,999914579286220959)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751070,get4 s2751070 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751070 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d6a04ac4130129 0x932209c05900a6 0x21ca5fac38b0712 0x10242028873910e) (w 0x2a361a28a8c97ef 0x2fe6256810d152d 0x16943ba88911375 0xe601c83ea9377)) (q (w 0x180424783870ab1 0x113451f43eb88b6 0xbf628882fc8ab3 0x1c0a550c3c91541) (w 0xb72381c5bd0a3e 0x1945d642dd86f6 0x13fc20c853297f7 0xa9408c82e897fb))) (q (q (w 0x1eac4fc87ce97ff 0x2ac4133895c8f9f 0x2bfa4fcc63d0d16 0x25244c64aff868a) (w 0x1dbc2f380d71293 0x1fa600c765116a 0x300e0ec800501c6 0x90617f8241173d)) (q (w 0x123c4f684630245 0x110c03341238a22 0x87c2d1825480cf 0x29aa12ac27f150e) (w 0x1254309838715f2 0x1d6a221c11f0922 0x2dd2078c0f101ea 0x1ae409a4af9888e)))) (q (q (q (w 0x2dd60d887f68d73 0x27fa4f7c12113dd 0x1dce14e89b30ee6 0x1c864a881b10e41) (w 0x1fe235cc0610d71 0xf72229c45301ae 0x1a6456f43dd8f12 0x1fe60ed897c8f13)) (q (w 0x15324becbdd15d9 0x22845004b9f8a12 0x30161a2831b06de 0xf8a0a9c153034d) (w 0x142c5eb423d847a 0x2f5e28e8bf887c7 0x2bc25cec1d51739 0x187c1a64af18c32))) (q (q (w 0x290e2308a42869b 0x2fda5e9c46317a5 0x149452a4bf78a3e 0xc7630c831c8a4b) (w 0x15aa03fc00500fd 0x147c439456b8736 0xb7624d82dc90e7 0xe4a229c31f08a5)) (q (w 0x18744dd43938792 0xaa625082a89377 0xfaa01cc6210071 0x102c35343eb8bee) (w 0x1a9e2508b728817 0x2f624c8c4a11321 0x9cc0554a55838e 0x1c8c59f870a8157))))) (q (q (q (q (w 0x1fcc069882484e7 0x1f940e7880a8e17 0x209647f8a109017 0xf3a508c155079d) (w 0x2cfe2a78ad3088e 0x261257ac42115e9 0x16402986b7167a 0x16641f940539456)) (q (w 0x196c16440818102 0xc7c44e42c99306 0x444004465b8c32 0x19e03e8066913b) (w 0x26162898bcd0f35 0x277c0a3804117c9 0x43448584a703a6 0x123c21f83a09457))) (q (q (w 0x182c1e4854514a2 0x5e412081a696e7 0x18aa059c0b302a2 0x2f964108bd985ea) (w 0x15325fcc5870365 0xf9c2a64c0797ee 0x154c3cd4c098a92 0x277c0044985930a)) (q (w 0x9563cc82549817 0x156625786990ab1 0x16ea4fdc57913f5 0x12ac365496392c6) (w 0x303613e89448d97 0x15b634b85b90ad9 0x222dcc2f10c59 0x37c46d4c0f80ca)))) (q (q (q (w 0x93246dc29d01ce 0x11cc23a845d08be 0x4442558a989823 0x304e14e82e89533) (w 0x2f6a1c7cb3d071d 0xe6425d42838506 0xeee2c283ba8733 0x156a25dc9f11591)) (q (w 0xa120fbc5a903ee 0x13946024285850e 0x140c46949f18c2e 0x188c33e48d3836e) (w 0x234e1a588d28cfb 0x24521eec5f107b9 0x143c55a491580f6 0x38c5c54ac98736))) (q (q (w 0x181422f8ae4967b 0x1cce399837e95cb 0x2f3a02cc0590769 0x128c4b14b8b879a) (w 0x116207804492c7 0xa4c18a88c50569 0x190c345440f81ae 0x244e3508912918b)) (q (w 0xf3a5e7c2ef0ee5 0xf3a286c50d0a2e 0x105228bc5210a3a 0x145a04cc0410132) (w 0x5dc4f2441580fa 0x243238157054e 0x22404283cf0462 0x1e403e807b0116)))))) (q (q (q (q (q (w 0x4740044157882a 0x55c0d381a902a2 0x55e20a8079039a 0x294202811d0099) (w 0x63c12f825b0132 0x2661ab8b370462 0x264117811d12fd 0x68a04cc357166e)) (q (w 0x2641e78155023a 0x55c20a807d039a 0x45c0d1409980f6 0x73404c800902a2) (w 0x133204cc41500f2 0xc1c18180bd02e6 0xf3c118800908ca 0x22c04480850336))) (q (q (w 0x10540ab8099033a 0x26603d807d00f2 0x2f642788851085 0x3743f684eb169a) (w 0x210a0aac0e11042 0x24444278885119a 0x22c0a883cf02aa 0x3743f680b5033e)) (q (w 0xe0a05ac0e11042 0x8c412583f30772 0x151c12082ff014e 0x5565a6844702fe) (w 0x26aa0abc8851041 0x210c0ab884f064a 0x3843f680b502aa 0x54404c81cd01ba)))) (q (q (q (w 0x2d60cf80890116 0x1fb403884ad0319 0x1c1f380a7110a 0x1fb2038cb4d1086) (w 0x1c41e7888517ae 0x2d34410884f1086 0x5ec1908241064a 0x2240cf80b502f2)) (q (w 0x54404c81cd0116 0x29e20383ce80e3 0x90425f80a307ce 0x68a05ac17902f6) (w 0x213a0aac1cd0a2e 0x13cc421815782ae 0x23020aac15509de 0x210c426849d038a))) (q (q (w 0x1fb403a844d089e 0x90404e80a3082e 0x1fb40aa817f0616 0x13e405a80dd01c2) (w 0x2640e680710346 0x45c19c8151000e 0x148c449885080e3 0x20b205ac61909f2)) (q (w 0x133c0ba80b50862 0xc8441081a50616 0x6840448325109e 0x210a05ac1cd02a2) (w 0x3743f688850a26 0x208442780b502f6 0x6840448321064a 0x2640e68117034a))))) (q (q (q (q (w 0x2f205ac07102a2 0xf3c3f68b4d09e6 0x12fc41080dd0116 0x22540bc81a50342) (w 0x1c405a885f02fe 0x1c604c81cd02a2 0x126c21483170e89 0x20e4428863309f2)) (q (w 0x167205ac1cd00ce 0x2fec1f980ed0302 0x2d442184ef088e 0x2640e680670706) (w 0x192c15580710012 0x145a05ac5170b9a 0x2640e68bfb0892 0x1fb205ec0710012))) (q (q (w 0x2f605e80dd910a 0x2040a8c0ed0ebd 0x19c2778bfb0706 0x2f4421850d08a2) (w 0x2640e680b5109a 0x192c15580710012 0x504241804c816b 0x5f403289a104b2)) (q (w 0x148404280bf165e 0x7340338513023a 0x293a05ec51709e6 0x187c1a28ba3069e) (w 0x1fb42568aaf105a 0x186c0e6809b038a 0x1d54448875d0d9a 0x126c45a87650a76)))) (q (q (q (w 0x7143f6409b8852 0x26c04e806502ab 0x73445a87650a76 0x1c400480850132) (w 0x199204dc4290936 0x13450e8259064a 0x1dd45b282b4809b 0x1e7c3c9836b0bce)) (q (w 0x15dc2d280d50576 0xe1c1cf884b0c3a 0x268413684ad009a 0x13e4042815500ca) (w 0x1734279811d0a42 0x19c41c842910a2 0x1c400481cd0a2e 0x20b2026c5131086))) (q (q (w 0x1e041798375068a 0x1944d0826d095a 0x1cc42e68521010a 0x10a427c853b0ede) (w 0x73428b80671072 0x356289884310a2 0xc2c12882350e9d 0x354076818302fa)) (q (w 0x14ec3b787310bce 0x26c23b86af009a 0x13e4016809907d2 0x214424d84f30c36) (w 0x145c03388390852 0x2f42898843039a 0xaac05a884f0b9a 0x11f204dc0710012))))))) (q (q (q (q (q (q (w 0x2eb43f68155009e 0x2f404d815597f6 0x13e404c85cd0852 0x19c41c849b0556) (w 0x1c400481cd0a2e 0x2d442785131086 0x11242ca83f28137 0xe0c04d884d02e7)) (q (w 0x213c28b806709e6 0x2404c81cd016a 0x7340aa409b80e2 0x2d603880090132) (w 0x19bc185824d0f65 0x1d8c07688910306 0x13429d80d50eca 0x2f421480b507d2))) (q (q (w 0x2642798173109a 0x186c15584f9005a 0xe0c22f845d10a2 0x145c03388390936) (w 0x210c0388009039a 0x3042026c09b0a26 0x22d444880bf0cde 0xc2c3b2876302c6)) (q (w 0x13e421487450a66 0x2d626c849b0bfa 0x11240408bfb02a1 0xb404c80b5109a) (w 0x210c428861b0556 0x19c1c188390a26 0x240e6809b0a2e 0x206026884f00e2)))) (q (q (q (w 0x2041f38bfb01b9 0x144c421804d109e 0x2404c81cd0a2e 0x2b9a026c52300e2) (w 0x10ec04f850d094a 0x13a427783cf0116 0x94c4254071839e 0x184430988510ad6)) (q (w 0x1e6c16486230d32 0x279c416884d094a 0x54c0b5811f050a 0x13c442781a7173a) (w 0x1b441c806b0fda 0x143405180b30012 0x22c0e7843b013e 0x26427484ef079e))) (q (q (w 0x233430982c88103 0x2041208179032e 0x20e424f88611042 0x1ac00d806d0fda) (w 0x13c442784cf0012 0x10ec05180b3013e 0x13a41e7808b0132 0x1c40e784ef0a1a)) (q (w 0x159c004401b8132 0x20626c847480e3 0x2204dc51b152d 0x2ce30a8add1532) (w 0xa9454784631281 0x12ac54c89df0012 0x144441240b58226 0x160c1ca83be817b))))) (q (q (q (q (w 0xfc01e82ea81ab 0x3b6284844a81bb 0x32651180c90e5d 0x54603081b11289) (w 0x11ca0a9c8850fcd 0x106435341558e7e 0x7141378b1911c2 0x5ae186886e82c7)) (q (w 0x2c3c57a8a3702c6 0x1b7c477872f0ede 0x34c09a86d70dba 0x2ea20b1c061038a) (w 0x21620b9c26f1652 0x23d20bac7f1110a 0x23120bbc69f094a 0x1b0c384417d8a16))) (q (q (w 0x6364c08b948303 0x63e2e0839b10e5 0xd420cbc4470a9d 0x183c24784930276) (w 0x66e25683e5072a 0x1e2c24a860f008d 0x17c2023c39b0a1e 0x6bc3b0419d8632)) (q (w 0x51c54f80088343 0x20040ec8be71806 0x204c5ee83cf0342 0xbcc564895f0226) (w 0x39433d41a184fe 0x6bc5b741a383b2 0x1ee43988a2306de 0x2004272831b1402)))) (q (q (q (w 0xa743c488510346 0x9fc30b81a11042 0x129441687ed05e6 0xe641df80348343) (w 0xd62c2844d072a 0x144c08f897d0a8d 0x6c453a8a22834b 0x18424f81a51026)) (q (w 0xc5c0ed80351072 0x2ec45f5403581a6 0x20e42c28395097a 0x4bc09a80ef093e) (w 0x16c5e8872b0d7e 0xe4c41c41a58382 0x21841e7849f0876 0xd426784e909de))) (q (q (w 0x34c18b81a50fae 0xd60d0882d094a 0x25ac4e281db0f49 0x278c19c8aa70e56) (w 0x784010830b0642 0xa7438b82c50ea2 0x861788935174e 0xa7401089ef1305)) (q (w 0x20b401a882105e2 0x2002010c1a1024a 0x86c1d7872d098a 0x2ec0f082e503e6) (w 0xa74178864b0e2e 0x1594609403584fe 0x2ee289811f092a 0x204c428834b02a1)))))) (q (q (q (q (q (w 0x209a0a8c27f1072 0x5440f982e5103a 0x192c252893b0176 0x24d45d38035053a) (w 0x20b40d0802105e2 0x2ee41682f1140a 0x7cc4a281b91001 0x2c44ee82e90672)) (q (w 0x20e403080bb01d6 0x4945d3827f006a 0x24d414e80210342 0x1d8201ac82d05e2) (w 0x208440081b904fe 0x860d08021006a 0x2b140d68b3f0fad 0x144c5a74035826a))) (q (q (w 0x1cbc4a888130163 0x122c42880350dba 0x127c25281770c4e 0x20e4069827f00c2) (w 0x2dfc2948b151002 0x19b43f688210d3e 0xd6010884f105a 0xd405dc2f11579)) (q (w 0xd6010884f105a 0x20e413f849f0ee1 0xc543f68161134e 0x19b401a80bb1042) (w 0x844278b7f105a 0x19d40384021909a 0x12a41ca856e806b 0xbcc3f640718b0a)))) (q (q (q (w 0x58c41c40bb905a 0x1c624e885100e2 0xf3c28f85c10d0d 0xcb422b866309d6) (w 0x204a075c6910c7a 0x47c36c81518696 0x20e425484bd01de 0x214403881630c1e)) (q (w 0x208413f849d01d6 0x714426882d05e2 0xbc441080d30176 0x322038c0bb105a) (w 0x186c24e831509b6 0x208442681c51002 0x20b417880bb00e2 0xe1c27c895a80e3))) (q (q (w 0x1c42075c4930922 0x3ac0778991072e 0x11ea075c0610942 0x6862b484970672) (w 0x55a0d2c885109d 0x20b403880bb05e2 0x55e2548a1a80e3 0x124a0d3c69114b9)) (q (w 0x132417586130172 0x2ffa0f0c113095a 0x243a10dcbd30172 0xd601a80090412) (w 0x1dbc3b486b104a9 0xac4e9804f0a72 0x13d40b881d701c6 0x7b42cf8665099e))))) (q (q (q (q (w 0xb0c3528aa105fe 0xb9c3418367103a 0x184c23084f909fa 0x124c50e84950ac2) (w 0x2e9c10380b91392 0x277c0d6802711ba 0x256a0b8c21b006a 0xcc42042078936)) (q (w 0xac4e9804f040e 0x6440b7816d03ae 0x7b42cf86650616 0x2a84293881d097e) (w 0x13f434183670d4a 0xa8c1c3839b09f2 0xbac23588210c1a 0x5c460982e90e1a))) (q (q (w 0xd44ef8027035a 0x2134010882d0436 0x1c446e8ba7030a 0x140c45f8952804f) (w 0x9c3f6402b836e 0x5b625687ec804f 0x44c3f64027804e 0x1252013c82d004e)) (q (w 0x44c256846b0172 0x2e40ca81e08173 0x86c01a89df1026 0x1c401384ad0226) (w 0x2082013c7ed105a 0x184c35c40358046 0x7142148b2f01d6 0x127409288390046)))) (q (q (q (w 0x2e9c013884d105a 0x68205cc07111ba 0x13e442889bf0c26 0x11f444281630d72) (w 0x10a40308821165e 0x20b441c8023038a 0x23740138125109a 0x2e605c849900e2)) (q (w 0x12840e2827f0441 0xec10140eb80c2 0xaa436c83fd03c6 0x204c0e2827f01d6) (w 0xd4069849d00c2 0x9c42685551072 0x20b405c811f01de 0x9e03888dd174e))) (q (q (w 0x12f201dc4c302f1 0x9c42140718c1e 0x230c15840218042 0x82013c0d3178e) (w 0x247c50040b996f6 0x2e605c884281d7 0x153a0b8c1b116d9 0x21420bccb9f1696)) (q (w 0x1fb424c85e502c6 0x226c1798a330172 0x160441683331042 0x12a441c884f0042) (w 0x2e20d0c0211466 0xccc41081a1110a 0x1fb40108581105a 0x84416889b05e6)))))))) (q (q (q (q (q (q (q (w 0x842c089c88343 0x221401a41e1905a 0x784101c7ed03db 0x1a7442740b98172) (w 0x8605c80210342 0x2e60a08b3d181d 0x1bfa0d0c31b0ee1 0xdc36841e18a46)) (q (w 0x1ee43668a7b006f 0xd1449680331402 0x81e18b861b0c3e 0xa4c16b803705a9) (w 0x841a28850806f 0x12cc5e68b5e8413 0x8862e088888437 0x204c0e9821b079d))) (q (q (w 0x5f411083430a22 0x210c19c80210d32 0x20820bec7ed0412 0xa4c109420993a2) (w 0x1e1c11185908427 0xf842018723129a 0x193c5168671096e 0x84c3dc87c71402)) (q (w 0x88619888208437 0x184c04180e71545 0x7744fe836c8447 0x8a4400422f835a) (w 0x92e39488ef0483 0x6b40ec827f06ea 0xc2c4f542538526 0x18fc46a87c70426)))) (q (q (q (w 0x153c27c86fb0c62 0x186c30f8ad30a92 0x20045c98b6a84ab 0x9fc12a84f10c36) (w 0x2b1c428884d04a6 0x12cc34f8be51732 0x14444fc42538042 0xf8c28a869f16a6)) (q (w 0x86a129c2530966 0x186418b861f0c66 0x2144473884c8437 0x5f4129884f0436) (w 0x210c25985550042 0x1edc00442558fda 0x205c51287db0de6 0x1f1c398851315ba))) (q (q (w 0x97e27c8541145a 0x2892136c89d0105 0x1f6c16b82a391b2 0x26e437980ef0522) (w 0x2b7440b826d13be 0xc2c55d42a792be 0xa444fe89e705ae 0x39c4dc86f30292)) (q (w 0x3bc08181090012 0x42630f82a68207 0x7644fe89f11009 0x2d4412f810903ba) (w 0x208417a8bd91606 0x213c259802104aa 0x1fb40be884304a6 0x204c15187d68213))))) (q (q (q (q (w 0x40c004806b05ae 0x52414882a101de 0x3940d18b430f8a 0x12cc4f8880103b2) (w 0x8413f861f0b9a 0x5f4129884f0212 0x2aca081c7ed1086 0x2a3447185ab03f2)) (q (w 0x2a443a88ef145a 0x1c9c39487b90f8e 0x9fc5e5821315c6 0xc5c30c84410347) (w 0x42408188210526 0x213c31980210c3e 0x1fb40be884304a6 0x18cc30f81a28207))) (q (q (w 0xc5c22086190526 0x40c17a88210347 0x94c42781090042 0x40e3f6817d1086) (w 0x25dc16b80a903e9 0x2a614985f50c6e 0x14442a481d90481 0x7940548651099e)) (q (w 0x21f418e82b3056a 0x1c9c394887511de 0xa4c18b86191796 0x214434c8bd91042) (w 0x94c42781090206 0x210c259817d0042 0x641f941038fda 0x197414783cf003e)))) (q (q (q (w 0x273459e839b0282 0x66136849501c6 0x7e13681070105 0x289c307813b0925) (w 0x8416683e5072a 0x43452c4083895a 0x4261a2821a81c7 0x234a09dc9d91041)) (q (w 0x15b4428417d8c66 0x40c0108339068a 0x1f1400441dd8b02 0xbd456e80e50de6) (w 0xd140d141f5895a 0x840f081a390a2 0x2cf44004253895a 0x12b408181bf035a))) (q (q (w 0x71c08682530fae 0x95641087ed0206 0x55c3078a450d49 0xb3425483e5072a) (w 0x192c08185290042 0x277c0f086a482af 0x12b408682f513a2 0x40c29482550fda)) (q (w 0x208212ac1ad0c96 0xd144e8825f8436 0x2cf40f088510d4a 0x20143ed84ad021a) (w 0x71c40982550fe2 0x842aa81ad037e 0x78632581030a52 0x1a9444785230445)))))) (q (q (q (q (q (w 0x40c29482f513a2 0x88e08684ad0c96 0x1a3c19c8b931339 0x18b44ef85630396) (w 0x186418b80210526 0x1254447860b1042 0x95608684ad0a46 0x72c13f824b06ed)) (q (w 0x1ca4511424b862e 0x50405f82b511de 0x92c0d4824700d6 0x43431182df0d02) (w 0x186418b80210526 0x223c30785230006 0x19f43134141895a 0xc41082550282))) (q (q (w 0x148c24a888f0c16 0x94c0d1810d095a 0x55c1118821109a 0x1fb40f088130042) (w 0x15c407782d28283 0x2a432841578926 0x267438c80150902 0x21f439388750526)) (q (w 0x186418b83710e52 0x20840db834309b2 0x5608181410042 0x40a054c4d90205) (w 0x9fc4d241a38406 0x237441c84290936 0x841a181a305ea 0x2a60548103036e)))) (q (q (q (w 0xb34254807107c9 0x2a400a40718042 0x97a00ac84d0282 0x173401085550662) (w 0x1fb400a81dd0b02 0x21440b688e68153 0x90200ac0150152 0x162c477865f09e6)) (q (w 0xc2c55382c10e52 0x2a613f863d08ae 0xfdc28d8a7d0cf9 0xce41a18a3a8283) (w 0x5040c783cf0152 0x15d414988390852 0x22b431e8be516c2 0x213c42689bf176a))) (q (q (w 0x19a400a80210206 0x2a63f684ad11ce 0x22ec0b6c49b0a75 0x6dc28189530e5e) (w 0x10a41cd80e31026 0x12b45cc884d04fe 0x214400a884f1072 0x68e3f681030152)) (q (w 0x2f9400281cb0031 0x136c3a5801f1002 0x2b9427c866b099e 0x1b4c2a8853b0a7a) (w 0xf1c39188751176 0x16ac39387290e5e 0x15545a48375146a 0xf441a2861f0a52))))) (q (q (q (q (w 0x204c08681a3079e 0x20e4214849b0056 0x12b45cc884d04fe 0x40c01080a910a2) (w 0x1600a884f0fda 0x2cf4410804d0dfd 0x71c40087d703ea 0x43400281ad037e)) (q (w 0x214424d802b1026 0x2134214827f0152 0x213c3f684ad1732 0x1641c8103002a) (w 0x183c2f680a7091d 0xf941ca80830336 0x12d44278b990c92 0x8416680050b0a))) (q (q (w 0x1fb400a81030a52 0x20e4214816c800b 0xb4445d80ef00e2 0x140c4a987270e5e) (w 0x845eb8813036e 0x1408180a910a2 0x12b45cc884d04fe 0x163f68015109e)) (q (w 0x2c9200ac69113f1 0x260c2f940198f2a 0x20440d688fb0332 0x9fc393895112ea) (w 0x14011884705a2 0x21445cc8a1b0d3e 0x3bc3088585115a 0x183c24784f900e2)))) (q (q (q (w 0xe5401082cd07ca 0x6e433b401f8656 0x1ffc1a282d104fe 0x13e400f8023108e) (w 0x1c430780ef091e 0x8416683e5072a 0x2e6450d869f000a 0x7e2c288ad10a2)) (q (w 0xf0a026caad077d 0x10d406a40838b0a 0x45c28e86a50012 0x55a053c523023a) (w 0x20c3e385df0d9a 0x21443528aa1145a 0xd0c42784f90b0a 0x183c24780a71022))) (q (q (w 0x1c41ca82cd07ca 0x7cc0d540a98042 0x19fc423857104fe 0xd0c0d880a911ce) (w 0x161400280a71022 0x183c247807101de 0xe5401082cd07ca 0x2a60118004814f)) (q (w 0x24f42e482690145 0x264c13080a281ab 0x1cc06a85710416 0xf0404183ed007a) (w 0x14fc2a0804d0776 0x2c0c5d88ae9008e 0x183c24780a9014e 0x7c1f2839500e2))))))) (q (q (q (q (q (q (w 0x140928021059a 0x7e41085851436 0x2084023c0231085 0x2d4c4fc404d800a) (w 0x1c6288869902ee 0x4d45438401071d 0x255435f87990766 0x2514395872d03f2)) (q (w 0x127c13f806106ea 0x1a342e1875880e7 0x105c0d680728107 0x682053c5450a92) (w 0xf3c2778801019a 0x502054c27f093e 0x213c05380a90982 0x14010855500e2))) (q (q (w 0x1a640c783690aea 0x20c19c884d0a22 0x65a053c6990a22 0x1e9c1e740a983b6) (w 0x3560ed80a91396 0x151c34f801b09ed 0x204c21d81d50a9a 0x3bc3d187210fae)) (q (w 0xf341cd850f092a 0x127c01083450792 0x10b40394103800a 0xe3c09a411d8382) (w 0x7e44aa86bf0762 0x25d44a2841b0e56 0x127c1a2806100e6 0x28440bd414184fe)))) (q (q (q (w 0x1bfc53c809901d2 0x2004409801b0a26 0x6e0d681b90362 0xb3c3a486390c0d) (w 0x4cc029824d08de 0x1afc3be829b026a 0x1cc40fc86af10ea 0x108c20d87270e56)) (q (w 0x1cc4ba89450282 0x40c08e87d70036 0x155424f884d04fe 0x187c002883900c2) (w 0x6e0108851068a 0x7c2ba8839014e 0x352026c04d1042 0xbe400d405389e2))) (q (q (w 0x8c4218839145e 0x208400f804d000a 0x1458180468037 0x1c0200dc8210036) (w 0x9bc14d86bd14b6 0x1cc436686df14c6 0x210a00fc3450c3e 0x6e00d8023894a)) (q (w 0x11e2e0851f12b9 0x6e00280350035 0x20e2026c2190a6d 0xc545f140738952) (w 0x29e45a8c108133 0x8415581251315 0x40e31480050036 0x1c1c20c85b31155))))) (q (q (q (q (w 0x63208eca3d0e9a 0x1d5c23e86dd0e5e 0x71408e899f0826 0x47621480f3068a) (w 0x47426b837b1205 0xc34189884d0852 0xd144ce887b146a 0x34c30f8293038a)) (q (w 0x8400d811d8c36 0x40c0398499000a 0x253a081c4a51086 0xc2c409887101ee) (w 0x18f44fc86630a46 0x1b744b3413381a6 0x21c438a81c50283 0x2620abc0d30616))) (q (q (w 0x146c40084870672 0x55c22b83cf09d6 0x6c30d80230266 0x1cc24c80050042) (w 0x40c4288691008e 0x1ce17b88dc808f 0x8416682f70c55 0x6c1558005024a)) (q (w 0xc344ce4099808e 0x11c5cc8bec8207 0x12741a2887b01de 0x26434888510c3e) (w 0x8400d8005038a 0x1a44428811d1072 0x2e6400d80210132 0x11e002849d008e)))) (q (q (q (w 0x49401082cd00e5 0x1ce002801b0556 0x11c04c869f1085 0x1b8417d8920808f) (w 0x3cc07c800d0002 0x4c448d816501ee 0x1c5436e86e9026a 0xa4c32d831f09be)) (q (w 0x6ec00d80cb0042 0x5040024099800a 0x4760238073107e 0x26408e87150451) (w 0x8414981bb093a 0x26600d80050196 0x1b7406581b90269 0x11c427865b0e2a))) (q (q (w 0x14010801b0526 0x1b2402d823c823b 0x32c094899f02ce 0x196c38a86e9063e) (w 0x4c32a8b870526 0x139438784730bfa 0x1c5448286dd0196 0x8400d82930cb6)) (q (w 0x11c427811d000a 0x288c581883c823b 0x4b424f883700e6 0x23bc394831f00e6) (w 0x11c04c884f0cb6 0x14010801b0526 0x2262094c11d0932 0xa4c32d87150dba)))))) (q (q (q (q (q (w 0x4b600280210036 0x11e439a83df06fd 0x2334005845b08fe 0x203c0b385130dfe) (w 0x3dc07980f90256 0x127c41b812d01de 0x1864065807309ca 0x1c5448286e9063e)) (q (w 0x11c04c884f0cb6 0x14010801b0526 0x2e094811d0932 0x12039c047109d) (w 0x1ce039801b110a 0x2660e1886316b1 0x155406984410435 0x140108345062e))) (q (q (w 0x32e00d8047109e 0xce40d683170181 0x239c5a680830a92 0x214434c8511031e) (w 0x8400d82930196 0x213c40084a5000a 0x2c0398843008e 0x2b4c28583ce800b)) (q (w 0x2d32005c0a90a92 0x12bc34c8aab0f22 0x2fdc5f484108037 0x8628882fd0e3a) (w 0x1a1c1e484091231 0x204a023cb8b1492 0x76427b40738a26 0xf341e485450a9a)))) (q (q (q (w 0x295c46b83d48107 0x45c24840c18696 0x6e459540cb88c6 0xa4c1a2899c81e7) (w 0x45e0fd83f881ef 0x2e2a054c4ef0151 0x2bca08ec0050a16 0x17f40f441298476)) (q (w 0x38e1c880e28257 0x1d605283ef00e9 0x2f62096c0d314ed 0x143c5ef41338d32) (w 0x77c10b81228283 0x55e22289128247 0x1aea0b6c5230c11 0x394410417b8c32))) (q (q (w 0x63e18b87bc81cb 0x5f20cbc9dd1041 0x146c4f4417d8c3a 0x22d416e4199879a) (w 0x6862f188208337 0x20820d1c3271041 0xb1c41041ab83d6 0x786432882083bb)) (q (w 0x20820f4c2c51041 0x3a441041eb85e2 0x386070882081d3 0x208206fc0df1041) (w 0xbbc41040e781ce 0x80e14e882083eb 0x7c2105c29f1041 0xaac06d41f18556))))) (q (q (q (q (w 0x866195882081b7 0x208210dc9b71041 0xc84410422393aa 0x8f638b88208477) (w 0x2082123c8971041 0x25a4410424b9366 0x9564fa882084a7 0x208212fc8cf1041)) (q (w 0xa4410426988b2 0x9b637988208053 0x6420c4c1891041 0x2c2c41041918556) (w 0xa464ff8820851f 0x208214dc2ab0fc9 0x2884410429d9672 0xa861558822853f))) (q (q (w 0x2082151cb231041 0x278441042a78596 0xb0635688208567 0x2082161cb7d1041) (w 0xaac19742c591fa 0xb2656f8820858f 0x1c2a165c7891041 0x1dcc41042cf8556)) (q (w 0xaae155880a85a3 0x2082169cc131041 0x16e441042d791b6 0x2ce059882085bf) (w 0x2082175cbcf1041 0x181415b41338266 0xade009801108ee 0x266a177c4a70331)))) (q (q (q (w 0x100c28342f18526 0xbd6319867110ce 0x83a17bc7310319 0x48a17cc2e9084e) (w 0x10cc1ed840d0682 0x8438e82670792 0x2202010c9d705fa 0x144eb82fd05c2)) (q (w 0x213c01084af0b9e 0x860028699095e 0x1cb440082830fad 0x20b40fd821f075e) (w 0x48e42589fd00b6 0xa0e511817b0e51 0x284176806d0ce9 0x9142e3825d04c6))) (q (q (w 0xb84248406d9572 0x1834305806d0d1a 0xf240028047157e 0x47427b843f07e2) (w 0x1b625786990c96 0x1a342e3826314d5 0x1b41e481df06ba 0x18342a2854d09ee)) (q (w 0x2ab4002864b008e 0x144434c84af023a 0x156409187d680db 0xd0c3fb40a1800a) (w 0x288c1ba84c5141e 0x2002091c27f0c96 0x1ca443e86510636 0x151426780a10246))))))))) (q (q (q (q (q (q (q (q (w 0x47455684af0a22 0x12bc51785750d32 0x14440238631109a 0x12bc00286170c96) (w 0x1fb4010806d0d32 0x6b4288854c80db 0x47455684af00da 0x19e410f406d8d32)) (q (w 0x16c0138b0f056a 0x1f5c477896b0af2 0x288c394872b1096 0x27f442680d3062e) (w 0xffc40940278c2e 0x87c37b8875105a 0x20b2050c05b0aea 0x1f32050c0a103f6))) (q (q (w 0x212c05087d10296 0xb2c51789fd000a 0x6b40ed81cf004e 0x14257806d0036) (w 0x2e2a00dc0210fda 0x15344978aad15d2 0x17d457d40218a22 0x1b6187819c804f)) (q (w 0x782050c5231361 0x13b42dd412383ea 0x73c570414b89ce 0x125409c81dc833b) (w 0x1a8c10441df9522 0x185c18f89f283c3 0xb2e2888c0684c7 0x2ee201dc03b0305)))) (q (q (q (w 0x60e30d88ef116a 0x1de42ff8a4b004d 0x1dec01342fb868a 0x1694181c71f0ef2) (w 0x1de2183c34511c6 0xad2187c1fb068a 0xa4c18b820701d6 0xa0415d40eb89b2)) (q (w 0x81e2bc85a5085e 0x1daa119c30b0465 0x16945434281862e 0x7ec18182788577) (w 0x180c0fb874e8607 0xac415a81e303ca 0x12602483628633 0x288a18dca290bb1))) (q (q (w 0x1a6c4cc431d8616 0xc601886b68643 0x172193caad0a89 0x34c01b405d81a6) (w 0x21a452183a0806f 0x35c0c1432b894a 0x15145b98552865b 0xcaa197c60b091e)) (q (w 0x3042195c005079a 0x2b34608402d805a 0xd1454a43318c36 0x17f456783ea8667) (w 0xc944de43418b4a 0x98a15ec2bd02da 0x18142fe8229123e 0x98e3dd890508f2))))) (q (q (q (q (w 0x144434a83e3064d 0x13b447843258946 0x246048826a864f 0x18f434481910cc5) (w 0x1984520866284d7 0x285435a817286a3 0x1fcc18b8a2286af 0x8141ac43638fe2)) (q (w 0x9c50943598242 0x9e2d287751122 0x30321b3c63517a9 0x23a4031436980be) (w 0xa5414b81e50632 0xad415885f90c06 0x221c24840638af6 0x1294502851105c2))) (q (q (w 0x104412243198d32 0x1294502831905c2 0x1e9c0bc4245800a 0x76c3518451094a) (w 0x3c01841798fd6 0x201a007c3b5075a 0x2da2018c4d909b6 0x23da067c0cf00ae)) (q (w 0x117c39c84d706fe 0xd5c0b98297015e 0x2da40308051019e 0x4c44778729120a) (w 0x71415887150dba 0xbdc3cf40518c36 0x2be13f8a87130e 0x2bdc56581e300a1)))) (q (q (q (w 0x107429587231502 0x15e426b84d1015e 0x34c2d281c504fe 0x2be095865880a3) (w 0x1cac45a86bf14ed 0x1074057818d0e52 0x1b6a067c7b1084a 0x1aa409a8557122e)) (q (w 0x9fc2bc80610552 0x35c131412b838a 0x5ce27f87c08263 0x1ff2131c61303d1) (w 0x12142f5429789b6 0xbde08981888553 0xef2184c20b0611 0xc662468aa108aa))) (q (q (w 0x51402082630925 0x41c3b340418222 0x17c2083c4ad000a 0xdc41bb833f04ee) (w 0x1682088c26f0ae6 0x272131c58d09ba 0x984004807900d6 0x273c172810f020a)) (q (w 0x92c168823b11fe 0xa8c3e680e50276 0x80c166824703ea 0x74459426f8cd2) (w 0x92c004829f00f2 0xb9414e8115047a 0x80c0f5825f032e 0x252c3e48b8906ba)))))) (q (q (q (q (q (w 0x6fc0db81c704de 0x2c1c1764115835a 0x80c28c835d023e 0x9be08a87eb035a) (w 0xba214fc2cd12f5 0xd6c10782a383d6 0x1e3214fc203053e 0x1ec11181eb047e)) (q (w 0x8fe10188ff0346 0x1db40bf84cb0d1d 0x111c5a685c7079e 0x280c04f82870876) (w 0xa1e021803f00f6 0xc842288979079d 0x2be457580a48643 0xc240ac83210516))) (q (q (w 0x8ec14389950462 0xbb401f8043040a 0x1f84101829f047e 0x6d43e4812102b3) (w 0x1fac13787e3035e 0xea102c1ad022a 0x8b40d1807b10be 0x190c28582268077)) (q (w 0x97421d8447079e 0xa2a11fc09d013e 0x27404f823f08a2 0x27403c8656813b) (w 0x195c00e823c813b 0x27601d87eb013a 0x190c4ca808d079d 0x1fc046c511044e)))) (q (q (q (w 0x2dc552808c80ff 0x27404a807f0012 0x564102829d0076 0x1f8408a87eb035a) (w 0x1f8c0da87c9035e 0x12c560403b84de 0x44c0c4828f041e 0x91c08a81af1022)) (q (w 0x44c01d407f8076 0x39456087fe811b 0x83c01f804b027e 0x1fc0468189051e) (w 0x6b408a803b03ea 0xfe0448b1a8077 0x1bd428c835d0352 0x80c16680f30fee))) (q (q (w 0x6e40d88669035a 0xd6c0cb404b8076 0x1fe10182a3041e 0x21c05188ed0445) (w 0x13a427783cf0876 0x2e2a043c07b0346 0x131c0af87f90d32 0x68c03d808702fe)) (q (w 0x80c58488ff06aa 0xc0403f8197000e 0xec0d682031612 0xd740cb404b8096) (w 0x6c40e2804b1022 0x6c4409811f0076 0x6bc3f1403b8076 0x2dd43f0404b8372))))) (q (q (q (q (w 0x6c43f5404b8096 0x1fda03fc94b1022 0x22043c1bf036e 0xea044c0e701be) (w 0x1ac3e6403b800a 0x2363fb8009037a 0x6d4004806b0f95 0x524082808d035e)) (q (w 0x2360d681430f8a 0x2245a2842705d1 0x6b410184b3011a 0x12c4515408d83ea) (w 0x2340fa81ad011e 0x2242598b40811f 0x2260fa808d011e 0x22407281f51685))) (q (q (w 0x6f43ff40898226 0x62415386f10faa 0x39c09f806b003a 0x44c04481f5035a) (w 0x23607282ea80d7 0x44c01d81f50521 0x242568780811f 0x1f5404780df012b)) (q (w 0x204404687ff037a 0x1ac089808903ea 0x21c04a86f0811b 0x1ac0fa80e501be) (w 0x7d401d808d0522 0x394148406b8226 0x1ac0d781b70ffe 0xec0fa80890226)))) (q (q (q (w 0x1f240e287d480d7 0x7040e387ea810f 0x88c4768a028113 0x38411d807b0012) (w 0x95459b835301d2 0x80c0cb829105d2 0x21c03f803b035a 0xb9203dc06b0112)) (q (w 0x2cdc11d801d1166 0x92c0f481dd00f2 0x21c03d8a9b01d2 0x6b4101807f0112) (w 0x484004407980d6 0x1d203dc1a10582 0x114431780a5007a 0x99412d8bc5102e))) (q (q (w 0x206c03581ad0672 0xf600288150076 0xfbc226832b15d9 0xb9412c82610cae) (w 0x864427803d04be 0x6c403d830b0476 0x6b403c811f0406 0x2f140bc87f0807b)) (q (w 0xb140f4884f0616 0x14a40b08203053a 0x4841a580050fde 0x47c01e87e30fea) (w 0xf601d806b00f2 0x6d403ac11f0fc5 0x1ee01e806b0f92 0xf403d811f0601))))))) (q (q (q (q (q (q (w 0x3841348008807b 0x1e401d829101d2 0x2824148403d807a 0xf4025811b0076) (w 0x954107403b80d6 0x1408f820305d2 0x1ac01e804b0076 0x1a84193403b83d6)) (q (w 0x146c28f83ce807b 0x1e634d8a6080d7 0x38a03dc49d1255 0x1a6408e40878956) (w 0x236290839c8113 0xd3a047c0051669 0x75c59e40958c3e 0x19e0e68066813b))) (q (q (w 0x8204fc4b30265 0x185c1b340218946 0x2960028a488147 0xb5a05bc57903ed) (w 0x12ac05940e183ea 0x20630b80808167 0xbc205ec69b0179 0x186c60040e38c36)) (q (w 0x2e0ed800a81d3 0x4aa02ec49f00b9 0x75c05c40f38942 0x4560e281808173) (w 0x4c2068c0d1056d 0xa4c10a411b863e 0x48630d812c823b 0x53c25c83ab1105)))) (q (q (q (w 0x2b401780010dc2 0x14d420f80768003 0x1df40008a3d044a 0x24144b7898d07be) (w 0x1d6c43886c70e2a 0x4d4017810108fe 0x34c07481830dae 0x227c4384001815a)) (q (w 0xbc000810102ce 0x34c0c186d7026a 0x18144654001815a 0x44009800d1172) (w 0x22bc4a4400d8c36 0x40b286e71192 0x60c36b8135001a 0x19ca000c0d30c36))) (q (q (w 0x1364593400d821a 0x9e446c8a468027 0x2eaa017c34304fe 0xcac1e740778d26) (w 0x1a8c60489c1125e 0x12940a040ad894a 0x2c3c39987068203 0x51c08780088257)) (q (w 0x374004410f84ae 0x2a7c49b40dd821e 0x277c08981470286 0xb9c1ad820e821f) (w 0x2454782a517fe 0x44c0a2806f00d2 0x142c4862680d3 0x4b646c8bca80df))))) (q (q (q (q (w 0x9e2098c3430e0a 0x1a1a096c339025a 0x148c08680a50822 0x96012820e8267) (w 0x17ac2d1860312e1 0x188443a87751642 0x142c4413f83f6 0x13e40f983fa8283)) (q (w 0x1dd444887cf176e 0x1140d441438b4a 0xaa413c4147892a 0xd2c51287d48293) (w 0x1eac53789ba829f 0x162446f41599122 0x50c19c867682bf 0xec30e811f032e))) (q (q (w 0x59616f857503d6 0x1c9a0bcc9010ce1 0x26245ff415982b2 0x245208cc2a50232) (w 0x2e820bfcb37033e 0xcec14c41818622 0x28320c4c27714ca 0x250a0cbc3490b62)) (q (w 0xc1a02bc05703ca 0x19320cfc57903f6 0xbfc1a841a1886a 0x17a20d1c3610456) (w 0x6d62e585970512 0x99c31e8ac10345 0x128c4f681930e3a 0x844eb83250296)))) (q (q (q (w 0x52e56d88248043 0x64e40387250659 0x17a2041c4390105 0x20620d1c4450b32) (w 0xb420e0c85d138e 0x2d5a06fc10501be 0xf1a082c52306ba 0x11b400741db9736)) (q (w 0x11c4247400f818e 0x1a2c346860b14a2 0x36e06d824e83bb 0x2d520abc157079d) (w 0xf3a0f4c9f914e6 0x30241e741f38b2a 0x129c177808303b2 0x2672041c5110d36))) (q (q (w 0x1a6c0f441f7837a 0x26c1e741e98a22 0x26e2558087021a 0xf3c28d84eb0295) (w 0x1a4c38180770b7e 0x8634a802080ef 0x28c3a6858d0bdd 0x180454440a39626)) (q (w 0x54e0a9882a8297 0x1fe0c2807f0975 0x24a102c38b08d1 0x14940d48b83007e) (w 0x4fa01fc11f020a 0x124424a860b070e 0xfe1ae803e8127 0x41634a82cb05f9)))))) (q (q (q (q (q (w 0x1fe13f8b0f00fd 0x9fc55389090ba9 0x6b419c8b56827f 0x20ca10aca23154e) (w 0xfa111c819007e 0x2bf2113c523039a 0x1044038422b961a 0x277c06e40718e3a)) (q (w 0x48e089812281bb 0x55a11dc0550499 0x144434d8a7302b6 0x1d043a983dc82af) (w 0xc5c43e84d90026 0x56e18b82128027 0x2bc211ec3f5079d 0xaea112c2251266))) (q (q (w 0x3c587423f8852 0x2454290835e801f 0x73408f843d0116 0x91e08888f88117) (w 0x16bc492800f11f1 0xf1a007c4d709a2 0x13ec210852f0222 0xeb411d83b28223)) (q (w 0x125c12685b48477 0x1742125c3870716 0x40a126c5ad04e2 0x2f042e94103852a) (w 0x3143cc827b04ea 0x10a432985ab0f86 0x1d60898074818b 0x22d435f80d10269)))) (q (q (q (w 0x1ca439580f111de 0x1d340ed8b79022a 0x714081849d0e46 0xae2068c61b01a6) (w 0x3c4477816903ce 0xddc244872901ea 0x1d340ed88e10ae6 0x127430d841d1432)) (q (w 0x2382078c1c501a6 0xc2c18988f3047a 0x3dc18580f596ce 0xd1433382510206) (w 0xdc446c803681ef 0xde30f83450066 0x944185830d01e9 0xdc07b40f58cce))) (q (q (w 0x22aa01bc0f50c36 0x3de27f84190b5e 0x1dfc3e38a690751 0x1fa208ac61d0ede) (w 0x520b4c7ef0aee 0x146c0f941db8a46 0x79e381888d002a 0x1ac135859b058d)) (q (w 0x223400a88a50d22 0xaa0f9c1e7000a 0x1222015c27f0852 0x3441a381871652) (w 0x34c0e285010e46 0x1e64587831a830f 0x9fc394872d11de 0x1e642d38a86847b))))) (q (q (q (q (w 0x8f62bc872d047a 0x43e25682f3021d 0x20b2127c0051095 0x76c5b88813005e) (w 0x2cb442889bf095a 0x95e089810e84a3 0x213442784cf04a1 0x96e0e5825684a3)) (q (w 0x2cb412ec82d1026 0x9fc0cf838104bf 0x9465c8884d04a2 0x3441a3833d01e1) (w 0xcf459940d1883a 0x1c2451185a90b4e 0x61c068823d130e 0x3cc0e2857904fe))) (q (q (w 0x76c40940f1893a 0x1fb4078818790a2 0xbcc5da885081e3 0x20b4017818683b7) (w 0x83612c820c830f 0x213c07881db030d 0x94426b84d1099e 0x127402840f1909a)) (q (w 0xe0412e80f10fda 0x146078819f04fe 0x1b7c3978115048d 0x3c624e81c50dba) (w 0x136c40080511099 0x251a028c24f09b2 0x2004428829303f6 0x7cc34e8b71105a)))) (q (q (q (w 0x3c44284115895a 0x15ec03081c5026a 0x1ec59688390fda 0x61e2678be103ce) (w 0x15ec03080f10269 0x213a078c49d038a 0x23bc0074187830e 0x1c6c3a387c7069a)) (q (w 0x238c10985310a5a 0xdc18180f50936 0x20e430e81fb068a 0x186c2678851105a) (w 0x2dc42ba84d709a2 0x1a745f081e715de 0x213c0c384ad099e 0xa6c07887e0801f))) (q (q (w 0x2cec14b811509b6 0x3c01881f317c2 0x133c26c824f00a2 0x1cc0b887ec801f) (w 0x1a8c076832a806f 0x2ddc076c95700a3 0xda078c1010d46 0xde27c8619062e)) (q (w 0x15145fb832f0149 0x22634c80890a22 0x4bc36b890d1071 0x287407787ed01a6) (w 0xde41c180030742 0x229c0d6816f07e6 0x197c1858b770a9e 0x165447984450152)))))))) (q (q (q (q (q (q (w 0x12940808177079e 0x1434e8be11086 0x3d63108b5a8153 0x241c0eb8727029d) (w 0x44c17982570286 0x58430e819f1056 0x210a08ac579095a 0x544540412f801e)) (q (w 0x53e2d287ed0602 0x1e7c33187310639 0x6b420b8a87065e 0x53a0a8c5490a8a) (w 0x142d2815109f2 0x2c41e5857502ee 0x1a7c25280d513fa 0x144442840b1909a))) (q (q (w 0x35400a885081ab 0x2ab403740158162 0x1a7c0bb801516ee 0x2a40978015894a) (w 0x1400784cf1096 0x1743608bc680df 0xa940bf8a6a80bb 0x9241078009029a)) (q (w 0xf3c03e843700ce 0x2e14227808b039a 0x19e2c38005023e 0x1e00280070231) (w 0xda03ec523007d 0x2a141b84037965a 0x151401b88508117 0x1441e7844500f2)))) (q (q (q (w 0x129426781010d46 0x1e4c3ba8442806f 0x18745438339105a 0x9fc2d28bc5177a) (w 0x14426884b0af2 0x12942a38417062e 0x1e3c0e788510a26 0xd2c5e24079894a)) (q (w 0x2132058c7f10fc6 0xc5c05888130182 0x30603c80051096 0xad439e85f9163d) (w 0x1dd4477816b161e 0xddc02b87270e52 0x216c0d8857904fe 0x1fd4069861b1036))) (q (q (w 0x20e402e87ec80af 0x1a64005801b0fae 0x1e4252831700ae 0x133c01b80c11096) (w 0x213c27084d3000a 0x20b2005c12f00de 0x62c4fe80bf0afe 0x258c19b83a115da)) (q (w 0x144c4858bd70a8e 0x129418b861b000a 0xde07881d904ae 0x205c14983431499) (w 0xd2c40640579062 0x9fc5e28bbd00bb 0x1ee411288e080f3 0x49c109850504ee))))) (q (q (q (q (w 0x205c02b83430402 0x186c30e80791062 0x2aa202bc633062e 0x84c2bf81f908ce) (w 0xd2c149861f0262 0x214c40a882f04fe 0x14319803700ae 0x138426983170c36)) (q (w 0x133c07881d904ae 0x12943c78850806f 0x1e62528ad680af 0x30631081fb0261) (w 0x215c40d885b106a 0x3c401b805700f2 0x133c00581d904ae 0x4bc037884f000a))) (q (q (w 0x129400280888017 0x172c14281a2806f 0x6440da86410462 0x1654222803d0c8a) (w 0x7cc0028101079e 0x2ac201ec1770d3e 0x184c580804906b2 0x124424a8aad0c16)) (q (w 0x14289811f0a8a 0x1260bb869f094a 0x15e267803d1099 0x13e4540834b00e5) (w 0x1426785a502a2 0xf2c2ba81770d3e 0x9ca037c27f094a 0x78c2fc85ff1122)))) (q (q (q (w 0x40c4ce87270a0a 0x138c18a82bf118e 0x200c1a5895109aa 0x186c002806f102a) (w 0x13e41b9406f84fe 0x169418a834b02a2 0x1bc3f787e10fc6 0x1a7c14d800500ae)) (q (w 0x12941e5857502ee 0x2af44c780490096 0x213c0f98851099e 0x2002024c843099e) (w 0x2f7c076404b89ca 0x1a6428880370a8a 0x12c0244037894a 0x1fea024c00b001e))) (q (q (w 0x22a025c805033e 0x6b4483861d0696 0x15142a7880309f2 0x1c9422284e50c66) (w 0x14401e83cf109e 0x1426781010d46 0x22c201ec843095a 0xafa028c927068a)) (q (w 0x54427c851300ba 0x144418827f0b4a 0x15d402580d7062a 0x1a7c0bb83cb0cda) (w 0x15e30d84ad000a 0xd2c003890701b9 0x2f1408982f30672 0x1c9427288050096)))))) (q (q (q (q (q (w 0x12b42678057109e 0x213a003c03d1086 0x139418a857f011e 0x214c4018b8f04fe) (w 0x186c002803d000e 0x133c421803710a2 0x1e007800b0092 0x73c0ce854b079d)) (q (w 0x162005c6a10a26 0x5041e5400f86fa 0x117c22e8bf4807b 0x14f450f80d08093) (w 0x1df2025c1c514a6 0x11cc29e801707a6 0x22d43b785e108ea 0x186c36b86df11de))) (q (q (w 0x2ac5d2401781a6 0x28dc0b983d31302 0x5ac23985370a7a 0x22d4397876f046a) (w 0x1b5c36e86df11de 0x2eea02bc0d3038a 0x34c0c180010dae 0xc5406440018376)) (q (w 0x179c03f40598c36 0x12c3b787310dbe 0x1064398811080bb 0x28044b689970f72) (w 0x1be18b86190c66 0x3a039c34b10d9 0xbb2007c37d02aa 0x1145f98613160a)))) (q (q (q (w 0x2545cb824c80f3 0x1e603c81a880ff 0x14f2044c1430f25 0x2fba045c49b01d2) (w 0x18742d281430f26 0x187404485d6812b 0xc1403c40898b4a 0x5340898bdd03a6)) (q (w 0x11655a8045094e 0x1df203cc1d31811 0x180401c855d0712 0x11cc4c6837d06f6) (w 0x1c6c3bb8715120a 0x1884149818301c6 0x44201cc49b01ae 0x22c29b8bfd0e52))) (q (q (w 0x6fc18a80e90306 0x8a2055c49b01ae 0x179c3ba83a7136a 0x114c08d81e303ca) (w 0x280449187b90f5a 0x15ec18a861d0c66 0x2e2064c61b01ae 0x2382068c40b08c6)) (q (w 0x17f43b285b10336 0x134189830d01ee 0xd2c4698a350a6e 0x18740db85030066) (w 0x1e0c05340338c36 0x1dbc3b2838b0712 0x9f40e38ad112b2 0x15ec30d805f0856))))) (w 0x7fc55b8012809b 0xd0c1b882810e52 0x6dc30d82930c42 0x13862e)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2576106207839924255953191956619289),(2,231),(3,761909),(5,76473450434699700372496541),(6,122059079540889),(7,257519336712197518726959104005),(9,2535578530158677665981532637405215),(10,9335133488917425397863),(11,46691100973484290722258640916405493766),(12,1873559574641705040),(13,1148549861475950744),(15,1072094462027994447973057822745),(16,9408979020254092533913),(17,1777760),(18,69521425955097937299488935),(19,124826276857169123924754470),(20,7268863942936511954996),(21,4685981954812339101727),(22,841840032240529585316131577876),(23,4169428084749983195167),(24,138548934877277),(25,314467903397424396374408339487),(26,6509985817),(27,17114603740),(28,17282053273581258078512949131338891293),(29,12281348129),(30,1139542662221332680),(31,77077876473537962840424607),(32,65288931063708144234455092),(34,569520428339883438613174911129),(35,42540468503563585627910612355464757404),(36,463916396251242565),(37,7139687984254112208092232883101721),(38,31133418937806550030786577),(40,572013781216305181),(41,9445872500154570088593),(43,46691709495292722443538166543892553745),(44,34155549001368743157407769),(46,304918258385233250053569744654135678148628),(49,59489200080769155095906353697595424788),(51,72845750530545391389352081),(52,77076990899197144867217556),(53,17114587340),(54,224858516987950),(55,314474552489432276834869223456),(56,1148557008301654166),(57,2576153251072795879985238769917972),(58,100615447625752),(59,1148557009375125661),(60,77379554490087314770092185),(61,109961364119641),(62,9408920467958559670431),(63,38387564173814434376359983),(64,12544348973408136609812),(65,631425591254546256987340120217),(67,113812943659161),(68,35892888302691194258427484790573367344),(69,240188175867022757356680511517),(70,118761148637319),(71,1139494825210150966),(72,4827723574395753611402740665286790),(73,1022615549662051768393469321271),(74,35892888302691194258427484790573506577),(75,3800308532600855855126),(76,34155733486843119746056209),(77,1148530068655693977),(78,7969700589106730508421),(79,140202833289268),(80,1148536665524134041),(81,14611532742963426345020),(82,9445881521099331322062),(84,9335137989764045340725),(85,4685909894468515307549),(86,132506252460192),(87,21103888044654108532797328184570019860),(88,594258977035239534090749706264),(89,905324690909896756),(90,905324692453458073),(91,13208400243661388660783),(92,65287787225962336526418065),(93,12415582232),(94,1148550411231617196),(96,4612194981813821022239),(97,222652782518278),(98,172884047721941211696153895954762795827258),(100,38388006922704247738245149),(101,122060287500435),(103,95043462333976994185917113962291163025562984750718996),(104,4665489059389050127770934213509265),(109,623993112917222048522187145269),(110,534847527736942039470343110802),(111,828762947018973236),(112,896316941429547060),(113,1387141674270367773),(114,86321931657268),(115,84122639835188),(117,38388006981253790465171480),(120,1085491220019650713),(121,4169428084751190925332),(122,3800425626191503024153),(130,77078356133924276428013728),(131,13423026323),(132,4686036006255144132661),(135,824246703276368022),(138,554644593583545943187033686069),(139,1333127619021299748),(141,4612208486566261596189),(142,1000291217268122909644077498390),(144,6896712539472108586512008779923481),(145,104465886814260),(148,2576175538829538359203331123642448),(149,6247170346573896533360953658605572),(150,7047219248239789662261),(153,77380661420845721787293849),(157,846774596749393972),(159,7464719093149544858080135938375742),(161,68625776738487919047333166685182820455),(163,569519521424157802605137092758),(164,31435871780650793260474421),(165,124825944775242849408565286),(169,8264961083725333315637),(171,1148557009375469784),(172,794822792750068567855600558142),(173,130870832190790567415177269),(174,4503234730088753546258102210412686),(175,8855473102055559061657),(177,4685909892269492051993),(178,534845411194168282762797547568),(180,8486403077402335715352),(182,1153061708514033823),(186,9298239960630583631925),(187,16980386011),(188,38387896309803694757904416),(189,15385147558008749203476),(190,38388006922706997792669727),(192,11363757363134139375636),(193,15384998937022022721556),(196,14906365392316679987238),(198,792320012706817202465853055008),(199,563000536862203924),(201,126039814556467958842589237),(203,14093884498194169913391),(204,1148544363515281608),(207,572019281995685941),(208,596757224676844247363819208837),(210,138544975093785),(211,140204712583327),(213,95118829854772),(217,16175136993),(224,5152356008864469182996290690351129),(225,10330613578821393350673),(238,77380661330763833635569854),(239,549710666742617364079471394868),(240,132506251894836),(243,140204713058524),(244,140204713058529),(245,12416639028),(246,8389402649),(248,11074043957),(250,101717107744820),(251,287220829678260257643938611217),(257,12282388532),(258,99136086636484344523857927),(259,38387564200849228897435665),(260,17181122612),(261,12550823988),(262,126456052457639),(266,53174292464888129770479564605247856700),(267,65289669023569476798521479),(268,139100905775156),(269,846777897297674292),(270,26598397344524330000916488),(272,15570509876),(273,5172638443255011468803841641070622),(275,77077876473516520753045649),(276,169328347856925),(277,841888691062047216371048513541),(279,96722921019724151673831484),(281,140204713017405),(283,7464233777429770646554098381996108),(285,6652887868729997186768862794268690),(287,111225861386504545709596745),(288,169335260094514),(289,27808540784355812424450056),(290,1148549861475868855),(293,3791428879417409662941280501166947148612821010),(295,102),(297,139100905914420),(298,828762948495392820),(299,100616052646041),(301,100615985537177),(303,707094831868133397),(305,2576175539736601690325922725101645),(310,65288783381669163299807284),(316,1396172513494884405),(321,37783101241481974692184084),(326,16107577488),(328,9371774752391269875764),(333,85772107948053),(336,1080947480969256981),(341,8301759996275745603605),(344,1387141674136010772),(345,9334881253798960111668),(350,9445881522748665356445),(353,1139511871331786804),(356,140751985369140),(357,9445881507353825239200),(359,1134990677303009301),(360,828762946817654836),(361,828762947891413044),(365,11437512807084491972630),(366,12544308441011087581257),(369,11437445230550092865561),(378,7748194943148202315491278884159518),(379,100617059246132),(380,4665489054554195494126945872060566),(381,4685968447862754172966),(385,38387453524891682654838837),(391,4686022494356885004343),(396,345766766175358964119881903029279402360968),(401,76776087754003975184654520),(404,1004412676522704926),(405,15101288648),(408,983027153281856450965373624326),(409,11806488217657130016797),(410,1153061709319610556),(416,945894396844451498458656596051),(433,96723363809130960600170520),(434,139650796011678),(436,3837251564191795642385),(448,4685981958111477760031),(450,140203907678424),(483,224306412503116),(485,139103792013528),(519,35061136412816505835880477),(545,59487456041154523683219924076567789671),(555,140204712763580),(569,1531274456746983444),(638,17181376665),(687,99438502590357785601949734),(703,38387674687635794682052628),(731,38085258954455229361668140),(733,119860459282631),(743,139103322177720),(755,3547445),(786,2576175540340474259280834415018016),(809,14093884491595690663998),(822,139103321907353),(823,14093884491595489370191),(830,631424986496452501952418750598),(834,4612235521360111583261),(853,216055242866692),(856,3547433),(857,213858904293420),(858,222652312633348),(866,38386973868998523199995908),(869,1040453573203402902),(870,3547447),(879,3547417),(881,4095501482570561929220),(882,3416349),(885,3547421),(886,17181368473),(887,3318049),(894,139104395919544),(897,140204713058511),(898,11437512780696078565407),(905,12544457070244822450258),(913,222657145061452),(920,3547457),(923,3252551),(925,10920940906132697022489),(929,3481929),(934,217709342736460),(937,1711436585662906427),(954,3383655),(958,373841655125557252),(960,7969822189595405721735),(972,3481969),(973,9445746394416664543391),(976,2292152473388800928553180386721800),(980,108203214796074095909396553),(981,14093884491596093440062),(983,17181712568),(984,2292184663456931934276724996833312),(990,4612100397975644577812),(991,108203214782563847118676038),(994,7969822190145161560199),(1038,139650795937950),(1039,103064763441275221303656456),(1072,563000536862203929),(1075,14093884498194169839678),(1077,7969822190145564254356),(1078,2576153251072795879985240783192084),(1082,3383607),(1083,217896187293743957622208512008),(1084,2393542229418190921537392270819348),(1086,3416445),(1087,17114734793),(1090,68725986730009),(1091,1153061708313116883),(1093,2393604140929036111538690053242918),(1095,1148536666329440409),(1096,3383679),(1104,3121473),(1105,175928370495505),(1108,824256600089026713),(1110,140204712984792),(1114,3416405),(1115,287231409033736143941212438548),(1117,3514721),(1118,11843246595068828188704),(1128,999917878022234247),(1132,2629943),(1136,3320765255823988736044),(1138,110514274451588),(1141,13577312605488242302993),(1143,3416373),(1153,287231408959931148848878321684),(1157,123708346982553),(1166,37783285542285676277661727),(1169,309521886338902304169849552916),(1171,169328482099229),(1172,1135017065582436441),(1176,900819987542515766),(1180,86321931657350),(1183,38388006981251042021474335),(1186,3837202016899313172488),(1189,86871619936289),(1192,1441221702968401945),(1194,3449161),(1198,1153061709319880926),(1200,38387896201690914952200230),(1202,38388006967746290587762736),(1205,3449129),(1209,139102919057565),(1216,1824027674583752780),(1218,77379554472072915857965215),(1223,101717040627765),(1232,39881383643390443131807643919503704200),(1233,34155733468820477919412232),(1236,1148550411231371409),(1238,15348087403687419478024),(1239,2292179711696774792755625400336416),(1245,124826276857169123924820030),(1246,1148557009375166637),(1247,17248010364),(1249,1396185707164614694),(1252,15570755737),(1257,900799097895395409),(1261,240188176162202172338382995464),(1270,1148541614534738070),(1275,1148541614534836374),(1277,13577375657532561612848),(1280,14020097521899197399100),(1282,17114603704),(1283,16175079608),(1284,85772108734599),(1285,140203907547337),(1289,14093884496544566927422),(1291,38386641647440321484890120),(1297,175929444237344),(1298,175926021447697),(1304,140202833543321),(1308,1153061709319487647),(1310,1783495277937418316),(1311,77380661308242536426627217),(1315,1441205210763886623),(1322,3579082729848782159889),(1323,1441221703773708313),(1327,99135754527527676485877785),(1330,27112456241),(1331,1265568673117290504),(1334,118760544583775),(1336,1720444884563640379),(1339,56497869182777844721168145067295318036),(1343,108203214755541699262988295),(1344,4685968442362444513312),(1345,8620331124837915860719091705299020),(1347,1657386792662138960),(1349,13421977609),(1353,9372080983420290474079),(1358,140204712853688),(1360,1144037465621373086),(1363,175929444253756),(1371,15385147558008279416877),(1377,1441185969176043549),(1378,1261056275853246481),(1382,218256615055366),(1383,14094316844858177626215),(1386,15938558905564990767164),(1388,9445818456959041659025),(1398,123709689569425),(1399,139104396050648),(1403,222109872152620),(1407,1441221706256932881),(1415,169328347815956),(1416,59847953106111429574983815),(1418,139103052759068),(1419,9335065932721440604188),(1422,725166961448943632),(1428,222105442885678),(1432,725163654659670032),(1443,628940642055373859503874424974),(1446,123709890871453),(1454,4169401060405654568977),(1455,9445746397715199426713),(1457,16175145062),(1464,140751985369241),(1472,131956832010345),(1474,120411020058774),(1476,85772108308513),(1478,819740897712709653),(1480,10469416981),(1489,38387674926326574932664340),(1495,819740898182479925),(1496,17114661089),(1497,140202833535129),(1503,12416393268),(1504,4575283464424686731308),(1505,572025878662783007),(1506,4686036006804967112764),(1507,175925887180817),(1508,4686036001307006263349),(1509,1441220607819104309),(1515,14698143897),(1520,16980517065),(1528,132506252427473),(1532,16175079625),(1534,106390158035981836896297033),(1541,65288783381669163635458182),(1544,841834288957424680393089646598)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751070 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x17e31081fb1239 0xdec47089810189 0x11cc1868b2908ba 0x15f4587818308ea) (w 0x29e45a88ef0c36 0x16dc3c283c50b25 0xd1c18b83130d66 0x1cc41ba8a23067a)) (q (w 0x14f43d889af0ede 0x9fc2be84290056 0x22845e540c5836e 0x35618b834b1402) (w 0x1da427f84fb1505 0x19ba057c0af06f6 0x186c23a8a77031a 0x16943d4823681af))) (q (q (w 0x117406b87ef02d2 0x1e6423a85f70c02 0x1b7c45a87751122 0x1d943b187690e62) (w 0x240c29e837b0ede 0x206bc61b0852 0x71406b4001862a 0x1264002886101a6)) (q (w 0x14f4057890281af 0xdec3be40af8852 0x11d41b58653040a 0x22444aa822b08e6) (w 0x1e5c35888b50306 0x8fc3cf87950f26 0x187432580af04fe 0x186c00287ef0b4a)))) (q (q (q (w 0x8ea057c0051702 0x14cc27c84fb0496 0x22d44aa88bb17fa 0x1e543cb879d023e) (w 0x67c11f87e30fce 0x31c214861b0066 0x1fbc24c8b81015e 0x157a057c00501ae)) (q (w 0x2b341c5820503fa 0x4a41318a3d031e 0x169430e80af0fe6 0x2e0421480d70fde) (w 0x2be24c861b000a 0x186c0e2827f019d 0x169430e80cf81a6 0x2e0405787e91076))) (q (q (w 0x1b12057c499000a 0x297c29a845f0716 0x22d43a1876f08ea 0xdec36b86db0dbe) (w 0x3c0308243026a 0x30443008a7e801f 0x106445a877508ea 0x3c1d286d70daa)) (q (w 0x18740308243026a 0x214c41e82a1038a 0x126430d80af0fe2 0x11ca007c0051702) (w 0x1efc23a40af903e 0x1b5c36a88b50eea 0x35e1218135074a 0x297a007c00f0045))))) (q (q (q (q (w 0x22d43a184750092 0x18405786d70db6 0x1c00788508047 0x214c0e287a0801f) (w 0x168c06b80228093 0x17dc22b806b12ba 0x22d40c184750616 0x18434881350dae)) (q (w 0x1240e280d30c36 0x145c0806101a6 0x162c11981828047 0x1ae29e89af0eca) (w 0x8e24c80230fd9 0x18406980f30091 0x22f41b1404982ea 0x2b3443e80a2815f))) (q (q (w 0x87c1c583890df2 0x28e13f83171346 0xb6c06bcab70e35 0x1ad436780ff023a) (w 0x7ec05180550d56 0xfc0a982930c42 0x6b40db894b0a46 0x63c06380d9015e)) (q (w 0x1fbc3f9831704fe 0x8c0ba84290092 0x145c084a50932 0x129400788431072) (w 0x7144ed400f800e 0x34c21480610942 0x16244564023909a 0x12606b811c807f)))) (q (q (q (w 0x8e00380230fd9 0x169430e807b019d 0x20f441d87e9000e 0x2be0028b810046) (w 0x14057803f1081 0x2182057c023001e 0x1fa4057883f00f6 0x2182011c0070046)) (q (w 0x35440a40af893e 0x18a06bc61910ae 0x1ddc3dc81e30bce 0x18cc0bd86511246) (w 0x6e402c40638c32 0x6e40c189ac80b3 0xf2a074c0d3062a 0xf442140ed8b12))) (q (q (w 0x213a079c00f0046 0x3ce00380f3015e 0x3c01180ed0fd5 0xce40a340ed800a) (w 0x259403a82ab0a26 0xc5c06a80630162 0x9fc3f380ed109e 0x1fac3fa861b033e)) (q (w 0x1c07987ef0fe2 0x18e0028023001e 0xf6430180b71781 0x8a45878a870baa) (w 0x23bc3cc8a7102ce 0x1cb43ba88910dca 0x6e451187270e52 0x34c30e85a5062a)))))) (q (q (q (q (q (w 0xf441b40b184fe 0xf6031800f0046 0x1ddc19c85130885 0x3540bd8965101e) (w 0x20a401e883f062e 0x186c069819f04fe 0x20f442085a50c3a 0x18c3f488371076)) (q (w 0x2e04011800f000e 0x1401f403d800a 0x8e0118842807f 0x7743d78245131d) (w 0x8c00285110d32 0x62007c00f007a 0x29c1e8830d1782 0x2341e7857f1746))) (q (q (w 0x2740688009017e 0x2cc43ec810d17ae 0xac5ae8803102a 0x186c24d80eb0156) (w 0x1442b807f068a 0x10a40928107095a 0xc54045401984fe 0x52c3b14023837e)) (q (w 0x2c4429988b7070e 0x26845a3820d09f2 0x19404281d11702 0x34449c80bf011a) (w 0x1f7c0e880231012 0x186c24d810d009a 0xbc0fd86211036 0x12b41668019033e)))) (q (q (q (w 0x6621480051702 0x314401825b1029 0x28f2015c005105e 0x14cc5fe82dd0662) (w 0x255445d8341040a 0x1e7445a87751122 0x8fc3ca87930f2e 0xf624d861b0852)) (q (w 0x1f7c031c1d704ad 0x13401e88351012 0x6424d80230056 0x145c084ad0852) (w 0x6b419c80dc8033 0x50c3938a23154e 0x20ac18a811305e6 0x187408a819f0ffe))) (q (q (w 0x12b400c88451092 0x660028b81020e 0x2b52015c9851215 0xd1430f831702b6) (w 0xae0e9802a807b 0x249c40484f10029 0x206c382871b11de 0x3c256869f0056)) (q (w 0x19631081fb0656 0x144c0e9812d028d 0x213c060881b021a 0x14127819f00ca) (w 0x112032c00f095a 0x11628981d3021e 0x20bc427811301ae 0x1fe2948005011e))))) (q (q (q (q (w 0x6b409c815906e9 0x2b0c58b813e810b 0x7da045c7270f26 0x1f443fd8b8d175e) (w 0x2d7c2a48aed09e2 0x284c3d585ff09f2 0xd2c042808b1122 0x19b434f802b101a)) (q (w 0x9fc19584ad0b9e 0x2bda042c61b0b4a 0x23ac2c781c90dde 0x1cc43cc8a2313f6) (w 0x32450087b90f6a 0x213c06a831712ca 0x4942d2861b010a 0x9fc29480051702))) (q (q (w 0x44c0028044810b 0x1fc0428850808b 0x1c007801900ca 0x19618a83328033) (w 0x27405f802d0011 0xcc40b810d01a2 0x20140eb861b0936 0x1c9c57f87db00ca)) (q (w 0x1c6c43a85af116a 0x7ec1a289c30606 0x2e0408384ad0526 0x95a016c00510a6) (w 0x13401988051662 0x14429849b0156 0x216c423802d1062 0x201402987da805b)))) (q (q (q (w 0xac40b8051144a 0xd1419584ad0d3e 0x7ec4e188750e4e 0x146149800510a6) (w 0x14442786190079 0x146007885b000e 0x6b40d7810f1009 0x205c30c8317127e)) (q (w 0x44c3368045109e 0x216c01680511062 0x6600780070032 0x342016c4ad007d) (w 0x2fc3ec8b31021a 0x63c52a8803102a 0xc5c24d8023018a 0xfe42288550852))) (q (q (w 0xab402a89291821 0x45c10f8317055e 0x1bdc3aa85a7042a 0x182c049888b0e4e) (w 0x2844478523070e 0x7ec13f8b81021a 0x12416c40518c42 0x34402a80ef0d6a)) (q (w 0x2fc06380d90146 0x63c3e68b310fee 0x126c0268023062e 0x10a401780511032) (w 0x7ec149827f1702 0xb401f88430c42 0x342024c005095a 0x1fec0c78051817e))))))) (q (q (q (q (q (q (w 0x2c7403e82230fa2 0x14e0c2810d0a46 0x20cc3ee8063100d 0x6dc45e8a2280ab) (w 0x14c02a83171026 0x10a424d804d0046 0x12b4024802d007e 0x1c2011c843000a)) (q (w 0xb2a01fc1050272 0x18c402380a503b2 0x2f2c394887d0ca2 0xfc4278619062e) (w 0x1a640ee84fd0672 0x12b400280230a22 0x11e0db805e8047 0x1f6c59880511009))) (q (q (w 0x126c02680390102 0x148c049845b0eaa 0x11c40b810d111e 0xc5c4298b8103f6) (w 0x12b4002815e808f 0xb402388588093 0x20c42568005108e 0x2d32016c0230092)) (q (w 0x38c11788050596 0x21d418b88ef0e4e 0xfc382884f0e36 0x77451888170672) (w 0xdc28886990056 0x20c40fd8621005a 0x66401188530092 0x12b400280070032)))) (q (q (q (w 0x1e046054019801e 0xe044e9880f03a2 0x203c30d80d48047 0x20dc3368045107e) (w 0x44c17980890046 0x12b4420819f1052 0x1441d8b81020e 0x20fa011c83d04fe)) (q (w 0x4cc10a8691062e 0x223c049860b0e4e 0xbc4078329021a 0x1441d8b81095a) (w 0x1244148669107a 0xfc060883e805b 0x1a640158a31101e 0x124414802d106e))) (q (q (w 0x20ec41e80230332 0x1c00784ad0032 0x67c425400f800a 0x66428884d000a) (w 0x1dd44488acf0885 0x33a011c5a50c3a 0x169430e8579093a 0x2016c24f0fda)) (q (w 0xb44264001893a 0x52016c851000e 0x210c0588801162a 0x212c2bc864b000e) (w 0x8a00ac02d000a 0x204c2bc87ad0672 0x3544258a01178a 0x213c30c83170c66))))) (q (q (q (q (w 0x14003882d002a 0x1fb400780190952 0x206200ac851109a 0x201c3ee822700ba) (w 0x34c24e80590132 0x213a00cc1750a52 0x12a44c78a9d03da 0x1b7c45a81208047)) (q (w 0x1dbc3b2841d084a 0x34c24e804b00d6 0x213413f81c51026 0xe8c45681a70aea) (w 0x62016c0230952 0x14011802d03da 0x6c42140198746 0x1c00a87ed0032))) (q (q (w 0x67c4284015801e 0x50a011c82d0033 0xddc39388510c3a 0x2c72016c57904fe) (w 0x72c0868809012a 0xfc18a802c807f 0x8c17980b5035a 0x93c2bc84a9021a)) (q (w 0x20d41c0880c807f 0xe0404a8b30808b 0xb418a88510226 0x44c17980b5035a) (w 0x9fc254803f008a 0x6612780190af2 0x1ffa011c023049d 0x213c2e78849022a)))) (q (q (q (w 0x6b40168317062a 0x8c08982f3016a 0x5412784a90032 0x26fa00cc84d001e) (w 0x24c3938215062e 0x223c291860b014a 0x12a4002810d010e 0x204c12785790cd2)) (q (w 0x8e416824f005e 0x6b442783170505 0x1a405a8a9d017e 0x8e254802305e6) (w 0x210c0608021109d 0x26a010c24f1026 0x84288869900f2 0x210a010c4a91086))) (q (q (w 0x84016c82d1766 0x5400c884d0046 0x3042007c007001e 0xc7c01c40158eba) (w 0x860a988328033 0x214441c807b02c5 0x200458a80a88047 0x20e4030849f01d2)) (q (w 0x12943518ad8805f 0x2bc41b87d3101e 0x1ee43988bc714ae 0x213c30c83171402) (w 0x3c0118851005e 0x2152011c7ed000e 0x3d4409402f910a 0x1c6c13c8828807f)))))) (q (q (q (q (q (w 0xc2c074818300c2 0x28e44de88010672 0x116069816d057a 0x212c022803f1059) (w 0x8c03d8697000a 0x3a201fc007001e 0xfc03b88011516 0x1c007802300f6)) (q (w 0x12941c2403f834a 0x13bc1f880da808b 0x177400183cf03e2 0x221c33e85db0b7a) (w 0xb844fb89ed0c16 0x18ac0ab898f017a 0xdc288804503ba 0xfc42184a50656))) (q (q (w 0x3c0118697000a 0x13c0d040038fda 0x125409a80090b76 0x2e1400b88d10196) (w 0x3bc07c84f909fe 0x12741a2887910da 0x161c42e82cf0c36 0xbc31081c50952)) (q (w 0x70200bc00517c2 0x2f844428017093a 0x12740394017838a 0xb3c54988190047) (w 0xbe44281c510ba 0x19c3ee80570385 0xb3c000849d100e 0x12a41d185cd10ba)))) (q (q (q (w 0x14a45f080170042 0x8a000c885030a 0xb3c54988190c36 0xba00bc1c510ba) (w 0x2f8400080170c32 0x45fc88428003 0x60078003000e 0x59c0f283df0255)) (q (w 0x1f8415881810236 0x1f24033829b1712 0x1f8c07587e71146 0x179c39884a91786) (w 0x22440cb87b90dd6 0xc5c30c86510f5a 0x1fcc3fa861d0c66 0xe8c00287ef17c2))) (q (q (w 0x5c5fc87ea802f 0x3c00180070002 0x3c00184a91416 0x5242fd89608003) (w 0x124424984f9070e 0x2e2001c1fb0526 0x1f5c30d849b0e26 0x116c57f88390482)) (q (w 0xc47788b50e4e 0x212c13c871b10ea 0x144168293068a 0x21442ba8107095a) (w 0x42442a4017821a 0x34422d87128043 0x64c59887dd0006 0x2ac026857b116a))))) (q (q (q (q (w 0x20fc494871b0c36 0xd140108bc904f2 0x2e3406887d08007 0x63c02681ad017e) (w 0x20bc419893100de 0x2bbc42880031052 0x12b42e68005002e 0x152001c10d030a)) (q (w 0x20fc49480ab009a 0x63c12f8b90802f 0x212c00b88390936 0x21441668185000a) (w 0x12b400182f30dfa 0x204c24d80328007 0x14428884b1072 0x1a8c01540038006))) (q (q (w 0xc4218bd7095a 0x90427880f0802f 0x9e438d88ef1086 0x93c4168293068a) (w 0x86256869d16e2 0x2b0c0d6810f1005 0x2054089834b127e 0x1ee43988005105e)) (q (w 0x8e30c83171402 0x13e408780ad0ffd 0x24fc5618867035a 0x20b408988130696) (w 0x1cc444880230c3a 0x28043dc87ad007a 0x844278619062e 0xe4288003002e)))) (q (q (q (w 0xc2c41c80391001 0xf3c2ba84f3066a 0x1a5c38181e7115a 0x5e0fd80050332) (w 0x4340e580d10fad 0x204c4008a55017e 0x4c00c83170f7a 0x20e4427857b0936)) (q (w 0x1734002801703f6 0x20b412784ad0006 0x5e0f488428027 0x6f413e8339081d) (w 0x20c3eb81dd1002 0x210c01689a90a22 0x186400284ad0d2e 0x1bb40098017109e))) (q (q (w 0x2722001c0030d2e 0xf442840138b0e 0xc5f0884f0c32 0x282c0018013105a) (w 0x3c00084ad0006 0x22a417c4001800e 0xbcc00281d30216 0x1e4b9800a8007)) (q (w 0xda2005c5a5061d 0x15e4005400f838e 0x1574371855a8017 0xb5408b86030022) (w 0x3ec43a877512d6 0x2514393872b01fa 0x6dc1a18a47012e 0x15e40fd862104fe)))))))) (q (q (q (q (q (q (w 0x1f1413680088023 0x4e00080e503ae 0x1a9200bc4ad10d5 0x6aa00cc0010432) (w 0x407340218002 0xae00082028047 0x86a016c0010415 0x4129402f8002)) (q (w 0xe600082548067 0x4ea01ac0010069 0x4014403d8002 0xfe00082088053) (w 0xaca022c0010521 0x416140478002 0x13600082c88097 0xb42027c0010441))) (q (q (w 0x416940518002 0x15600080e080a7 0x7d202bc0010165 0x40f540598002) (w 0x17e000809e80bb 0x392031c001177d 0x40ef40658002 0x1a600081e080cf)) (q (w 0xea020c0010081 0x417b403b8002 0x1be00080de80d7 0x48a038c00102c9) (w 0x21f43a940018002 0x1ce0c48a650e36 0xd1452b88d905c5 0x1b340c4836e80ef)))) (q (q (q (w 0x1dc17a87c70e62 0x16bc39183c700da 0xd140fd86210b62 0x52036c4e109a6) (w 0x1cc07c801f0186 0x187c4a2887704ee 0x560308617068a 0x7e02d8a671589)) (q (w 0x8e439b873b0719 0x175c1eb88e10e9a 0x1e6405b81fd13f6 0x1dd401389bb12d6) (w 0x17ec31c863b0a0a 0x2a04393872b0e5a 0x9fc1a5895102f2 0x9e2d285790c3a))) (q (q (w 0x12ac365802500a5 0x572012c05900d6 0x8b440e813d08c2 0x7bc24a84970086) (w 0x8c02a802f0012 0x14c03780510066 0x10e02c800100d6 0x18c028c0350fd9)) (q (w 0x164191862c80b3 0x213202dc4a90cd2 0x7ba02dc05b17c2 0x8c0ca802f103a) (w 0x1be0898044805f 0x1f5a02dc05b1071 0x4c2ba81fb001e 0xe8c02784ad020e))))) (q (q (q (q (w 0x3e002884b068a 0x4e03281cb002d 0x1364417817d1019 0x1a74427800f0936) (w 0x140278589007e 0x19403780130746 0x16c02c80510cd2 0xd143428800801f)) (q (w 0x189200bc6170c66 0x1bc19c805514da 0x20b401d81130002 0x126c42786690c3a) (w 0xc425680171096 0x162401f869d109e 0x5e1d18005009e 0x11401c8a09041d))) (q (q (w 0x142018c07500a6 0x16c02c800f002e 0x1714048400f9086 0x51418c848f0722) (w 0x8400e828d0462 0x844004802903ae 0x11c0258613005a 0xf4020836500ae)) (q (w 0x4c2c486a50032 0x13c01f806300ca 0x19a416687ed095a 0x2600785cd000a) (w 0xd2c0eb82070fa1 0x203402b882f0a06 0x194009858900de 0x17340028669009e)))) (q (q (q (w 0x3c00480bb0fda 0x7ec17d4009806a 0x51200bc5a50027 0x32c47283b70046) (w 0x212a006c10d001a 0x1fb40278575002e 0x2a8410b4019800a 0x1540ca87d7082e)) (q (w 0x14c04a8089041e 0x4035806f004a 0x15e4416827f0226 0x13c2c48057095a) (w 0x173400c80bb000a 0xe0200ec669001e 0x743f3803104fe 0x2ec00480050cd2))) (q (q (w 0xbe200ec00f0032 0x1a940218033005e 0x44c000806b00de 0x20bc256803f0056) (w 0x6405d801d0fde 0x3c2e680050cd2 0x2642180350012 0x14a458a80071001)) (q (w 0x1f5c13e801e800f 0x1c3cd81d5019a 0x18424f8a171026 0x20e45f887ed0aea) (w 0x129403481b303f6 0x21343508bf902ee 0x281a003c24f0012 0x1c007c82d00ba)))))) (q (q (q (q (w 0x1e427884d0012 0x213400480690fd9 0x204c0d6879a8033 0x127c0368a17002a) (w 0x7ec03080130b5e 0x20e4195857517e2 0x1a8c25281b31096 0x14a400c800517f2)) (q (w 0x3c003884d0012 0x1252003c84d0012 0x1a007c067026e 0x4e416884b002e) (w 0x1fb40278575000a 0x15040f7800e802b 0xbe40118055103a 0x4035806f0006))) (q (q (w 0xac00286690226 0x24252804d00ba 0x4a001c0150fda 0x1a7c1e5804d0aea) (w 0x242528005109e 0x20b4005884a801f 0x3c3198005000e 0x9c03888128017)) (q (w 0x2425280051096 0xc005827f0076 0x210a001c851000e 0xfc003c7ed006a) (w 0x212a004c0030d2e 0x213442188130022 0x12b4006800b905a 0x1402785890746)))) (q (q (q (w 0x2a006c00900c6 0x16241d1800d0a46 0x240018005009e 0x1a0c0124007800e) (w 0xfc02481130002 0x24003884300a2 0x28fc40940018006 0xda424f87d7043a)) (q (w 0x1fb45b181fb00c2 0x1a6402f882d1072 0x281402e8bb10aea 0xdc0568543035a) (w 0x1443f81dd0672 0x425286990a22 0x6c2c440078006 0x2ec402f8005000e))) (w 0x30002 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h50 h64 h96 h106 h107 h114 h122 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u107 Z3028 107) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4001 u50 50) u114 114)
  have u81 := (R (R Z4002 u50 50) u114 114)
  have u32 := (R (R (R Z4071 u50 50) u96 96) u114 114)
  have u33 := (R (R Z4087 u50 50) u114 114)
  have u97 := (R (R Z4088 u50 50) u114 114)
  have u42 := (R (R (R Z4116 u50 50) u106 106) u114 114)
  have u53 := (R (R Z4142 u50 50) u114 114)
  have u117 := (R (R Z4143 u50 50) u114 114)
  have good : Claims4 f s2751070 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z3953 u50 50) u114 114),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z956,(R u37 Z1970 37),(R u57 Z2926 57)⟩,⟨Z293,(R u20 Z1201 20),(R u107 Z2200 107),Z3246⟩,⟨(R Z538 u43 43),(R u85 Z1481 85),Z2391,Z3515⟩,⟨Z722,Z1751,(R u124 Z2678 124),Z3797⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4042 u50 50) u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R u20 Z1015 20) u28 28),Z2022,(R u57 Z3014 57)⟩,⟨Z402,(R u121 Z1271 121),Z2241,Z3304⟩,⟨(R u107 Z558 107),Z1532,(R u107 Z2426 107),Z3579⟩,⟨Z771,(R Z1814 u97 97),(R (R Z2804 u114 114) u117 117),Z3835⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4113,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1104 85),Z2049,(R u121 Z3138 121)⟩,⟨Z462,Z1325,(R u101 Z2310 101),Z3339⟩,⟨Z613,(R u32 Z1558 32),Z2471,Z3654⟩,⟨(R u32 Z794 32),Z1869,Z2849,Z3883⟩⟩,⟨⟨(R u20 Z161 20),(R u85 Z1167 85),(R u121 (R u107 Z2102 107) 121),(R Z3206 u122 122)⟩,⟨Z491,Z1373,(R u42 Z2346 42),Z3446⟩,⟨Z671,(R Z1600 u96 96),Z2624,Z3756⟩,⟨Z883,(R u37 Z1913 37),Z2900,Z3918⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3960,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z982,(R u101 Z1987 101),(R u121 Z2939 121)⟩,⟨Z334,(R (R Z1229 u84 84) u96 96),(R u107 Z2207 107),(R Z3259 u123 123)⟩,⟨Z543,Z1496,(R u107 Z2409 107),Z3522⟩,⟨Z747,Z1771,(R (R Z2696 u84 84) u114 114),Z3817⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4053,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2028,(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩,⟨(R u1 Z408 1),(R Z1282 u81 81),(R u124 (R u107 Z2257 107) 124),Z3318⟩,⟨Z570,Z1544,Z2435,Z3615⟩,⟨Z775,Z1830,Z2813,Z3866⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4140,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1109 85),Z2053,(R Z3155 u117 117)⟩,⟨Z470,(R Z1339 u122 122),(R u101 Z2320 101),Z3375⟩,⟨Z617,(R u32 Z1562 32),Z2484,Z3661⟩,⟨Z799,(R u101 Z1889 101),(R Z2856 u117 117),Z3895⟩⟩,⟨⟨Z176,(R u85 Z1171 85),(R u42 Z2126 42),Z3211⟩,⟨Z502,(R Z1391 u123 123),Z2359,Z3456⟩,⟨Z700,(R Z1604 u96 96),Z2639,Z3761⟩,⟨(R (R Z908 u17 17) u50 50),(R u101 Z1934 101),Z2909,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3972,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z986 u81 81) u84 84),(R u101 Z1998 101),(R u121 Z2943 121)⟩,⟨(R Z348 u69 69),Z1235,(R (R u107 Z2219 107) u123 123),(R u124 Z3291 124)⟩,⟨(R u107 Z547 107),Z1507,(R u107 Z2414 107),Z3564⟩,⟨Z754,(R u107 Z1796 107),(R (R Z2776 u50 50) u53 53),Z3825⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4061,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2034,Z3105⟩,⟨(R u65 Z434 65),(R Z1309 u28 28),Z2267,Z3322⟩,⟨(R Z588 u28 28),(R Z1548 u96 96),Z2450,Z3619⟩,⟨(R u32 Z783 32),Z1842,Z2824,Z3875⟩⟩,⟨⟨⟨(R u20 Z149 20),(R (R Z4147 u50 50) u114 114),(R u20 Z149 20),(R u20 Z149 20)⟩,Z1129,Z2057,(R Z3181 u64 64)⟩,⟨(R u42 Z474 42),Z1358,(R u42 Z2330 42),Z3427⟩,⟨Z645,Z1572,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3670⟩,⟨Z808,Z1905,Z2863,Z3902⟩⟩,⟨⟨Z185,(R u20 Z1189 20),(R u42 Z2138 42),(R Z3233 u64 64)⟩,⟨Z513,(R u124 Z1424 124),Z2371,Z3488⟩,⟨Z712,(R (R u32 (R Z1629 u28 28) 32) u64 64),(R Z2645 u123 123),Z3773⟩,⟨(R (R (R Z933 u81 81) u84 84) u114 114),(R u101 Z1940 101),(R u57 Z2917 57),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3979,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R u20 Z1010 20) u28 28),Z2016,(R u57 Z2953 57)⟩,⟨Z392,(R u57 Z1248 57),Z2223,(R u124 Z3296 124)⟩,⟨(R u107 Z554 107),(R u32 Z1515 32),Z2418,Z3572⟩,⟨Z763,Z1801,Z2795,Z3829⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4106 u50 50) u114 114),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1083 21),Z2045,(R u57 Z3117 57)⟩,⟨(R u65 Z449 65),Z1313,(R u37 Z2285 37),Z3328⟩,⟨Z597,Z1553,(R Z2459 u64 64),Z3639⟩,⟨(R u32 Z789 32),Z1859,Z2837,Z3879⟩⟩,⟨⟨⟨Z156,Z4163,Z156,Z156⟩,(R u85 Z1156 85),Z2063,Z3188⟩,⟨(R u42 Z479 42),(R Z1365 u28 28),(R u42 Z2341 42),Z3434⟩,⟨Z654,Z1596,Z2615,Z3710⟩,⟨Z816,(R u37 Z1909 37),(R Z2885 u64 64),Z3911⟩⟩,⟨⟨Z284,(R u32 Z1196 32),(R u42 Z2142 42),Z3237⟩,⟨Z520,(R u21 Z1455 21),Z2382,Z3509⟩,⟨Z718,Z1712,(R u20 Z2654 20),Z3787⟩,⟨(R u20 Z944 20),(R u37 Z1960 37),(R u57 Z2922 57),Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3954,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z962 u17 17),(R u37 Z1972 37),(R u57 Z2927 57)⟩,⟨(R Z323 u5 5),(R u32 Z1202 32),(R u107 Z2201 107),Z3247⟩,⟨Z539,(R u85 Z1484 85),Z2392,Z3517⟩,⟨Z723,(R (R (R Z1762 u97 97) u106 106) u114 114),Z2679,Z3799⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4046,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1044 21),Z2023,(R u124 Z3096 124)⟩,⟨Z403,(R u121 Z1274 121),(R u107 Z2254 107),(R u124 Z3307 124)⟩,⟨Z559,Z1533,(R u107 Z2427 107),Z3589⟩,⟨Z772,Z1818,Z2806,Z3841⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4133 u50 50) u114 114),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1106 85),Z2050,(R u121 Z3143 121)⟩,⟨(R u42 Z463 42),(R Z1336 u122 122),(R u101 Z2311 101),Z3341⟩,⟨Z614,(R u32 Z1559 32),Z2476,Z3656⟩,⟨Z795,Z1870,Z2850,Z3884⟩⟩,⟨⟨Z163,(R u85 Z1168 85),(R u121 (R u107 Z2106 107) 121),(R Z3207 u122 122)⟩,⟨Z496,Z1375,(R u42 Z2347 42),Z3449⟩,⟨Z678,(R Z1601 u96 96),Z2626,Z3758⟩,⟨(R u20 Z894 20),(R u37 Z1915 37),Z2906,Z3919⟩⟩⟩,⟨⟨⟨⟨Z35,Z3964,Z35,Z35⟩,(R (R Z983 u81 81) u84 84),(R u101 Z1995 101),(R u121 Z2940 121)⟩,⟨Z335,(R (R Z1230 u84 84) u96 96),(R u107 Z2211 107),(R Z3260 u123 123)⟩,⟨Z544,Z1500,Z2411,Z3524⟩,⟨Z748,Z1775,Z2753,Z3820⟩⟩,⟨⟨⟨Z87,Z4056,Z87,Z87⟩,(R u85 Z1060 85),Z2029,(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩,⟨(R u1 Z411 1),Z1288,(R u107 Z2258 107),Z3319⟩,⟨Z572,Z1545,Z2437,Z3616⟩,⟨Z776,Z1831,Z2814,Z3868⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4141 u50 50) u114 114),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1111 85),Z2054,Z3158⟩,⟨Z471,(R Z1340 u122 122),(R u101 Z2322 101),Z3388⟩,⟨(R Z640 u5 5),(R u32 Z1563 32),Z2485,Z3663⟩,⟨Z804,(R u101 Z1891 101),(R Z2858 u117 117),Z3896⟩⟩,⟨⟨Z178,Z1180,(R u42 Z2130 42),Z3225⟩,⟨(R Z507 u106 106),(R Z1392 u123 123),Z2365,Z3458⟩,⟨Z707,(R u32 Z1609 32),(R Z2641 u123 123),Z3762⟩,⟨Z926,(R u101 Z1935 101),Z2910,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z3973 u50 50) u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u20 Z990 20),(R u101 Z2000 101),(R u121 Z2944 121)⟩,⟨(R Z349 u69 69),(R u57 Z1239 57),(R (R u107 Z2220 107) u123 123),Z3292⟩,⟨(R u107 Z548 107),(R u32 Z1511 32),(R u107 Z2415 107),Z3566⟩,⟨Z756,Z1797,(R (R Z2778 u50 50) u53 53),Z3826⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4063,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1076,Z2042,(R u57 Z3106 57)⟩,⟨(R u65 Z437 65),(R Z1310 u28 28),(R u124 Z2268 124),Z3323⟩,⟨(R Z590 u28 28),(R Z1549 u96 96),(R Z2456 u64 64),Z3620⟩,⟨Z784,Z1843,Z2826,Z3876⟩⟩,⟨⟨⟨Z150,Z4150,Z150,Z150⟩,(R u21 Z1133 21),Z2058,(R Z3182 u64 64)⟩,⟨(R u42 Z475 42),(R Z1362 u28 28),(R u42 Z2335 42),Z3430⟩,⟨Z647,Z1591,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3689⟩,⟨Z810,(R u37 Z1906 37),(R Z2880 u64 64),Z3906⟩⟩,⟨⟨(R Z188 u84 84),(R u32 Z1190 32),(R u42 Z2139 42),(R Z3234 u64 64)⟩,⟨Z515,(R u124 Z1430 124),Z2375,Z3491⟩,⟨Z715,(R (R u32 Z1630 32) u64 64),(R Z2646 u123 123),Z3774⟩,⟨Z936,Z1957,(R u57 Z2918 57),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3980,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R u20 Z1011 20) u28 28),Z2017,(R u57 (R u42 Z2956 42) 57)⟩,⟨Z398,(R u57 Z1251 57),(R u42 Z2234 42),Z3298⟩,⟨Z555,(R u32 Z1516 32),(R u107 Z2420 107),Z3574⟩,⟨Z764,(R u107 Z1808 107),Z2799,Z3830⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4107,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1085 21),Z2046,(R u57 Z3118 57)⟩,⟨(R u65 Z450 65),(R Z1314 u28 28),(R u37 Z2291 37),Z3331⟩,⟨Z599,(R u32 Z1554 32),(R Z2460 u64 64),Z3645⟩,⟨Z790,Z1865,Z2838,Z3880⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4164,(R u20 Z158 20),(R u20 Z158 20)⟩,(R u85 Z1157 85),Z2064,Z3193⟩,⟨Z480,(R Z1366 u28 28),(R u42 Z2342 42),Z3436⟩,⟨(R Z665 u69 69),Z1597,Z2616,Z3713⟩,⟨Z818,(R u37 Z1910 37),Z2886,Z3914⟩⟩,⟨⟨Z287,(R u32 Z1197 32),(R u42 Z2143 42),Z3240⟩,⟨Z524,(R u21 Z1467 21),Z2385,Z3510⟩,⟨Z719,(R u42 Z1723 42),(R u20 Z2657 20),Z3789⟩,⟨(R u20 Z945 20),(R u37 Z1961 37),(R u57 Z2923 57),Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3957,(R u65 Z21 65),(R u65 Z21 65)⟩,Z979,(R u101 Z1985 101),(R u57 Z2928 57)⟩,⟨Z331,Z1218,(R u107 Z2203 107),Z3253⟩,⟨Z541,(R u85 Z1487 85),Z2402,Z3519⟩,⟨Z724,(R (R (R Z1763 u97 97) u106 106) u114 114),(R u124 Z2681 124),Z3810⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4048,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1046 21),Z2025,(R u124 Z3097 124)⟩,⟨Z404,(R u121 Z1277 121),(R u124 (R u107 Z2255 107) 124),(R Z3314 u96 96)⟩,⟨Z565,Z1536,Z2428,Z3613⟩,⟨Z773,Z1819,Z2811,Z3854⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4134,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1107 85),Z2051,(R u121 Z3144 121)⟩,⟨Z465,(R Z1337 u122 122),(R u101 Z2316 101),Z3352⟩,⟨Z615,(R u32 Z1560 32),Z2482,Z3658⟩,⟨(R u32 Z796 32),(R u37 Z1873 37),(R Z2853 u117 117),Z3885⟩⟩,⟨⟨Z172,(R u85 Z1169 85),(R u121 Z2109 121),(R Z3209 u122 122)⟩,⟨Z497,(R Z1389 u123 123),(R u42 Z2348 42),Z3452⟩,⟨Z694,(R Z1602 u96 96),Z2630,Z3759⟩,⟨(R u20 Z897 20),(R u101 Z1932 101),Z2907,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3965,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z984 u81 81) u84 84),(R u101 Z1996 101),(R u121 Z2941 121)⟩,⟨Z336,(R (R Z1233 u84 84) u96 96),(R u107 Z2214 107),(R Z3262 u123 123)⟩,⟨(R u107 Z545 107),(R u32 Z1501 32),Z2412,Z3525⟩,⟨Z749,(R (R Z1787 u33 33) u43 43),Z2767,Z3823⟩⟩,⟨⟨⟨Z88,(R (R Z4057 u50 50) u114 114),Z88,Z88⟩,(R u85 Z1062 85),Z2030,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨(R u1 Z417 1),Z1305,(R u124 (R u107 Z2259 107) 124),Z3320⟩,⟨Z583,Z1546,Z2439,Z3617⟩,⟨Z777,Z1839,Z2815,Z3873⟩⟩,⟨⟨⟨Z139,(R (R Z4144 u50 50) u114 114),Z139,Z139⟩,(R u85 Z1112 85),Z2055,(R Z3179 u64 64)⟩,⟨(R u42 Z472 42),Z1341,Z2325,Z3412⟩,⟨(R Z643 u5 5),Z1566,Z2486,Z3665⟩,⟨Z805,(R u101 Z1895 101),Z2859,Z3897⟩⟩,⟨⟨Z180,Z1182,(R u42 Z2135 42),Z3231⟩,⟨(R Z509 u106 106),(R Z1393 u123 123),Z2369,Z3460⟩,⟨Z709,(R u32 (R Z1627 u28 28) 32),(R Z2642 u123 123),Z3763⟩,⟨(R (R (R Z931 u81 81) u84 84) u114 114),(R u101 Z1938 101),(R u57 Z2914 57),(R (R Z3932 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3974,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u20 Z995 20),Z2009,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R Z352 u69 69),(R u57 Z1242 57),(R (R u107 Z2221 107) u123 123),Z3293⟩,⟨Z550,(R u32 Z1512 32),Z2416,Z3569⟩,⟨Z760,(R u107 Z1799 107),Z2793,Z3827⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4064,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u21 Z1077 21),Z2043,(R u57 Z3111 57)⟩,⟨(R u65 Z441 65),(R Z1311 u28 28),(R u124 Z2269 124),Z3325⟩,⟨(R Z591 u28 28),(R Z1550 u96 96),Z2457,Z3632⟩,⟨(R u32 Z785 32),Z1844,(R Z2829 u53 53),Z3877⟩⟩,⟨⟨⟨(R u20 Z151 20),Z4152,(R u20 Z151 20),(R u20 Z151 20)⟩,(R u21 Z1142 21),Z2061,Z3183⟩,⟨Z476,(R Z1363 u28 28),(R u42 Z2336 42),Z3432⟩,⟨Z648,Z1592,Z2594,Z3707⟩,⟨Z812,(R u37 Z1907 37),(R Z2881 u64 64),Z3909⟩⟩,⟨⟨(R Z191 u84 84),(R u32 Z1191 32),(R u42 Z2140 42),(R Z3235 u64 64)⟩,⟨Z517,(R u124 Z1436 124),(R Z2377 u106 106),Z3501⟩,⟨Z716,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2647,Z3784⟩,⟨(R u20 Z941 20),Z1958,(R u57 Z2919 57),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4034,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R u20 Z1013 20) u28 28),Z2019,(R u57 Z3010 57)⟩,⟨Z400,(R u121 Z1265 121),(R u42 Z2236 42),(R u124 Z3301 124)⟩,⟨(R u107 Z556 107),Z1518,(R u107 Z2421 107),Z3575⟩,⟨Z767,(R u107 Z1809 107),(R (R Z2801 u114 114) u117 117),Z3831⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4110,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1086 21),Z2047,(R u121 Z3132 121)⟩,⟨Z455,Z1315,(R u37 Z2296 37),Z3333⟩,⟨Z604,(R u32 Z1556 32),(R Z2461 u64 64),Z3651⟩,⟨(R u32 Z791 32),Z1866,Z2840,Z3881⟩⟩,⟨⟨⟨Z159,Z4167,Z159,Z159⟩,(R u85 Z1159 85),(R u57 (R u42 Z2070 42) 57),Z3199⟩,⟨Z486,Z1369,Z2343,Z3437⟩,⟨(R Z669 u69 69),Z1598,Z2618,Z3715⟩,⟨Z821,(R u37 Z1911 37),Z2892,Z3916⟩⟩,⟨⟨Z288,(R u32 (R u20 Z1199 20) 32),(R u107 Z2197 107),Z3241⟩,⟨Z529,Z1470,Z2386,Z3512⟩,⟨Z720,(R u42 Z1727 42),(R u20 Z2666 20),Z3791⟩,⟨(R u20 Z946 20),(R u37 Z1962 37),(R u57 Z2924 57),Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3959,(R u65 Z25 65),(R u65 Z25 65)⟩,Z980,(R u101 Z1986 101),(R u57 Z2929 57)⟩,⟨Z333,Z1224,(R u107 Z2205 107),(R Z3258 u123 123)⟩,⟨(R u107 Z542 107),(R u85 Z1488 85),(R Z2404 u43 43),Z3521⟩,⟨Z743,Z1765,(R u124 Z2690 124),Z3816⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4049,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1050 21),Z2026,(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨Z405,(R u121 Z1280 121),(R u107 Z2256 107),Z3317⟩,⟨Z569,Z1543,Z2432,Z3614⟩,⟨Z774,Z1820,Z2812,Z3861⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4137,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1108 85),Z2052,(R u121 Z3150 121)⟩,⟨(R u42 Z469 42),(R Z1338 u122 122),(R u101 Z2317 101),Z3372⟩,⟨Z616,(R u32 Z1561 32),Z2483,Z3660⟩,⟨(R u32 Z797 32),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2855 u117 117),Z3886⟩⟩,⟨⟨Z174,(R u85 Z1170 85),(R u42 Z2124 42),(R Z3210 u122 122)⟩,⟨Z499,(R Z1390 u123 123),Z2358,Z3454⟩,⟨Z697,(R Z1603 u96 96),Z2636,Z3760⟩,⟨Z900,(R u101 Z1933 101),Z2908,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3969,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z985 u81 81) u84 84),(R u101 Z1997 101),(R u121 Z2942 121)⟩,⟨Z344,(R (R Z1234 u84 84) u96 96),(R (R u107 Z2217 107) u123 123),(R Z3263 u123 123)⟩,⟨Z546,(R u32 Z1504 32),(R u107 Z2413 107),Z3563⟩,⟨Z751,(R (R Z1791 u33 33) u43 43),Z2768,Z3824⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4058,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1066 85),Z2031,(R u124 (R Z3104 u122 122) 124)⟩,⟨(R u1 Z421 1),Z1306,(R u124 Z2266 124),Z3321⟩,⟨(R Z586 u28 28),(R Z1547 u96 96),Z2444,Z3618⟩,⟨(R u32 Z780 32),Z1840,Z2823,Z3874⟩⟩,⟨⟨⟨Z141,(R (R Z4146 u50 50) u114 114),Z141,Z141⟩,Z1128,Z2056,(R Z3180 u64 64)⟩,⟨Z473,Z1355,Z2329,Z3424⟩,⟨(R Z644 u5 5),Z1571,Z2487,Z3668⟩,⟨Z807,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2862,Z3901⟩⟩,⟨⟨Z182,(R u32 (R u20 Z1187 20) 32),(R u42 Z2137 42),(R Z3232 u64 64)⟩,⟨Z512,Z1423,Z2370,Z3473⟩,⟨Z711,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R Z2644 u123 123),Z3764⟩,⟨(R (R (R Z932 u81 81) u84 84) u114 114),(R u101 Z1939 101),(R u57 Z2915 57),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3977,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u20 Z996 20),Z2011,(R u57 (R u42 Z2952 42) 57)⟩,⟨Z353,(R u57 Z1245 57),(R (R u107 Z2222 107) u123 123),(R u124 Z3295 124)⟩,⟨(R u107 Z551 107),(R u32 Z1513 32),Z2417,Z3570⟩,⟨Z762,(R u107 Z1800 107),Z2794,Z3828⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4105,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1080 21),Z2044,(R u57 Z3112 57)⟩,⟨(R u65 Z443 65),(R Z1312 u28 28),(R u37 Z2278 37),Z3327⟩,⟨Z592,(R Z1552 u96 96),(R Z2458 u64 64),Z3635⟩,⟨(R u32 Z787 32),Z1854,(R Z2832 u53 53),Z3878⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4153,(R u20 Z155 20),(R u20 Z155 20)⟩,(R u21 Z1145 21),Z2062,(R Z3184 u64 64)⟩,⟨(R u42 Z478 42),(R Z1364 u28 28),(R u42 Z2340 42),Z3433⟩,⟨Z651,Z1595,Z2613,Z3708⟩,⟨Z814,(R u37 Z1908 37),(R Z2884 u64 64),(R (R Z3910 u50 50) u114 114)⟩⟩,⟨⟨(R Z270 u5 5),(R u32 (R u20 Z1193 20) 32),(R u42 Z2141 42),(R Z3236 u64 64)⟩,⟨Z518,(R (R Z1441 u84 84) u96 96),(R Z2380 u106 106),Z3508⟩,⟨Z717,(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2653,Z3786⟩,⟨(R u20 Z943 20),(R u37 Z1959 37),(R u57 Z2921 57),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4038,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R u20 Z1014 20) u28 28),Z2020,(R u57 Z3012 57)⟩,⟨Z401,(R u121 Z1268 121),(R u42 Z2238 42),(R u124 Z3302 124)⟩,⟨(R u107 Z557 107),Z1519,(R u107 Z2425 107),Z3577⟩,⟨Z770,(R u107 Z1811 107),(R (R Z2802 u114 114) u117 117),Z3832⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4112,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1103 85),Z2048,(R u121 Z3137 121)⟩,⟨Z459,Z1316,(R u101 Z2304 101),Z3337⟩,⟨Z612,(R u32 Z1557 32),Z2469,Z3653⟩,⟨(R u32 Z793 32),Z1868,Z2841,Z3882⟩⟩,⟨⟨(R u20 Z160 20),(R u85 Z1166 85),(R u57 (R u42 Z2074 42) 57),(R Z3205 u122 122)⟩,⟨Z488,Z1372,Z2345,Z3439⟩,⟨(R Z670 u69 69),Z1599,Z2619,Z3752⟩,⟨(R Z824 u96 96),(R u37 Z1912 37),Z2893,Z3917⟩⟩,⟨⟨Z291,(R u32 (R u20 Z1200 20) 32),(R u107 Z2198 107),Z3245⟩,⟨(R Z534 u43 43),(R u85 Z1475 85),Z2390,Z3514⟩,⟨Z721,(R (R Z1735 u33 33) u50 50),(R (R Z2668 u50 50) u60 60),Z3792⟩,⟨Z954,(R u37 Z1969 37),(R u57 Z2925 57),Z3952⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
