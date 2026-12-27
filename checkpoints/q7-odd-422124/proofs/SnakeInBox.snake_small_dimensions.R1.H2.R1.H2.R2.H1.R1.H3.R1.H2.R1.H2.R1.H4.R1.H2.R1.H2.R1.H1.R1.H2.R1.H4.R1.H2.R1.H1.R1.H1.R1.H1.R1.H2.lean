import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2733710 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 12080414772) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1035927981061849222) (lf 1679437) (lf 16712130743)) (node (node (lf 927828394321764486) (lf 123159664394326) (lf 927828394321764486) (lf 927828394321764486)) (lf 1466419) (lf 991257) (lf 3416479)) (node (lf 118208171532423) (lf 16845873339) (lf 6913040483) (lf 3342703)) (node (lf 35736342749213) (lf 9371810785588751548590) (lf 140203773255855) (lf 10469531676))) (node (node (node (lf 4630814725) (lf 12214689846) (lf 4630814725) (lf 4630814725)) (lf 1053944579064430754) (lf 14966972615) (lf 136905574121656)) (node (node (lf 12013756563) (lf 17047486560) (lf 12013756563) (lf 12013756563)) (lf 11363716796102272647188) (lf 121510733455517) (lf 3457321)) (node (lf 720660063086346376) (lf 33538661785629) (lf 131407277777063) (lf 3441021)) (node (lf 106113677910169) (lf 106115691389089) (lf 1085497268139327664) (lf 10603749406))) (node (node (node (lf 10134560903) (lf 138551351017536) (lf 10134560903) (lf 10134560903)) (lf 3288719399) (lf 12470404365078690807826) (lf 114852675792886373586534460)) (node (node (lf 117108525703317) (lf 16644923512) (lf 117108525703317) (lf 117108525703317)) (lf 11437512784544503578646) (lf 53332690001951) (lf 3473719)) (node (lf 981871590655615122) (lf 103915996946589) (lf 860261) (lf 9664495632)) (node (lf 303139) (lf 1728707) (lf 2007219) (lf 12886237248))) (node (node (node (lf 79174032212100) (lf 16643981379) (lf 79174032212100) (lf 79174032212100)) (lf 3288719377) (lf 122609976631447) (lf 9408965512754617893054)) (node (lf 30238650327059) (lf 136901614297269) (lf 140202699514015) (lf 3473751)) (node (lf 17044242358287) (lf 106115691405495) (lf 13429788191944845393964) (lf 117657945423896)) (node (lf 99517413499013) (lf 1035945575395639430) (lf 16980582645) (lf 1925283)))) (node (node (node (node (lf 1597573) (lf 16107601972) (lf 1597573) (lf 1597573)) (lf 1333122667527847944) (lf 15906513101) (lf 16577781975)) (node (node (lf 6493974569610265067656) (lf 15772336214) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3959873587) (lf 16846135515) (lf 3457297)) (node (lf 7895918115861830975622) (lf 9224227824150620029082) (lf 107598678076773038304280644) (lf 3252619)) (node (lf 53330676293663) (lf 35738356260913) (lf 132507192107217) (lf 123155772080156))) (node (node (node (lf 13221568645) (lf 138550679928886) (lf 13221568645) (lf 13221568645)) (lf 7315234853) (lf 14966972559) (lf 16980599003)) (node (node (lf 29139004465171) (lf 16643981412) (lf 29139004465171) (lf 29139004465171)) (lf 103916265447573) (lf 123709890928797) (lf 3309867)) (node (lf 828750302635262088) (lf 106115557187765) (lf 9076870068535266394278) (lf 3211649)) (node (lf 88521223381137) (lf 869299194305118384) (lf 1007735) (lf 123155906297886))) (node (node (node (lf 13355835527) (lf 14362001475) (lf 13355835527) (lf 13355835527)) (lf 7449600047) (lf 14698602707) (lf 1139548161054572732)) (node (node (lf 99516339626117) (lf 16644964472) (lf 99516339626117) (lf 99516339626117)) (lf 105015777091763) (lf 123710025162959) (lf 3326269)) (node (lf 1286173) (lf 7084401006900703232156) (lf 16644907238) (lf 138548129792016)) (node (lf 1351843) (lf 6778560517) (lf 2056419) (lf 1736739))) (node (node (node (lf 86321394720901) (lf 2080835) (lf 86321394720901) (lf 86321394720901)) (lf 4362477585) (lf 1108003719927611542) (lf 70926620958785)) (node (lf 47832446984199) (lf 106115288703129) (lf 1843297) (lf 3514795)) (node (lf 88521357615255) (lf 106115691372703) (lf 139104127393965) (lf 10201423896)) (node (lf 1368103) (lf 12101532530699875680264) (lf 16980549813) (lf 16644333688)))) (node (node (node (node (lf 1335443) (lf 105565330604086) (lf 1335443) (lf 1335443)) (lf 1417379) (lf 15906611405) (lf 13872528070710259515496)) (node (node (lf 7674638256168252850312) (lf 17047404630) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12148170899) (lf 16846119067) (lf 3490073)) (node (lf 84122774184073) (lf 33539064504349) (lf 1892455) (lf 3449251)) (node (lf 35736342732817) (lf 11806492703664705601584) (lf 132507057856721) (lf 136349911810076))) (node (node (node (lf 13221666949) (lf 14228652096) (lf 13221666949) (lf 13221666949)) (lf 12685025453) (lf 132506252353743) (lf 2072701)) (node (node (lf 86321931657363) (lf 15772467302) (lf 86321931657363) (lf 86321931657363)) (lf 9002857885867424759972) (lf 139103053717709) (lf 3375413)) (node (lf 50029859676187) (lf 139100906021045) (lf 66527500755045) (lf 86871082516496)) (node (lf 123708011454621) (lf 869298094524989600) (lf 1007667) (lf 136350046027806))) (node (node (node (lf 1122313) (lf 819267) (lf 1122313) (lf 1122313)) (lf 12819226791) (lf 990909030104334484) (lf 140204578824415)) (node (node (lf 6641530511650192507012) (lf 17047683192) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 7010591510958326464662) (lf 123710025097375) (lf 3440961)) (node (lf 103914654638235) (lf 9298010295745849426076) (lf 1007723) (lf 10200834072)) (node (lf 1351717) (lf 1630279) (lf 9224480056518695862450) (lf 15033172003))) (node (node (node (lf 95118293049477) (lf 1736804) (lf 95118293049477) (lf 95118293049477)) (lf 132503030849681) (lf 8120967255) (lf 3187075)) (node (lf 87421443301511) (lf 864792845495992472) (lf 123710025113761) (lf 3457381)) (node (lf 105014032031895) (lf 140200686117023) (lf 1648378493627121710) (lf 138548666662936)) (node (lf 6912663591) (lf 1794253) (lf 8121147479) (lf 2080931)))) (node (node (node (node (lf 1409359877) (lf 117659958689846) (lf 1409359877) (lf 1409359877)) (lf 1532079) (lf 14027448519) (lf 1121531563521933496)) (node (node (lf 10134659219) (lf 15772418144) (lf 10134659219) (lf 10134659219)) (lf 1482805) (lf 123709890978005) (lf 3522847)) (node (lf 101715631349909) (lf 68723839311925) (lf 108203214782563847118569510) (lf 3187075)) (node (lf 88521357631641) (lf 106115691421881) (lf 1085498367919587504) (lf 10940039198))) (node (node (node (lf 1543577607) (lf 126456722931776) (lf 1543577607) (lf 1543577607)) (lf 15906218149) (lf 132505178579089) (lf 114852675792889672658419804)) (node (node (lf 117108525670547) (lf 17047535718) (lf 117108525670547) (lf 117108525670547)) (lf 9002857885867424645268) (lf 9298167940976811344076) (lf 3506485)) (node (lf 120407194837147) (lf 139101174472885) (lf 8121032807) (lf 9664225296)) (node (lf 123708011454609) (lf 680003) (lf 2023669) (lf 12080930868))) (node (node (node (lf 139273) (lf 1925187) (lf 139273) (lf 139273)) (lf 16040452239) (lf 1098999269653250196) (lf 1148555360443678910)) (node (lf 17044108140563) (lf 9076653869361651826838) (lf 140202699612319) (lf 3490121)) (node (lf 6936696433977169445004) (lf 35738356244511) (lf 2056427) (lf 105563317338136)) (node (lf 6778429477) (lf 118211393151111) (lf 8121131061) (lf 15435874339))) (node (node (node (lf 87420906365063) (lf 1966292) (lf 87420906365063) (lf 87420906365063)) (lf 132504104607889) (lf 8120885273) (lf 3260675)) (node (lf 118207768879239) (lf 94905178124558541550665754) (lf 1013431976714698912) (lf 3457383)) (node (lf 8191210140627843104918) (lf 140200551833775) (lf 140203907735727) (lf 10940022812)) (node (lf 127005875364007) (lf 1925327) (lf 7986667575) (lf 13087703092))))) (node (node (node (node (node (lf 1106053) (lf 126455917625396) (lf 1106053) (lf 1106053)) (lf 3288653861) (lf 7315497029) (lf 17114783975)) (node (node (lf 927837191354310790) (lf 14362116182) (lf 927837191354310790) (lf 927837191354310790)) (lf 3691421747) (lf 6241869907) (lf 3514795)) (node (lf 118209782210711) (lf 12819325083) (lf 1053968771877191842) (lf 3482023)) (node (lf 53328528793629) (lf 9371810785588751483038) (lf 8855513644349823500462) (lf 13087506460))) (node (node (node (lf 9463472261) (lf 15772074038) (lf 9463472261) (lf 9463472261)) (lf 1417261) (lf 16040714439) (lf 2056315)) (node (node (lf 14161240211) (lf 15435874404) (lf 14161240211) (lf 14161240211)) (lf 11363716799950764670996) (lf 139103053766813) (lf 3522857)) (node (lf 828750302635278484) (lf 68723570810925) (lf 128108608413863) (lf 3506557)) (node (lf 123705863954585) (lf 106115691323553) (lf 974965) (lf 13087522846))) (node (node (node (lf 11208302727) (lf 17047224384) (lf 11208302727) (lf 11208302727)) (lf 4228259887) (lf 14430150867) (lf 139104664527069)) (node (node (lf 99516071190661) (lf 16913358972) (lf 99516071190661) (lf 99516071190661)) (lf 11437512780695877238806) (lf 123710025195735) (lf 3506487)) (node (lf 981886983952629915) (lf 139100905971885) (lf 991337) (lf 126453501706256)) (node (lf 319523) (lf 1859779) (lf 2056439) (lf 1597475))) (node (node (node (lf 1155085) (lf 16644595832) (lf 1155085) (lf 1155085)) (lf 35737416622097) (lf 1108007568553951430) (lf 70926889590881)) (node (lf 47832446984211) (lf 106115288719513) (lf 8265145767599913156766) (lf 3539287)) (node (lf 86440483642843358226989070) (lf 106115691405471) (lf 139104396091597) (lf 123155503644696)) (node (lf 98967590576290) (lf 581701) (lf 16712114389) (lf 1966115)))) (node (node (node (node (lf 1204359) (lf 136351522422836) (lf 1204359) (lf 1204359)) (lf 1333122667527831560) (lf 14832738501) (lf 16577781943)) (node (node (lf 7674566190327676371080) (lf 16107880534) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3691405331) (lf 14832853147) (lf 3178773)) (node (lf 7896026205551422750854) (lf 1548349) (lf 107598678076773038304280612) (lf 3375481)) (node (lf 18143888220177) (lf 70922862583869) (lf 132507192107185) (lf 10469802012))) (node (node (node (lf 11074117765) (lf 17047142454) (lf 11074117765) (lf 11074117765)) (lf 7315365933) (lf 16040714383) (lf 16980598971)) (node (node (lf 29139004497941) (lf 16912449636) (lf 29139004497941) (lf 29139004497941)) (lf 101716973625493) (lf 139103322218701) (lf 3326251)) (node (lf 1269787) (lf 106115557187741) (lf 8781695141208057757862) (lf 3342721)) (node (lf 106113677893785) (lf 869299194305118368) (lf 974947) (lf 10604019742))) (node (node (node (lf 11208417415) (lf 14362894422) (lf 11208417415) (lf 11208417415)) (lf 11879702695) (lf 14430134419) (lf 1139548160517701820)) (node (node (lf 117108525670533) (lf 16913399932) (lf 117108525670533) (lf 117108525670533)) (lf 105015777091751) (lf 140202833862871) (lf 3350935)) (node (lf 85837127663781805736280084) (lf 9298023808194401697964) (lf 893035) (lf 17046831120)) (node (lf 1368227) (lf 117111747289221) (lf 2056403) (lf 1736867))) (node (node (node (lf 95117487743109) (lf 2080963) (lf 95117487743109) (lf 95117487743109)) (lf 11215908654132681342992) (lf 1108007568553853078) (lf 1729453183732547648)) (node (lf 87421443301523) (lf 136902151184565) (lf 106390194929471084095471648) (lf 3375461)) (node (lf 105014166282395) (lf 140200686117047) (lf 1080994218401956012) (lf 15771828248)) (node (lf 3691372583) (lf 12175328519692063703106) (lf 16443416757) (lf 16912449571)))) (node (node (node (node (lf 1597587) (lf 12214362166) (lf 1597587) (lf 1597587)) (lf 1532077) (lf 14832738445) (lf 136905775456441)) (node (node (lf 7674638256168252833928) (lf 15033204832) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12550856883) (lf 9224371956933029675162) (lf 3293467)) (node (lf 101715094462613) (lf 68723570860085) (lf 108203214782563847118798918) (lf 3473785)) (node (lf 53330676293661) (lf 11806492703664705601568) (lf 132507057856689) (lf 138548935098396))) (node (node (node (lf 13221798021) (lf 117660629778496) (lf 13221798021) (lf 13221798021)) (lf 15906250925) (lf 123709085573265) (lf 70926889607229)) (node (node (lf 99516071190675) (lf 16108011622) (lf 99516071190675) (lf 99516071190675)) (lf 9002857885867424759956) (lf 121510330736797) (lf 3391797)) (node (lf 10404369013426366930962) (lf 139100906021021) (lf 7047274597) (lf 9663963152)) (node (lf 106113677861009) (lf 1597507) (lf 811091) (lf 138549069316126))) (node (node (node (lf 73735) (lf 1597540) (lf 73735) (lf 73735)) (lf 11745419407) (lf 1098999269653364884) (lf 140204578693311)) (node (node (lf 7822122132367603810436) (lf 17047715964) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 9076653869361651925158) (lf 140202833862815) (lf 3473729)) (node (lf 121506840682651) (lf 9298023808193998979228) (lf 1941739) (lf 10939990040)) (node (lf 3557138469) (lf 6912925767) (lf 2007157) (lf 15033720928))) (node (node (node (lf 112710479093893) (lf 15436775526) (lf 112710479093893) (lf 112710479093893)) (lf 106114751766673) (lf 6510272537) (lf 3195139)) (node (lf 100615985504407) (lf 1116998273120780468) (lf 123709890896033) (lf 3539301)) (node (lf 122608365592727) (lf 105015911309471) (lf 140203907735783) (lf 17046896664)) (node (lf 6912532487) (lf 1925325) (lf 8121147447) (lf 100067638165556)))) (node (node (node (node (lf 4630585349) (lf 123157516910646) (lf 4630585349) (lf 4630585349)) (lf 1925295) (lf 14966989007) (lf 136905708437688)) (node (node (lf 10403094675) (lf 16107962464) (lf 10403094675) (lf 10403094675)) (lf 11363464594523139899412) (lf 139103322218715) (lf 3375401)) (node (lf 101715094446217) (lf 35738221912093) (lf 108203214782563297027211302) (lf 3219847)) (node (lf 106113677910173) (lf 106115691421873) (lf 8892402629997261095088) (lf 98966650126366))) (node (node (node (lf 2617434119) (lf 15772155968) (lf 2617434119) (lf 2617434119)) (lf 15906349229) (lf 132506252353681) (lf 114852675792889672658419772)) (node (node (lf 117110136283283) (lf 1966187) (lf 117110136283283) (lf 117110136283283)) (lf 1499191) (lf 9298167940976811278492) (lf 3522869)) (node (lf 120407060603027) (lf 106115557073053) (lf 860263) (lf 14228258832)) (node (lf 7084274890716363292816) (lf 811075) (lf 2056437) (lf 12214255651))) (node (node (node (lf 204809) (lf 1925315) (lf 204809) (lf 204809)) (lf 8781505959783715618958) (lf 1761367) (lf 1148555360443547838)) (node (lf 17044108140551) (lf 9076653868811560468630) (lf 140202699579599) (lf 3260747)) (node (lf 8117288054694580748428) (lf 35738356211759) (lf 1941613) (lf 10201096216)) (node (lf 6778298373) (lf 127008023044231) (lf 8389566565) (lf 15436374118))) (node (node (node (lf 96217938927759) (lf 16644735096) (lf 96217938927759) (lf 96217938927759)) (lf 864788446912544912) (lf 991329) (lf 3293443)) (node (lf 118209782161559) (lf 12819341499) (lf 123709957996704) (lf 3539303)) (node (lf 8191210140627843072142) (lf 140200551833759) (lf 132507191861423) (lf 98966515908636)) (node (lf 819750800901554310) (lf 1794243) (lf 17114800375) (lf 14228553780))))) (node (node (node (node (node (lf 1204357) (lf 12080472116) (lf 1204357) (lf 1204357)) (lf 1333122667527847972) (lf 14027432133) (lf 17114783959)) (node (node (lf 44533509398541) (lf 126458199326806) (lf 44533509398541) (lf 44533509398541)) (lf 3959857203) (lf 6376087579) (lf 3547567)) (node (lf 118209782145159) (lf 12550824091) (lf 59930162520101) (lf 3359091)) (node (lf 35736342749209) (lf 9371806279240076607646) (lf 9372022478413690945710) (lf 14228357148))) (node (node (node (lf 10000343173) (lf 16107618358) (lf 10000343173) (lf 10000343173)) (lf 4094042157) (lf 13893165199) (lf 8389615675)) (node (node (lf 7748434236364146507923) (lf 1925220) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 103915996995749) (lf 123709890928845) (lf 3162411)) (node (lf 828746454143238280) (lf 68723570810909) (lf 131407143297191) (lf 3539325)) (node (lf 123705863954577) (lf 106115557171361) (lf 1007733) (lf 14228373534))) (node (node (node (lf 13355786375) (lf 1736771) (lf 13355786375) (lf 13355786375)) (lf 7449485359) (lf 14698586323) (lf 1139548161054703836)) (node (node (lf 117108257235077) (lf 2080875) (lf 117108257235077) (lf 117108257235077)) (lf 11437512784544503480342) (lf 140202833862875) (lf 3522871)) (node (lf 981886983818403986) (lf 139100905971869) (lf 136905372803303) (lf 16107307024)) (node (lf 417827) (lf 1613893) (lf 2023635) (lf 1335363))) (node (node (node (lf 15944059559941) (lf 16912449603) (lf 15944059559941) (lf 15944059559941)) (lf 4362477613) (lf 999917328870719638) (lf 70926889590849)) (node (lf 30238650327047) (lf 136902151184567) (lf 9371954918371161129118) (lf 3318163)) (node (lf 86441664369572614550798358) (lf 140200686117051) (lf 139104396091565) (lf 10201366552)) (node (lf 94569074278532) (lf 4765294601) (lf 16712114357) (lf 1966243)))) (node (node (node (node (lf 1335431) (lf 138550545711156) (lf 1335431) (lf 1335431)) (lf 10994736881380318609442) (lf 15906480325) (lf 16577650871)) (node (node (lf 7674638247921714299016) (lf 136353804124246) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12282405043) (lf 14967070875) (lf 3375385)) (node (lf 1253401) (lf 35738222026805) (lf 107598678058756990325784612) (lf 3408249)) (node (lf 35736342732825) (lf 70922862583857) (lf 132507192074449) (lf 126454307012636))) (node (node (node (lf 13221601413) (lf 12885450816) (lf 13221601413) (lf 13221601413)) (lf 90673421238059478307602444) (lf 1712209) (lf 17114816731)) (node (node (lf 29139004465157) (lf 2080868) (lf 29139004465157) (lf 29139004465157)) (lf 134702859460773) (lf 123709890863261) (lf 3391789)) (node (lf 17044376608787) (lf 139101174472891) (lf 9076870067985174806694) (lf 83572547584016)) (node (lf 123705863938201) (lf 869299194305052832) (lf 974899) (lf 126454441230366))) (node (node (node (lf 13355901063) (lf 15033172035) (lf 13355901063) (lf 13355901063)) (lf 12819243183) (lf 14698569875) (lf 9335178535360133824700)) (node (node (lf 117110136348821) (lf 2081008) (lf 117110136348821) (lf 117110136348821)) (lf 105015777091735) (lf 123710025162911) (lf 3375425)) (node (lf 85837127663781805736230924) (lf 9298023808194401697948) (lf 909419) (lf 85772107743256)) (node (lf 1466531) (lf 112163408068740) (lf 2056371) (lf 14362001443))) (node (node (node (lf 95118293082253) (lf 14363033686) (lf 95118293082253) (lf 95118293082253)) (lf 106114751783057) (lf 9076798001593970114710) (lf 14167680481138641207360)) (node (lf 100615582834835) (lf 136901614280857) (lf 123710025212113) (lf 3391845)) (node (lf 105014166282391) (lf 106115691307167) (lf 1135037413930401964) (lf 16107372568)) (node (lf 6912598055) (lf 1695949) (lf 2023543) (lf 16912769148)))) (node (node (node (node (lf 873787397950718084) (lf 13087719478) (lf 873787397950718084) (lf 873787397950718084)) (lf 1925293) (lf 15906480269) (lf 136905641238713)) (node (node (lf 1543675923) (lf 126458870415456) (lf 1543675923) (lf 1543675923)) (lf 12282388627) (lf 1810525) (lf 3440925)) (node (lf 88520954929289) (lf 35738221977645) (lf 108203214782563847118798886) (lf 3506553)) (node (lf 53330676293657) (lf 11806492703664705503264) (lf 132507057660081) (lf 17046929436))) (node (node (node (lf 7231862348606289805445) (lf 123158187999296) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12684992677) (lf 132506252353741) (lf 68727732019293)) (node (node (lf 117108257235091) (lf 136354877866086) (lf 117108257235091) (lf 117108257235091)) (lf 9002839869819446395028) (lf 139103053717661) (lf 3424565)) (node (lf 87421711769747) (lf 106115557138605) (lf 7047274597) (lf 98965710602256)) (node (lf 123705863905425) (lf 565315) (lf 811059) (lf 17046945822))) (node (node (node (lf 73733) (lf 15435874371) (lf 73733) (lf 73733)) (lf 16040452263) (lf 1098995421161226388) (lf 140203773386943)) (node (lf 7822230220957683957892) (lf 9076653869361651925142) (lf 140202699612375) (lf 3522881)) (node (lf 103914654638229) (lf 1564735) (lf 1958123) (lf 98966247473176)) (node (lf 6778363941) (lf 56630151012359) (lf 8389599349) (lf 819235))) (node (node (node (lf 918828892453707908) (lf 1736811) (lf 918828892453707908) (lf 918828892453707908)) (lf 132504104607917) (lf 991319) (lf 3227907)) (node (lf 118208171548823) (lf 1116998273120780440) (lf 123709958095056) (lf 3359079)) (node (lf 7010483411371519295630) (lf 140200551866551) (lf 132507192058031) (lf 86871887822876)) (node (lf 56628540203047) (lf 1695939) (lf 7986798679) (lf 105565196386356)))) (node (node (node (node (lf 2483200005) (lf 12214632502) (lf 2483200005) (lf 2483200005)) (lf 1532067) (lf 16040730831) (lf 1121531563521933496)) (node (node (lf 14161191059) (lf 136354475212896) (lf 14161191059) (lf 14161191059)) (lf 11363716799950764785700) (lf 123709890977949) (lf 3408169)) (node (lf 101715631349897) (lf 68723839311917) (lf 128108608643271) (lf 3391869)) (node (lf 123705863954589) (lf 106115691421857) (lf 1085498367919390896) (lf 100066161770526))) (node (node (node (lf 4764917767) (lf 16107700288) (lf 4764917767) (lf 4764917767)) (lf 8707709976289488437388) (lf 1008921229322190992) (lf 114852675792889672658288700)) (node (node (lf 86321931657349) (lf 1966315) (lf 86321931657349) (lf 86321931657349)) (lf 11437260579116744491030) (lf 9298154428528259072156) (lf 3359031)) (node (lf 120409073885339) (lf 139101174472877) (lf 8121032805) (lf 117657408552976)) (node (lf 8265006124671624773776) (lf 1614019) (lf 2007267) (lf 12215148598))) (node (node (node (lf 84122371432583) (lf 1966147) (lf 84122371432583) (lf 84122371432583)) (lf 1450033) (lf 5839052823) (lf 1148555359906676926)) (node (lf 30238650343447) (lf 106115288719541) (lf 122609976598687) (lf 3293515)) (node (lf 8117414157133615890572) (lf 35738356211743) (lf 68726792429645) (lf 13087473688)) (node (lf 55528894341157) (lf 963883583311200390) (lf 8389566517) (lf 1925155))) (node (node (node (lf 113810124972175) (lf 16913170556) (lf 113810124972175) (lf 113810124972175)) (lf 1080969475564880044) (lf 794649) (lf 3326211)) (node (lf 118208171532435) (lf 12685107379) (lf 123709823778976) (lf 3342701)) (node (lf 1318945) (lf 140200551768223) (lf 140203773452495) (lf 100066027552796)) (node (lf 1035927981531652258) (lf 1925339) (lf 16712130791) (lf 117659824472116))))) (node (node (node (node (node (lf 1335429) (lf 15772057652) (lf 1335429) (lf 1335429)) (lf 1333122666856742920) (lf 14832771277) (lf 17114783927)) (node (node (lf 82209907429036952849072136) (lf 14362173526) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 3557187603) (lf 14967087323) (lf 3383707)) (node (lf 6715326495144419672198) (lf 16845856923) (lf 59930162274341) (lf 3391859)) (node (lf 35736342749201) (lf 1581121) (lf 132507192107241) (lf 117658213859356))) (node (node (node (lf 11074084997) (lf 136351656640566) (lf 11074084997) (lf 11074084997)) (lf 4094009381) (lf 16040845519) (lf 17114833147)) (node (node (lf 1220629) (lf 1966180) (lf 1220629) (lf 1220629)) (lf 103916265447589) (lf 139103322218709) (lf 3244331)) (node (lf 828750302635278472) (lf 95509714830349899919622172) (lf 9076870068535266394310) (lf 3383707)) (node (lf 123708011454623) (lf 106115557105825) (lf 958515) (lf 117658348077086))) (node (node (node (lf 11208351879) (lf 1736899) (lf 11208351879) (lf 11208351879)) (lf 7449468967) (lf 14295916691) (lf 1139548161054703804)) (node (node (lf 117110136316053) (lf 2081003) (lf 117110136316053) (lf 117110136316053)) (lf 93696104730988573316399126) (lf 123710025195679) (lf 3359035)) (node (lf 981886983952621714) (lf 139100905906333) (lf 16108036326) (lf 136349106503696)) (node (lf 811043) (lf 6778626117) (lf 2023603) (lf 1597603))) (node (node (node (lf 24740957921293) (lf 16913031292) (lf 24740957921293) (lf 24740957921293)) (lf 3288702993) (lf 1108007568553951382) (lf 70926889394241)) (node (lf 47832447049751) (lf 136901614297241) (lf 9371950412022486253726) (lf 3490145)) (node (lf 86441664369572614550765582) (lf 106115691372719) (lf 132507057627309) (lf 126454038577176)) (node (lf 98967120789636) (lf 565257) (lf 16980549845) (lf 16643981347)))) (node (node (node (node (lf 1597575) (lf 17047126068) (lf 1597575) (lf 1597575)) (lf 1433773) (lf 13758931085) (lf 2039929)) (node (node (lf 7674638256168252850316) (lf 138552827412566) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12550840499) (lf 14698569883) (lf 3408153)) (node (lf 10330320810210796666888) (lf 68723839311931) (lf 107598678076773038304034852) (lf 3424633)) (node (lf 53328528777241) (lf 11806208975238779502624) (lf 132507192074417) (lf 16107405340))) (node (node (node (lf 11074183301) (lf 13087801408) (lf 11074183301) (lf 11074183301)) (lf 11879686309) (lf 6510223439) (lf 17114816699)) (node (node (lf 10182728842672787832836) (lf 15435915366) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 6936804533563976614036) (lf 139103322218653) (lf 3178801)) (node (lf 32437673631771) (lf 103916399665309) (lf 1908841) (lf 85771570872336)) (node (lf 123705863938193) (lf 869299194036617376) (lf 1007715) (lf 16107421726))) (node (node (node (lf 13356032135) (lf 15033983072) (lf 13356032135) (lf 13356032135)) (lf 16040468655) (lf 1098999269653364932) (lf 1139544861982818492)) (node (node (lf 117110136283269) (lf 138555109113976) (lf 117110136283269) (lf 117110136283269)) (lf 101717107859607) (lf 140202833862863) (lf 3408193)) (node (lf 88521223397525) (lf 9298023808194401632412) (lf 876643) (lf 86871619387416)) (node (lf 1859747) (lf 116561454579844) (lf 1728691) (lf 14362632278))) (node (node (node (lf 112711552868493) (lf 15034122336) (lf 112711552868493) (lf 112711552868493)) (lf 132504104607919) (lf 794711) (lf 3162371)) (node (lf 118207768879251) (lf 136902151184537) (lf 123710025212065) (lf 3424613)) (node (lf 122608365609119) (lf 140200686117039) (lf 1957999) (lf 136349643374616)) (node (lf 3691307015) (lf 1679555) (lf 8121147495) (lf 2080803)))) (node (node (node (node (lf 1089541) (lf 14228570166) (lf 1089541) (lf 1089541)) (lf 1433763) (lf 1695823) (lf 136905708437736)) (node (node (lf 5570207763) (lf 15033262176) (lf 5570207763) (lf 5570207763)) (lf 6863008549520194945170) (lf 68725987057693) (lf 3490077)) (node (lf 101715631349911) (lf 35738221977629) (lf 108203214755541699262988326) (lf 3539321)) (node (lf 53330676293649) (lf 11806492703664571285536) (lf 1085498367919587536) (lf 10603487262))) (node (node (node (lf 1105927) (lf 12885721152) (lf 1105927) (lf 1105927)) (lf 11611185293) (lf 123709085556881) (lf 68727329366109)) (node (node (lf 99516339626131) (lf 138553901154406) (lf 99516339626131) (lf 99516339626131)) (lf 9002857884217955877012) (lf 139103053652125) (lf 3473717)) (node (lf 102815008792731) (lf 106115557138589) (lf 8121032807) (lf 100065222246416)) (node (lf 123708011454617) (lf 581699) (lf 111830139851395718072385586) (lf 12080021539))) (node (node (node (lf 1677860873) (lf 15436636262) (lf 1677860873) (lf 1677860873)) (lf 16040583343) (lf 9003002017000365523092) (lf 1148555360443678942)) (node (lf 1237015) (lf 9076626847213796245654) (lf 122610245099679) (lf 3547567)) (node (lf 121506840682645) (lf 35738356244535) (lf 1925347) (lf 100065759117336)) (node (lf 3557072901) (lf 127008023109831) (lf 8121131109) (lf 1335396))) (node (node (node (lf 17043571204103) (lf 1925332) (lf 17043571204103) (lf 17043571204103)) (lf 132503030833297) (lf 712729) (lf 3252619)) (node (lf 100615582834823) (lf 4228358203) (lf 123709958095008) (lf 3408231)) (node (lf 8191075032088930599054) (lf 140200551866527) (lf 140203907735759) (lf 10469269532)) (node (lf 56628540137479) (lf 1794255) (lf 7986798647) (lf 12080144436)))) (node (node (node (node (lf 4630683653) (lf 126456051843126) (lf 4630683653) (lf 4630683653)) (lf 1925307) (lf 14027448463) (lf 136905708339384)) (node (node (lf 10403111059) (lf 138553498501216) (lf 10403111059) (lf 10403111059)) (lf 11363716799950764785684) (lf 139103053766869) (lf 3424553)) (node (lf 6789122479188201341064) (lf 68723839311901) (lf 131407277777095) (lf 3416479)) (node (lf 88521357598865) (lf 106115691389105) (lf 1085498367650955440) (lf 105563719991326))) (node (node (node (lf 9597689991) (lf 136352327729216) (lf 9597689991) (lf 9597689991)) (lf 1433647) (lf 1080978823360118928) (lf 114852675792889672121417788)) (node (node (lf 99516339658901) (lf 16643981419) (lf 99516339658901) (lf 99516339658901)) (lf 11437512784544503578662) (lf 1826911) (lf 3408183)) (node (lf 837756402579759250) (lf 139101174472861) (lf 8121032805) (lf 123154966773776)) (node (lf 1335331) (lf 1630403) (lf 2007251) (lf 12885426211))) (node (node (node (lf 84122371432581) (lf 1966275) (lf 84122371432581) (lf 84122371432581)) (lf 4362477615) (lf 103367511432038389123694614) (lf 1148553160883421374)) (node (lf 47832447000599) (lf 101717107974297) (lf 140202699579551) (lf 3277139)) (node (lf 1302559) (lf 35738356146207) (lf 68726792429613) (lf 14228324376)) (node (lf 55528894275589) (lf 1035941177349128326) (lf 7852564533) (lf 1335403))) (node (node (node (lf 113810124955783) (lf 2080980) (lf 113810124955783) (lf 113810124955783)) (lf 1080961229026328720) (lf 8120967193) (lf 3350935)) (node (lf 118209782145171) (lf 12685107355) (lf 1859683) (lf 3285391)) (node (lf 18144022470681) (lf 7084410014100092207262) (lf 140203773452463) (lf 105563585773596)) (node (lf 1035923583015338118) (lf 1053962173398220994) (lf 16712130775) (lf 123157382692916))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23560c0835d0725 0xb6246bc47110dd 0xae2168c2d10b8e 0xd04157c2af0b82) (w 0xb5216cc0c903c2 0xdbc11048d9851a 0x1c7c376436586ca 0x193c2dd864a8ddb)) (q (w 0xcdc17482b28c97 0x181426d84628c9f 0x237639386bc91b7 0x195a46fc71f0e39) (w 0xf32470c5c50b96 0x179c22784530062 0x26c09f48e3888a 0xbfc0a3414f829e))) (q (q (w 0x1142472c15b02ba 0x114a228c4590b7e 0x179c32284598b96 0x23a614182c091cf) (w 0x189c32248eb81ce 0x119a477c5e711db 0x23ce07a88f18c0a 0x23d607580f10029)) (q (w 0x119623285c508d5 0x23b2235c0ab053d 0x170c32248ed8bc2 0xd8c1b6822091ef) (w 0xdb60d0812686c7 0x192247cc5010a25 0x31c22948fb8c4e 0x1ad4388869491fb)))) (q (q (q (w 0x23fe38f86ce8d2b 0x187e31085b90c3d 0x18860db81a10f51 0xce4480c5e911f5) (w 0x1a1c38285b69207 0x24162f086168e0b 0x1ad2483c5e30c2d 0x137c47846b58e22)) (q (w 0x1e6c3fd880f0886 0x237435849098ffa 0x1962486c2bf1217 0x182c313836b0ae6) (w 0x1b9e37486e6921f 0xb52488c8ff0d65 0x178430d49138c1a 0x245e2668466922b))) (q (q (w 0x23f248cc6270c8d 0x2374366491b8bd6 0x1dec0638784923b 0x24862e382b2923f) (w 0x1f2c43b836510fd 0x249635e82be9247 0xa6a493c2830541 0x224214dc2a30b4e)) (q (w 0x2032151c5fb0bfe 0x21ea494c5e50bc2 0x1a5a495c80b018e 0x179c43d46838d06) (w 0x179c3fd46978bc2 0x203c063887e925b 0x24b62f4892c925f 0xfac35486e50db9))))) (q (q (q (q (w 0x17fc30d46dd841a 0x17a419c86489263 0x6841b883ae9267 0x83433f86aa926b) (w 0x243648689268d57 0x1c3249bc5bf08d1 0x114a49cc6b30e3e 0x17cc486493b8886)) (q (w 0x181c16a490d8506 0x24fe2da850c927b 0x25061a285e90c91 0x23ca4a1c62b0441) (w 0x3043fd48f389be 0x247e48f8945817e 0x8824a3c5e708a5 0x1c7c3594949845e))) (q (q (w 0x1fa443180149297 0x12dc2b1864a90c7 0x253e1ba8220929b 0x25463ff81b70fe9) (w 0x254e43781b71061 0x255644081b71065 0x255e0d681ab1069 0x1c3a4acc55b0c95)) (q (w 0x256e368870f8e22 0x129c27b495d8c22 0x1334232495f8346 0x258e39386f492c3) (w 0x173c16b49658dd6 0x259428b49678b8a 0x25ae314849292d3 0x8324b6c4ab09e9)))) (q (q (q (w 0x17ec30d46a98d52 0x179c25388fa92df 0x68c26984fa92e3 0x25d624584f692e7) (w 0x1136226813b0925 0x25de0d580bf0251 0x1e8e3cc87a30029 0x25e607a80f901de)) (q (w 0x1f3c42588f50f4d 0x125c0a648f592f2 0x1ef430682d692f3 0xe4a4bdc1cb039a) (w 0x1ad4390497d923a 0x125431e46b58c7a 0x1d54170875692ff 0xb9c17687f29303))) (q (q (w 0x23fc38e49819302 0x196443f48ff8726 0x1d7c17381fb04a2 0x187c30b85bb0bc6) (w 0x13c0e585fd08fa 0x1a724c1c5250a46 0x4924c2c6b30e3e 0x1c443684987814e)) (q (w 0x1a1437149898d3e 0xa724c5c6c508be 0x17f448346b58d6a 0x263e0c4874e931b) (w 0xb2e165825103f5 0x1cb24c8c6270cad 0x1c2433a499380b2 0x882384c0010d4e)))))) (q (q (q (q (q (w 0x1c4434f49958686 0x265619889948d3f 0x142a4cbc2830539 0xa0c15f49998b5e) (w 0xccc1a382209337 0x26760ec850c8667 0x5ec0bb83030701 0x19f633f867c8703)) (q (w 0xacc1b982350441 0xdce14688d9056a 0x174233fc1d90409 0x1504286499f8c52) (w 0xd841d549a183b2 0x23fe47f863c9347 0xa7c4d2c9110725 0x10642b383fe934f))) (q (q (w 0x26a61df859f0b32 0x26ae2cf82330b2d 0x26b632c85bb0c2d 0x15b2475c5f911d5) (w 0x26b24d7c5971356 0xb2e02781cb0596 0x187a4d6c62f0441 0x149429185fd0596)) (q (w 0x149637486d88597 0x21fa36cc90710fd 0x19d400049b18bc6 0x1a1c49246758cee) (w 0x94412583a88cef 0x167c204856c8d0f 0xa3415849258b32 0x1a8e34286a29367)))) (q (q (q (w 0x1aea362c6850d89 0x1c2410646858d0a 0x1c262ad86388d77 0xafa353c6a70419) (w 0x16bc28449b58b6a 0x26e61948220936f 0xcbe1a0832f0441 0xa9e153823503c5)) (q (w 0xaca4ddc6ed0d39 0x28414b49bd846a 0x19c43378000852f 0x19c636783968cdf) (w 0x26b2350c7030d41 0xd7416249ad8ab2 0x189c32c49bf8bf2 0xb142d682bc9383))) (q (q (w 0x20cc1728818857b 0xf761df83dc858b 0x185a4e1c23b0691 0xa0c16149c58bfa) (w 0x7642a08206938f 0x25f64be899a9393 0x18f24e5c06d011d 0x273e14f89cd8b62)) (q (w 0x1a0634086b30e3a 0x1742359c05b1391 0x273a38ec447052a 0x1c8e2ee87230d72) (w 0x18724e7c05f0115 0x1c9c34d49d18bc6 0x114a35ec6bd13a7 0x9a43a449d5896a))))) (q (q (q (q (w 0x27662f1887c93af 0xa724edc35d1335 0x110c23349a5934a 0xc1c18285d093bb) (w 0x1a603489ce93bf 0xe5a4e7c2ff0695 0xc943bf49e184d2 0xbb42f2861c93c7)) (q (w 0x26e619a89b88c3b 0xd361a6821306a5 0x1b620fdc1cb03f5 0xb2e29182cb0bfa) (w 0x8121a9c3c508a1 0x110c22a46d98d46 0x279e2d5850893cb 0x27a615085b50a15))) (q (q (w 0x27ae2cf84090b31 0x822129c2530105 0x17943fd49ed80b6 0x9b44dc49ef8bc6) (w 0xd924f8c3af0756 0x27ce1d583b104e6 0x191c2e6822f0561 0x4c436e49f58466)) (q (w 0x178c30d4131825e 0x17f42a286188dbb 0x14001810893ef 0x93c118827e8213) (w 0x24c24fcc3af0756 0x132423149fb8bca 0x27fe265880e93fb 0x280622484c308c5)))) (q (q (q (w 0x183407f844b08d1 0xec411782ae9407 0x167429085a0940b 0xdac265865a940f) (w 0x178c3fd4a098c1a 0xcac19d82209417 0x2836269865a8657 0xac2507ca0b0c35)) (q (w 0x2846109828f03ca 0x284e026804f05ad 0x7fa50ac03303c9 0x10c0934a1784a2) (w 0xb545098a169433 0x285e07d846905ae 0x30c09480270569 0x287613783ae9437))) (q (q (w 0xebc1d883670655 0x88419589a2943f 0x268e50f827504de 0x191a377c7110ddd) (w 0x9d41b147118ab6 0x1be250fc3ab0762 0x10c427d46f98e06 0x288e26684fa9443)) (q (w 0x285c4bdc0fb12f5 0x10c426484fa942f 0x130c24e84f6944b 0x1bd64e986f4944f) (w 0x72c12580f703fd 0xb4a4e9c2d305aa 0x14861b586590a42 0x48a378c7030de1))))))) (q (q (q (q (q (q (w 0x187a514c127004a 0x9d41104a2b8a8a 0xeac1d8836106ce 0x28be0fc82d2945b) (w 0xc22518c3610441 0xdac1694137826e 0xdac3b943098c0e 0x9401382ae9467)) (q (w 0x28de2ea887c946b 0x252251cc6471185 0xacc15c828f049a 0x31c22a42b98762) (w 0x28ee2e486589293 0x252251ec6090a59 0x196251fc5eb0886 0x102427e4a41849e))) (q (q (w 0x19f633e80009487 0x1192522c6030a51 0x9bc4dc4a478996 0xebc1b389b89493) (w 0xdac4634a4b8762 0x293e2fd887e949b 0x294641280e70f5d 0x7fa1c1c2fb0705)) (q (w 0x196416985790ae6 0xde44a74a538c0e 0x236412882d6929f 0x156c2ce4a55851a) (w 0x2966280851494af 0xe0a517c60b145d 0xad252dc8d914aa 0x132c47849bd937a)))) (q (q (q (w 0x14001810a94bb 0x2986134874494bf 0xb4236ac6d70da9 0x253c46c4a638496) (w 0x299e280851694cb 0xdcc52d4a6987a6 0xdce14682b314aa 0x29a252ac60714c9)) (q (w 0x181c46c4a5b8bea 0x26b432c48d986d6 0x69c1b183ae94cb 0x25ee15d897a86c7) (w 0x882534c4a708a5 0xd42535c33d065a 0x27021a8c20f0432 0x1962536ca6b049e))) (q (q (w 0x298c1d74a6f8b9a 0xa422a4a6386ce 0x1a6636b869894e3 0x26b236bc5f111a1) (w 0x29ce32f865b0af2 0xad253ac6651195 0x239c2e78565142a 0x31c25388fd08a2)) (q (w 0x10344de856a942b 0x23f422888e70b9e 0x239a47ec0c7094e 0x31c25388fd0aa6) (w 0x292451648fd942a 0x9d41d84a159496 0xddc32d4a49866a 0x191a525c9ad0442))))) (q (q (q (q (w 0xacc15c85cd0aa6 0x197a15cc3390756 0x42a32ec65d0b86 0x79232fc28d0522) (w 0x94a015c02b046e 0x7240154047808e 0x8060e582008057 0x16120fec1cb03f9)) (q (w 0x15542c142378aaa 0xf7e1df83de84a7 0xf321e1c3c30a05 0xef41e743cd877a) (w 0x7fe0e581fe879f 0x15aa1f0c3bf07c1 0x154c2b645038aa6 0x7960e481e48ad7))) (q (q (w 0x78a0f3c1c903cd 0x72415341e38392 0x15b62ff8906854f 0x236214bc305052d) (w 0x2fc327430585ba 0x15862a58560817f 0x15c2220c3b90881 0x176449345718a9a)) (q (w 0x161617489768b07 0x2522034c1a900d1 0x14cc52d464f8bd6 0x24362ec890c91b3) (w 0x26fa493c5df1341 0xd0c4fa494981ce 0x268610a89a892ef 0x238a4d4c21d1421)))) (q (q (q (w 0x181c29048e387f6 0x26fe15d8a168a43 0x233dc67b0001 0x19e400046738ce6) (w 0x836352820c8003 0xbe2116c6ad0459 0x1b6c1f542f98d8e 0x110636f844087d7)) (q (w 0xbe22dbc7070b6d 0x1c7c11642f98e4e 0x16de38f85b6845b 0x1a4233cc7030d11) (w 0x1c6410646898dd2 0x19ce38d8672841b 0xfaa000c6ff0001 0x1b9434943eb8dfe))) (q (q (w 0x19ee372867a8d23 0x52349c6cb0d91 0xfd400a46a590b6 0xf061e0801487eb) (w 0x521dec3bd0029 0xecc00a46ad8f86 0xefe1df80148767 0x521f7c3ef0029)) (q (w 0x214c00a43fb87f6 0x1b2642380148d8f 0x52365c82f0029 0x21ac00a46db90ce) (w 0x1b9642f80148dbf 0x52374c84b0029 0x215c00a46ff902a 0x1c1e3ae80148e07)))))) (q (q (q (q (q (w 0x5238cc84f0029 0x1e0c00a471b8ff2 0x4e00983fe802b 0xffa38fc7c707fd) (w 0x3c1ff40098012 0xffe3f0871e801f 0xf0a352c7e10d49 0x73414b43c3839e)) (q (w 0x1ab60df86ac852f 0x1b1a1d9c7c50765 0x1f2c36446c78fae 0x1b2e3e086ca8d93) (w 0x1b7a36dc7ed0db5 0x1f9437246df8fe2 0x1ba63e786e88dcb 0x1c0a37fc7bd0dfd))) (q (q (w 0x1d4c38347038fb6 0x1c663e987188e0f 0x5238dc7b90e35 0x17a44bb40158ef2) (w 0x1c9e1f888e28e3f 0x26fa3aec39b14d9 0x7644f447838c1a 0x3c00483c08f83)) (q (w 0x111c47085770f87 0x1f864ae83968f8f 0xd74475891d071d 0x20560ec850e8ff3) (w 0x20be0ec893f0539 0x158c3e384cf0f85 0x239c22384450aa6 0x1f0e2f384a708a6)))) (q (q (q (w 0x1f1e18b83190f25 0x211e14382850d75 0x75e14d829f03ae 0x177c4a586ed105d) (w 0x3c0098862905f 0x142a425c8c10012 0x3b41de484f8dda 0x39c160485381ee)) (q (w 0x133c007485786ba 0x8ec324485b898a 0x172c433c50310bf 0x179c2298451081a) (w 0xaca435c4a711ce 0x173431789bd069e 0x184449c829e91c7 0x253c49e493f8506))) (q (q (w 0x25de1e28454927b 0x1f824dfc95b0725 0x26fc30849e9862e 0x27d61e98802937f) (w 0x264432d825706fd 0xd744154a118c4e 0x25764ae88d4942f 0x234a52dc53d1159)) (q (w 0x16ec4714a6d8cca 0xc6418f877a91c7 0x219e433864494ef 0x29e62ea85d71155) (w 0x133c53dc43109e9 0x29fe22383bc94fb 0x2a062eb85d91001 0x189c227840d10cd))))) (q (q (q (q (w 0x2a0e25385e711de 0x22aa542c53d1001 0xc5c3fc4a878a7a 0x3dc076871a8ff3) (w 0x2a2e1b783ae9513 0x28c23aeca6b0eba 0xec41d5826d04e6 0x2a361b383ae9463)) (q (w 0x28c65188a6b04da 0xeaa547c3c508ad 0xbc158475d8eba 0x26a64d4828f1523) (w 0xeac38f824d0442 0x140a549c2b90762 0x192415884110472 0x2a562e185c70c8e))) (q (q (w 0x192c32482331285 0x250e2ff86dc8467 0x2a5e0f681f30d75 0x2a4a54cc6270cb5) (w 0x792549c3390bd2 0xac4159802f0472 0x2a6e32586490b9a 0x26a614789a90565)) (q (w 0x9b6139826d0441 0x296254ec5cb08d1 0xa3c09b4a9f83e2 0x70c0e08204826f) (w 0x112c07e80a49543 0x2dc09a82911547 0x2a9e3028a98954b 0x21a4284855b1231)))) (q (q (q (w 0x2aa61da83bb10a2 0x1922555c4d51095 0x103c03a4aad8c56 0x2ac601983cc955f) (w 0x7c428b4ab3881a 0xeca55bc501156b 0x114a55cc0bb019e 0x17a425a8abb819a)) (q (w 0x2afe2088648957b 0x1b2a560c0cf08a5 0x2b0e004800f0026 0x1b7a562c1ef0585) (w 0x2b1e4638009001e 0xb52564c3710759 0x142c3ea4acb85ba 0x2b3e0e081c7159b))) (q (q (w 0xf32568c69902c9 0x18e2569c40f005a 0x189431e45518aa2 0x2b5630286608c73) (w 0x212a56bc60908c5 0x159448c4ad98966 0x1aba56ec36515b7 0x143a106c26b041a)) (q (w 0xb74159426b803e 0xdec54c450f851a 0x153e2a7850a8d5f 0xdac1d4833514e5) (w 0x16d428b4adf85ba 0x2b8e12182be95c3 0x81a2a8c54b0aa1 0x18e2572c1c30382)))))))) (q (q (q (q (q (q (q (w 0x16c5724639861e 0xf601e851695cf 0x906122824114b1 0x81a122c6f10e25) (w 0xce4287471380b6 0xec01e450f8bd2 0xf61aa82be8077 0x142252cc5730b3d)) (q (w 0x76c1354ae98a02 0x17a419c89b284d7 0x173432449b385ba 0x16d42844aeb856e) (w 0x2bae2f48aea95db 0x299a577c5730cb9 0x152c2a74a678bde 0x18d428287048a97))) (q (q (w 0x153e4db863a8a0b 0xef231ac28d1595 0xd641c949b78066 0x15242d0430f861e) (w 0x2bc62b281e49597 0x26da31ac60d0c69 0x40c16d49b78392 0x2b0e41d8ac295e7)) (q (w 0xb0a57ac35f0729 0x102c25d4af781ba 0x15dc4c84af988aa 0x17a41a18ada95f7) (w 0x29cc13a83ac95b7 0x1aa20cdc3710336 0x14a257ec25f04ca 0x29ca57fc57503f2)))) (q (q (q (w 0x181c1b58adf04ea 0x2400786e895bf 0x822580c8890026 0x27aa581c3951312) (w 0x17dc54f4b058a92 0x2c1e1b28a72953f 0x2992584c6f50411 0x299613a826f06ca)) (q (w 0xf32585c1f1040d 0x114c22a8b0d8816 0x2c4600280bb161f 0x2a9c4c882571495) (w 0x15943234b1395b6 0x41a58ac221132a 0x119c58bc463009a 0x2c6e32985d09633))) (q (q (w 0x27ea58ec5e50c35 0x241e649fb85c2 0x114c22a840b163f 0x195c2e485289643) (w 0x149a591c5450ae6 0x15cc4c186570b92 0x1bea591c5451646 0x2c9e15f8b258d8a)) (q (w 0x23fa594c37d14e5 0x23fe3338497063e 0xe3a595c6770d35 0x26ec28649899312) (w 0x26ee0e081c715ca 0x2b1e4638013158d 0x2c3622a8b0d1275 0x17dc0f88b090a2d))))) (q (q (q (q (w 0x43a584c5350a02 0x2cbe3618b2d8d12 0x9be13a826f0441 0x2cc62ac8657118d) (w 0x2cce0e681c90561 0x2c72598c5551661 0xd9259ac5ff05d6 0x173415a4b3795b6)) (q (w 0x55e0ab80d29673 0x11a259dc94310f1 0x17dc55a4b3d87b6 0x4c00786e4967f) (w 0x23741604b41917a 0x2ec1df4b438d9a 0x2d1e1e185d0968b 0xaca1e1c5570785))) (q (q (w 0x199c4654a919522 0x95c1294b49907a 0x2d3655389911697 0x23c255fcabf1231) (w 0x35c15e4b17962e 0x1c461858710969f 0x26ba5a8c44b0781 0x15e432c49af8aee)) (q (w 0x158c25888ee96a7 0x15e41be865896ab 0x2d662fd861696af 0x191c5488af10561) (w 0x81a548c5c30b8e 0xdfc3304af18d7a 0x98e1318af496b7 0x176c1e3855d0a11)))) (q (q (q (w 0x157620683cc878f 0x7de1ea81f70a2d 0xaf21eac4d508c5 0x7da57ac0dd06ba) (w 0x15bc28a41f78bee 0x149c165852896bb 0xc6431d42cb8bf6 0x2d8621183de96bf)) (q (w 0x241df4b638a3e 0x115425284990132 0x51a5b2c04d089e 0x8c03a4b67813e) (w 0x196203ac08f0122 0x11525b4c5fb04a6 0xcd45024b6b8bc6 0x17a415c4a0586ca))) (q (q (w 0x2db630389c08573 0x24525b7c4ef0c91 0x129c2284b718c02 0xdac303875c96e7) (w 0x29ac1378a8c8ebb 0x2992546ca2d065a 0x195a5bac6030ae6 0x1141ef4b7796c6)) (q (w 0x2dee07a891696f3 0x2df616b80430249 0x24625bfc0fb08cd 0x15e453583a90b16) (w 0x17c0944b819382 0x3ec4b384689707 0x2e1621083de92cf 0x3c40934b8788ce)))))) (q (q (q (q (q (w 0xeaa5c4c05d033e 0x2a525c5ca4906ca 0xcc0f24a919522 0x48c0208128952b) (w 0x2e3e4de81e4971b 0x18625c8c5eb0565 0x260c2944b938bfa 0x110c23449838a4e)) (q (w 0x15fc5378308972b 0x12c0ff41f983f2 0xcfc25a88fa94df 0x2e662fd8a98972f) (w 0x7fa5cdc9bd1529 0x129c3254b9d8496 0x28c60dc8a30973f 0xafa5d0c1051729))) (q (q (w 0x114a5d1c1c3038a 0x178c5d2c44f0062 0xacc14889b6974f 0x2ae42294ba9855e) (w 0x2eb623b88489757 0x2e9c5d7c09b0765 0x122c24785e308a6 0x17ec4344bb1908a)) (q (w 0x2ed62bc865c9767 0x21125d7c0c5175d 0x114a5dbc7f70bd6 0x6dc27b4bb9975e) (w 0x218423d884d1777 0x2ef6246848b1762 0x29740d3809f020d 0x122c246848f09ee)))) (q (q (q (w 0x2efc23c8848977f 0x21844348bbd0eb6 0xc40684bbf9762 0x123c229844f0136) (w 0x16e422940318916 0xecc08380cb08ce 0x123424781390276 0x2132018c0310916)) (q (w 0x2ef43ad8bbf08fe 0x142209ccbb110c2 0x1c9c422413b848a 0x4ec30842458916) (w 0x91612288648277 0x2ee6245848f1771 0x119a5dec43b09f1 0x215c160884901ae))) (q (q (w 0x1e843628bbf86ba 0x1d6c3088b7b0e2e 0x11d4240853d1092 0x19942ea85f310a2) (w 0x123c14185b910c2 0x20b41228813091a 0x4e65db8bb10272 0xc2122cbb91089)) (q (w 0x11e442488451756 0x123c09c82450eb6 0xc65d888610916 0xc409cc47b1099) (w 0x2c52018cbb110c2 0x189c42c87c5176a 0x2eae29f850c848b 0x2ec630185730cad))))) (q (q (q (q (w 0x196a568cad10dc5 0x23ca5dbc3070606 0x132c4344bb98886 0x1c5c3628bbf1783) (w 0x1e84332853d0c22 0xa0c5bd886510a2 0x1fdc2dc85d30bce 0x110c5d7891b08a6)) (q (w 0x1cc47245d38be6 0xecc0a0800900e7 0x68c0a048e590b2 0x174c4224bbf835a) (w 0xedc568845e8ba7 0x11d44244ad18772 0x23922e9c5d31787 0x174c41648e58026))) (q (q (w 0x23922e9c8130272 0x13f453e84d3086a 0x1972472c85909ee 0x2f1e2bb8bc5899e) (w 0x5040a180130606 0x219425388449793 0x4c00483b29797 0x101c5e7c431179b)) (q (w 0x12a45e44bd190b2 0x21644b98845094a 0x4e42e98bd110d2 0x2f2a2e9c85d0062) (w 0x107c0bd4bc98baa 0xcdc0a24bcb89f6 0x173c3274bd185fe 0x2f445e9c2b31752)))) (q (q (q (w 0x2f4617485eb175e 0x50c5eac1a10245 0x28415980bf05fe 0x17ac1748bd1013e) (w 0x6840a040bf975e 0x18242344bd18356 0xed40ec8baa97af 0x18425d5c5d90776)) (q (w 0x129c09c4bd98e1a 0xa74308863310ca 0x1bb434287050e1a 0x7645d586f30dd6) (w 0xeec1dc854310a2 0x1fdc2ec82830be6 0x204c0188845017e 0x2eac42846338ba6))) (q (q (w 0x2fc3fb870d0dda 0x2eae09a87808e0b 0x2ad61dd83b71569 0x174c01887051089) (w 0x213447288688e0b 0x150c308866310ba 0x110c22985e710ca 0x204c2f98031175e)) (q (w 0x239642287050c66 0x198c422894710c9 0x26c05185430c22 0x23940db8bd1109a) (w 0x174c40985f30062 0x2f3a319c7050c66 0x18cc5e14705886a 0x211405f87f68c67))))))) (q (q (q (q (q (q (w 0xc42e986330bb2 0x174e269865c817f 0x2fc319c4810eb5 0x15dc270865c817f) (w 0x179c25a864c91cb 0x26c06583b28c9b 0x251e5d587a08137 0x225d5c5e714d1)) (q (w 0xbfc5258abf09c2 0x5140a082130432 0x17ec2f088590f8a 0x2d5c42e4bcf8c4e) (w 0x192417f8333028e 0x17ec3138bcf096a 0xecc2f088590f8a 0x13045684b5790d2))) (q (q (w 0xed44ce44c181ce 0x1b64379499d8776 0x2f3e31388688db3 0x17ec313837d1419) (w 0xc45ab884497a3 0x13ea5abc0bf10c2 0x1a143794bdb8866 0x21225efc2a117bb)) (q (w 0x10842344be188e6 0x21242ff8be388ce 0x2f9e23e875a97cb 0x119a5f4c47d1099) (w 0xbb41594beb8bfe 0x2d642a28b4697db 0x2164434885d0bf6 0x64c4a34b478bc2)))) (q (q (q (w 0x28c5a349478312 0x1a540a540a18142 0x17e42604695853e 0x2d1e258893a8983) (w 0x2825f7c2ef1261 0x1a7410540a1979e 0x2fc62a2885c979f 0x29a25a3c5e1168d)) (q (w 0x2845ab4bf38bc2 0x1a52050c0bf10c2 0xa0c2ee83250156 0x2d5e20584548d2b) (w 0x178c2218af91275 0x2d5e5ab845297eb 0x2f8257ccaf908a5 0x1a543fb8ab917ea))) (q (q (w 0x63c43284970256 0x21220c7c781109a 0x2ebc5fa869588de 0x63e426818f0eb6) (w 0x21a255cc4430d29 0x2f7414e4baf92de 0xa0c18c81d9124e 0xbbc176882d0fee)) (q (w 0xa442881290bb6 0x2ae4229845502a6 0x219440983bb076a 0x2fc43085e30142) (w 0x21a255cc3b30136 0xa641784be196b2 0x63c55c8be697eb 0x218440980310142))))) (q (q (q (q (w 0x236a55cc84d017e 0x136c5f54bf787ae 0xd742608be497f3 0x48c177882d128e) (w 0x27c095847d0eb6 0x2d5c0a980130146 0x28c09a87a108a6 0x178c0c7809b1572)) (q (w 0x2184018881310b2 0x26e42680a1017e 0x54e2fb853b1569 0xe520c7cb430725) (w 0x17945f644c184d2 0x26e04d8844928f 0x29ca382c8590e09 0x6b40a182130606))) (q (q (w 0x1f1438284fb12e6 0xbbc30f4ab990ba 0x2ae62fd8ab89687 0x17e44c54be590d2) (w 0x21241ae80e711d6 0xedc26984cb0f42 0x262e43484bf0772 0x2f9617687f717ca)) (q (w 0x2fc4308ab90135 0x1fda55cc8690062 0x21a44b785e51316 0xc44098be51572) (w 0x2ae605f88610136 0xbbc2fd86dd1089 0x218455c882d10d2 0x151430b4ab9817e)))) (q (q (q (w 0x178c4224be58bfa 0x21a42fd8bed8c2e 0x21725fdc0bf10c2 0x12a449d4bfd8ae6) (w 0x2ac42287810bc6 0x12a45d24bff814e 0x297404f83b3028a 0x7645ef43b38886)) (q (w 0x21245ff8851133a 0x17745fd852f08ee 0x219440987f70506 0x26c55c875b0142) (w 0x2112050c0bf10c2 0x17ec2658bb70766 0x21a40508bad0bca 0x218404d8ab90eb6))) (q (q (w 0x13ea018c031017e 0x10ec3d0809b834a 0x9a4362873915ea 0x7c458485470df6) (w 0x14bc1db8511156a 0x110c42240a190a2 0x21541ed8463017f 0x132c2ff805b0142)) (q (w 0x196c1b881468767 0x26765db85cb0892 0x267452e8101162d 0x204c26583b3105a) (w 0x4342ff80310016 0x118c02684668767 0x2fa41d98868933b 0x5141e189de8767)))))) (q (q (q (q (q (w 0xf640078b570182 0x2674234848d07b6 0x3e442285e30886 0x2c42c83b30eb6) (w 0x11921d9c5ff0062 0x2c5e0808ab987b2 0x2f7e2ff84431339 0xece1d985ff17d9)) (q (w 0x2f825f4c5ff0c2d 0x12c2344bfb8b7a 0x17fc5fe852697ff 0x21a45f88bfb07b6) (w 0x204c1d985f710aa 0x10d442e43b38062 0x3c218885c97e3 0x67427b84fb095a))) (q (q (w 0x2edc0058859028a 0x5ac27b4bfb8bfa 0x2fec248848b0cb6 0x6c41bf416b8bfa) (w 0x195c32d84f70afe 0x51c09f84910916 0xc40058bb702d6 0xd74416416b8bfa)) (q (w 0x17e40be81b115a2 0x61c0b2449181ce 0x9fc1d6416586ba 0x10dc39c8165105a) (w 0x15cc34c849109fa 0xc0c22f86590dc6 0x84c10c82ff060e 0x51c0a084ad01ce)))) (q (q (q (w 0x1234269885b0f42 0xee442c83b7097e 0x17f42fc800b0256 0x2124018881302d6) (w 0x11bc426412b8766 0x4ae1d988490256 0x21a20b2c19d09ed 0x158c1e6412b8256)) (q (w 0x106c21a800e82d7 0x67627b84fd091a 0x2c5df80f102f5 0xede23b875a84ff) (w 0x134403f830304fe 0x12a40078141028a 0x21642458845094a 0x21720a0c84d0016))) (q (q (w 0x11dc3ad81a3033a 0xc0c5b4427f90b2 0x51c2738219060e 0x13f40ce848d0836) (w 0x29ca0cec00b09ee 0xc0c21f88690bf6 0x123409f84f50426 0x6b40da83f707e2)) (q (w 0x6741db87c5177e 0x2c42c814104fe 0x196a0a0c849109a 0x17ec0cec6571696) (w 0xecc0a0803084ff 0xecc34a412b8256 0x177414f412b8256 0x3044ea41418506))))) (q (q (q (q (w 0xece22183078bce 0xede095847b10c1 0x1922248c5770cb9 0x297443446958b96) (w 0x170c2e5899c8e73 0x2d2e521864a95a3 0xa7a5b4c0f91785 0x110c39c4bbf8506)) (q (w 0x2da423a8849108a 0x4ac43084810eb6 0xc61db884d0062 0x1c12095c48d12e9) (w 0x131443443b7801e 0x1c16221891a891b 0x1ce623a88451092 0x2cc148844b0149))) (q (q (w 0x132c27a429181de 0x1ce639c863292eb 0x2f325b4c44708a5 0x21641db4bcd801e) (w 0x126442243b78862 0x2ff620383b697f7 0x21125e6c8591799 0x28945e14c01894a)) (q (w 0x30045e1cbfb179a 0x6dc3194c038e72 0x9342ce46339806 0xcc42bb82451807) (w 0x126c5548bcd132a 0x199443288690bd2 0x1c2c28486110ab6 0x1f1437b89630dda)))) (q (q (q (w 0x2f241dd83b510b2 0x91627784f310a2 0x18245e683d708c5 0x211442484990886) (w 0x91455a885508ea 0x214429f85f309de 0x18cc4168c011786 0x25aa122c7391026)) (q (w 0x91442e44f38986 0x18ce2f38b96848b 0x1ce6262862d0925 0x2114018844510d2) (w 0x106c20e865c90b3 0x2aa6222873892d7 0x217255acbc11091 0x132456b4b9797fa))) (q (q (w 0x212456bc3d70886 0x2f3429b847510aa 0x1afa5e0c4a50932 0x35c16086230b6e) (w 0x181452e83550cae 0xee422184c90cba 0x19944ae43b98776 0x25cc0db87a1105a)) (q (w 0x13ec42484790eb6 0x21a42bb83b9099e 0x1e04192885d1782 0x12a42528865179a) (w 0xa0c2f984a70932 0x2e5a1dcc8450bb2 0xee61dc88450932 0x2ad22dbc4cf10d1))))))))) (q (q (q (q (q (q (q (q (w 0x172c322478188ea 0x179c2028409089e 0x10d455483b68f43 0x1e0427a886910ba) (w 0x9143fb83b90062 0x13ea018c8451026 0x300427a4245836e 0x1e060d184e68773)) (q (w 0xbb4432c5e5175d 0x6dc4c5882c9553 0x300455487f709fa 0x132c5d643b98772) (w 0x1d6c60084f510d2 0x204c01888610772 0x15140a988548773 0x26e269809a9317))) (q (q (w 0x2ad62fe854517d9 0x123624685b71799 0x2f842fb805b0141 0xbb4175875b105a) (w 0x259449340a18bca 0x2843fb885102a6 0x21541dd83b5091a 0x21841dc885d156a)) (q (w 0x1fda050c8130062 0x1bdc376892710ca 0x2154050885102a6 0xeec1da885d156a) (w 0xc601888611026 0x2672050cbfb10b1 0xedc42e41538892 0xc45f880310142)))) (q (q (q (w 0x28618c829c8063 0x1fda1dbc9630a2d 0x1bdc37689271552 0x21441dd88131316) (w 0x24ea1dac3b510ba 0x2fb21dcc5e30182 0x18621dacbb3076a 0x2f9a1ddc5e505d6)) (q (w 0xed6018884d076a 0x4e2246c1930725 0xc61da88610062 0x24ea1dac3df08c5) (w 0xd5416d45b7818e 0x20b622484669027 0x2df2428c6271411 0x183416d485581ee))) (q (q (w 0x2176123857090b3 0x2972432c36b05a1 0x212443480fb017e 0x129c2f3844e817f) (w 0x262e25388ee92cb 0x2aa606385eb0569 0x1834021804512cd 0xc423a80be92cf)) (q (w 0xfc427240bf8272 0x21142f18bae8273 0xc405f886105ce 0x180417389d0817f) (w 0x2df65cd8aa8956b 0x1aba5cbc60d13b9 0xb9c48a46af8c0e 0x2eb626586569737))))) (q (q (q (q (w 0x26ba57dc4cf15f5 0x1b224d7c3ed0862 0x21dc00780090026 0x4de1bb8136975f) (w 0x2ece05980c30d91 0x119423383db16a1 0x2f43644b518c12 0x180c29340b18162)) (q (w 0x14ac30483dc9783 0x33415a4bc38a52 0x2f262f1828d05c2 0xb024c7c195131d) (w 0x1c1a2d3c5a70b46 0x1dac004800f0026 0x126c22484f2979b 0x2f86181814489e7))) (q (q (w 0x8825b6c94f16d9 0x1924322823b05f6 0x22f40048b4097cf 0x211e423829e9683) (w 0xf56302844907a9 0x11925f6cbe102ed 0x3a45624bf181f6 0x2b16354867b01d3)) (q (w 0xc8c14e82290c81 0xd2a5fdc8df1296 0x1fba1a5c20f0432 0x7140504bfd8bf6) (w 0x1fba600c5dd0382 0x180458e4c0592de 0x15143f14b1d85c2 0x30262a087d4980f)))) (q (q (q (w 0x1f221dbc3b70d99 0x302e17086010dba 0x70c2fa83d30a2d 0x3ec2344c0d838e) (w 0xc7c0c089be981f 0x2fc62658bf09823 0x1ab2567c55b159d 0x1f42609c0b30186)) (q (w 0x24260ac7ef0996 0x48a048c43b036a 0x31c48d846709de 0x1f2416f80fb0886) (w 0x11ec24087d10ea2 0x305e60587e70c1a 0x1f9c60b84750f99 0x243564c0b9816))) (q (q (w 0x49a42dc85b0026 0x129c2db4c1792ce 0x132c54c45b78bd2 0x1fbc1aa8c198c0a) (w 0x1f2260dc5f31746 0x173c15a4c1d8b6e 0x6fc47e87c8983f 0x134c4af48fd8bd2)) (q (w 0x1fbc3cb87c912bf 0x70c34d88dd1292 0x3c00986ac9843 0x104c2438c238012) (w 0x24c27d84fd0852 0x1ccc0da843b0122 0x1f8c028825d04d2 0x1f746108ae51542)))))) (q (q (q (q (q (w 0xba43f387bf0a86 0x30743e688fd05da 0x1d42048cc0b0f76 0x307604888fd8902) (w 0x1fbc2fd89070f91 0x156c2d18acc9843 0x26541aa89191746 0x1fbc2698bd11732)) (q (w 0x1f740df8af50f2e 0x30743f385e9038e 0x1a6c46e869d0dda 0x70c604805b040e) (w 0x1eec04887510382 0x37c16145a39816 0x24c43e685f9159b 0x23742d187bf05d6))) (q (q (w 0x70c02d82070d36 0x302c3dd81c1038a 0x1f9c04887510bd2 0x1d42048cc09183a) (w 0x1c4a2d1c2ed08fa 0x37c16186c10d42 0x2f460e081c50386 0x30762a28c0d0fb1)) (q (w 0x1f442d185e91809 0x180c4e045a38122 0x1f42613c573184b 0x1f9c0488c2988f6) (w 0x11ec3f340918b46 0x179417689308b47 0x1f6460386169857 0x302c3dd85ed0bee)))) (q (q (q (w 0x301c5f44c2d8bca 0xf445234c078bca 0xb0c28b80d70fde 0x7140e188dd12c6) (w 0x1a6c3894c2f838e 0x1f6430b852f185e 0x1eec0e081c3180e 0x17fc61685e51816)) (q (w 0x1f42389c2ed0ea2 0xbb43a8871308fa 0x1c4c4a187c88e27 0x301e2f28c048e27) (w 0x1a84610852f15cd 0x1d4406f82c30d82 0x7140e18c0705da 0x1f346168c0b0f76))) (q (q (w 0xbb436e40df8e26 0x7140e18acc8e27 0x27465fe89d0959b 0x15bc2b9851b0fb1) (w 0x301e23887e68a37 0x37c610c4750fcd 0x2d765ae865c985b 0x30c606f88fd0fcd)) (q (w 0x17cc3088c2f0e15 0x2443f586650baa 0x302c3dd80df0fce 0x1f9c29c8c2d0f9a) (w 0x1f9c3ec8c2901be 0x30a43f34c2f81be 0x110c3e44c3381be 0x30bc3048b7b186b))))) (q (q (q (q (w 0x30cc6188c2d0f9a 0x1c2c2a18610985f 0x1e5c1ae8ba311ba 0x1eec2f98665185e) (w 0x37c3f385d51816 0x2bba617c0910fd6 0x1f8c0db8a050996 0x304c23d87d10fde)) (q (w 0x1f9c3ee81bf07b6 0x30bc3df82e901be 0x11ec60a84629827 0x304c30480df0fce) (w 0x37c3f388fd186a 0x304c61687cc9827 0x14ac20c8bc29827 0x37c24087e68a57))) (q (q (w 0x26e41b28a1c9787 0x6dc50ecb8b1492 0x1f8c33187ef0fa2 0x17cc3ee81bf0c22) (w 0x1fac2ea8c0b0f76 0x1f643ea85310122 0xba406f87e71826 0x30bc3df8bc30ea2)) (q (w 0x1d4451f87c89717 0x1bb428683c51786 0x1fac2ea81c10e1a 0x14c40e38b8b0122) (w 0x1f9c60987d90faa 0xf4c3e6409181be 0x1c2c4b185170122 0x1f643ea85311716)))) (q (q (q (w 0x37c3f385f31826 0x71c0e18c0b0f76 0x37e2f18c048123 0xbbc6104b8b9842) (w 0x30043df8b8b1787 0x2443db894b0f92 0x24460087b69717 0x302e23c87e6980b)) (q (w 0x2e2c3a887c901be 0x37c1728c0a81bf 0x2e2c3a88c050f7e 0x30245e840df9296) (w 0x2e2c3a880df0f76 0x1a746048ae681bf 0x14bc60e4b8b81be 0x178c3f18bd196b2))) (q (q (w 0x1f2404887ef05e6 0x1d445e180df0dee 0xb9c6104bc39716 0x2e2e5c587511786) (w 0x2f0e3f18bd10fdd 0x1bdc60689f70fb1 0x1f9c2f18b8b01be 0x37e3f187c908ea)) (q (w 0x1f9c06f852f13a1 0x37e3e48b8b08ea 0x1fba4e8c5730595 0xc2c4ac490f921e) (w 0x27de1738b7092b3 0x185a5c5c4b50eed 0x1fac3e485e717fa 0x29c1a94bd181be))))))) (q (q (q (q (q (q (w 0x37c5cd87ea86a7 0x1bd446c4b9b8c02 0x1f8c2a287d915ce 0x2f4429781c30faa) (w 0x192a5cdcb9b0ea2 0x156c055830b1716 0x2e2e28582a1053a 0x1e5c09081a10f7d)) (q (w 0x39c0288389014e 0x2a84150829d01ae 0x1a145d182c315ca 0x7140e186c50d46) (w 0x14bc04887b70382 0x2ff65e88b9b0f76 0x37c3f585e71785 0x177c5fe86fb0f92))) (q (q (w 0x2e2a5e1c0910f6e 0x2b3435f894b0dda 0x7142ef8bc30ea2 0x2443db81c70382) (w 0x1fac5cd87bb0f92 0x1f545e8852f01be 0x2e2e25a8648959b 0x1fbc238895f0fa1)) (q (w 0x1f9c3e480df0fd6 0xb0c0738797159a 0x29aa4afc1c50386 0x309c3f74b9b8af2) (w 0x2f4623887d09787 0x29a24afc95f0ea1 0x1a562f384a70d2a 0xa74053830b17a2)))) (q (q (q (w 0x257c35f894b0b06 0x1fac3e481c1038a 0x2b343f385d901be 0x2e024afc0910f6e) (w 0x1fbc3f1860706d6 0x301a534c7bf05c6 0x19a45344bd1959a 0x13f2534c7dd037e)) (q (w 0x6dc5dd8bfd8836 0x10343df800f180f 0x1ab43bb8965062e 0x30405a85cb0c52) (w 0x1a545cf8649018a 0x2443db87dd0616 0x216a356c4a70bce 0x1f8a42dc4c50fba))) (q (q (w 0x2a64213885b0ac6 0x23bc11d894f16da 0x1f740df860711f6 0x1fbc42dc4a70bce) (w 0x37c3f58bd10fa2 0x11e44af87bb0f92 0xb2a06fcacd0fce 0x15142b986190b7a)) (q (w 0x1f642f687e30c33 0x17c43f387ef0bea 0x15145ac495f81be 0x1fbc2fa87d90fc6) (w 0x2b3606f85f10fce 0x185416585730fc5 0x1f9c4af8acd0b7a 0x17d42f887d90fde))))) (q (q (q (q (w 0x15144e840df81be 0x257e2f187c88597 0xb9c28b85f70f75 0x2b9c286875107ca) (w 0x258c35086f1040e 0x7040e186b10d6e 0x2443db85df038e 0x29c4ea877693a3)) (q (w 0xa7415087eb062e 0x1f642ef89d11802 0x15b429785450faa 0x1edc0e081c51286) (w 0x1f24221895f0122 0x1e0a4afc0df0f9a 0x2daa3c1c5bf0b82 0x26ec15083c5014e))) (q (q (w 0x1f6402d85df13a2 0x14bc2a287510faa 0x178c4a1856d17de 0x257c3df87c90886) (w 0x2443db81c1038a 0x25da3eac0df0f9a 0xbbc48a495f814e 0x1f563ea87e292ef)) (q (w 0x1f224ddc36705a1 0x1f7461149d18bce 0x1eec2f982c293ab 0x7140e180d701f6) (w 0x1f543f380df0f9a 0x1fbc42d87c8959b 0x1ab43e4485b8f76 0x17640e086ad853a)))) (q (q (q (w 0x2443db87d50fce 0x1444c34ae7838a 0x1a8c3428ae50542 0x17bc29c86110e2e) (w 0x17640e081c50fb2 0x1f4453480910f6e 0xb8c3f18a8d036e 0x1f543f387dd037e)) (q (w 0x243e3f1890f13a2 0x81a4c3c3551785 0x1b0409286a100a2 0x261c486899b014e) (w 0x2443db81c10386 0x2b963ea87e70be6 0x4843f783a1184d 0x1b04350820700a2))) (q (q (w 0x2e8a5e1c1c10386 0x1f9c2f98bc3130e 0x2432572cae50faa 0x302457280a7130e) (w 0x2443db81c10386 0x1f9c48787bb0fc6 0x158c48c49878faa 0x15dc26a8a6b13aa)) (q (w 0x6fc4e08aa70af2 0x2b9606f87cd0fba 0x1f341aa87ef0c0a 0x2b3c2cc4ba381be) (w 0x2a8428a825d0ade 0x1b0437686a10df2 0x14e45d1899b0d7e 0x1eec2f989870fb2)))))) (q (q (q (q (q (w 0x17640e381c3121e 0x2443db87d50fce 0x1f22487c7e313a2 0xc5c4c3c7770766) (w 0x1afc4a58aa1853a 0x7140e185f31336 0x176406f87cd0382 0x2443db87d50fce)) (q (w 0x7040e28aa09747 0x1f9c2ec80df0f9a 0x2a8604887b70faa 0xc1c3bb83170919) (w 0x2443db87c90886 0x288a246c0df0f9a 0x1ccc3cb8bc38876 0xe4c0be81910302))) (q (q (w 0x1f3404887b7062e 0x12343e8898701be 0x1f34550894b0d9e 0x1f8c48787bf01be) (w 0x2f9c20389d4891b 0x13544d5837909b6 0x15cc6138b6d0cae 0x17bc3f787d90c4e)) (q (w 0x1f543f387dd037e 0x1cce06f87cd0c1a 0xf4432b89630a35 0x2b9c52384cb0d62) (w 0x29a43f787d10c4e 0x1eec3068733091a 0x1f340e381c31746 0x27443ea87e701be)))) (q (q (q (w 0x71e48787bf0fc6 0x158c32284b10f91 0x189c26d84d513aa 0x27443f780df0f9a) (w 0x2a9c3f7448d8fc6 0x1f340e38355091a 0x252c35641c781be 0x1f543f385d90382)) (q (w 0x30a40e280910f6e 0x2b92246c7d50fce 0x1efc3f7860515ba 0x1f343ee81bf0cd2) (w 0x146e3ea87e701be 0x71c566848d0d7d 0x71e3ea87e711fa 0x1682246c5650c95))) (q (q (w 0x1f9a2d0c563086a 0x2d2a356c7d508fe 0x30d423347338956 0x37c3e6860d01f6) (w 0x1fbc1aa8aa68f2f 0x184438b86c51336 0x37c3e681c30cd2 0x1edc0e3852f0bb2)) (q (w 0x1f543f385f30122 0x172c56786468387 0xa744e884670616 0x1b1434286ed159a) (w 0x7040e287170e1a 0x1f9c2ec80df0f9a 0x14bc04887b70faa 0xcf428d490f838e))))) (q (q (q (q (w 0x1f243f785e7160e 0x1f740df890f0c22 0x1edc3ea87e70bb2 0x1f8c0e3852f0122) (w 0x6fc30287ee837f 0x1eec2f981c30f7e 0x1f9c06f87cd0f2e 0x13ea0dfc7d10faa)) (q (w 0x71e0da81c38876 0x2894255849b13a9 0x1f340df87e309ee 0x306c42d451b81be) (w 0x37c3e686b111ba 0xa740df87d50fce 0x6b43df8777062e 0x7140df851b036e))) (q (q (w 0x1f543f385d90382 0x2eaa0dfc0910f6e 0x1c9c4ea41c18886 0x129c27a87a10862) (w 0x1ab43e887c90fc6 0x168a0dfc1bf0ea2 0x6fc60a81c58faa 0x6fe06f87cd0fd6)) (q (w 0x17642f785370c21 0x1c3404887b70cca 0x1f543f38c051296 0x2b343a84091837e) (w 0x15cc470848114ba 0x2443ec87ef0996 0x1ac446e80df0f9a 0x6fc3ea87e7180a)))) (q (q (q (w 0x1142048c1c50fa2 0x146e0ae81bf95a6 0x54c32b857307bd 0x10d44ea862d07aa) (w 0x132c30284fb144a 0x1f443f780df0f9a 0x6dc47e40df838a 0x1f9c0e287d101be)) (q (w 0x1f8c04887bf0faa 0x2fe05f875a8123 0x24ea06fc5e11231 0x110c5f541c58bc6) (w 0x1ab60638bb28b47 0x18623a8c5fb1229 0x14c453346198c06 0x1dde3018b228eb7))) (q (q (w 0x2fe23cbc5fd1305 0x101c3d047b78886 0x1eee2ff89168f43 0x2b023dfc60d1741) (w 0x127c39347c98bd6 0x1f362fc88568e4f 0x1fe23e8c5df1029 0x189c47147d58302)) (q (w 0x1f762f58b108fb3 0x98a3f1c627157d 0xfe44d74263830e 0x1fae16e8a148fcf) (w 0x23fa3f7c5f3127d 0x18145a647f98326 0x215e2dc8a90902b 0x7e242dc5e91535)))))))) (q (q (q (q (q (q (q (w 0x17644f441f98c16 0x23f62f9895c91c7 0x2c523e0c5df0f81 0x176c2a748ff8bd2) (w 0x141631b85048a9f 0x1f7231bc535153d 0x17643f747dd888e 0x7e61bc81f88fdf)) (q (w 0x55a487c6051625 0x14320abc0030016 0x245e28081d90bbe 0x172c11c8a9508ad) (w 0xd144a08aeb0c96 0x24fe2f384b5019a 0x140a4a0c05b1325 0x133c32b495d882a))) (q (q (w 0x260e2dd85b90afa 0xbdc04a803b0d75 0x814150829d0486 0x1a8c342899b0586) (w 0x7c42fb82830d8a 0x89414e46bb8122 0x1a8c34286bb040a 0x812112c1f10506)) (q (w 0x14d412082491656 0x90631b81f10bee 0x7c01d80950cf5 0x2374150850d0586) (w 0x1a7434d894b0dda 0xaec01882830bbe 0x14d40ec85f70a02 0xa8201dc09103e2)))) (q (q (q (w 0xa0c34282250032 0x143204ac2bb0062 0x89604a86f307ca 0x177c354803b040e) (w 0x17dc0f885350a2e 0x76414182410a02 0xee04886370a9a 0x18dc2a685df0449)) (q (w 0x7c429a8517040e 0xa82112c5010bee 0xf0c2e8424183be 0xf96206864a8493) (w 0x129c06782a9079a 0x11f441a8bf312ca 0x30ac22189430eb2 0x2df4327454d9066))) (q (q (w 0x31c30d85c50b8e 0x11dc3ac46bb85da 0x1784418854d0d76 0x261e5ee850c8a9b) (w 0x14524c9c5df0542 0x2d5c5584515936a 0x17c42fa88b4935f 0x14041e98512936b)) (q (w 0x15941a1864a8a27 0x275626581c693a3 0x27a607c80ef0dbd 0x356005800301a9) (w 0x17e446c8b250585 0x299e0678b44942b 0x29a6071828b0585 0x48a548c0c31705))))) (q (q (q (q (w 0x2aa254dc0ef0166 0x2a7e06385eb171e 0x20aa550c1b70251 0x17cc40c4ab18be6) (w 0x17e44464abf8be2 0x13da560cabf104e 0x132c2364acd97fa 0x12b427c4acf8c0a)) (q (w 0x1bb43e04ad3886a 0x104022846495bb 0x10dc219800895cb 0x24162ff890495cf) (w 0x75a098c0910261 0x24454b41d78122 0x19be048866e952f 0x19ca000c0910001))) (q (q (w 0x24433e46738122 0x19d604886748cfb 0x1aa233dc0910cf5 0x24435546a98122) (w 0x1a9e04886a68d57 0x832575c09115f9 0x244423420d8122 0x2460488ac4908f)) (q (w 0x2452562c48709c5 0x121c2724afd8bfe 0x2c4e33d86a89623 0x264258ac1d91105) (w 0x17f445c4b238bf6 0x3c38c4b2b8bf6 0x2d1644c80130012 0xdc43ab88eb0e9d)))) (q (q (q (w 0x119a5a5c35506d6 0x2d36225860d01fe 0xa821f2c40b07c9 0x1d5c1418b7d83b2) (w 0x2e0e3b7875905ca 0x21ea5c7cb9b1381 0x17bc45c4b9b8902 0x2e8e05587849743)) (q (w 0x5125d9c1b709f9 0x2e5a051c0a3091e 0x1ac044414581f6 0x10fa044c05f04da) (w 0x9b620c83df0ae6 0x123e10782190691 0xd74160891d11a9 0x2f4623a886c972f))) (q (q (w 0x178c5c985451179 0x21da5c9c39f10ee 0x7ec2964beb8bc6 0x2fce526882283f7) (w 0x2e4c5fcc47b1181 0xff41f983f9168a 0x300623a888897fb 0x231c3018b310996)) (q (w 0x2e4e5c988c117fa 0x82a5fec1d91149 0x2e345e94c0583b2 0xe7c43b85eb018e) (w 0x24321cdc39b0746 0x2e3405381f117fa 0xe8c1cf835517e6 0xe6c4038b931162)))))) (q (q (q (q (q (w 0x49c04c8128921b 0x1a84104805117a7 0x208c0f8899b0d82 0x24343528539149a) (w 0xe7c1aa825d0bde 0x201c5c988b10746 0x1af4104490d8736 0x97402881f11336)) (q (w 0x21da35ec5f70a5e 0xe142fd8c098dba 0x49c5e986a501e2 0x87c10d82bb0d7a) (w 0x2e4c45883a306aa 0x230430f839b100e 0x1a921c2c39f121a 0x7fa352c0ed01ee))) (q (q (w 0x1a9409382d70086 0x208c300861b0b82 0x86c48688c1070a 0xe165c983a3073e) (w 0x14bc352cbfd0409 0x1b0435081f104ba 0x35c2fb82830582 0x14e435246bd9452)) (q (w 0x1a8435e861f1182 0x17dc0f882c10d82 0x35c52688230506 0xd5412e83851452) (w 0x2e4c45883a3073e 0x266a1c2c39b100e 0x37415e439b83e2 0x12045e643a383e2)))) (q (q (q (w 0xfcc1fc83fd070a 0xfce2fb8bf2870b 0x1a965f5896f118d 0xe161c288c1073e) (w 0x17fc5ef84430769 0x24362fd86588d7b 0x230432c86051801 0x15642aa8385121a)) (q (w 0x24360f88208870b 0x29361698a6f05a9 0x231a36cc6d90a15 0x261414e4385870a) (w 0x177c0ec82830416 0x2e4e301865894df 0x28625f5c0a70fdd 0x27544634a198096))) (q (q (w 0x86c10a827b04fa 0x11ec4448899070a 0x2fce240876b08ea 0x2ff607780b50249) (w 0x165a600cbf31181 0x1e5c44c8c0b8876 0x300413d827d0a8a 0x154c10d8555042a)) (q (w 0x302a2abc3850aae 0x2a7a600c5530aaa 0x259254fc28d05be 0x110c5d24c0b8886) (w 0x142a606c4a70bce 0x2eb2113c2270456 0x2eb62aa85590c0a 0x2a5a488c9110721))))) (q (q (q (q (w 0xed2143c285050e 0x3ec2714c13933a 0x30561fe83f901e6 0x9f4600847b1131) (w 0xe1410d821504f6 0x137c237888884fb 0xe1410f821b06fe 0x17ec48388769803)) (q (w 0x9f6463827d1182 0xb5c27185c11261 0xfe4173837b182a 0x17ec32b865907fa) (w 0x13a460085550ab2 0x15642fd86570cb2 0x27ec4034c158aaa 0xdec10584e303b2))) (q (q (w 0xfe43688c010d3e 0x2294274825d07fa 0x37c46143f980b6 0xe3c1ca830b0cce) (w 0x9742a9819507f2 0x6561aa83851076 0x195c0ca8c150ed5 0x15542ac85fb0cb2)) (q (w 0x6565fc827d0a5e 0xe56303837b1419 0x1daa1fccae1057d 0xdfc60482e708ee) (w 0x17ec32c865709a6 0x2eb44448bf31182 0x15542ac81951132 0x6561c2821f0436)))) (q (q (q (w 0x11921c2c0fb05a1 0xc6451c43fd81ea 0x27ee2a985590616 0x28362348b790241) (w 0x1efa0cac195118d 0x28e60ff81fd009e 0x1c02570c04f17fd 0xf7a2b8c5710d56)) (q (w 0xb9c36e4bf9809e 0x1bec35189ed0ed6 0x229451c888911b2 0x97443b827d0a5e) (w 0x7f430081e91162 0x23042ab81950436 0x166445e419597e6 0x7f60ca85530aaa))) (q (q (w 0x21da10dc0c10245 0x1dac1768349096a 0xe64276889908fa 0x87c10a89190c8a) (w 0x231c32c8b310c2a 0x15542ce85590c26 0x22f40ca85530d4a 0x7c4578419583fa)) (q (w 0x208c1cd81d900b6 0xb941f988070ed6 0x1a9429782eb05de 0x22942a288b106aa) (w 0x222210ac1fd117a 0x11f444c8bad08ee 0x242c14e421f918e 0x27ec141839b04fb))))))) (q (q (q (q (q (q (w 0x208c40385f703b2 0x87c3b582e705da 0x230c2ed82151076 0x151445888a5032a) (w 0x19641aa8615117a 0x7f43528613118e 0xa720cac5550ab2 0xf7a0fec1d90bbe)) (q (w 0x177c13e40498092 0x87e141821583b2 0x2baa13ec2850539 0x91c35543f38cf6) (w 0x1a9c0f78674848f 0x155601484508aa7 0x23522abc1e90a31 0x11d44604559863e))) (q (q (w 0x2eb444446a5832a 0x1a9644c88c70d4a 0x1a92355c26911c5 0x6560ca88c108f6) (w 0xe444cd82030539 0x80e36a86c50d0a 0x7642808095040d 0x86e0d5821a812b)) (q (w 0x1972352c4d30d5d 0x1dae2b984d306f6 0x143c4d9802f01a5 0x143e19c885a81a7) (w 0x201e0ec83170535 0x66e0cd833b14e5 0x77618a81dd0535 0xec2411c2e310c9)))) (q (q (q (w 0xdac16a483b8672 0x72c110486585c6 0xb5416b836106ce 0xb7c4144877832a) (w 0x6d439848898ee2 0x98435347318346 0xba40db883a84c3 0x219630388649077)) (q (w 0x9f2130c26704c1 0xd7c353427d8626 0xba415746a786b2 0x181c1b58a989133) (w 0x7340e582d2914b 0x22f602882089163 0x23060e983210535 0x196a461c5731725))) (q (q (w 0x1462463c60706d6 0xb8c184451983e2 0x8400d820691c7 0xeaa00dca690cfa) (w 0x65417481b7140a 0xd960ca83648043 0x2492110c1950441 0x654199467d832a)) (q (w 0xcbe0ca832e8667 0xcaa492c1951371 0x65450f432b832a 0x1fae0ca87ea9373) (w 0x28b24a7c195129d 0x6541b149fb832a 0x287e0ca8a6a86c7 0x292a4cac1951329))))) (q (q (q (q (w 0x6541b94a2d832a 0x292e0ca8a5486e7 0x24f24f8c19513e1 0x654004493d832a) (w 0x29560ca8a928013 0x8ca4f9c19513e5 0x6540074233832a 0x4e0ca8012801f)) (q (w 0x2992487c195121d 0x65447f4a65832a 0x29ae0ca8b2091ff 0x2c7a549c195160d) (w 0x6545024aeb832a 0x2bc60ca8b80940b 0x2d92137c19504dd 0x65450e4b07832a))) (q (q (w 0x2c7e0ca8b36943b 0x2a32590c19516e9 0x6543ae4a8d832a 0x268e0ca89a28ebb) (w 0x2f9a518c1951461 0x6545b64b31832a 0x2b9e0ca8ae6966f 0x2e3a044c1950111)) (q (w 0x3ac36d4195832a 0x1d8c0d3874e96cb 0x6dc3c446218c42 0x2438d4b6d8356) (w 0x2e0647186fe96eb 0xce42f48b3314a9 0x2eb600986da971f 0x24009800f0e05)))) (q (q (q (w 0x2fce2e4865697cf 0xd920e1c1b90385 0x3c5ba4bff866a 0x2e02600c01316eb) (w 0x734003800d0396 0xdf45da4b818022 0x142a60ac9951813 0xdf41104c1b8a02)) (q (w 0x171c1478a10983b 0x1fc5f6817a9843 0x16e4490407f81e2 0x24862d8829c82f7) (w 0x2eb6004800f1759 0xc3618683150d51 0xad218ac9210c79 0x1432490c1cd0392))) (q (q (w 0xdf454c4bed8a02 0x30a62b7865c9847 0x1d7260acc151201 0x2ec444a475d9702) (w 0x30b621186569703 0x2a644e0842709c5 0x2dc0648706985f 0x13845a240b78e9a)) (q (w 0x6d43974c3189b2 0x156c2854c33835a 0x7244d987ec986b 0x131c2688c009367) (w 0x30e621884f8986f 0x212a61dc07102b1 0x4da61ec433086e 0x13f209bc221135a)))))) (q (q (q (q (q (w 0x15ec2ce4c3f8876 0x310626c884a8af7 0xad44ca85c71845 0xce44908a11055e) (w 0xad42e382af0662 0x13f43c084f4855f 0x19141f683f10812 0x140c06f478190ce)) (q (w 0x2bb41604a118fc6 0x1274256801295db 0x19862c086609847 0x2642516cb291459) (w 0x196a594c57d0c06 0x133c4254c4386fe 0x13846204c45898a 0x311e4b788cc9883))) (q (q (w 0x2dd624e8c2316e9 0x2d92611c0eb0dc9 0x6b43c74b6581e2 0x312e50983be9893) (w 0x1a9a626c4311095 0x10d427e46a78cea 0x17d42fc881e989f 0x596269816498a3)) (q (w 0x314e0d5832b0761 0x315624d84ab1095 0x192262bc9f7103d 0x258c1124c598666) (w 0x8ce126823298b7 0x1bcc37586a318b5 0x142e28081d90a16 0x2a62375c58f14c9)))) (q (q (q (w 0x109e3138659084e 0x2996175833910ad 0x1a1e16986871499 0x75e34288c103ad) (w 0x230617582e50fe5 0x1f0614d89590f81 0x256648c856506c9 0x14fc4494c5b984e)) (q (w 0x30962bf8c2498bb 0x2bc262fc53f0ec9 0xdac30386870b82 0x6840798a628d0f) (w 0xcf41b28c2495e3 0xbc0f34c25943e 0x318e0ec88a898c3 0x8825e5c4d11795))) (q (q (w 0xddc1104c658aca 0x31a62bc8b3698cf 0x306a199c333068e 0x161c59b43478a6a) (w 0x7a44e44c1b8aca 0xddc60e4c6b80a2 0x315e62b8766983b 0x31b630082e70c35)) (q (w 0x219a129c2531381 0x13d2521c6451486 0x3cc0934c6f89a2 0x19ec1864c7185ce) (w 0x1abe61886ae861b 0x13f2618c40910cd 0x38c1864c73835a 0x94e213825298eb))))) (q (q (q (q (w 0x191263bc2fb0691 0x74c14e4c319862 0x31ee2be88e098f3 0x2aba63ec0530411) (w 0x17843f14aaf805a 0x2c606080b098ff 0x29a248bc535122d 0x17645df4a698bf2)) (q (w 0x182e3058afe977f 0x902487c4df121d 0x17d428942418bbe 0x1aee2f186ba8a27) (w 0xe6a486c5391219 0x17dc28c439b8bee 0x4de19781368a33 0x2d7a197c2bb0eb9))) (q (q (w 0x1784508475d8bba 0x1a9635286ae9423 0x222357c5dd17f5 0xa346104089800e) (w 0x1fe005807e95ff 0x2e0a1b9c92106e5 0xdc40cd4b5f8bbe 0x142e29a850a8337)) (q (w 0x242112c1d90449 0x2e9c1e640918bf2 0x17145c1c44f081a 0x1b742e184a70c8a) (w 0x14cc2894bfb8bc2 0xcbe171832e8a27 0x1fa044c1b30111 0x177c285407f87ee)))) (q (q (q (w 0xd14257885a8a17 0x308629d88b290b7 0x1924325862b18c9 0x18a424d878098cb) (w 0x242e485839a9903 0x320e4b186a10449 0x1bdc15e845d0a2d 0xb6a28bc5f50d7e)) (q (w 0x3052642c5c30b9a 0xb8c5464c8789a6 0x32260f88766951b 0xcc62f483311351) (w 0x1986270837d0cc1 0x167a645c05f0241 0x2f92646cb31049a 0xba45c74c8f8bc2))) (q (q (w 0x1be41fc4b8f836e 0x1b8637186e10d8a 0x13da371c5e116b1 0x882648c49b098e) (w 0x2ab62f48995155a 0x73c3f885731489 0x16f43244a458396 0x6b406a4c938b92)) (q (w 0x32562a0880081ab 0x7644a586ed0f81 0xa6c0ef88468f83 0x2b720eec5df03ba) (w 0x2f943b648479296 0x1a5c23b876f15bb 0x32661b58426992f 0x23ea64dc2e517f5)))))))))) (q (q (q (q (q (w 0xbc2284c9d984a 0x328623b876e993f 0x179c313885f11dd 0x2e2e5c5874c90bf) (w 0x2eba64ecc9d0ee5 0xec2651c49b0956 0x325a119c3ab0466 0x12c44254c9788ea)) (q (w 0x9341104ca5893e 0x32a6206844e994f 0xc4618883210d51 0x2df2190c4050799) (w 0x121c5d74b7d8bbe 0x13f43d08bcc9957 0x1d3c3108c91159a 0xbc2648c4a709d2))) (q (q (w 0xaec5fd84a7193a 0x32763af85e70ea6 0x179c18583171715 0x179c25a8c589717) (w 0x32b6237876298b3 0x82a5dec1af1779 0xf0422b4caf84d2 0x3c0048aeb0026)) (q (w 0x6c41194cb187fe 0x2460e980908467 0x21aa0e9c33f0465 0x242119c5e117ca) (w 0xa7415d80310506 0x32ce199894c8123 0x32d62be84e11645 0x138e1f683f109c5)))) (q (q (q (w 0x32de24f84b11801 0x2fc337868b015d 0x191414989c2815f 0x19be64282db0c92) (w 0x1a2e05a80c50e31 0x4a203cc0790115 0xef44b249c385e6 0x2400983ff0782)) (q (w 0x2b343938435001e 0x2a3a65cc4a709fa 0x179c3e0882f014e 0x20bc1a9829a951f) (w 0x2a4056867a86a7 0x32f61e689649977 0x13f43c087a10b96 0x2fec25380c50232))) (q (q (w 0x8ce2f38be50466 0xc424c2c9850535 0x24440fe43119976 0x32ee14181fc9223) (w 0x19fa64cc6071931 0x252c3508517071a 0xe3628081f10d6e 0x145e3b982ef1085)) (q (w 0x1fd265fc9630075 0x1b92660c2ef05da 0x1be41124cc3816a 0x6a662c6c10d42) (w 0x9044c986b70d42 0x3a45348673015a 0x76429a8501198a 0x316a00dc1f10506))))) (q (q (q (q (w 0x124c4254241984a 0x19742e28577194a 0x19ce5aa86271532 0xf72534c41b0b39) (w 0x72c0e7852d0842 0x15cc5d883dd801a 0x309630186270482 0xa0c1ae821511d5)) (q (w 0x88417f8672842b 0x189c2f3885f1662 0xddc47246738fd2 0x30546048ca50442) (w 0x1fa45aa8adb1882 0xcf41b2819486ef 0xffc22285d0832b 0x37a620c1cd039e))) (q (q (w 0x17ec0ca83650aca 0x316e2ae845681bf 0xf0c1a482fd0ba1 0x30bc24f844510be) (w 0x331e31385e7184e 0x33262b282310b39 0x332e40883170ef9 0x15e43248c59198d)) (q (w 0x179c61789c1093e 0x106c6644c598c4e 0x83c109837e998f 0x284663b8a10999b) (w 0xdf6313837d1661 0x2e0e2f38b830c89 0x7f2667ccc50735 0x1c46141850b0e22)))) (q (q (q (w 0x1a141cd838b03f9 0x27221c5c2830d8a 0x2e0a37ac8d90dea 0x1f6a668c5c30b8a) (w 0x1142669c1cf0596 0x23bc4338cd5881a 0x18da66bc6270bce 0x336e15e8cd9964a)) (q (w 0x29961758a650c35 0x65428586071035 0x1ffc3e98893112a 0x23ec2ad83a51972) (w 0x206a66ec5e711de 0x1e245a2801b1932 0x1ffc4268893112a 0x26d466e84a7093e))) (w 0x116c5aa8c250c66 0x337639587290bce 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(13,67964752563663041946522721148515819549),(16,631417429234187251788138356884),(21,1351821),(24,1491011),(29,108202661339683947196882988),(30,11437841578103627202598),(35,113260906135695),(36,126457663250575),(52,7674552683927042113669),(57,4462669916623847844076646281920645),(58,515044718053547161499015979150),(60,62870046294216368882516103),(63,67103020661321796974485639),(68,58337533764408135539343493),(72,28320028695955450043137993170677102140295747878916),(74,589428548463757270514257525631228429377574),(77,1148541613997547665),(80,93091900318798168300339236),(81,116010960257179),(87,1033125766064871882756),(88,86321931657350),(91,6678405983748827086872),(95,548888),(105,626461740068109465145184551058),(106,68009899583546597808709767),(111,77078356174462718240612514),(116,11437512798288398925831),(132,963857191877664901),(149,123709756276891),(152,2150128559605231334346751075393563),(155,77075699505508196780597405),(156,9371954918370355814558),(157,2596448046424512685994376161935428),(160,11363757332347545362452),(162,999917329071923353),(167,837758051981418645),(169,1108007568822427783),(171,8154415732221512163463),(178,1148541614802854045),(181,1139543212782297220),(189,1112492474403037332),(199,2596440602764017399259205999001622),(202,77078356160951919358484642),(205,631423777865780788651822932125),(206,77078245480486929828659406),(223,120960574455949),(224,1139534415213011092),(225,1085491220154163345),(226,1121517267924459668),(227,1085491220153835665),(233,626471412655424642681155109021),(235,71946818293835833033059999594930405382),(238,51177428023221085793878941840464576518),(241,12081004709),(242,11544076420),(243,12080947332),(251,108202698242201285713911815),(252,9408879915221015519407),(253,609138438938087850119729102982),(254,1387164214594281522),(255,126455515504774),(256,126456052375686),(257,71947061712476749553207377256276992050),(262,32038895664264827462058000),(266,30528586971505176942649375),(269,7859182271293958594710),(271,1400675013476409397),(272,102266259734690),(274,13209201878897367900213),(275,107598678058756990325727277),(278,126034501461787381667758092),(281,628950013702582808874755727513),(283,1144045712428351662),(288,77078356151944722653913250),(290,1013431975909269657),(291,15089936610131060293671),(292,9224480056518964297906),(297,77078356160951372085706926),(304,1783483730447704081),(305,11806492703663698731025),(309,107598678076773038303649797),(310,77077839485464328715501702),(311,1085473625552068770),(318,11363757363134139375652),(319,77078245493997728710770894),(323,262474420603564631530274086916),(328,968373436022988947),(331,100067639189659),(333,1387141674136010772),(337,16712130646),(339,12685090981),(343,5172640920343720540149153875132564),(348,76471679362599595298521236),(350,1396149973036613654),(354,9187442420738211446838),(357,1148554810352263394),(360,855785096552431766),(364,828761848849604741),(380,124826092160020613624643610),(386,1148524020133961878),(387,1139527817807241369),(388,9408708773487305965734),(390,2150098845719558045365482201071620),(391,96718788498638895130607647),(392,262463237855265752723526688774),(394,7708078259142072991503992664530980),(400,14027366532),(405,869298643609600157),(407,9408978994412750373017),(408,139100771778741),(409,77078356138405333248000157),(419,13134604257418516668452),(421,1135012671898681519),(422,1135012671898681500),(424,1135011022027219100),(425,8458527442285725221245237135319076),(433,68009198625294442967613599),(434,1148524020670759074),(438,7121271962204766388360),(441,5152341179578412069757485218709652),(443,631425893744305110674123776120),(446,77078356151933175097213087),(448,5152281742740121736583994464714894),(449,9371810785588952809630),(450,7932955736791659626649),(453,130870979697180916545151029),(454,6267583987494373583281562814177333),(458,1148555359033942175),(461,1396172513494884405),(465,11437445230550092865561),(473,1139528917520195737),(474,74357424408490929508958342),(475,97020650924106379396956198),(476,9187469458837173674137),(477,1121531562716307637),(478,887298196832829572),(479,896305396087570564),(480,950348591616016516),(481,1884387),(483,13134644787616005505101),(486,13691822212),(487,14228693124),(490,140202431144134),(494,9076870067984973611171),(495,126457663250566),(496,126458200121478),(498,139101979844796),(501,14794766178158820032578),(503,923326993851793540),(505,262463238002862224959869075460),(506,932334193106534532),(508,7261870196598804012851694345314342),(509,986377388634980484),(510,999917328065093785),(511,119860593524899),(531,1148557009710866622),(544,1801489334743490578),(550,9224371956933029240979),(552,120960574849172),(556,1130537661654278292),(562,122060220711062),(565,93091568025196665124397081),(582,1139543211641372845),(583,864795044384989340),(584,1148550411030487230),(608,11806492703664705372177),(625,1008928926440464542),(633,1139534415481462938),(641,131957301805228),(642,8376944686985294753913264056713253),(645,486445391383289909),(647,1139531664957309109),(649,1612349146651205719),(650,7261870196599025378302320429162534),(651,1144051206965428248),(652,13208364209916567142455),(653,8117526762517664342164),(656,631424986496493030499767738546),(658,3514697),(661,71939646596776409890603142),(677,13134604256868827963428),(678,1139547607808778304),(679,7708197101385844351988185782845500),(680,14020102025498824892508),(681,2150098843603716468584701136879620),(682,990909025943101573),(683,108205022599515166275854406),(684,96718788498638894862163997),(686,15906414724),(688,1639378441399271468),(693,138554371571884),(694,136904768676053),(696,4095654608808867905580),(701,8892393607403165581487),(705,11363739315200122454036),(706,869294244422164616),(720,9335137996365679403184),(721,1121518367436087446),(723,1396180210076278806),(731,9335065929424987136153),(745,1148548761964232863),(773,8892375605650314944687),(780,1148554810352263352),(782,1121531562716209305),(783,16712007864),(784,869283245211238424),(793,1148557007496159389),(794,7932969250889076744342),(795,1612349146651205687),(796,114852675792886372512571451),(805,139104060407996),(806,9335178530960543547549),(807,959382182505652377),(814,140203706269886),(815,7896021713497137275014),(816,9408965512752537133215),(823,344406634034312806131769974060046991196310),(824,15348267565816805195808),(825,42374274429365022778951784214488793208),(826,1787965337157812228),(827,15237542063728671211558),(828,3481873),(829,1823994134176776196),(830,9298244511517264707756),(831,10920940921526195453990),(832,1032480683002443303965184925716),(833,3514653),(834,3547445),(835,5172640919437321363879056729628834),(836,3514649),(837,8265100695865148883040),(840,3318043),(841,3350845),(842,1139534415078588564),(843,16980549752),(844,3547423),(847,3449129),(848,3481897),(849,3547433),(850,9408979000460064317536),(851,2150098845719631791801134055735300),(852,1819512527466643500),(853,2596448046424069770453780978180113),(854,99516071190662),(855,126035239624308495621701677),(857,1333121018595950617),(858,2596457951153752716569418014277668),(861,136903493329049),(862,9187514498681872752846),(866,3547447),(867,80273342496868),(868,116558031536260),(869,864771401797632064),(874,3547457),(875,139654620700759),(876,287234733948715503537556340772),(877,1134987379439861884),(878,136905708183736),(879,139647775719556),(880,849262534098836176721727119398),(881,140204713124072),(882,131951194325124),(883,3514721),(884,963850593599782998),(885,77078097884012491241300130),(886,3416421),(887,3449189),(888,3481957),(890,3800484190578844942344),(892,3481959),(895,819735405523927094),(897,1035908187637710950),(898,990910129817165977),(899,684627416702812184),(900,114856697196610189892943964),(903,3449209),(904,762647537982355846428642172981),(905,1121531561441140889),(908,1008886589873487968),(909,810728206269186100),(910,75566940623001156706558099),(911,1139511872942645421),(913,129359785628248726321930260),(915,16980336853),(920,1013398437112299536),(921,1139534414541717664),(924,9408852908469007302810),(936,140204713124024),(941,13208413748962578186278),(942,114852675792889672121196597),(949,9408924972110761615519),(955,9408961006405741690977),(960,5152358512554269508111614856577177),(961,9039940542241825022105),(971,9187550532977523703905),(976,139102516814029),(977,711649014467035166),(987,9408960992110882447510),(989,9187491976835109216406),(991,968391031162069127),(992,126039851738175487900819476),(993,77078356138425126470566036),(995,1134992872366907445),(996,990909030104211589),(998,11437373174605322534943),(1000,13134568226422339960885),(1002,26296534901074886576562205),(1004,77078282130749907755303060),(1006,14295670931),(1008,2596448046424512667958534423838752),(1009,1148557009576632508),(1011,9408974517204690936015),(1013,8892199938873548357792),(1015,38690090808141321588875284),(1020,37783433390982034291671069),(1027,11363649248705133125652),(1033,9076622340864584368191),(1034,77078356133924276226678990),(1041,9408708772936409096342),(1046,1108007568822427798),(1047,15385052987364913676341),(1053,9335065917328211706009),(1059,15385071003414905135124),(1061,1117012568181407864),(1063,126034796825896133218549796),(1064,9408979012007084171447),(1065,7268841412844082880644),(1066,74355727132375417971966087),(1067,1139546508028739765),(1068,7932955736241568268438),(1069,1139534413132374173),(1070,201218077605927),(1071,1148557007966085293),(1073,1116972980930379896),(1074,9408708772937214402710),(1075,9335178535360402260172),(1077,1139542662221308052),(1083,74356059178275094828253334),(1092,9297992278594801811480),(1100,7121289988698641997972),(1106,1148557008100139191),(1112,1107989974287311011),(1118,1333140813227884582),(1120,1121502422502916148),(1121,1148555360108077246),(1123,1148555358832697527),(1130,96718788228420168440864797),(1131,123159530381399),(1132,1612345298226176038),(1133,1148536116574019782),(1134,3383607),(1135,3416445),(1136,140203706269907),(1137,9408708772937214509209),(1138,1148550410023714975),(1139,1139540462862508180),(1140,11437512784544503603222),(1141,11437373172956055117855),(1142,1148557009912430812),(1143,1148557009039884501),(1144,1148539965200285846),(1145,1148536116573626521),(1146,689133764974657566),(1147,1139546511787262172),(1148,108203214782563847118823494),(1149,1148557009576755388),(1150,2596448045819606860650316225044509),(1151,76473782548131927001776290),(1152,1148557007965880501),(1153,1148557007965921461),(1154,139104932921559),(1155,136905708339413),(1156,810730402070560798),(1157,1391668913867513909),(1158,10921017483819506597896),(1159,77078356138419626764943519),(1160,316943177832358605508881825840),(1161,7932955736791659724950),(1162,139104933036216),(1163,1603338098971279413),(1164,1148557009576886460),(1165,990909030104211609),(1166,2629943),(1167,84122639171612),(1168,1098979476296196244),(1169,116561186119852),(1170,869298644079460514),(1171,1603336999258325045),(1172,136905640345652),(1173,1116976830227611700),(1174,16980549684),(1175,139648245604404),(1176,136905573982392),(1177,1139548159443738805),(1178,9408708773486836048025),(1179,1108020212937572502),(1180,3088693),(1181,1098999269787607188),(1182,77075810226508334890238102),(1183,139102516584605),(1184,10201726985),(1185,136903627808952),(1186,86321931657268),(1187,9187325324955051303060),(1188,11437373174605322436639),(1189,3416373),(1190,1139543210634739869),(1191,1148522920622260386),(1192,6641553030194527731764),(1193,954851641957023808),(1194,7895931627206777421888),(1195,725165861937872960),(1196,631425893596731147090002411682),(1197,3088705),(1198,131957301543053),(1199,1098995421160185877),(1200,1013428126947205270),(1201,3383655),(1202,1139534415078768836),(1203,7932928714642126086279),(1204,107900983300638041969311782),(1205,140201759989950),(1206,1139534415682732237),(1207,140204444647608),(1208,1148557008301629628),(1209,1148541613997547673),(1210,1148541614803312848),(1211,1139547611432755353),(1212,703187724824897537175839735820),(1213,968375087236669593),(1214,2596440602764017399259206200377376),(1215,114856106900799831187292220),(1216,1121498015665127448),(1217,1148552610657870031),(1218,1337602078234935316),(1219,93393799678285097522987044),(1220,10957658747848140128288),(1221,1148557009039925461),(1222,136904768807125),(1223,711652310518341665),(1224,1148557009711120606),(1225,257522057164172478927826354196),(1226,1139514621721690274),(1227,11363716799950899028004),(1228,107598936367221066481573924),(1229,11437512784544503603238),(1230,1108007568553951367),(1231,76473634987712128990462130),(1232,72846562326915467196104877),(1233,72844901903756807286030493),(1234,2596435651003860257737006890909728),(1235,2596435651003860257737006890876948),(1236,1098981675722277045),(1237,1085498367650955437),(1238,1148555905367113890),(1239,9002970490152833818772),(1240,17047691509),(1241,869295345544487036),(1242,136354877857879),(1243,108312969494662),(1244,72844901921771755551326367),(1245,7121271975400382447766),(1246,9002839869819446468756),(1247,2596448046424512667958534558154784),(1248,1148557009711120574),(1249,614076294640315697284754079880),(1250,136905574121703),(1251,11437512780696078565398),(1252,1333121018595950600),(1253,62870636653085369849487502),(1254,114852675792886372512530483),(1255,9298023808193998979227),(1256,1139543211641315501),(1257,609136019573626447386241278105),(1258,9408924968811555397777),(1259,1134986279256596529),(1260,138555177214076),(1261,93696104744499372399837215),(1262,1108007568553975958),(1263,9076897086833086128283),(1264,11806492703664571154449),(1265,7084252354570109820981),(1266,1098996520874180756),(1267,107598788793268476805161028),(1268,1144032513120985220),(1269,1085498367650930864),(1270,1333122667527847961),(1271,16712114228),(1272,58337681387915715420618897),(1273,77076142290422957662797969),(1274,1035926876180766772),(1275,139104932520089),(1276,72544367589844177684529296),(1277,72844901921771756960628896),(1278,9076811512392852299974),(1279,1013432526134738996),(1280,1108009218089869510),(1281,118210789040275),(1282,631407757753825344061393076372),(1283,8892393620047616409767),(1284,9408965501208202059959),(1285,136905640804404),(1286,4990042279903893563844248003068052),(1287,1121531559494975540),(1288,5172640921855541933487838641619100),(1289,9076694401758298259591),(1290,31133566489222998084861974),(1291,1144014365272825887),(1292,828754151395762311),(1293,73751264213560904599675013),(1294,77077913200372033191690400),(1295,1139516821281816738),(1296,1085491220154278048),(1297,1013428127618302111),(1298,1085491219684516000),(1299,1013430327111319709),(1300,828750302635278469),(1301,136905372786872),(1302,77078097884006442517938335),(1303,8523251547150365376687),(1304,76472859994754360032903313),(1305,869299743725125656),(1306,846777897163235461),(1307,138552693170293),(1308,1035946126090813607),(1309,1148553160883462334),(1310,8781690634858913120422),(1311,968391031027835033),(1312,9408965512751396298927),(1313,76473782561672415651004576),(1314,132506722295971),(1315,1148541614467629206),(1316,8892199939423304261792),(1317,77075810226509984157679766),(1318,74357424264358697190703278),(1319,16712130772),(1320,1080963976730959895),(1321,5172633491795609871536364742525062),(1322,9334921797192333410464),(1323,1085498366040080493),(1324,9408924972660920287408),(1325,17046642793),(1326,1148541614467727510),(1327,963870386419851397),(1328,131951059542065),(1329,7121271975400382398614),(1330,1139547611298537653),(1331,7859209291242790887558),(1332,8892402629996657107120),(1333,9002993009801110864020),(1334,1144052852475240513),(1335,31435797822529465640943624),(1336,9002970490149545255045),(1337,77078097884006443725979810),(1338,1135039056150732865),(1339,810733703222796349),(1340,16912425077),(1341,1085491220154384591),(1342,1148550411231920335),(1343,7859263343234412232836),(1344,12080586869),(1345,9408979020254092632274),(1346,98964167532596),(1347,138546787590249),(1348,6752319063033396625460),(1349,9408708773486836179104),(1350,76473450290564167573438617),(1351,8458391268881404306798210751889461),(1352,6789217058628868120709),(1353,77078097884006443927306402),(1354,13221855397),(1355,262474420603587145679784525828),(1356,1148557009710989502),(1357,7932928713543084351635),(1358,1130538760830238870),(1359,959367338091815044),(1360,8301904129062719357064),(1361,7932901679850289528979),(1362,968373436358566035),(1363,1148557008100319422),(1364,7859141737249454194841),(1365,77078171589914098054824056),(1366,9335043392732535292066),(1367,108313439338637),(1368,139650191532151),(1369,15906414757),(1370,1121523864859762841),(1371,108203214755541699464314935),(1372,999917328668999815),(1373,9003002017000365400221),(1374,1139527817807437981),(1375,117659958976631),(1376,136353804632183),(1377,981897982156210240),(1378,8265145769249180598430),(1379,139652608147660),(1380,9408708775685859311775),(1381,9150670557827942711472),(1382,123709823770784),(1383,9408852905719624155286),(1384,138003609215111),(1385,8892344075503711551645),(1386,9408965508355497582782),(1387,1040455223410860239),(1388,74961555258889419034435704),(1389,1148557009375109293),(1390,1121530463137234968),(1391,77077913330981370322133154),(1392,1108003719927357575),(1393,93696104699460627078701094),(1394,122060220211335),(1395,1013429776952729733),(1396,107598678076773038438522948),(1397,119860593524933),(1398,484613600473864605426766289019245269803030),(1399,1148550411634589886),(1400,7121271975400382390425),(1401,74356870862035935812698271),(1402,11437274089914821238809),(1403,93696104699460626340372505),(1404,623995532539951397781544075412),(1405,9408979023553701355727),(1406,139104932782264),(1407,77078356052838589461323934),(1408,981902380337037398),(1409,316944084526723309882686308360),(1410,9150670558927454314672),(1411,4949465080691734459407733284421783),(1412,3800484181233130405896),(1413,10920940922625841201160),(1414,9002979499002228277380),(1415,1098995421160833156),(1416,9371954918371362455710),(1417,262463237744553761983627837444),(1418,117653515968549),(1419,999917328669073543),(1420,609133602644441514852582883474),(1421,631423777976479283988485628082),(1422,16711606453),(1423,77078356138407532808282274),(1424,9408924972108614082722),(1425,1148557009912447198),(1426,2941239),(1427,13245293703768039637030),(1428,1148557008704356559),(1429,16712130662),(1430,15827450544176243048456),(1431,11474018942780788867080),(1432,76473782561661418252648610),(1433,1098981675520925859),(1434,136903627645109),(1435,9408979019151762096290),(1436,9261364504478491115668),(1437,136905305546936),(1438,9076838533990616055943),(1439,13208337187768711561271),(1440,131956026753228),(1441,136904768495769),(1442,1008926177124515936),(1443,9335174015816044224660),(1444,1135039060378656865),(1445,767599900499239686596781842456),(1446,122060220588179),(1447,1396198901773951014),(1448,8523395679379461947524),(1449,9408965512754818957487),(1450,1148557009375371469),(1451,1098995421161300116),(1452,140204444647656),(1453,42374213577183544972308164667814297758),(1454,7261734054629726838555180886933542),(1455,6247440241682858900109815296753684),(1456,131407076188294),(1457,131407277514886),(1458,9297875169613139968124),(1459,981886983952621719),(1460,1098999269652856979),(1461,1121513419298078868),(1462,869283249036984348),(1463,76473782561664169179316385),(1464,139104932528311),(1465,1139534415078654100),(1466,68010231742057156204273716),(1467,77078245480483081000902790),(1468,126457663250569),(1469,9076811512392851906713),(1470,1387164214124494868),(1471,9076798001593969991833),(1472,77078245457960135060930656),(1473,9335178538107839094994),(1474,126458804101254),(1475,74357424376962982599639174),(1476,828749752879423623),(1477,626473225601125891704227274776),(1478,828750302635262087),(1479,1139534413736353945),(1480,7859159753297432559764),(1481,1148555359906750654),(1482,1108003720128938134),(1483,2596440602763943589762162969780246),(1484,1148557009912316094),(1485,16644735001),(1486,126455716831366),(1487,1139540463198052540),(1488,139653412757623),(1489,954848886466486293),(1490,1098999269653364869),(1491,1121517267790217349),(1492,73751743860435318383739014),(1493,1139534415078768788),(1494,1135026966690889852),(1495,119860996194508),(1496,1148555360108077278),(1497,1013430876397641881),(1498,1148550411030347951),(1499,1148553159809392795),(1500,1148536116774953113),(1501,1013431976714576025),(1502,8892344075504718160017),(1503,11363739317949035880468),(1504,9408911461862038323398),(1505,8892344071652400947345),(1506,1148548761964372158),(1507,1148550411231813822),(1508,9187437916045448609949),(1509,8301967182756507279510),(1510,981897982155882520),(1511,1873554622812291080),(1512,14363033721),(1513,828750302635253896),(1514,7121271962204766388372),(1515,1040449725517054102),(1516,15348267596607023644776),(1517,1013431975841890449),(1518,2924853),(1519,1121518367436087431),(1520,981889732597473426),(1521,1108003719927685270),(1522,136905574195431),(1523,1035947774888738918),(1524,136905574121687),(1525,45037209692120539946475573),(1526,107598678058758090038738980),(1527,1121530462063829145),(1528,9408852905718818726041),(1529,1148553160883462366),(1530,864792845495762997),(1531,1148544913002610895),(1532,126457663250599),(1533,1139547610023633080),(1534,7933059319581075726472),(1535,9408708777335999340706),(1536,981897982156111924),(1537,8892402629995650343087),(1538,10920940921526195453960),(1539,1013430876330533017),(1540,1148550411030225055),(1541,1139534415213011140),(1542,1139534415213011077),(1543,9076766473646994022553),(1544,21270183533376267524117599657289572381),(1545,9076834034239615418574),(1546,631425893485965129097560735903),(1547,64986552030352146263359623),(1548,1148557008301646014),(1549,77078356138431724882682018),(1550,1148522919883980959),(1551,9002961468658854166676),(1552,16108011625),(1553,8855153311844110745732),(1554,77078356151944722654085313),(1555,1148557009375518910),(1556,140202632265839),(1557,136903627546777),(1558,9408965512753544028359),(1559,631425893670441575936614187166),(1560,9335178535360402260177),(1561,1013398437112283152),(1562,107603142224867673034735652),(1563,8302039248048468779060),(1564,8892344075504718569632),(1565,56825896815999337094086789),(1566,9150598490336890331256),(1567,1085491220019675281),(1568,75566940622994009411387555),(1569,5172633493307947773705815177150622),(1570,9408956494009484279928),(1571,136905574187192),(1572,1080987616432824348),(1573,609126650177158998776142250116),(1574,74962293160180313788874872),(1575,1085491220020043936),(1576,126456051982423),(1577,58337459990954185596313753),(1578,9335169517714511872120),(1579,9335174024054931111960),(1580,2843689419446627926033295149607142242687139998),(1581,73753219744092348088483972),(1582,123153423343712),(1583,83571004743704),(1584,12080947349),(1585,136347495342117),(1586,76473561187221734654591138),(1587,9408699760789754757279),(1588,77078356138402034176327842),(1589,1333157308117327925),(1590,136905573720217),(1591,1013430876397756575),(1592,9187302795410767290504),(1593,1013430876397346969),(1594,144294180267732053952854139556379268005892),(1595,7084410015749225414812),(1596,11363716799950764785709),(1597,1148544913472381135),(1598,1333122667527847943),(1599,1148557009912176828),(1600,628950013518155900534642098329),(1601,15681592505930850164789),(1602,1130507972356915350),(1603,631425893485978639896442847391),(1604,1035911480870232088),(1605,5903647236803349586053),(1606,42041906573286463131781375812271857826),(1607,139104932995303),(1608,76472860084831298301181976),(1609,139103456428220),(1610,12080455732),(1611,139103724306519),(1612,1148557007093506231),(1613,9335174021313602265271),(1614,626472924034082600701301022744),(1615,990909029164556421),(1616,136349643374679),(1617,1139534415615656142),(1618,9335169515514951745656),(1619,860289795288826018),(1620,9003078582042522960077),(1621,1004424227167256780),(1622,123155503570968),(1623,10920940901733845049352),(1624,73752592545786642441011348),(1625,77078356138414129341022365),(1626,9408979025202297561247),(1627,9335047913926496256052),(1628,1139543211977121952),(1629,1387164214594297909),(1630,9335065928325274370180),(1631,124825391359385098349092908),(1632,1121498022309003316),(1633,8855396506223854534788),(1634,1400676115739500597),(1635,76473450493248144057802925),(1636,9335137999663073304749),(1637,7084369465202650300469),(1638,864796144030818462),(1639,463926291117563957),(1640,1139547611500085461),(1641,1148554810351706214),(1642,1067474072261730452),(1643,9408979020253757087892),(1644,1400679964164792375),(1645,33249260523579137388232726),(1646,524077219332674598756043684223227056095319)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733710,get4 s2733710 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733710 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b3421a8727158d 0x1dca66fc4a709fa 0x337c0db8ce188f2 0x337466fc8d11142) (w 0xc400d87bc99bb 0xc22671c72b0e52 0x1f5c3ed8ce3039a 0x1de60e587b90ef2)) (q (w 0x206c30381950d0d 0x224c44a87890036 0x1ca43ff884d0fa6 0x4c06846878e56) (w 0x19740db84c519c7 0x17142bc83af174a 0x65450f836504de 0x29f43198b550f86))) (q (q (w 0x23ec196898b0aca 0x1a1c3bc85e7094e 0x116c6128633136a 0x18ce66e8cdf0bce) (w 0x19aa343c1b71971 0xe1c23786310c66 0x115c1e287d08c67 0x1912335c5cb0ab6)) (q (w 0x7f42e585b5186a 0x1bb425385e7151e 0x19ac324477983b2 0x29c3bc830b173e) (w 0x1bb425385e70f82 0x32c40048ce28cd7 0x13f45668727086a 0x129c2f3833f074a)))) (q (q (q (w 0x172c22747798d0e 0x2a3e5ee829a936b 0xcb450f826f0af5 0x1a944a78c588af7) (w 0x1a965aa87d30c0e 0xdf45eec7cd0f51 0x22543588c2711ba 0x206c141850b053a)) (q (w 0x217c477855b0d4a 0x20d43e985e708b6 0x26421bec7ff03b2 0x15dc3038b37198e) (w 0xe342708b80984b 0x1ac446e87cd0f52 0x309440d8283053a 0xc2c1be849f168a))) (q (q (w 0x2d5431385d90fa6 0x1ffc0ec88351142 0x13845ee438d88de 0x22543588bb111ba) (w 0xc5c141850b053a 0x1a943c48b451036 0x156c2b284b5093e 0x7641c689190c92)) (q (w 0x179c22d889318ba 0x2d5431387ff0bb2 0x227423788351142 0x2ec21c6c63308de) (w 0x152464646a5898a 0x133c2bb86030cba 0x10c425385e715f6 0x142c19988269703))))) (q (q (q (q (w 0x2ec433988b5091e 0x2e042ad884b098a 0x129c3138b551316 0x19ce454880b0fd2) (w 0x19ae2ef894b0cd5 0x18cc23a867311a1 0xc5c0eb4673871a 0x1f443ca80370de6)) (q (w 0x2d41e283070dbe 0x25945d28773014e 0x88411f84791756 0x2314456884314b6) (w 0x179c40788690fe2 0x18ac4688a81094e 0x19242ad85650b96 0x179c33988fb173e))) (q (q (w 0x8fe1c684a70c66 0x23621c6c1b51971 0x11d444e462b83e2 0x1384604463388de) (w 0x2e3c4818ce089c3 0x2344319823f094e 0x8fc31984a71206 0x1f0c53e8c408ce7)) (q (w 0x2bb23e8c4a70bce 0x1b5436686f311ba 0x9a4073835d071e 0x296c3a587b50bae) (w 0x156c3e88843115a 0x172c1e2840d0616 0x5f40da81a30b8a 0x246c5b9869511ce)))) (q (q (q (w 0x17c425380c71972 0x1405d8c5a8d2b 0x2f342228739027e 0x2d544c58c871702) (w 0x1dcc3a983310c4e 0x24fc2f3869505ea 0x18cc11f82bb094e 0xcc55446958ce6)) (q (w 0x1f4441582df153e 0x17142e585cf081a 0x31c48d8b7311ce 0x31a455647d1894e) (w 0x1dcc3a9875710d3 0x1a5425389d10fa2 0xaba34ac633047e 0x111426284571566))) (q (q (w 0x179c4908b811962 0x262c5aa8627094e 0x310443442af85ea 0x27442f3860715f6) (w 0x115e5aa8627094e 0x234234ac4790d29 0x1f463f480c70f86 0x2ec222813f0e71)) (q (w 0x115c5c082af1096 0x24fc3138b5506ee 0x27443f48aad0432 0x1a543e888d1094e) (w 0x8fe11f86330ce6 0x2392157ca1f18c9 0x12c45a2437786e2 0xdbc5e24457893e)))))) (q (q (q (q (q (w 0x1a56262865c8ce7 0x179c47385631961 0x2e9465e48698e4e 0x335a54fc4a70bce) (w 0x113a556c4a7018e 0x1e841ff800f077a 0x32042e580c5016a 0x6dc3c0886b09fa)) (q (w 0x19ca559c4a70bce 0x30c45d945818b02 0x19ce31384a70bce 0x2aca576c09901a1) (w 0x219a559c4a7180e 0x13f43d0884b0c52 0x129c2f381b7180e 0x8fc23a88c89703))) (q (q (w 0x2e3e23b8762847f 0x8fc45085fb12ee 0x177c1be4bdd88de 0x189c324830b0ffe) (w 0x1aec5c7437d8bce 0x179c313886706fa 0x1bec315437d9126 0x2f943ff88950716)) (q (w 0x11bc11f85e70d76 0x8fc1be88a09813 0x22821becbdd08de 0x226c1be846f16aa) (w 0x6c44a437d88de 0x179c35d8be50ffe 0x17e43958729109a 0x2dc200dc893171e)))) (q (q (q (w 0x6c40d872985ca 0x183c31888350cda 0x2e3a00dc46f047e 0x2e3a336c46f1812) (w 0x6c336881b18da 0x1e24449823f0bce 0xdf444d846f096a 0x32d4666401b88de)) (q (w 0x31b44838a110a8e 0x17ec21385e70e26 0x1804172861a86fb 0x1c4e12e88bc8cdb) (w 0x1d5407382831429 0x18aa395c9771922 0x1cac3fa866b0dee 0x1a1c41c472b83e2))) (q (q (w 0x19b43ab484d8ece 0x31b440848bd92ee 0x22f62f388bd0eb2 0x213439582eb0a99) (w 0x22f45fd85e717ca 0x4643138a428a9b 0x2fec25385e70466 0xbac64e423390d6)) (q (w 0x15342a382330eb2 0x334430b845b117a 0x15362f38bfb094e 0x158c395c5cb153d) (w 0x179c3bc8b9f0c92 0xe9427e4779894e 0x22f63248c31109b 0x113c3d0884d07c9))))) (q (q (q (q (w 0x1de445e85cb153e 0x15323bcc4a70bce 0x213611f801b08ee 0x19242ae85cb12c9) (w 0x22f615480cf173e 0x1f524b2c50b101d 0x1d0c3c68a4384d2 0x156c4b288030f5a)) (q (w 0x46443488e715f6 0x32e40d181b5035a 0x129c66882bb05e2 0x179c5f2838717f6) (w 0x9a4367838e92cb 0x1cdc33587c3142e 0x46466587bd0f3a 0x5f40d181b5035a))) (q (q (w 0x2fec2f38cb918da 0x1f0c3b947bd870e 0x306c4c54bdd8ea6 0x1a145c5829a9813) (w 0xd1c54f86f30b96 0x7642ef855b0ac6 0xf1437889169717 0x172c0ee844f0d6e)) (q (w 0x2e2c5cf86450616 0x7b40f98bdd014e 0x77633586f711b2 0x260462b87bd0ed2) (w 0x129c2f38be512ca 0x213411f801b17f6 0x8cc3b641ed817e 0x185c22d81ed0a8e)))) (q (q (q (w 0x6c2f384a719a2 0x302440741ed847e 0x7b623b81ec9717 0x2325eec43118dd) (w 0x13d40dd80290852 0x2f742c9855d155e 0x239c5b98431159a 0x22f2434c4a710d2)) (q (w 0x21a245ec4a70bce 0x22f4435886993a2 0xe1c0f6893f0d76 0x129c6688617109a) (w 0x8fc00d85e717f6 0x1d04521878a83db 0x6d40d6881d0f56 0x179c65c8c6d0346))) (q (q (w 0x213423b8764909b 0x2fec4008779106e 0xbac45e8868909b 0x185c426893f0d76) (w 0x179c5fd84a719a2 0x6c0f688a7109b 0x1e8439541ed847e 0x274625385e71862)) (q (w 0x241a60dc3ff0781 0x7b42978c3599a2 0x6e11f801b094e 0x55463b848f04a5) (w 0x129c2f388fb10be 0x10a404681ba83db 0x23ec63f8caa847f 0x37c0ca8b99084e))))))) (q (q (q (q (q (q (w 0x21ec34b87cb0bf6 0x1bec34287108853 0x21ba62cc62b1883 0x317600d8c5b88de) (w 0x29ca546c1b71519 0x8ec5d7894f098a 0x1f2c32486450ac6 0x181c57d8ca30c4e)) (q (w 0x21ec22d8bd098cb 0x133c5944c698036 0x31be21a8bae9653 0x25243fd8c870f49) (w 0x7c437d86c50716 0x21cc4188ca30c56 0x1f2c647842915f6 0x21e42fd801b0c1e))) (q (q (w 0x6c4388c5d18d2 0x21fa1c5c01b10fe 0xe2c40b85e118ca 0x21e400d8c6918ba) (w 0x7c404a401b8036 0x242c38840958d46 0x23942708c668717 0x13862b785128853)) (q (w 0x2560ec854b0129 0x1d6107827100e9 0x8822a5c059195d 0xb8c578427184e2) (w 0x179c4da86489217 0x2bc659987b8936b 0x1d2599c4711135 0x9941cb407580f6)))) (q (q (q (w 0x314661407b8636 0x17140f684fc8637 0x2a0c66b8aad1862 0x7b625385e70c4e) (w 0x2aca497c92f0ee5 0x8741a446738ce6 0x2ace2e18c58955b 0x31765be831103f9)) (q (w 0x234434286270e21 0x22d4405862b0df6 0x319623a85e71152 0x179c5958c591159) (w 0x1b8c483880f0b86 0x1b8c4154b2b98ca 0x2ad65958633156a 0x11bc44a8c591125))) (q (q (w 0x1ffa595c6270bce 0x2282595cb2b08de 0x2cae5958c5988de 0x31b4595846f1035) (w 0x2ad655a85490bce 0x2e3a595c4770ea9 0x20da55acab508de 0x319623a883f0a9a)) (q (w 0x19ac1348059179d 0x19ae454874703b2 0x19ac42689650f79 0x32e40da853b18ca) (w 0x15323dec4750d0e 0x1d943b4853b03ba 0x11d42f387bd0ede 0x139a0eec0bf094e))))) (q (q (q (q (w 0x172c0d18a9f07da 0x32043c084f509fa 0x7b425385e713a2 0x185a0f6c45b0ce6) (w 0x151c0f6876f19a2 0x129c23a85e703ba 0x315a0eec477156a 0x20e42a3896508ee)) (q (w 0x2fec6688779120e 0x11d40ee88b51146 0x1fca0eecab5094e 0x1fd42a389651716) (w 0x2fec6688779120e 0x77440588010f72 0x77623a8ab5094e 0x77431986bb1959))) (q (q (w 0x1f443b741ed88ee 0x11dc23a81ed03ba 0x241a2a6c4751192 0x22f4668886b10d2) (w 0x15345fd86bb14ca 0x129c0ee85e7127e 0x179c5f241dd83da 0x7720f6c1dd0c66)) (q (w 0x7b444d454d992e 0x64c0cb872e8ce7 0x202442386ce8e5f 0x6c5308397114e) (w 0x284461780790e5e 0x30408c811b0782 0xc2c05380b5018a 0x2e0c2ad895d07e2)))) (q (q (q (w 0x219c618864919ae 0x179c22d88ef10be 0x14bc35d81ed070e 0x18cc2fe86dd120e) (w 0x19ce339862703ba 0x127c258837d1681 0x2ab21bec387096a 0x192466b86730182)) (q (w 0x179c313837d10be 0x18cc35d81ed070e 0x7b60f6854d119a 0x20f21bec82f0ce1) (w 0x18cc2fe854d12ee 0x241a0f6c1ed03ba 0x18cc0f685fd0a8a 0x8cc64b41ed83ba))) (q (q (w 0x7742f3845b17ca 0x11d4464823383da 0x1f44335880a8a9b 0x1a1c65c883f036a) (w 0x325c23a88a90a82 0x15340f6823303ba 0x7b60f4881283bb 0x182c29389a10441)) (q (w 0x2e4c2e4862d0c5e 0x149e1b585731642 0x132c30f82cd0cb5 0x2fdc575454d8c1a) (w 0x11542298b570942 0x19c6172896e8cd7 0x3ec52e847b112d 0x21d2339c4810ed2)))))) (q (q (q (q (q (w 0x19ce339872f8886 0x21d42f18be51175 0x20844578673117e 0xb42339c8c5110e) (w 0x1b7443a478197f2 0x22fa3dec60d05ce 0x11f43b487bd08f6 0x21d23dec821110e)) (q (w 0x1f4641084cb028a 0x26741668b610cb9 0x132c3068a5d08c6 0x2dda409c5110e5e) (w 0x16ec423c463133a 0x18344b7872f0c3e 0x120445f472f8996 0x1f443b488130e5e))) (q (q (w 0x208444387bd112e 0x211a339c673118a 0x25bc30f85bb0b7e 0x118a397c60d0996) (w 0x16fc23147bd8886 0x204e0d884f68fa3 0x2422a9c1eb0aa5 0x24614186c50d0a)) (q (w 0xf7a423c0fb05b5 0x2136233846909ba 0x26e41b1832904dd 0x54409f43639492) (w 0x219e0b4809f05fe 0x21b2434c72710f5 0x10fc2c889050e4e 0x178432283f107ee)))) (q (q (q (w 0x1d7a435c6290936 0x21ac393889788ee 0x6940d184f510d2 0x1d7a434c49b09ee) (w 0x183c393886b9736 0x126c27b81a310d2 0x22be2dc846690d3 0x4fc232800b07bd)) (q (w 0xf7a45dc2ff10ce 0x16e460948bd933a 0x88245dc8bb0c92 0xf7c295860b0396) (w 0x20b4231899d020e 0x16e42b285910b12 0x54464986490c96 0xfdc22484f3027a))) (q (q (w 0x113443484f509ee 0x14a209ec49b0c52 0x16442c483a9059e 0x324c32583610b2a) (w 0x27c4338107027e 0x22ec304882d133a 0x18a41fb844909e6 0x13dc0d8886909ea)) (q (w 0x140c21d81bb0936 0x219c09f864b0426 0x22ec304882d013e 0x13dc31483f107ee) (w 0x1124434849b09ea 0x4f421f415189e6 0xfc41fb8151035e 0x4f624d84f509ee))))) (q (q (q (q (w 0x1c9c21f8bb110fd 0x4f40d681b51176 0xfc41fb844909e6 0x126c27b84f50c52) (w 0x1c9c5e8413d90d2 0x11d4419413d827a 0x124c17f814e82a3 0x126c31484451756)) (q (w 0x185c2c88c30829f 0x21ec527864509ea 0x4f434b8649029e 0x21a424d84f70c52) (w 0x53e29e8882827b 0x21e2167c5c50925 0x64435543618876 0x7340e785d0889b))) (q (q (w 0x13e02782da8927 0x192a279c4c30279 0x231a281c565067a 0x13cc448452b898a) (w 0x21fa29ec6290a56 0x23422c4c8d117f6 0xb94468459597f6 0x1626314852b0b12)) (q (w 0x1dbc43d86871701 0x14f423a85888c17 0x162616e8a548a7b 0x18a664d84751941) (w 0x18a423a872910f5 0x21b45a680d28c53 0x216c28784a709de 0x18c44d982dd0b12)))) (q (q (q (w 0x15745cf40d38c52 0xcf41b5887f1816 0x183407f887705aa 0xaba19ec295000a) (w 0x35c44581e91376 0x1a3c34e810f040e 0x14fc055818b0f82 0x74c4468787040f)) (q (w 0x2c542538c9b00ae 0x21b43b0873d1106 0x34c314833d0ffa 0x282443f433d9462) (w 0x143e2dd85e710da 0x143a19ec629067a 0x214443f450f8c52 0x1aae314858990da))) (q (q (w 0x110c60680d11755 0x2c5402b82068e53 0x1cf4441888d0f0e 0x74c39487fd0ec2) (w 0x143c35584a71936 0x34c3148a31067a 0xf9456683fe83a7 0x1ca4253833f0362)) (q (w 0x443e787cb1816 0x74c3bc8588840f 0x14f431480d3040e 0x74e1d2864a81a7) (w 0x1672103c51d0785 0x25ec3e7433d8846 0x14760a7888c8a1f 0x139a2c4c60d181d)))))))) (q (q (q (q (q (q (q (w 0x287c4858a6301f6 0x2b3427e843f0e66 0x6dc197853d09ee 0x34c1718a31151a) (w 0x139c23a850e89cf 0xb8c4fb810d0c16 0x129c43f44e781a6 0x34c0db832f09ce)) (q (w 0xcbe302899081a7 0x139e20c800f07bd 0x6dc6518a2510f1 0x2ebc21a88788a1f) (w 0x13dc2618acd1766 0x17845f7453d836e 0x129c287853c8c17 0xffc1de8c0a8a1f))) (q (q (w 0x2b9c5d7800f0026 0x1e8421f4629886e 0x130c314853d1972 0x143c5d984f7159a) (w 0x13245ed450f836e 0x18a62dc88f68a7b 0x2a72355c5b90fa1 0x24dc32247298b86)) (q (w 0x41a394c7290c52 0x169432047c18006 0xf5c5e045a58c7e 0x3fc1de463f8afa) (w 0x9dc0494641820a 0x21461b489128fa3 0x2f82191c32318f1 0x216e27b812b0952)))) (q (q (q (w 0x219e2e085cf16ad 0x21a62f580cd1275 0x112c14a80ff0149 0x171c2e78462814b) (w 0xefc1e084629177 0x1bbc4f38610918f 0x2f62377c5d70e1e 0x153c31d86ed0b52)) (q (w 0x153e37787210bae 0x237438785a70c21 0x14822d3c6cd0da2 0x8c411089ad05fa) (w 0xdac0fc83af0756 0x21fc30c887883f3 0xd544c442fd85ce 0x17040ec8a530416))) (q (q (w 0x21fc63688710b76 0x14ec39d818704d2 0x1f2c094805100be 0x3cc3d282fd10e6) (w 0x1e1405880ed0d92 0x2dc443e831901ee 0x2c658e87fb05ce 0x1e1405881ad18b5)) (q (w 0x82a058c0fb10da 0x82e13480591312 0x6d402f806b0fa1 0x21bc105873b0876) (w 0x294c1aa894f08de 0x14bc2dd85c103b2 0x21b43e5861f18da 0x3b407b86c901f6))))) (q (q (q (q (w 0x60458e87fb062e 0x21c407987a50162 0x268a058c87f05ce 0x9ba079c2e70356) (w 0x29341d782938526 0xd461b589fb06a2 0x21fc1a8846f12a5 0x2c7417386010c62)) (q (w 0x3cc07d886d05fa 0x2c63e580b11062 0xb9c0588b7110f9 0x215406a8a188163) (w 0xb5416b825103fe 0xb9c3008c6d0b82 0xbf40588c5b01ab 0x1e0c49840b1963a))) (q (q (w 0x2c443682fd05ce 0x3ce44b80b190f2 0xbf626d84d51801 0x28f21a8c4750ff9) (w 0x1f2a0e7c1cf0396 0x18662ff85218dba 0x119231dccd30fc9 0x3d459186ef96c6)) (q (w 0x1f5a390c6e309be 0x1c843d1835d0716 0x1c6c36586270bc2 0x186417386ff05da) (w 0x18ec008800d000e 0x252c0fe87d68717 0xa0c390c9db0d7e 0x1bbc32b47838632)))) (q (q (q (w 0x23d447984df0b96 0x17fc22d87830f32 0xb9c37f82ed0e36 0x1bbe008800d000e) (w 0x1e0e47985bf16b1 0x1bbc3c187210f45 0x17dc1c587ed0632 0x1bfc141863b03e2)) (q (w 0x186417682e70e36 0x3400380110d96 0x2c94315438b8fe2 0x1ab415a46198736) (w 0x340e685e505da 0x17ec290463b8392 0x15418c80908a43 0xd6c1ab86fb01c6))) (q (q (w 0x18ac50a86f50fda 0x7c436482330c32 0x148417386ff0506 0x1f3c36587df0fe2) (w 0x18ec38d85df0716 0x2460088007001a 0x1fa40488cd30fe1 0x2463a987e50fae)) (q (w 0xe2e22185e70925 0x124e3f885730fc9 0x14863ed8a450fc9 0x1ee448f85eb056d) (w 0x7341858319063e 0x4400386c90392 0x11d43e7463b801a 0xe2e313838a8ddf)))))) (q (q (q (q (q (w 0x1bfc3e984cb0289 0x1c6c00a87ef0ff2 0x2d5c05380c70182 0x16ec311862d07fe) (w 0x110c00680070022 0x2d6a390c6650baa 0x11ec3e984cb028a 0xe2c3f6863b0e42)) (q (w 0x87410b86df1772 0x4400386c90d96 0x2ee436f4721801a 0x211c37f835d0f32) (w 0x734364872106aa 0x1c00886cb0396 0x18240e783d7001a 0x148429787db0dde))) (q (q (w 0x1692249c7db0926 0x242290c451092a 0x2e1423445a588ea 0x110c30680fb028a) (w 0xf1428385208e43 0x40fb83ea8a0f 0x141424180970882 0x258c28087df0f8a)) (q (w 0x302c1a483e48003 0x87410883b3153e 0x310a04bc2990886 0x188c3028bb90996) (w 0x153c000863d0dbe 0x265c1e381df0a0e 0x29c34286ed11be 0x1fbc38b870d0e16)))) (q (q (q (w 0x1fb4332863b0c22 0xa0c23d87d3012e 0x87410b87210dfe 0x1b2436585ef0a22) (w 0x3400880070dd2 0x124c29885010bb2 0x25e302838a8003 0xd3a000c0010fad)) (q (w 0x11ec3e984a70952 0x1ab42f58705056e 0x84436480010f72 0x1ba410e81c9039a) (w 0x600680070022 0x20efc35d134d 0x63a980910b4a 0x1b242f1896f0fe1))) (q (q (w 0x34003801105de 0x7de1ef846c8123 0x196c32e85cb0aee 0x11ec3e942178c0a) (w 0xd2620c83de843b 0x1c00886c90f7a 0x6dc26584fb001a 0x87430280010ea6)) (q (w 0x3400380110dbe 0x1fa210ec6ef0a22 0x43a9821d0122 0xce42f48af08123) (w 0x132c27d421d8f72 0xf1e171897a8717 0x8763dc82e90439 0xfae3588c830d6d))))) (q (q (q (q (w 0x2772220c4a908a1 0x69c51144838996 0x118c08383490927 0x101c27b450588ce) (w 0x148606b810e8a0f 0x130c2a7c49909ed 0x7341748aa88b4b 0x12a443441cd8392)) (q (w 0x129424c83fe8c77 0x108c1b5865c8d5b 0x132c30283df0a0a 0x1e662ff84628f07) (w 0x113a3e2c0f512c1 0x132c3cc47d18bd6 0x178c254844e8faf 0x13440d1807e8fbf))) (q (q (w 0x1fc6264899c80ff 0xd3a42ac4c31339 0x21a617d820f06de 0xb74182804b0611) (w 0x3dc3744309851a 0x31c5c848f581da 0x237c4e681fc91ef 0x65c4f0490b9296)) (q (w 0x252c46f83149227 0x9a40c38396862b 0x24ee46e8948926f 0x254e40786bb10fd) (w 0x22424aec47d0ee5 0x140436c496188ee 0x25964a189608db3 0x115236cc1f10db1)))) (q (q (q (w 0x110c4b0497b935e 0xaac4b0c5e312f6 0x11dc15142ab92ca 0x254c155877292cb) (w 0xaae43f88d1101e 0x1dcc14c8c6112c1 0x25860f889c692a7 0x23324a9c95311a1)) (q (w 0x268645c898997ca 0x79a4d1c033193d 0x171436e49af8532 0x31401984551367) (w 0x26e62f182ef135e 0x26924ddc4d71059 0x22424d2c5dd0632 0x178c22a844308de))) (q (q (w 0x27364d78033018a 0x129c4f0c9a3135d 0x23324f3c9cd1142 0x2b1c26884fb0862) (w 0x68c4f084a50932 0x1ac446e87cd0f6a 0x234c2ee8319132e 0x210c0e8828313ce)) (q (w 0x27864e688a11372 0x27de2f18c6d1055 0x285c46e839b1341 0x2dec4cb87b50d62) (w 0xa8c2ee83190886 0x279c4f088d31122 0x273445089f70576 0x7444a989b91086))))))) (q (q (q (q (q (q (w 0x2daa4a9c8d10bc6 0x254c15549a18886 0x2cf45d042ab90fe 0x129427345ed8bda) (w 0x254e27b84fb0932 0x224dcc05b1615 0x5624e6c4b30942 0x210c25081ab16ce)) (q (w 0xc5419283190f2a 0x234c33186110e1a 0x78c2f38213046a 0x125451f8455101e) (w 0x268c5588033005e 0x1dcc07a80fb13d2 0x175c22181d108fe 0xae52d802b115a))) (q (q (w 0xc5630483d713f9 0x268c25284990011 0x279e1e687d093c3 0x27a44fbc4810ee5) (w 0x228418a89e113f7 0x23324fec4430056 0x152411782390b36 0x1aac0f184190846)) (q (w 0x278422a84c90bd6 0x183c4fd8033005e 0x1dca4fdc9fd0886 0x28fc4ae49fd88fe) (w 0x27ec01588a09413 0x11f44978b0e8057 0x110c0f382990bd6 0x281c51c49fb90fe)))) (q (q (q (w 0x6841798847119a 0x2b1c272840702de 0x11a423384870842 0x268c22a85b90b82) (w 0x9c2218121024a 0x8e44fe802f0066 0x28240f1820f045e 0x183c27489fb0066)) (q (w 0x78e43f82ab0056 0x278422a84c9115d 0x2ae2017c443005e 0x2ec56386df0992) (w 0x1f4422a84a50932 0x110c01781e70bd6 0xa64240892e805f 0x2284017803303ce))) (q (q (w 0x21fc155802b03c6 0xcc0f385eb161e 0xac0f188a1005e 0xae43f84430556) (w 0x313a017c5011325 0xc9414d41e3894a 0x122c0a341e78156 0xac23a8890828f)) (q (w 0x273c0ae402b8556 0x6441cb415b82b6 0xb8c60b422f863e 0xbe0ec802e8557) (w 0x7f23e8c4c31059 0x250c44848af87d6 0x23424e7c87f08de 0x25a24e7c9cf08f6))))) (q (q (q (q (w 0x14d4280891703e2 0x1e5418388d292d3 0x22ba183c319062e 0x2f9445c48af8506) (w 0xc1c45681fd07d6 0xbb4415880f0506 0x110c28b85e305ce 0x11f444888d10ee6)) (q (w 0x273c43f846f08f6 0x11060608440860f 0x17ac22380bb08a5 0x273e4b7887e8a2f) (w 0x234a475c35d11d5 0x273c4b788a117f6 0x114c0148a7e93c3 0x12a42208b8d0252))) (q (q (w 0x13a44f049fb835a 0x27f60c384c093c3 0x195c166851f148d 0x1972503c4cb0cb6) (w 0x1f5c5b18a09859a 0x285e2e58ad114ba 0x1cbc2658601140e 0x1cbc2658a16940f)) (q (w 0xb342d187fa942f 0x18043978a170cb6 0x153452e4a178996 0x28665ac85bb0b7e) (w 0xfdc25d4a17942e 0x101c6004a3187da 0x28f6243841b1473 0x10c4522c4991801)))) (q (q (q (w 0x78c61b84fb09ee 0x2024526c7fb0346 0x10dc2198c0094a7 0x45c20c846494ab) (w 0x298e2648acd09ea 0x1ce1f884ad00e5 0x282c532cb59101d 0x2a3612c808294ff)) (q (w 0x1fea01ac1190069 0xd254ec7fd03ba 0x105420484fd023a 0x192432282a7081a) (w 0xd4313880e806b 0x2a742798a631802 0xd6494880d13c2 0xf441eb8b091005))) (q (q (w 0x1cd4232826900b2 0x47626481b5022e 0x47608e8a251011 0x203401a84a70ff5) (w 0x330408e8800806b 0x202208ec10d1302 0x203c26784fb0862 0x2f943158802854f)) (q (w 0xe3c366880912c6 0x6b439a8a7704d2 0x1ff4153817d036a 0xd7430a8801023a) (w 0xd453f8a530f36 0x476660810d1302 0x2f9410481f11005 0xe3c36888090d3e)))))) (q (q (q (q (q (w 0x1cd453b826900b2 0x14bc0be81b5035a 0x294c3cd835d0c2a 0x4344c0803514fe) (w 0x2d3c52342a79982 0x1a6c3fe880f11ba 0x7c4584820913ea 0x2022204c80307be)) (q (w 0x16420484158a8a 0x10261ae852f04d2 0x1405e807316e9 0x200c31587fc80e7) (w 0x1b345f2896313aa 0xd74400838f1012 0x1dec0c0803514ee 0x24c2098c00806b))) (q (q (w 0x20240e3843b098a 0x1cc407803504ba 0xa9c204873500be 0x1854529879b023a) (w 0xc0868cc11302 0x283a01ac80114fe 0x47640780738bf6 0x18b432b4035806a)) (q (w 0x13d421a858d1802 0x260450742a794fa 0x25440da87350812 0x1314600843509fa) (w 0x203c2fd8a7d054e 0xd44048a4d0f36 0x13a4086800314fe 0x1b7406a40359002)))) (q (q (q (w 0x2c243f989811512 0x151440189f500b2 0xd601a8801021a 0xe3c0f8893b0d99) (w 0xc7c165835d1006 0x187c40685bd1302 0x9a401a86e316b2 0x5f44a881b50e6a)) (q (w 0x10d463984fd0ef6 0x20242fd84e9021a 0x1962153c80f0ffa 0x12943fd440993f2) (w 0x1e6c60082a70d3f 0x134c26284cb099e 0x6d461f42a7901e 0x24ee077871a8dc7))) (q (q (w 0x200c2b781f119b5 0x2d642dd8bb10cae 0x9a440085fb006a 0xd7415381c70e6a) (w 0x29343cd80e71982 0x43408e89811012 0x23745a74035901e 0x27d61e8869b08ca)) (q (w 0x1644fccb090412 0x2414401852f03e2 0x2416406892917ca 0x2ec44ce87e707bd) (w 0x16ec2df86150d56 0x7c44fc46158bfe 0x16430a8be51006 0x2414318880f192a))))) (q (q (q (q (w 0x9a41ae80350ffa 0x1cd408e8cc11302 0x202452681c70f36 0xd61538801021a) (w 0x14b208ec0f91275 0x10544c642a797e6 0x2c8c26d8c00882b 0x24643248587093e)) (q (w 0x333463b8a1118fe 0x24a41738bb90766 0x20344a1856d0c4e 0x185417889428c2b) (w 0x174410384688c2b 0x151a103c2c9059a 0x127c60088db07ae 0xd941cc885f18fe))) (q (q (w 0x1ee4103861501be 0x15b431385fb1252 0x37e221880d1286 0x135460084b11705) (w 0x110c06f8b99084e 0x37e40686270bf6 0x203406f82330ff9 0x3f446340df8ff6)) (q (w 0x34207ecb510202 0x2bb458741018006 0x37e06f880e840f 0x8ce21884351801) (w 0x3002164c1af09f9 0x2dd427b4399895a 0xbc230aca2515a6 0x8ca3dcc035142e)))) (q (q (q (w 0x241627b84fd0986 0x30023dcc7b9101d 0x110c0e2840b17c6 0x43c05387fb1342) (w 0x124c3cd817f01ba 0xd43aa87d10466 0x14282493b8bfe 0x30041e684c90fe2)) (q (w 0x7142058be50932 0x1fec4d085e30886 0xd43aa810f014e 0x2f0c39a45058bfe) (w 0x5f40bf818b0f36 0x1d5449d80d70a0a 0x130c1cc4505806a 0x6c45128615120a))) (q (q (w 0x289434f8c008733 0x12643fd4615920a 0x185648286150d3f 0x2d7249dca0b17c9) (w 0xb0c40785b50996 0x24ec40185f703e2 0xe840d3879b01ba 0x1a344b188dd0c2a)) (q (w 0x16c1cc877b0a0a 0x230417280350eaa 0x106451c43998f72 0x186c1d084fb09ee) (w 0x23842dd862d0f32 0x1416265865d0cae 0x18565f285bd0595 0x172c5688b630fad))))))))) (q (q (q (q (q (q (q (q (w 0xe8427d47998996 0x2954203843e9183 0x147c27b84fb07aa 0x196c2a383a10afa) (w 0x25bc29787990732 0x17fc28284cb16b2 0x40c4ee45059416 0x78c522493b8c1a)) (q (w 0x1efa482c905144a 0x28ec3cb498187b6 0xa242a947978bf6 0x27e64b584fa931b) (w 0x282e3aa84770ff9 0x314a0cdc4df0335 0x43a507c1ab1516 0x250c3fd4a11814e))) (q (q (w 0x11f43aa4a179016 0x14143ff82ef1473 0x2caa282c80b142e 0x1ff4405807305de) (w 0x2412039c80f0a0a 0x11a2282c7ff12a2 0x1c6c06883db023a 0xbf447849058c12)) (q (w 0xf540a983de92a3 0x10ae2158a8c87ab 0x202250bc60d16fd 0x1fec24c82338466) (w 0x291623d87fe9477 0x29dc47e4a3b9476 0x238446d4a4d8baa 0x8cc34f87fe94a7)))) (q (q (q (w 0x106452942338ffe 0x1634404441d883a 0x195c3fd85e30c2e 0x28f451d880b0bf6) (w 0x3d441644898912 0x1224407458d8bfe 0x1a7e23782328913 0x1ff452ac5ff0f79)) (q (w 0x13a425c8a3d0d3e 0x202c06f86310466 0x122460084191476 0xf342284233880e) (w 0x12e626588148913 0xcba09cc3ed0271 0x1e2197c57709b6 0x8cc27b407980ba))) (q (q (w 0x1814549469f89f6 0xf6e1ed8bd6902b 0x183414a80ff05ad 0x28ee0628a7085af) (w 0x1a7a2aac0c50aa9 0x203c52e84cb022a 0x11ec405469f8886 0x47408880291342)) (q (w 0x1a7e34f87fe8223 0x2d45864a3d88f6 0x28ec23480450e36 0x28f440585e30bfe) (w 0x44434f471b8886 0x9a458441118e36 0x1a439a80590d3f 0xf441ef8a31084a))))) (q (q (q (q (w 0x18c407d87f301f2 0x2e9c11984151006 0x1cc3fa80df0886 0x4744058801006a) (w 0x118c17e880e80d3 0x178c2ff8b5700d2 0x47406284431016 0x1994526877a80d3)) (q (w 0x1ffc0da89c28467 0xe1c30780c508f6 0x58c242813285fb 0x1a4433d807702ce) (w 0x98c4df831d0d52 0x52417e8735030e 0xb04144828b0466 0x184438b86c50d32))) (q (q (w 0x1fdc332835d0b4e 0x1fcc2f98017100a 0x11ec28240778baa 0x44454280771012) (w 0x3ec06b811d00d2 0x2022034c0f50f36 0x2e9465b880f065e 0x110c034880d0bce)) (q (w 0x29745224069823a 0x1de407844300d2 0x23540f88501076d 0x14bc3f988010bee) (w 0x11a41e88b5918da 0xd43ff86670bfe 0x247c18f845b1212 0x200c03987f501be)))) (q (q (q (w 0x2d406080c5120a 0x1a4407895116ae 0x1dc40585e30886 0x168c04c83be80d3) (w 0x40203bca5517be 0x132460041018016 0x18b40ce41118986 0xdc41b58106823b)) (q (w 0x23e442e875a8267 0x59e0348a3882c7 0x196c59882571321 0x1dc0e2419d8c4e) (w 0x672119c443174e 0x1ee44b742638bce 0x202c03987ff0bc6 0x1a43aa848108fa))) (q (q (w 0xb341784289901e 0x299217ecb630cba 0xbf430d431d8bc6 0x29545ef85a3063a) (w 0x1a440580730bc6 0x9b2034c80f0c0a 0x195427a84f7035e 0x9b621a84f480e7)) (q (w 0x132c651813d175e 0x21e400d886d065e 0x19a443e887f10de 0x3d41b642fd8cca) (w 0xbec1188ca6863b 0x2f8c5bc846886db 0x105636b8890876f 0x12163b080ab0f0d)))))) (q (q (q (q (q (w 0x173c1e8855715e5 0x1416081846708ca 0x155e06c80db0d4d 0x36e06c80db0ce9) (w 0x169e418831f0f09 0x223233ac449133d 0x1dd2348c4770902 0x29d441e4699830a)) (q (w 0x24f41b946a79192 0x20f21b9c28d137a 0x237c4bf46d794c2 0x2d406283f48e37) (w 0x8be134822e8e6b 0x2eea29ec1b90a79 0x11ec3e984cb0d5a 0x1f6c2b981cf07ae))) (q (q (w 0x1c00887070122 0x1f4a0e7c7e5001a 0x43423f813314ba 0x340088443039e) (w 0x4ce1b286ef0f96 0x120a0b1c5ef02c5 0xf7c23441cf8c0a 0x1264252884a88ff)) (q (w 0x105630784148907 0x115a356c4a71945 0x178c6364457894e 0x1d5607d88f48ddf) (w 0x4f23bdc4cd1275 0x135c2c6479b898a 0x226109808889af 0x14aa1c5c1b70715)))) (q (q (q (w 0x40c428452b8c5a 0x1ee630688468b1b 0x21523f9c5e313c1 0x133c63d47f58892) (w 0x107626d841c8fef 0x149a074c5f901d1 0x177419145278c0e 0x3f630480fc8647)) (q (w 0xaaa400c5f712d1 0x17b420a42ab81ee 0x17b626d8a52882b 0x26e2370c5f70dc1) (w 0x14d401748038a76 0xdce4908372805f 0x1b62402c5db1215 0x199452646d98a6a))) (q (q (w 0x211e5f18a0c901f 0xf8204ac5350129 0x18b435243e18f06 0x181c4a78a728d4b) (w 0x214653688428f07 0x17244d6824b0a51 0x24372424b8c06 0xf042c486fe8a53)) (q (w 0x3fc0fb4589877e 0x8120fbc60d0016 0xc94235420595c6 0x3e438c446b8bba) (w 0x12a40b2485581de 0xb9c51580d482cb 0x1814265899c81ab 0x2e605c8b6890bb))))) (q (q (q (q (w 0x288a0c8c1910981 0x21ca260c4cd0a0e 0xed2283c88503ba 0x172c2e183ed15a2) (w 0x141c26588b891eb 0x13d421a88b2920b 0x22e2482c4af120a 0x2f9c26484f5083a)) (q (w 0x141c25784f3120a 0x241608288588a0f 0x23940f1812b1759 0x5e626981a302f2) (w 0x186a484c49910f9 0x37c494890b85da 0x131e263854e923f 0x153e27b84d311a5))) (q (q (w 0x48442d800500c1 0x2f2c03f873502ee 0x101c5d6841f0866 0x68c263854f09da) (w 0x10c4465407f8fda 0x5de2038499175a 0x234a276c4351195 0x13dc5668bad098a)) (q (w 0x1d24521888e8a9f 0x6d427887930b46 0x13b42a781ad022e 0x1bbc41487b302ee) (w 0xbb440682ef1082 0xbc44b741778fe6 0x43414c82bb13b2 0x5dc27d454f870e)))) (q (q (q (w 0x168c5dc8943022e 0x1cd63b8887d0996 0x13ea3f9cb2d0d71 0x1074460480d883a) (w 0x12645b18bad0cba 0x2f7c4838943094a 0x210443e823314aa 0x132c2ff87ed0a9e)) (q (w 0x5b4666834e8a9f 0x173431784fb056e 0x195c32e897b083a 0x12645b18a67175a) (w 0x168c5ef863b094a 0x1fb4221823314aa 0x37c59a84cb0bfe 0x21f442dc92916b2))) (q (q (w 0x1cc09f49218576 0x196c0b48bb7013e 0x54c31687390cae 0x2eb44168a010892) (w 0x132c27a841d0bfe 0x132c27a84ed00e7 0x37c0f282b702ae 0xdfc2a7800305f6)) (q (w 0xe844148107199a 0x1dc412b816d059a 0x112c47081170cb6 0x1f5c45d896f0b96) (w 0x17fc3558a5508ca 0x2f7c43e409f8996 0x17fc32b8b5916c6 0x153c41441538996))))))) (q (q (q (q (q (q (w 0x29744ce8b630a9a 0x27c0a985bf1252 0x1cd426585ff0cae 0x1cd42a7892082a7) (w 0x2d641ef8a071052 0x27c0a985bb15a2 0x21f204fc4cb07da 0x1f4425e41538952)) (q (w 0x19720abc5ff0b46 0xb340b4c65b0f32 0x132c2ff8a190e5e 0x12f42a7885a84af) (w 0x55c12b88290e6a 0x54e48484cb02a6 0x132c0a9807309ed 0x13dc20384fa80e7))) (q (q (w 0x132c039809f02a7 0x27e45e86aa80e7 0x1f520abc283134d 0x95e3c981b513ae) (w 0x25aa17dc5411809 0x59403f444986aa 0x12945d6407f92e6 0x13ec27e84cf098a)) (q (w 0x1b740bb811709db 0x29bc455454d8bf6 0x2b9c3a4826900b2 0x59442086db0f8e) (w 0x25cc07880eb098e 0x20a417781170a5e 0x1bbc36e89070a9a 0x3ae2fd891f10fa)))) (q (q (q (w 0x3ac03f817709d9 0x3c40d6825681e3 0x20a417787b31082 0x247c37786dd00fe) (w 0x3ac039888f0bf6 0xb0a03fc8d310fa 0x1cc46940eb998a 0x1fc3b88477111e)) (q (w 0x1fe0d1812880e7 0x1e5a078c2691605 0x136432d41778ae6 0x173c50d42578c5a) (w 0x15365b284ed9476 0x17644cb83110b05 0x17c02e86da8623 0x153e0d181210fba))) (q (q (w 0x5e61aa817911a5 0x17cc3878a790c21 0x153e063854e8b07 0xc2c3c984a90a35) (w 0x160c36883910322 0x5e42a7874904d2 0xba4420810d1112 0xbb446780c7150e)) (q (w 0x11d444741798346 0x233c0bc80f50323 0x10c45d6417985da 0x21440f184c712e6) (w 0xbb446782e902f2 0x246a0bcc8cb0346 0x6422a7c4450932 0x1cc46784a50e0a))))) (q (q (q (q (w 0x1674126827a8b07 0x71c32e8ccd0ad6 0x1672368c4cf0aee 0x10c4368470f8ad6) (w 0x5e446986d19196 0x160c5d682df05d2 0x1b420bcc89f0a9e 0x153c2c18bad0576)) (q (w 0x5140c8415f82be 0x1cc467815f1052 0x153c2c18bad099e 0x1534091415f913e) (w 0x17ac06381a300fe 0x27e203fc179113e 0x133c0af81b7140a 0x160c5d680c70fda))) (q (q (w 0x1ecc0bc889f0a9e 0x233a03fc8d300fe 0x1fe03f86bb08f6 0x31c51d8027183d) (w 0x2cc625415f8bd6 0x1f82059c28d0186 0x2ce20bcc30b02fa 0x16fc60f41918b76)) (q (w 0x3bc2258a5c8a9b 0x1fe03f887c8b07 0x17cc308895b13f9 0x140409d46d186ba) (w 0x2b2a09dc5d70a62 0x91c38047358ace 0x165e2a48596848f 0x1c0660083df1401)))) (q (q (q (w 0x11423a4c3991455 0xd450543cb8796 0x9dc138403588b6 0x13d425487fa84e3) (w 0x1e4e01a87fd0222 0x183c1fb80690979 0x44427a80df0c62 0x1a63c980350ffa)) (q (w 0x1fd43808c950e91 0xd43fe85ff1802 0x27a034c06901bf 0x24c44ff809f8b7e) (w 0x17fc64a87490732 0x1a41f680350ffa 0x10d421880de806b 0x1fea01ac809006a))) (q (q (w 0x1dc587406982ce 0x1a43ff40df8886 0x11bc3fe4069806a 0xd601a87ff00d2) (w 0x202a034c5fb0db9 0x1fea01ac03506a2 0x322a01ac0350512 0x101422840bd817a)) (q (w 0x4761fb811c8223 0x2242024c4250091 0x26a4137416792de 0x2242144c3390bd2) (w 0xce414483a9163e 0x812144c2e90f9e 0x8160f586c50d46 0x301c58084351115)))))) (q (q (q (q (q (w 0x133c510435189fa 0x2c04448888b0733 0x22421a8c351094a 0x1264222812b0e72) (w 0x11ec5e8888106a2 0x220c2ad850a86a3 0x15ec323442591de 0x15ee1748a1c897b)) (q (w 0x223c4408cb917a1 0x20cc44586650cd2 0x1a443b0435186a2 0xd4630783510c8f) (w 0x21b2380c97110d9 0x133c61c474996aa 0x192c1b6859c8f27 0x15ec01a47978ac6))) (q (q (w 0xdc41d187a68af7 0xa4c4e9479986aa 0xd2149c2e3075e 0x11f43b047d7924a) (w 0x2c02144c2890fdb 0x2d541b785790d2a 0x129c15788910b02 0x1a563e7886d0bce)) (q (w 0x1a145df80a708a5 0xf1422747fb8de6 0x171440c87fb15d2 0xc2c0ca8b370a62) (w 0x23ec2ad8579110a 0x217c47782af0482 0x220c01a87cf0bce 0x21b444889031502)))) (q (q (q (w 0x190c5348ac4832b 0x15cc5908bb106e2 0x9063138c270482 0x220c28582890069) (w 0x189c4b584bd0ab6 0x22044488241110a 0x2c042f387cf0d2a 0x65443684b1093e)) (q (w 0x9041ce89588483 0xd443e7886d0bce 0x12c443642419122 0x326445284871602) (w 0x22440ca82411032 0x183c34841959116 0xe1c4aa82418ec2 0xd440ca888f0cc6))) (q (q (w 0x99c033822c832b 0x1bb42af822703aa 0x13c42778796844f 0x15cc5948bb11602) (w 0x189c3e78c270d4a 0x19943a4888e845b 0x65444588331122 0x126c1678a9884cf)) (q (w 0x18a2144c627098a 0x126c32e8a990b16 0xabe5e38b01098a 0x99c157836d0e01) (w 0x19a444088910f9e 0x222c4198665111e 0x46417a4267832a 0x2bec0e88857056e))))) (q (q (q (q (w 0x156c57f8b010db2 0x24645b7849b0956 0x221444186271202 0x74615d85e9045a) (w 0x2f1c24d84ab1601 0x2b6c3e78c1d190e 0x1d840638450855f 0x1bb428483a3078a)) (q (w 0x1b34367855b11ba 0x21b41c784a71316 0x175c0be81d10616 0x8b444285010a6e) (w 0x1e9c1ae888306a2 0x223c3348881055e 0x183c44588910cca 0x2c020e8c1951066))) (q (q (w 0x158c3cd84a714fa 0x23fc2bc859d10da 0x10ec0da82f50662 0xaec0e882690e7a) (w 0x99c1a886270f9e 0x223c3348881006a 0x222c41988910cca 0x2dba0e8c60f032a)) (q (w 0x2cdc3c18579132a 0x17a456d81d11032 0x222c1a887cf006a 0x224431386691102) (w 0x6544198665111e 0xbfc1448b0083a3 0x217c5988221178e 0x179c253897116aa)))) (q (q (q (w 0x220444587cf10da 0x223c44886270cd2 0x99e0ca88330cca 0x206443684a70849) (w 0x99c1078579166e 0x2204116888503a2 0x19943348891111e 0xd440ca88331116)) (q (w 0xce401a41958f9e 0x13142678b0083a3 0x12642188b00845b 0x99e0f184f709f6) (w 0x3a144c4810ee1 0x196a157c7f50fe2 0xdca167c6030c5a 0xbfe2df85c505be))) (q (q (w 0x7407080e5015d 0xc04110401d831e 0xcc626d8aaa8603 0x110c5d58c0d1985) (w 0xd4625283ca8673 0xd21b6c0f907b5 0x45427643738fb2 0xa2c4c644258bd6)) (q (w 0xa3416f8aa88517 0x12f626a811c8937 0x21b2075c1f101d5 0x17dc07544ed88ee) (w 0x12a427b40eb8506 0x135441644f18362 0x2ea44f245098c0a 0xb7401a45378bd6)))))))) (q (q (q (q (q (q (q (w 0x162e265878285bb 0x21b22b5c4110ad5 0x1fac01a447988f2 0x10c02082d08b8b) (w 0xb4656f80348087 0x19f20fcc1f90a4d 0x1fc3b845278a92 0xea45908b9c80ff)) (q (w 0x190e23a88808bd3 0x1d7a331c4751105 0x1cc44f46958162 0x1b6626282ce80e7) (w 0x17b62be83d70bd9 0x192a380c43709f9 0x178c3364749895e 0x7644a583528f2f))) (q (q (w 0x1f661738c4686a7 0x125440247eb8bc6 0x11dc44547f186a6 0x178c5ac8a070ff7) (w 0x21e43f5876d119a 0x11f444d47fd904a 0xd9e1b38a2e8fff 0x20263fe846f1135)) (q (w 0x20264048b3b1115 0x1db2239c4731115 0x226c40482e708fa 0x5623fec7fd104a) (w 0x3cc4364147828e 0x16f416589b081e7 0x5663fe8be50ffa 0xeea2dec9cd1749)))) (q (q (q (w 0xb221ddc5fd0a8a 0x7644c942c9895e 0xc5453547fd8506 0x16be2d7863c9013) (w 0x18f62f18443089d 0x202e43f85e31311 0xf2a42bc5bd161d 0x48a1e5c009139a)) (q (w 0x137c07e485b9846 0x63e06b818e81fb 0x1d7a42fc0f90dc9 0x186a444cb43120e) (w 0x21e43b685e305de 0x22262fe88890a8a 0x22963af85e315b9 0xc4160828b0579))) (q (q (w 0x15f45e2428b8576 0x22f630a883c9177 0x1eba47fc5e51215 0x54c5a0490189a6) (w 0xd7448087af0346 0x1b6430a88bb117a 0x226a481c35502b2 0x202c48189098c2a)) (q (w 0x80a481c889114a 0x242440542038506 0xfa61e883e89213 0xc2c18b8c490e65) (w 0x6d4530838e8e67 0x274427e490b82fa 0x1b3c4854919894e 0xa74618894b09fa))))) (q (q (q (q (w 0x177c0ec84ab0e66 0x189c3cd88a71682 0x247c141880b1652 0x17f431885e1191e) (w 0x23ac445473382b2 0x242c27b84cb1202 0x1ac44a588dd0d9e 0x56430a88a71976)) (q (w 0x15f420c82a691d7 0x2d042d28878854f 0x132c27d8153083a 0x21e22bec5f91116) (w 0x54c1538b410932 0x294444542a789f6 0x7a415384cb09a6 0x242c2be899b0582))) (q (q (w 0x1ac44a588dd0d9e 0x17f447588a71976 0x185418c82830576 0x240c39980731016) (w 0xa9e452890902b2 0x311a2bec85f16a1 0xd42f282ed17ca 0x202a153c8a5054e)) (q (w 0x18544054733917a 0x2224153873290bf 0x2d41b683bc854f 0x110c0e2863d174e) (w 0x8140748c5c9113 0xaec01886c50d0a 0xd2074c1d90506 0x3bc5a845378a6e)))) (q (q (q (w 0x2ffc4f8457d8afa 0x1b7443c48bd93e6 0x1ccc1778a2b0bfa 0x156c42786be8e67) (w 0x15cc2cc8b4b09fe 0x202c59081770596 0x15043ac8753054e 0x7640ee87710bb6)) (q (w 0x1ccc3af8765006a 0x1db2165c7330eda 0xb2e39982cb0a8a 0x1d6416583bb0ed9) (w 0x137452a42cb8e66 0x1ccc3b643bb87ae 0x15142b6875e8b33 0x1ccc16587610b32))) (q (q (w 0x166623782a68597 0x67c03c47338ec2 0x213e42f88a680f3 0x1dda475c9470069) (w 0x17f430e490189b2 0x7644d249038a8a 0xd448fc2831217 0xd740c4888b1206)) (q (w 0x213c39982a70cce 0x2c02481c1590596 0x15cc4f5859f0836 0x202c12e87771202) (w 0x213c15386671222 0xa0c2a289030f4e 0x1dde165831902b2 0xa9c1aa81771015)))))) (q (q (q (q (q (w 0x187401a41778a8a 0x15140bb87770c3b 0x166444587330bfa 0x2e24548885a82ef) (w 0x26643ae419f833e 0x2ee443c45998bb6 0x1db43d781771016 0xd461581768e67)) (q (w 0x6243b688a7123e 0x199c0ac873306ba 0x5de42f82cb054e 0x232a153c1dd10e1) (w 0x21e20bbc17710be 0x1d760bb8733991e 0x127c5758bf71015 0x110c4f28889168e))) (q (q (w 0xb2c1c380010eba 0xc6a165c1770bc2 0x323c43c844306da 0x222a165c2cb02ee) (w 0x5dc647887903ba 0x12d43c341778596 0x5de0bb88a48597 0x1c6218dc0091835)) (q (w 0x11dc440475d88fa 0x1ffe3ff81768eef 0x15162f289c50a8a 0x279a427c47d02ed) (w 0x17941f687f7174a 0x132c06f47f78a8a 0x15145f287e51116 0x37e0bb84770bca)))) (q (q (q (w 0x1114228835115d5 0x1fdc06f87c9019e 0x37e01a85451016 0x1516419831f0f0d) (w 0x17945f287fb02ed 0x14a600785288f93 0x1f742948ad70f91 0x129424c85e517ca)) (q (w 0x1f2623e88808a53 0x17945f285290ffd 0x37e43c803501be 0x37a294c1af0e01) (w 0x37e01a85e517ca 0xc6a145c8dd0515 0xbc430d431b801e 0x4340ac82bb0bfa))) (q (q (w 0x178406f829902ee 0x24543bc889a85e3 0x323c06f82990bfa 0xbc6427873305e2) (w 0x226a2f2c1a70981 0xbc440586151692 0x1c0602d81768c2b 0x16fc399cbe510f1)) (q (w 0x35c06e87a50f76 0x124a3ddc15902ee 0x20c43d2873b06c2 0x43c0c6817f0316) (w 0x1c04437886d0f76 0x1cc23586b90d12 0xbc40ac8283109e 0x5fe06f81770156))))) (q (q (q (q (w 0x2c1c24c84a515d5 0x17f43de89dd0466 0xc542f18be50fca 0x132c405418b8886) (w 0x222c0c5c18b06c3 0x24240bf85e317ca 0xeec083417f909e 0x1400185bd17c6)) (q (w 0x4340ac82bb0bfa 0xeee22185e302ee 0x1a1437887250b31 0xc642ee829d0d6e) (w 0x124e42f887888d7 0x1f7c1dd832109f9 0x204a2ccc4430952 0xc545d784ad06c2))) (q (q (w 0x289c2cc87330b7e 0x2f943c743618362 0x24241b087850bc6 0x62e0c5849286c3) (w 0x29c3d4818503bd 0xeec30a8b0f01fa 0x202c43785e30886 0x1f4c3c488350632)) (q (w 0x5dc0ac82830316 0x37c17880730bba 0x37e0bf884f06c2 0x37c2f18be51115) (w 0x5dc23b80df10da 0x132c2fd816881bf 0x1aac616809e81fb 0x566265809f8b76)))) (q (q (q (w 0x14a20b4c5ff1401 0xcdc01a4177895a 0x616175803482ff 0x29520c5c2eb0ef1) (w 0x4720efc0df12a6 0xbae06f85fb098a 0x2642178c6bb0069 0x181426d88db0846)) (q (w 0x172c3168af8866f 0xeee07a8bd486c3 0x195c2ce86230e11 0x14a631d80348927) (w 0x29ea066c0cd0069 0x10d44b645998992 0x15e460186588b7b 0x19646648c768bfb))) (q (q (w 0x137c51646158c4e 0x1a062ee86808c77 0xf561fb84d507a9 0x1fe40c985b1134d) (w 0xd42355c5dd062e 0xba401a4351818a 0x1aee20e838a85d3 0x27604e809914b9)) (q (w 0xd21a0c3410069 0xbb401a41e183c2 0xac6158803485db 0xd215ac2b50069) (w 0xacc01a42d985b2 0xb8617080348567 0xd2194c3290069 0x31c01a4335866a))))))) (q (q (w 0xade15b8034818f 0xd2068c29901a1 0x2ec01a40c98192 0x30e06180348177) (w 0xd2154c2a90069 0x17ac01a40cf819e 0xb7e16f80348bd7 0xd2146c28d0069)) (q (w 0xa3c01a42a5854a 0xbce14c82f2851f 0xd21a6c2990699 0xd1401a42ad855a) (w 0xd0e1a18034868b 0xa5a2c2c5850069 0x292401a42978532 0xc1618280348e03))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,12886237208),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(13,16979599447),(14,11693328931097654785886927603960318491178777640981),(16,631417429234187251788138356884),(21,2080933),(23,3800484180133484576788),(24,1491011),(26,1474612),(29,108202661339683947196882988),(30,11437841578103627202598),(33,855785096552194183),(35,113260906135695),(36,15436669071),(39,74356280566225577106915463),(52,140204444393656),(57,138555176222816),(58,596749970605233053198351302801),(59,75263823593770421912248452),(60,7674561691126296838279),(61,11806492703663564521501),(63,138550612819992),(68,7121222419309793493125),(72,10939588632),(74,1072164286016599082043380785205),(75,1148557007630540963),(77,1148541613997547665),(78,1148541614467227795),(79,9408947497805815726295),(80,93091900318798168300339236),(81,116010960257179),(82,968374535534575763),(87,1033125766064871882756),(88,136903426236569),(89,609126650177159000425409749141),(91,6678405983748827086872),(92,1098999269652930707),(93,117107988783156),(94,5903665252851260727429),(95,548888),(97,84122639835188),(99,117108257234996),(100,86321663090740),(102,117108525670452),(103,117107988668468),(104,5756068780064155664437),(105,139103321989303),(106,616566985646740855215235473558),(109,14647012049144898576388),(111,2040039),(116,8782575544270816240780435528261661),(117,463926290647785494),(120,316944084526723304384725393416),(121,136903560691895),(126,9408961002007292469438),(128,810733705035423879),(132,963857191877664901),(136,990909030037299348),(142,9408947495057036656859),(149,123709756276891),(152,2150128559605231334346751075393563),(153,1148524020670759033),(155,77075699505508196780597405),(156,1144037465621373086),(157,38690090871218107872747588),(158,139103322226907),(160,11363757332347545362452),(162,999917329071923353),(163,4482878044082744748514611005898892),(167,117655865204822),(168,117660630065216),(169,123709957972128),(171,2596435651003860257738106603831316),(172,9408947497805815750871),(173,5111711971772587458231506138464396),(175,7859141737247776252037),(177,906280312082334367367880622150),(178,1148541614333091997),(179,1121530461996646486),(180,1121520016971980998),(181,1139543212782297220),(187,123708816728209),(188,3833774070472906473797053997129776),(189,1112492474403037332),(191,106115556941876),(194,136902151184436),(197,9335174021313602265273),(199,3062960798467169325983717952733216),(200,1130504673687797908),(202,117656402206806),(205,631423777865749263454431338653),(206,77078356160953570572337314),(207,72542338393935829594701969),(223,120960574455949),(224,1139534415213011092),(225,1085491220154163345),(226,1121517267924459668),(227,1085491220153835665),(230,959372835650035865),(231,1148541614467752086),(232,139101174472756),(233,9335115471768325136545),(235,71946818293835833033059999594930405382),(238,16980287575),(239,9187491980683735900320),(240,95118829854772),(241,1085491219550281888),(242,11544076420),(243,11363757328497979400217),(246,9076622340863509913639),(251,69521425950599287018021011),(252,631422266339440779555576758432),(253,609138438938087850119729102982),(254,1387164214594281522),(255,126455515504774),(256,126456052375686),(257,8782600306698821966944259918979125),(258,130870573873289604788248612),(259,604179122219603297817372844164),(261,31434469665966105446055953),(262,32038895664264827462058000),(266,30528586971505176942649375),(267,631422266302677912840251293830),(269,7859182271293958594710),(270,1139516819536814132),(271,1400675013476409397),(272,102266259734690),(274,13209201878897367900213),(275,8458074324795254058363747674857489),(278,9408852910117939150934),(279,11806492736650255507473),(281,9187478468785342161058),(283,1144045712428351662),(287,303566435420301727351683638885278209376392),(288,117657945710678),(290,1013431975909269657),(291,13540410107939457957927),(292,9224480056518964297906),(293,631425288912419899384035377314),(297,77078356160951372085706926),(299,1148553159608090783),(304,1783483730447704081),(305,77078356160941475810156706),(307,72846082666531356390195286),(309,107598678076773038303649797),(310,1085491220154384589),(311,1085473625552068770),(312,1085469776657268881),(318,11363757363134139375652),(319,77078245493997728710770894),(323,262474420603564631530274086916),(324,138548666663033),(325,1022574139672391735670175088644),(326,12282388532),(327,12550823988),(328,968373436022988947),(329,4990069519117602404421700014047385),(331,100067571884085),(333,1387141674136010772),(337,16712130646),(338,103915862663220),(339,16979361879),(340,103916265185332),(341,7932969247039242313863),(342,134702859329588),(343,9076811512392852275335),(344,9002857885867223318580),(345,9002857885867223187508),(346,9002839868169239298100),(347,9002857882567748780084),(348,76471679362599595298521236),(350,1396149973036613654),(354,9187442420738211446838),(356,1139534414742790289),(357,9335047914476721061916),(359,1148544913472446654),(360,77077913330981370321977396),(363,968375087236694163),(364,828757449729155124),(366,106115288719412),(367,101717107744820),(368,136901614297140),(372,106115288473652),(373,1148554810285105371),(374,136901614051380),(376,136903493099572),(377,1116998273120780341),(380,124826092160020613624643610),(381,1333121018596032520),(382,116556890579009),(383,63777921358654241313570964),(384,1130507421997170850),(386,1148524020133707828),(387,17047625825),(388,1148524020133961863),(390,2150098845719558045365482201071620),(391,96718788498638895130607647),(392,51177732271744540592822693277680771078),(394,1040455223410835663),(397,981900731069595794),(398,7932969247588931018888),(400,14027366532),(401,1387177408264028205),(404,106115557187636),(405,869298643609600157),(407,1148557009375387855),(408,9408956492909435781240),(409,77078356138405333248000157),(410,106115557072948),(411,1148557007630516431),(412,76473413541208803838730374),(414,8892393607403165769904),(416,103915459944500),(417,139100905906228),(418,139100905775156),(419,13134604257418516668452),(420,126457864577158),(421,1135012671898681519),(422,1135012671898484789),(424,1013427027905290373),(425,126038634221541425678876725),(432,631425591623544188307430932628),(433,596755108134178589692453453983),(434,1148524020670759074),(435,8523265057949247488175),(438,1040449725516685447),(441,77078282130749906077515828),(443,1148550410023739551),(446,2596405951323471168592803027877920),(448,5152281742740121736583994464714894),(449,9371810785588952809630),(450,7932955736791659626649),(453,9408852905719489896601),(454,9335137992516582973585),(458,1148555359033942175),(460,1148550411231813792),(461,1396172513494884405),(465,11437445230550092865561),(473,1139528917520195737),(474,74357424408490929508958342),(475,9076834030390988685449),(476,9187469458837173674137),(477,7932969247588931018900),(478,887298196832829572),(479,896305396087570564),(480,950348591616016516),(481,1884387),(483,968380035038994585),(485,8043739796118229385349),(486,13691822212),(487,14228693124),(490,1148553160346525911),(493,1040449725516660871),(494,9076870067984973611171),(495,126457663250566),(496,5172583969359073115189290684530822),(498,139101979844796),(500,12101960385859286499336),(501,1391668916484759605),(503,923326993851793540),(505,262463238002862224959869075460),(506,932334193106534532),(508,7261870196598804012851694345314342),(509,986377388634980484),(510,999917328065093785),(511,119860593524899),(516,5172633493308611860998267505737872),(522,9371891827838632796279),(526,140202162659535),(530,64382089111533783996244101),(531,1148557009710866622),(532,9408924958913065140383),(533,131402243891334),(544,1013427027301343385),(548,140201759989823),(550,316949224417000704401096286225),(552,120960574849172),(555,1139532216055480416),(556,1130537661654278292),(562,122060220711062),(565,2596457946922069666595592298971172),(569,131955757424665),(572,117661972242457),(575,74357424376962983069401222),(577,9150598491986426708088),(578,7895909108658213396501),(580,990909029701288068),(582,1139543211641372845),(583,864795044384989340),(584,1148550411030487230),(585,4237488716613727274551724015734868826796228700),(589,959367338091905177),(604,77078356133924276428005582),(606,9408947495057036632279),(608,1013428127416975519),(611,1013430326977101983),(619,1121516718168203417),(624,1612420065151197271),(625,1008928926440464542),(627,1035947775090065607),(630,14363033625),(632,1013431976244813981),(633,139103322202327),(641,1139543211641413805),(642,487325227694881569500936433706974923522151),(643,1139537164662710374),(644,140202431144086),(645,486445391383289909),(647,1139534415212847257),(649,1612349146651205719),(650,7261870196599025378302320429162534),(651,120960574726291),(652,13208364209916567142455),(653,8117526762517664342164),(654,136353804001366),(656,10330856742414945779720),(658,3514697),(659,76171477306280565460566188),(660,1013428127953821748),(661,1148541614736023735),(667,64987621964039613358063668),(670,1013428127551463569),(674,7896071240446439505981),(677,1333122668668682257),(678,950360688592978068),(679,1013430326977274009),(680,14020102025498824892508),(681,262463237744594294381683556356),(682,990909026278645893),(683,2150098845719631791801134525636612),(684,96718788498638894862163997),(686,15906414724),(688,1639378441399271468),(693,138554371711148),(694,136904768676053),(696,4095654608808867905580),(701,77077913200359937154424884),(702,72544072572557129944342660),(704,1148541613930717359),(705,1148541614467260563),(706,869281050014056500),(708,64985740238497216365363254),(709,77077913344504263832076450),(710,7932969247590541836447),(714,9372085523859530776696),(715,9150670558927857172688),(716,1085491220020125903),(720,9335137996365679403184),(721,1121518367436087446),(722,1013430327111753888),(723,954868684588818493),(727,114852675792886372982554684),(731,9335065929424987136153),(734,1139543211977195725),(738,8892199938872273272884),(745,1148548761964232863),(754,1013428127417245855),(756,5172611194367792917330813988913286),(757,16443416628),(758,140203236450511),(766,77078245480487479987011759),(773,1139547609352380569),(778,42374274424413263212052018733197459612),(780,3800484190579449061429),(782,1121531562715979828),(783,16712007864),(784,869283245211238424),(788,139104798736604),(789,1612345298226176055),(793,16644833367),(794,7932969250889076744342),(795,1612349146651205687),(796,114852675792886372512571451),(797,77078097884002594227241119),(798,1121517267924459716),(799,9408884439714182652111),(800,7932987261437885997188),(801,123159664599136),(803,136353804386390),(805,139104060407996),(806,9335178530960543547549),(807,959382182505652377),(814,140203706269886),(815,7896021713497137275014),(816,9408965512752537133215),(817,14362288228),(821,631423173033904585663990440084),(822,136905573802167),(823,344406634034312806131769974060046991196310),(824,1148554810553278647),(825,7181353014),(826,76473634987712128990503090),(827,15237542063728671211558),(828,3481873),(829,1823994134176776196),(830,9298244511517264707756),(831,10920940921526195453990),(832,126035239624308496091488276),(833,3514653),(834,3547445),(835,9335137992516583301273),(836,3514649),(837,8265100695865148883040),(840,16644751385),(841,3350845),(842,136903426236440),(843,16980549752),(844,5829873724570430832665),(847,31133566412667302313074696),(848,3481897),(849,3547433),(850,1148550411634614491),(851,1135043461646909569),(852,1819512527466643500),(853,316950432567881425899734933524),(854,139103322218702),(855,126035239624308495621701677),(857,1333121018595950617),(858,2596457951153752716569418014277668),(861,9408852905719422787737),(862,9187514498681872752846),(866,3547447),(867,80273342496868),(868,116558031536260),(869,864771401797632064),(872,316949224343213728106392313873),(874,3547457),(875,131954281414705),(876,1148544913673773246),(877,1134987379439861884),(878,136905708183736),(879,139647775719556),(880,103669226418631032005124134),(881,1085491220019617937),(882,131951194325124),(883,3514721),(884,963850593599782998),(885,77078097884012491241300130),(886,3416421),(887,136903493345433),(888,3481957),(890,3800484190578844942344),(892,3481959),(895,819735405523927094),(896,8892199939422767284276),(897,1035908187637710950),(898,990910129817165977),(899,684627416702812184),(903,76171219038336240225484972),(904,762647537982355846428642172981),(905,1333162805675491366),(908,1008886589873487968),(909,126038670732235151053324348),(910,75566940623001156706558099),(911,1139511872942645421),(912,8486470664936548933766),(913,129359785628248726321930260),(915,16980336853),(916,9335115471769801638038),(917,1139548709535260876),(919,9408960997608574615735),(920,1013398437112299536),(922,74962293182692814098923693),(924,9408852908469007302810),(932,1139540463197847709),(936,140204713124024),(938,824242854582845526),(941,13208413748962578186278),(942,1008886589873487897),(949,9408924972110761615519),(955,123159664394265),(956,9335065928324133363892),(957,1013428127954034847),(960,69520835582720337681768598),(961,9408924967160140628130),(969,9408924968811891384480),(971,136903493427383),(972,6288178391236706028203118634131481),(973,140204712927451),(976,139102516814029),(977,711649014467035166),(987,9408960992110882447510),(988,7932955736241568268441),(990,1108007568553976006),(991,968391031162069127),(992,6715326495144419672197),(993,77078356138425126470566036),(994,1013428126947205273),(995,1134992872366907445),(996,123159664312345),(998,11437373174605322534943),(1000,1108009218089869462),(1002,26296534901074886576562205),(1003,869298643609600052),(1004,1121530463741468825),(1006,14295670931),(1007,9187491975735597891741),(1008,2596448046424512667958534423838752),(1009,1148557009576632508),(1011,9408974517204690936015),(1013,1121528262906273945),(1014,117657945514070),(1015,38690090808141321588875284),(1016,1032506372786831118273872363573),(1017,11400231966485950660616),(1018,1108009218089869447),(1020,37783433390982034291671069),(1022,31435797993673398440861716),(1024,3800484181234002878517),(1025,1333122118241779737),(1026,126035239624313446041354293),(1027,11363649248705133125652),(1028,604184562939365055085472792724),(1030,9408852909568250470560),(1031,3651220003732954158389372244975645),(1034,77077913330993465621053602),(1041,9408708772936409096342),(1046,1108007568822427798),(1047,15385052987364913676341),(1053,9335065917328211706009),(1059,609136020496080732015968829588),(1061,1117012568181407864),(1062,74357424376962979915284614),(1064,1144052856703164537),(1065,7268841412844082880644),(1066,8265109703064537825376),(1067,9002970490153437733012),(1068,7932955736241568268438),(1070,1148541614467727495),(1073,1116972980930379896),(1074,9408708772937214402710),(1075,117111747141780),(1076,9408974489714014150812),(1077,16644735128),(1083,74356059178275094828253334),(1099,14228324439),(1100,7121289988698641997972),(1111,463926290983346229),(1112,1107989974287311011),(1117,1148544913673674942),(1118,77076142272406909885874321),(1120,8302034746648737341625),(1121,1148555360108077246),(1123,74357129229031411410845828),(1130,96718788228420168440864797),(1131,123159530381399),(1132,1612345298226176038),(1133,1148536116574019782),(1134,3383607),(1135,3416445),(1136,140203706269907),(1137,9408708772937214509209),(1138,1148550410023714975),(1139,1139540462862508180),(1140,11437512784544503603222),(1141,9187325323304106098740),(1142,1148557009912430812),(1143,1148557009039884501),(1144,1148539965200285846),(1145,1148536116573626521),(1146,1130529965207118029),(1147,7859159753297432559769),(1148,108203214782563847118823494),(1149,1148557009576755388),(1150,2596448045819606860650316225044509),(1151,136905707921561),(1154,7932955736241568268423),(1155,136905708339413),(1157,316950432715455378489411518496),(1158,10921017483819506597896),(1159,77078356138419626764943519),(1160,316943177832358605508881825840),(1161,11806492721257092972561),(1162,139104933036216),(1163,1603338098971279413),(1164,1139542662221308064),(1165,990909030104211609),(1166,2629943),(1169,116561186119852),(1171,1603336999258325045),(1173,1116976830227611700),(1174,16980549684),(1175,139647976374296),(1176,136905573982392),(1177,1139548159443738805),(1178,9408708773486836048025),(1179,11806492703664571146257),(1180,3088693),(1183,139102516584605),(1184,10201726985),(1185,136903627808952),(1186,86321931657268),(1188,11437373174605322436639),(1189,3416373),(1190,1139543210634739869),(1191,1148522920622260386),(1193,8486515705882638606496),(1194,7895931627206777421888),(1195,725165861937872960),(1198,17046896737),(1199,1098995421160185877),(1200,11437512807084491972630),(1201,3383655),(1202,16712130585),(1203,7932928714642126086279),(1205,140201759989950),(1207,140204444647608),(1208,1148557008301629628),(1209,1148541613997547673),(1210,1148541614803312848),(1211,1139547611432755353),(1212,703187724824897537175839735820),(1213,1098995421160972436),(1214,2596440602764017399259206200377376),(1216,1040449725718257799),(1217,1148552610657870031),(1218,1337602078234935316),(1219,93393799678285097522987044),(1221,1148557009039925461),(1223,711652310518341665),(1226,1139514621721690274),(1227,11363716799950899028004),(1229,11437512784544503603238),(1230,1108007568553951367),(1232,1121514519011033236),(1233,120960574595205),(1234,316950431387276289435437924384),(1237,1085498367650955437),(1239,11074043957),(1241,136903493574840),(1242,1139531666299584700),(1243,108312969494662),(1245,1108005919286091926),(1246,9002839869819446468756),(1247,2596448046424512667958534558154784),(1248,1148557009711120574),(1251,11437512780696078565398),(1252,1333121018595950600),(1253,62870636653085369849487502),(1255,136905573957816),(1258,9408924968811555397777),(1261,93696104744499372399837215),(1263,9076897086833086128283),(1265,7084252354570109820981),(1266,1098996520874180756),(1268,1144032513120985220),(1269,1085498367650930864),(1270,1333122667527847961),(1271,16712114228),(1272,58337681387915715420618897),(1274,89770933429067899971493926),(1275,17046896761),(1277,604182749107760623844534198420),(1278,11806492703664705363985),(1281,118210789040275),(1282,631407757753825344061393076372),(1284,9408911456361392824471),(1287,77076142272404161106780313),(1288,10330847735215691055112),(1289,9076694401758298259591),(1290,31133566489222998084861974),(1291,999917328870596761),(1294,77077913200372033191690400),(1295,1139516821281816738),(1296,1085491220154278048),(1298,1085491219684516000),(1299,1013430327111319709),(1300,828750302635278469),(1304,1135030266232430748),(1305,869299743725125656),(1306,846777897163235461),(1307,138552693170293),(1309,9002970490149880799365),(1311,968391031027835033),(1312,9408965512751396298927),(1313,26296534901074885435695121),(1315,1148541614467629206),(1317,77075810226509984157679766),(1319,16712130772),(1322,1121518367436087494),(1323,1085498366040080493),(1324,9408924972660920287408),(1325,17046642793),(1326,1148541614467727510),(1327,963870386419851397),(1331,7859209291242790887558),(1333,9002993009801110864020),(1335,31435797822529465640943624),(1341,1085491220154384591),(1342,1148550411231920335),(1345,9408979020254092632274),(1351,1607818055877165076),(1353,77078097884006443927306402),(1354,13221855397),(1355,262474420603587145679784525828),(1357,7932928713543084351635),(1359,1139534415078768844),(1360,8301904129062719357064),(1361,7932901679850289528979),(1362,968373436358566035),(1363,1148557008100319422),(1364,7859141737249454194841),(1367,108313439338637),(1368,139650191532151),(1369,626472320050238656713551437877),(1371,108203214755541699464314935),(1373,9003002017000365400221),(1374,1139527817807437981),(1375,117659958976631),(1376,136353804632183),(1377,981897982156210240),(1380,9408708775685859311775),(1382,123709823770784),(1383,9408852905719624155286),(1384,138003609215111),(1385,8892344075503711551645),(1386,9408965508355497582782),(1388,74961555258889419034435704),(1389,1148557009375109293),(1392,1108003719927357575),(1394,122060220211335),(1396,107598678076773038438522948),(1398,6641530511650326749316),(1399,1148550411634589886),(1402,11437274089914821238809),(1403,93696104699460626340372505),(1404,623995532539951397781544075412),(1405,9408979023553701355727),(1406,139104932782264),(1407,77078356052838589461323934),(1408,981902380337037398),(1410,9150670558927454314672),(1412,3800484181233130405896),(1415,1098995421160833156),(1416,9371954918371362455710),(1417,262463237744553761983627837444),(1418,117653515968549),(1419,999917328669073543),(1420,609133602644441514852582883474),(1421,631423777976479283988485628082),(1422,16711606453),(1424,9408924972108614082722),(1425,1148557009912447198),(1426,2941239),(1427,13245293703768039637030),(1431,11474018942780788867080),(1433,131956428709975),(1434,136903627645109),(1439,13208337187768711561271),(1440,131956026753228),(1442,1008926177124515936),(1447,1396198901773951014),(1449,9408965512754818957487),(1450,1148557009375371469),(1451,1098995421161300116),(1452,140204444647656),(1455,6247440241682858900109815296753684),(1456,131407076188294),(1461,1121513419298078868),(1462,869283249036984348),(1465,1139534415078654100),(1467,77078245480483081000902790),(1470,1387164214124494868),(1475,74357424376962982599639174),(1478,828750302635262087),(1479,123155503644759),(1481,1148555359906750654),(1482,1108003720128938134),(1483,2596440602763943589762162969780246),(1487,1139540463198052540),(1489,954848886466486293),(1490,1098999269653364869),(1491,1121517267790217349),(1492,73751743860435318383739014),(1493,1139534415078768788),(1494,1135026966690889852),(1495,119860996194508),(1496,1148555360108077278),(1497,1013430876397641881),(1498,1148550411030347951),(1500,1148536116774953113),(1501,1013431976714576025),(1502,8892344075504718160017),(1507,1148550411231813822),(1508,9187437916045448609949),(1509,8301967182756507279510),(1510,981897982155882520),(1512,14363033721),(1513,828750302635253896),(1516,15348267596607023644776),(1518,1085491220020060319),(1521,1108003719927685270),(1524,136905574121687),(1525,45037209692120539946475573),(1526,107598678058758090038738980),(1527,1121530462063829145),(1528,9408852905718818726041),(1530,864792845495762997),(1531,1148544913002610895),(1532,126457663250599),(1533,1139547610023633080),(1534,7933059319581075726472),(1539,1013430876330533017),(1540,631425893486014671444388536482),(1541,1139534415213011140),(1542,1139534415213011077),(1544,21270183533376267524117599657289572381),(1546,631425893485965129097560735903),(1548,1148557008301646014),(1550,1148522919883980959),(1552,16108011625),(1554,77078356138415229255475362),(1556,140202632265839),(1557,136903627546777),(1561,1013398437112283152),(1562,1139547610493452501),(1565,56825896815999337094086789),(1566,9150598490336890331256),(1567,1085491220019675281),(1568,888917421989464634468352843829),(1570,9408956494009484279928),(1573,609126650177158998776142250116),(1574,74962293160180313788874872),(1575,1085491220020043936),(1576,126456051982423),(1578,9335169517714511872120),(1580,17047486551),(1583,83571004743704),(1585,136347495342117),(1589,1333157308117327925),(1590,136905573720217),(1591,8892344073305158459598),(1592,9187302795410767290504),(1593,1013430876397346969),(1594,144294180267732053952854139556379268005892),(1595,7084410015749225414812),(1598,1333122667527847943),(1599,1148557009912176828),(1602,1130507972356915350),(1604,1035911480870232088),(1618,9335169515514951745656),(1620,9003078582042522960077),(1625,77078356138414129341022365),(1628,1139543211977121952),(1629,1387164214594297909),(1631,124825391359385098349092908),(1634,1400676115739500597),(1636,9335137999663073304749),(1637,7084369465202650300469),(1638,864796144030818462),(1639,463926291117563957),(1642,1067474072261730452),(1644,1400679964164792375)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2733710 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd2384ca350069 0x1c7c01a4733947e 0x1eee4de80348e3f 0xd23fbc9950069) (w 0x27c401a47fb9496 0x202e55e80348fff 0xd2409caa50069 0x18d401a465f8cbe)) (q (w 0x213e56d80348c6b 0xd242dc90f0069 0x281401a47dd8fba 0x222650e803490bf) (w 0xd2452cba90069 0x246c01a49019266 0xa4614880349207 0xd2484cc2b0069))) (q (q (w 0x2aa401a45b78b6e 0xd2e14c834a921f 0xd2382c7050069 0x2a6c01a491b9792) (w 0x248649f8034923f 0x123a492ca670069 0x20ec01a448f8532 0x8601080349077)) (q (w 0xd2494caff0069 0x2dc01a4933982a 0x4de09b8034816f 0xd215cc2b90069) (w 0xa64337417b82f6 0x24ee14c8c768cdf 0xd23bcc2990ef1 0x2c7401a436386c6)))) (q (q (q (w 0x7360e68034927b 0xd249fc29915d9 0x23dc01a48999132 0x145e28b803491ef) (w 0xd20adc29902b5 0x2cd401a464f8c9e 0x81e14c8206928f 0x402184c3090069)) (q (w 0xa6440741018532 0x153e2a78034901f 0xd206ac29901a9 0x153401a41918322) (w 0x2ce05980348a9b 0xd20afc15f0069 0x1fc01a449b8936 0xbfe17f803480ff))) (q (q (w 0xd2212c4250069 0x22f401a48ff91fe 0x67e0cf8034917b 0x185201acabb0069) (w 0x37c43942998532 0x47a4a8c87b0c2b 0x224208fc3af0e26 0x6dc0f18267045a)) (q (w 0x222c43684810ec2 0xa5c051824884cf 0x287c196825902ea 0x2c0463f83a5067e) (w 0x35c21389c104ae 0x2bdc16187990f4e 0x61414182e50f9e 0xe1c16281f10bee))))) (q (q (q (q (w 0x183c34b80df110a 0x28e44886270546 0x6140518cc51105 0x37c4428387058a) (w 0x1adc35088028147 0xe1c16280df110a 0x1a6a0bac185162a 0x2c54359827d197e)) (q (w 0xc8c2ee81f11106 0x5d406f88850506 0x28c4478387058a 0x99c44040a3830a) (w 0x22343cb869482eb 0x18da0bac10d02ea 0x9262fb81f1164e 0x96a133c48b0285))) (q (q (w 0x8641a78869074e 0x2644ce88c68433 0x18142218c0d1756 0xff212dc1cf0996) (w 0x31f433d429789be 0x12745de42c58aa6 0x1a0438642e5898a 0x2acc15343238c22)) (q (w 0xd6c63a42a7922a 0x2854457803900aa 0xa0c0f886f50c32 0xbbc418884510ea) (w 0xe643d8697054e 0x23b4153cafb0d59 0x156c43685ff10fe 0x21ec438850b0072)))) (q (q (q (w 0xcb625f81c68073 0x21ec01c8a4f11fd 0x1b144b183f88073 0x254219fc7170e16) (w 0x6cc2bd434f97a2 0xfe649c8cba86b7 0x195a1fec47b10dd 0x109e302862d09aa)) (q (w 0x1e14245c325115d 0x187c43e86eb141e 0x1f2c177890912ee 0x187e06f88730bfe) (w 0x21cc06e80eb128d 0x187c43f467b81be 0x187e438867b0ebe 0x2e7c606816b1815))) (q (q (w 0x129424c8ac282d7 0x37c240883e8cf7 0x285c07d82fe8d5b 0x16e42e382b48dd7) (w 0x1c4e265880c8b8f 0xcfe0f885f7067d 0x258c1aa8c290a31 0x22f219fc70b067e)) (q (w 0x51c0ae478585d2 0xb0a0a3c2130676 0x2eea0f7c1ef01ca 0x84e265838b080e) (w 0x158419386930df9 0x183c28e8610864f 0xcee2ec85f3032a 0x223a28ec5e111f5)))))) (q (q (q (q (q (w 0xb2e18c83170596 0x28e05182ef0ec1 0x2daa2b0c47b12a9 0xbb438446939366) (w 0x574257888f0632 0x6b401180250616 0xbb42e388fe8047 0x1bf6062886c895f)) (q (w 0x20cc4aa80a30252 0x1bbc436470989d2 0x4940d18a5f0f33 0x1d2444748038252) (w 0xc2c18b83190f0e 0x142c1f5855b1976 0xb9c17688190e93 0x1c2406f88851006))) (q (q (w 0x59a37ec6fd1106 0x1a4c436416793de 0x9637e8029004a 0x265c01183170f0d) (w 0x206458a85df07d6 0x28c17382ed1066 0x221437e8883004a 0x354445402381be)) (q (w 0x1d2440c87550dde 0x220c01180df110a 0xbb40b34023911a 0x8e4468023004b) (w 0x28c15186dd10d9 0x223401180d59066 0x235448e89da8047 0xa8e2238b0e82cf)))) (q (q (q (w 0x2242349c31912f9 0x1bf644682e70ea2 0x189c44183eb0e21 0x223406f88851122) (w 0x1bf637e88190d2e 0xea384c7991119 0x23744b1899b06ae 0x142c65d855f0d62)) (q (w 0x1c2440c85f703e2 0x223406f88851106 0x9437e888f0632 0x9644680d5111a) (w 0x1f3c06ac8891115 0x23a406b812286af 0x942f987170d8a 0x1bf419d80248dfb))) (q (q (w 0xa8219dc35706aa 0x184438b8685162a 0x31c2ec8283029e 0x29c01285f3032a) (w 0x47a150c86d0676 0x1b1435189c701ae 0x18440f880a70e2e 0xc2c0a788850fde)) (q (w 0x1f3c1d783ab1642 0x176415085f3032a 0x354448888b004a 0x220a06ac8910f9e) (w 0x27ac297861107f2 0x13645648b010616 0x1f3c5778b210ae6 0x17641bb8371032a))))) (q (q (q (q (w 0x894441411f8be6 0x1c5c38586a312c6 0x2214112c5390c22 0x17640ca85f3023e) (w 0x1f3c0d0857b004a 0xb8c0fc8292823f 0xdc408f88190c0e 0x9208fc7cf0342)) (q (w 0x920fcc17508f6 0x7e441942938ac2 0x17640ca822483f3 0x1a1458a829c844b) (w 0x2c02150c30b0e2e 0x14bc52c89eb12d6 0xeb431682a10c22 0x221459085731726))) (q (q (w 0x17640ca87cf044a 0xfa429642258506 0x14342ce84ff085a 0x64135801f0ab6) (w 0x2df418880af0c06 0x7ac2b98883162a 0xafc44280e103d2 0x14941cd81ef0582)) (q (w 0x1c5436286850dda 0x53c30887170e1a 0xa0c1128355073e 0x221c2bd80d50bb2) (w 0x65408688490f9e 0x2afc40c811f0f4e 0x7e44198293004a 0x21b200cc2411116)))) (q (q (q (w 0x6444680a300d2 0x69c1b140199066 0x1df41928828803f 0xc9424b868080d3) (w 0x35633386aa815f 0x47e22384450635 0x1962026c04d009d 0x78415b404f929e)) (q (w 0x17ec0ce414f8682 0x5a43fa83de83c3 0x23d427341698bfe 0x7e62e5846309ea) (w 0x5a2112c60d0a09 0x620b4c0df07ee 0x143e0426b870e 0xe945fd8690800b))) (q (q (w 0xa8649f84648527 0x172c22182930c91 0x2b342f383ed153e 0x1de45fd4293894e) (w 0x114c20c82a0857f 0x303422184f109ea 0x1dbc23a87610992 0x179c6038293057e)) (q (w 0xa863af8293894e 0xa8415fc50f17a1 0xe443c42c18526 0xb04150850f069e) (w 0xa4c43842a18526 0xa4c07589508583 0xc4615080dd0582 0x333c06b83551795))))))) (q (q (q (q (q (q (w 0x25443d281a701d6 0xa4e14982c10622 0xa4e14984810541 0x225a150c5411151) (w 0x77401cc9510072 0x6600c88908583 0x2a9a160c3870582 0x140c46884cb06ca)) (q (w 0xb043f4829318aa 0xc6e1498bae8623 0x12ac2b181d309f9 0x13cc0c58c6f0636) (w 0xa4c160831115fa 0x4400681068317 0x147c2ba8729143e 0xe9c2d0859d0a92))) (q (q (w 0x192c21a85e509fa 0x21aa0e9c4ab0ac6 0xafc0c582938c1e 0x74c54f42bf8316) (w 0x11d434382410886 0xaec0c5860f057e 0x110c54189f68317 0x9ac44841d38316)) (q (w 0x74e23a81d30483 0x28e44680a317f5 0x62c05184770ed9 0x2a0c2ca40a383a6) (w 0x74c05184430ef2 0x151c30b40a38316 0x9ae0c5887883a7 0x13b43af40a38146)))) (q (q (q (w 0x6dc48c826a857f 0x248a051c18b0146 0xae41d5871f018e 0x6dc10e82e91076) (w 0xafc0c5c0a303a2 0x251c0c5886a843b 0x22420c5c0a3043a 0x7444b8816b03ba)) (q (w 0x224210ec18b0146 0x77405181d112e2 0xabc1de426b8316 0x302c60683e50a2e) (w 0x172c10e87e504d6 0x62c25389010b86 0x11fa051c0a303a2 0x1aa20c5c003000a))) (q (q (w 0xc615d8031058a 0x26d432483e50e55 0x8fa10ec5e7094e 0xa427e84f517ba) (w 0x15742c985911602 0x2dcc4738aaf081a 0x24841a182a90e4e 0x30d410e8bf50a8e)) (q (w 0x77444680df17f6 0x28c15d82bf094e 0x77401c88788053 0x2f44011c0290046) (w 0x222c1c6873c8053 0x5e410e403984d2 0x65401c888b1972 0x175c2f9802908ea))))) (q (q (q (q (w 0x8c2a181510cc6 0x8c30786470146 0xbfa014c02308ea 0x240c4d1845110a6) (w 0x192201cc49b018e 0x5e63138253091e 0x8fe33285d51821 0x94e26784950925)) (q (w 0xfc041842b0f26 0x10ec03689cb0126 0x61c12e87630e5a 0x26fc1c8817d131e) (w 0x1c3446f87170daa 0x1d3433285d50c22 0x572135c74f047e 0x2dc041842b04a6))) (q (q (w 0x6bc4e58093007e 0x2de3a6806d0876 0x2de05b847b0ec5 0x184438688df0e5a) (w 0x1d3c11f86650baa 0x17bc13583190616 0x253c3b68c5f0ece 0x181c1bd83790ea6)) (q (w 0x28cc3ac83550ee6 0x1b544fe872d04e2 0x1d9c2f786110e2e 0x1d6433285d506aa) (w 0x1d3c3a983751466 0x317c3b6877306f6 0x1cb413880b684a7 0xc2c36a88df13fa)))) (q (q (q (w 0x8fc13587170e1a 0x19942ea83550c22 0xde43038a330eb2 0x253c1bd874f06ea) (w 0x1db43b98c5f0ea6 0x3c602c80f0816f 0x2604231892514d5 0x238414985bb17ee)) (q (w 0x1d8c35284cb1762 0x15cc303875308f6 0x1dcc05b85f10ec2 0x1d9205bc2530eda) (w 0x11aa154c2691222 0x16742ad876503b2 0xaa439682710876 0x9ac2d6847b0ec6))) (q (q (w 0x94c2b980b70632 0xdd44a7876d18be 0x1dcc303837b06f2 0x1d641aa87530cca) (w 0x4d455140b79466 0x94e2a087f0826b 0x21b2011c60f0045 0x8c40c8601120e)) (q (w 0x35c1c1866e84d7 0x12140be81a5021e 0x10ec1648c3f091e 0xbec0f482690e7a) (w 0xd4c347869d1392 0x3024170821d0616 0x21b402d8bfb094e 0x20cc135852f1106)))))) (q (q (q (q (q (w 0x8c40c860101a6 0x943b085e10f9e 0x943b087c90c1e 0x2c02011c88b0c1e) (w 0x1e6c47d8b55184a 0x9ae2f384a70f9e 0x2242138c0291031 0x21b4014881904d6)) (q (w 0x121c32d88a084d7 0x171c0e8839d0976 0x4a455085850322 0xc51d8033114a) (w 0x31c2f582e9161e 0x1c14399840b0886 0x99c14842a98482 0x22941de817f0652))) (q (q (w 0x1ccc38285eb039a 0x99e06382e90776 0x121c0bd81d10975 0x6dc0228ae5172a) (w 0x3e45c681250436 0x1ccc20580c705d2 0xaa443742af8e0a 0x132c42f865a8573)) (q (w 0x9c0c885c710fe 0x30c15c81b70252 0xaa412082e9000e 0x2bbc0488702857f) (w 0x434265857b0266 0x1b94380894710c6 0x1b7c17481b7123e 0xb0617481b7123e)))) (q (q (q (w 0x181440a82cf0239 0xaa4160886e823b 0x21fa15fc2bf0482 0x3e40938ae50996) (w 0xafc15c82e9036e 0x1f6a154c2410552 0x11ec15440918122 0x3ec1b586348573)) (q (w 0x31c1578536857f 0x2c9459f42c185d2 0x99e1578266858b 0x218a157cb25058d) (w 0x2342163c0ef01f2 0xb2612089090572 0x1fa419a88151191 0x99c43d42cf9212))) (q (q (w 0x153423f42679212 0x30c0018125004e 0x6442bd840885ff 0xba4013805f022a) (w 0x9e061833506ca 0x64432c85791191 0x17443288218822b 0xab415282010786)) (q (w 0x4a40d98081022a 0x30c17f8461004e 0x137c26d82670006 0xafc30282e9059e) (w 0xd940bf81d10fae 0x9e48487e9066a 0x2e4c2dd836110f5 0x5fc19a836509d2))))) (q (q (q (q (w 0x1f5c013857f03a2 0x20606189090fd2 0xfbc1ed85cb1725 0x50c1488081058e) (w 0x5fc26f84d50662 0x15fc19a83650652 0x24243f487d7004e 0x1f5c013857f0cba)) (q (w 0x24243f4833506ca 0xae412082c90552 0x9c160887a804f 0x9e12082b91212) (w 0x2322040c02b1131 0x68444c81c90af6 0x173415940c38102 0x15ec43c41158b76))) (q (q (w 0x8446b80268253 0xba447b88990392 0x88452083a882ff 0x23dc43d420186ca) (w 0x18da10cc2e911d6 0x15cc45a81f1055e 0x106c21e42218ade 0x90632b859d09c6)) (q (w 0x8e41aa88a90442 0x9bc07382010752 0x2324560882706b6 0x9c22d80c30f62) (w 0x84174811502f6 0xa3c14088990392 0x17044b78219051a 0x2252061c2e90432)))) (q (q (q (w 0x224a10cc81b0492 0x11c4061422188e2 0x15bc2b98219004e 0x9bc1d483550502) (w 0xa34174828f0442 0x72401080c302fe 0x8e412080271132 0xd6c13781a10402)) (q (w 0x5ec013845b0af6 0x72401082e9022a 0x30c0bf828f1132 0x5fe599802682f7) (w 0x724061817b0042 0x248a010c0811132 0xcd4174802b121e 0x197c00887850ffe))) (q (q (w 0x84013845b0216 0x6dc1748123171a 0x9e40b983ae8103 0x48c040819f0386) (w 0x21fa040c1b705d2 0x30e0db87cb0252 0x2a840af8b8d00c1 0x20406181b705d2)) (q (w 0x138c4b5843c8103 0x15e45da84e30e1e 0x116c3eb836506b6 0x840e88335004e) (w 0x30e17489350102 0x30a085c1cd0f95 0x42c010832904de 0x9c0408b330187)))))))) (q (q (q (q (q (q (q (w 0x30c43c82f11192 0x20462c80268187 0x11c401340818186 0x4a634a887a8187) (w 0x21bc0618081021a 0xa3447188a08187 0x95433e415f8102 0x183c19a854902be)) (q (w 0xd9c194826f03a2 0x8406181cd0fae 0x2040bf828d05d2 0x30a0afc02708e2) (w 0x15e4293417385e2 0x74446488d104de 0xd9c0b98329066a 0x8406181cd0fae))) (q (q (w 0x57c040828d05d2 0xba42128aa08043 0x171407680f70dca 0x8404081b70216) (w 0x840db82e90246 0x6dc08585c510f2 0x9a010c0810042 0x9e010892b08ea)) (q (w 0xba401389ef139d 0x20a010c021018e 0x9cc0448093083e 0x9e02f81b3041e) (w 0x37c07a83b70639 0x21f2040c5ff05de 0x226177860b1286 0x21f42f1896f11a5)))) (q (q (q (w 0x77401240c385de 0x30e061860f0112 0x8ac20180e9064d 0x142c40086fb05ee) (w 0x17d431588af0c32 0x205c438853307a6 0x30c43a89510162 0x841c38089004a)) (q (w 0x83401840898c1e 0x16418986a3040a 0x22bc37d80e300aa 0xa0c3158a150dea) (w 0x7640f885330bee 0x202018c50b0abe 0x187c5f787a50b7e 0x2c440b860f004a))) (q (q (w 0x841c3803080ab 0x183c4a888750112 0x21e402a80b1102e 0x22bc3c5405590e2) (w 0x22bc36340818efa 0x22bc44940c38dfe 0xbea074c81b01c7 0x27ea076c1d9130a)) (q (w 0xc4456410b8182 0x841c3866d1056 0x37c45c88c50112 0xbbc02a85e312de) (w 0x942f18bee8063 0xc602a860f0062 0x234402ac47b1141 0x11ec40d40898062))))) (q (q (q (q (w 0x18145708823104e 0x2442c480f90062 0x49c0db8089021a 0x434048858901f2) (w 0xf1c2c4408997fa 0xdb4044415f8dfe 0x3a2044cbfd02be 0x227c44a8b6d064a)) (q (w 0x6dc01082bb08f6 0x22a424588ce82bf 0x57c3c888b502e7 0x8404480310bce) (w 0x3e4093821b06da 0x8445788a882f7 0x841928031116a 0x2241b6821b0f22))) (q (q (w 0xf320bfc0f90062 0x1034477419f87e2 0x113c0cf84e5001e 0x10840bf88cf194a) (w 0x3e409381b7063a 0x23420bfc03102f6 0xc40bf8b950c0a 0x23c4468417f81f2)) (q (w 0x5fe07c803102fe 0x49c47881b700a9 0x5fa02ac17f01f2 0x57c093419f88f6) (w 0x23ba0afc36d01f2 0x136c5a284571952 0x6dc0af88a10a12 0x5ec0cf80f9024e)))) (q (q (q (w 0x3a044c08902fe 0x1520afc4b1093e 0x101c08840558112 0x4cc044c5670b3a) (w 0x1a2c53585bb1726 0x21bc5a2844306da 0x227424085ed0ec6 0x1f4c590842701be)) (q (w 0x37c44e86430ae6 0x5fe171838482f7 0x67e07d82df0ff5 0x2b040e1c0df1109) (w 0x25ba0e4c2bb0bee 0x1d3a0e6c5eb05c2 0x1d320e8c18d0302 0x1dd20e8c1d10d32))) (q (q (w 0x1dba100c1930312 0x2062102c791031a 0x136c5a0420d88ea 0x11ec38c421989aa) (w 0x1ba43648c0b0437 0x1ba2110c3bd08ea 0x28c37f422b88ee 0x25d436f424181a6)) (q (w 0xf3c1e68321094a 0xef423b80008493 0x8aa12ac2490dd2 0x9545d987070492) (w 0x8ae1e6840b080a 0x1d7204bc0970dbd 0x11ec43142498456 0x9243a980010062)))))) (q (q (q (q (q (w 0x8ae1158719077a 0x25c124c1dd0dd1 0x1d7204bc6db0d92 0x882120c6db0482) (w 0xc443186db012e 0xfec1fa8241179a 0x11a2110c09707de 0x44e49885ff0226)) (q (w 0x23541838bb90f45 0x1b3c08988630cd2 0x1b1c2ef829f1296 0x5414180a7062e) (w 0xecc38c858913ca 0xefc11586e51816 0x1b6c2f380970782 0x1b6c12482210d96))) (q (q (w 0x25c1e0822b0c9e 0x44e0ee86da802b 0x1c6400a847d0e0d 0x1ba436d822b1816) (w 0xfbc1fd8baf0226 0x72200ac09707ea 0x4404b41138bf2 0x72623e875e812f)) (q (w 0x2c5a0eec4cb0459 0x37c35e422189ba 0x9062f988e8845b 0x12f205ec1a90179) (w 0x32c1e542498c0a 0x99e2ee827c84ab 0xf5201ac5eb0069 0x17840f042798c0a)))) (q (q (q (w 0x9f61b78b5283c3 0x7da13fc0df04fd 0x17bc09d41f78896 0x2ce16f80b28277) (w 0x18ea147c7e50af9 0x181c02742918c0a 0xa7e01086ea809f 0x203a013c003004d)) (q (w 0x16e404f42a58292 0x5663028158813f 0x47201cc0210071 0x177c04a411d86ca) (w 0x58e2988162812b 0x89a154c61316ed 0x72c2f442278bb6 0x7e62e181f88397))) (q (q (w 0x16ec3dd83010229 0x162437441158b9a 0x1e8a156c5f10be6 0x542c487c5054a) (w 0x6dc10d42af877e 0x7741ff88c68567 0x18141098a250b4a 0x1b7c10d86e50dd2)) (q (w 0x1fc4386421b8566 0xc6415686110d8e 0x86c36580010cca 0x150c00a85d5021a) (w 0x14c1f9421b88ea 0xa3416f88f680a7 0x41e08454855b 0x31c2f5810d0042))))) (q (q (q (q (w 0x6364822b0436 0x1b2210dc5fb11fd 0x2441e0822b0c9e 0x4431810d01be) (w 0x30c37786c88123 0x5418c80df0e06 0x218c04880310d96 0x1f7c06840018002)) (q (w 0x8ac24088631342 0x1b2422180010e0e 0x5600087070eba 0x24600084770e0d) (w 0x24c2061c0150dd2 0x30c43189ef05c2 0x41a068c0910dd2 0x297407e81df02da))) (q (q (w 0x2fa422186df0996 0x34423e871913de 0x24437480010e0e 0x24636480c310c6) (w 0x24400084810e0d 0x3f62f582b681a3 0x7ea0efc4390b35 0x7ee5d885730b92)) (q (w 0x17342dd80c9029d 0x5c41a08c3a829f 0x5c6064816d183a 0xb640c88661026d) (w 0xc441c40c98192 0x19fa09bc0df0ece 0x14e2a089c900a6 0x2420c8c3190281)))) (q (q (q (w 0x5a4009800f0012 0x8ae3078153144a 0xfe049803f011d 0x2f4c09380f701a1) (w 0x3dc02180d081ef 0x12642528bcc8087 0x2e545f1878081ef 0x20e2159c60d0886)) (q (w 0x37407542b78d5a 0x5ec41a42b98f52 0xb0633282bf9136 0xc6433287f117b1) (w 0xafc164c53f0bae 0xb661ae8240859f 0x224a038c071028d 0xaf436086f90eb6))) (q (q (w 0x206c32e835503e2 0x285c1e880d7112a 0x236c5f1857717ee 0x2204302844309b6) (w 0xb220a3c86f0ec6 0x20d4449881b0be6 0x14240bd803501f6 0x51c5a282790942)) (q (w 0x22041d9889f0886 0x211a0a3c86f0ec6 0x181416482cf12ae 0x21542f583b3113e) (w 0x224c1f883ed04aa 0xb3e060844316ae 0x5ec34280a11069 0x17bc49388950de6))))))) (q (q (q (q (q (q (w 0x76416785ad0b56 0x17ac1d9889f0baa 0xf142218b571126 0x51c06084b308a2) (w 0x226c43787631102 0x55a050c48108ea 0x170430d414786ba 0xb9c23483df1426)) (q (w 0x55e2fd80df01f6 0x22540bdc35d199d 0xb3e018883501be 0x3ec174cbe302ad) (w 0x86c44982cf1036 0xb3e2fd88f30f52 0x2274167844310dd 0x2c6c48242cf8142))) (q (q (w 0xbc40082811036 0x113c1e288930786 0x2d5c25980a7019a 0xf445fc83df168a) (w 0x17ec5ca85a30f6e 0x178c06f8279112a 0x14043fe42ef8886 0x224c40d853305e3)) (q (w 0x29c22783c50c82 0x2d1412a8b570966 0x37c44a87d309b6 0x1da17bc4430bc6) (w 0x282430d40778196 0x178c2fd8b0f000a 0x2954221822d0846 0x206c07588928197)))) (q (q (q (w 0xbdc03b80cb0206 0x37c13c88950fa6 0x226a03bc2ef01ae 0x2c3c002817111ca) (w 0x178c06682ef0fa6 0x1dc01a84b3168a 0xaec06f82790886 0x26dc48d40cb913a)) (q (w 0x32c40d40eb81fe 0x2d1446d83d901d6 0xd406684b313ca 0x178c06f827900ee) (w 0x1de44e82ef0886 0x32e05082cf10de 0x32e0658b8f1101 0x258c161845d167d))) (q (q (w 0x3ae0f885f511ba 0xb9c176830b01d1 0x1cc4b784b50a3a 0x5c62f180df112a) (w 0x86c18c8c6d01d1 0x5c42f18031106a 0x32c06f889510de 0x2202050c0a1113a)) (q (w 0x32e2fd86050c66 0xb2444f8b551135 0x2d1441188351126 0x3ec3908be315c2) (w 0x17bc22180e31036 0x18cc4408279113a 0x3a628880cb120e 0x179c47d833708ad))))) (q (q (q (q (w 0x110c1858325113e 0x1cfc12e81de82e3 0x15cc11783970ab6 0x16b444d86cf08d6) (w 0x224c16481d90fe2 0x206c07d8509168a 0x5c444f8665054a 0xafc0c0844317ee)) (q (w 0x77e5dc87a90f12 0x77c2f3845708a5 0x22545fb836d0d16 0x110c0b8854301d2) (w 0x241c44e86331102 0x32e05087890196 0xa0c65d80eb0d61 0x1522074c5350a02))) (q (q (w 0x176419140eb8c1e 0x3ae07580ca82e3 0x76416485ad1349 0x219c3dc889306aa) (w 0x14245ca8b450a46 0xa94345881b01f6 0x2fdc1b682c10302 0x1e2444f80eb057e)) (q (w 0x1814065852f0142 0x3ae5dc87a90886 0xdb422b868b08a5 0x77e2f3844317ee) (w 0x183c06580eb0a92 0x3ec15940cb8c86 0x2274377881a81d7 0x1e2418b80e2854b)))) (q (q (q (w 0x2841528031106a 0x32c44e80df112a 0x110c13c8af88197 0x206c2a188fc81c7) (w 0x1754332831f01f6 0x77c5a2889f0a12 0x2ee43d4844317ee 0x115c197889a83bf)) (q (w 0x1c145ab81df01c6 0x17ac06387890886 0x86c44e8021106a 0x32c10d889d0c86) (w 0x16bc59f40cb8142 0x1ac434289630e4a 0x16d401e8ad483bf 0x258c28c8b3f0ade))) (q (q (w 0xf60f885f711ba 0x2e52065c0cb10dd 0x24fc5ab42a5970e 0x236c26f8b450316) (w 0x110c3028b9514aa 0x62e06f82790bc6 0xfb45ab810107bd 0xcdc51882328567)) (q (w 0xace1598b4509b6 0x9e433881850316 0x227406f85e31286 0x2843e988350902) (w 0x62e22180cb0ec6 0x108c1198b231461 0x1f4c15942bf89b6 0x37c13c85e30886)))))) (q (q (q (q (q (w 0x252c40388928567 0x2e5406b810f0d1e 0x63430280ab0566 0xace3b1805b0f12) (w 0x237440d835d0745 0x43c38c868d0f7e 0x2d5c05380cf0132 0x35c26f8b450f52)) (q (w 0x18145ca8a5511b6 0x37c44a85e30886 0x3745978af48133 0xa3462542c183e2) (w 0x29c160881b05c2 0xc26f8b570f52 0xf7c1168b450016 0x178c22186050fa6))) (q (q (w 0x9e402d8099112a 0xacc04c82bf01be 0x1e240c687d300b6 0x227406f82790ec6) (w 0x32c3b180a10902 0x6144b7400b8316 0x1d8c00587768133 0x152005c86f0196)) (q (w 0x110c171800312ce 0x286162839a80ab 0xc320c5c00b1141 0x110c15242b381c2) (w 0x1160228b94854b 0x17fc06f8443109a 0x1060208044857f 0xb5c16a825103fd)))) (q (q (q (w 0x19fa022c29501fe 0x22bc1c486fb0d46 0x14ec0f886190c56 0x9e035802684a3) (w 0x66a035c4190679 0x72c169419b8c0a 0xdac16e828d0612 0x1fdc20385fc8397)) (q (w 0x189c2b187e30c8a 0x3404b42c1925a 0x11ec0c54097800e 0x19642b981fe8587) (w 0x3ec43285cd04fa 0x5fe302836b02fe 0x1c5c36281f10a29 0x3420ffc70b12c6))) (q (q (w 0xb3e004800f0026 0xb4e02c82691219 0x1672059c0b3053d 0x9ee11b8cc904f6) (w 0x20c405180d3102d 0xb562468782853f 0xa7e16182fd053d 0x110c46683370971)) (q (w 0xb0c00d8195053e 0x344020808c85db 0x93c2db87dd0376 0x165c11b8259091e) (w 0x103c31484cd02aa 0xc845aa85bd03c6 0x5ac2cc8a9f0aba 0x704221860f05da))))) (q (q (q (q (w 0xa7c6058c0d094e 0x236161801b032a 0x1c141b680b5055d 0x1e5452d89f70886) (w 0x15744c58631012e 0x70410e84fd02aa 0x302c606808d0642 0x6c0ca829f094e)) (q (w 0x2d406140978586 0xadc3ac870506da 0x110c0468511012e 0xa7c60684a70382) (w 0x236161801b032a 0x143c06984810ead 0x6c0ca808d0146 0x21741da401b8586))) (q (q (w 0x20c2046c6050996 0x25e00d887d0cca 0xdfc126856b00d5 0x5b4035c145199a) (w 0x181421186570c5e 0x1c4c0e78bc70512 0x1ef430786a714fa 0x181404b8443011a)) (q (w 0x6c42882c30996 0x5b40358a7c843b 0x18bc38981cf178e 0x18143de84230cae) (w 0x12043ac406b8996 0x23410e866500d6 0x183c35382c30886 0x87604b801b10a2)))) (q (q (q (w 0x87411bc4750329 0x4bc17c86b0843b 0x936192828504ce 0x1d6c47c824702c5) (w 0x20bc4af829a82c7 0x76437d86f70d0a 0x2eb4252826c848f 0x87433282fd0d4a)) (q (w 0xb0c30786a710a2 0x17b411b424f8036 0x214410e824f04b3 0x132c11b424f8036) (w 0xb0c428824f04cf 0x9b4561424f8036 0x183c35386a50cf6 0x6c428821d012e))) (q (q (w 0x92a04bc24f0586 0x92e2b98a591356 0x8744288259012d 0xb0c42882670036) (w 0x84c5a0401b8036 0xdc401340978492 0x2d0421f86d9023a 0x1aec1c58213051e)) (q (w 0x25a013c4cb0fca 0x45432b40978d76 0x217421189250b02 0x181422187bd011a) (w 0x12043b641158996 0x233400d8097023b 0x23204bc2370586 0x110c3de865d0846))))))))) (q (q (q (q (q (q (q (q (w 0x92611b821d8996 0x233404b80270239 0x25e11b82c30036 0x24009800f0185) (w 0xa4c35d82790013 0xa4a009c2c30036 0x6c16180130426 0x15242cf401397a2)) (q (w 0x2b3a08ec4310aee 0xf442b780d711c2 0x7c419f81ff057a 0x7fe38b86c50996) (w 0x6c00980210525 0x1410381148027 0xdc435d83a10422 0x23427889530266))) (q (q (w 0x73c3de821d013e 0xb0c26586050886 0x4e11b80130036 0x27e24c84c509f1) (w 0x2f4208ac431059d 0x25c0098aef0996 0x12c56742118586 0x238430181fb0a5a)) (q (w 0x132c5d885c90ae6 0x10d42b3859c83f7 0x7ec1eb82cf0427 0xdbc13a8bd103f7) (w 0x1a9400d82110266 0x25c00985730586 0x173446082b08423 0x8de2ce8bb10472)))) (q (q (q (w 0x129421a8ca90b39 0x18bc16783dd04de 0x22ec26585bb0b96 0x15cc3528aef1186) (w 0x96400442398c06 0x25c16180130d4a 0x260c19a8236849f 0xb3c1278431099e)) (q (w 0x8e409982750426 0x4c35285730422 0x4e04b801b0586 0xb3c21a838b17a1) (w 0x4c295836b178e 0x4ce04b82c30036 0x846003800d0185 0x7dc10887350b15))) (q (q (w 0x2f1c16784350996 0xa4a0fbc52b06d6 0x15e458241338266 0x22c419487d704de) (w 0xdac30382dd0396 0x181c12481328397 0xb0c00d801306d6 0x4cc1338aee8267)) (q (w 0x6c161801306d6 0x4ce43f8013812e 0x130c108c1e3059d 0x126416742378992) (w 0x9140f184f70862 0x28941674245836e 0x69e0d384c1098e 0x6c161824513ed))))) (q (q (q (q (w 0x9260998013012e 0x65411b81b713ed 0x25c00d82c308ea 0x4e12481330026) (w 0x6e51285a50421 0x25e26384d1059d 0x2a099c4cf059d 0x2d84231400b88f6)) (q (w 0x196c32e85cb15a2 0xd3411e41958c0a 0x8de2de82ce8423 0xb3a0cec2a70339) (w 0x12b4167423d8ac6 0x2f1c12b82ce8493 0x1c00680d0849f 0x132c0ce40078022))) (q (q (w 0x137c0ca400d8c0a 0x172c231401186e2 0x135425182d4833b 0xcbc6598333059e) (w 0x18140598bf084af 0x1eaa059c0070996 0xb3a12cc78b0ab2 0x17cc40f426789aa)) (q (w 0x10d4167426d8bde 0x1724125863f04df 0xa1635284cb1762 0xcbc1608427059d) (w 0x172c1e8803c851f 0xa7e302846708ca 0x80a153c96101ae 0xd740f582410566)))) (q (q (q (w 0x1b140f7801313b6 0xb3a0f5c5f30506 0x7be2e5862d062a 0x1e340f88b4f053d) (w 0x8fe2f9835d047e 0x1d5a021ca290085 0x99a14fc8110042 0x1814553832f0582)) (q (w 0x207c50b876684cf 0x2bec09e8236855f 0xb3a09ec4cb0c0a 0x18145e3865b0c5a) (w 0x15cc15742378996 0x181432d865d0b96 0x54c0f742af8996 0x95c3c542b18996))) (q (q (w 0xc6435a42579156 0x92624e82488567 0x83c2b986a503f5 0x1cdc4ea875683f7) (w 0x13ec0bb81dc841f 0x7ec40a4177835e 0x132c2b9865d06d6 0x2b4c08e82ce83bb)) (q (w 0x7ee13b81af05ca 0xade2b783550ba5 0x21e41fe813d17a1 0x1d7c5d1817085ab) (w 0x25d44ea81fb092a 0x4c30784cb0b16 0x10ec43985ef0f96 0x24dc39d8bd110f2)))))) (q (q (q (q (q (w 0x1b5443e83fd0632 0xb5451b86110e2e 0x5c643985ef0026 0x5c41fe80b30525) (w 0x11e43af40b397a2 0x15bc21a822512e6 0x134c1bd85d3049e 0x1c2c4b180b30f4a)) (q (w 0x17bc16a8a370c22 0x21e41fe801310e6 0x285c14940b38c0e 0x21e42b984cb11c2) (w 0x2ce1fe80b317a2 0xd541e8819d0cb5 0x28dc30881ff067e 0x4c30284cb027a))) (q (q (w 0x5c65e885f310f2 0x676059881707fa 0x5f40d685a7137d 0x21f414982b106aa) (w 0x4f45d8865d146e 0xff41c380130996 0x15cc05988170be6 0x2f4443c819d10e6)) (q (w 0x9d40fb40b38a86 0x2f1c16781cb0b16 0x5c20cec52b06d6 0x2f420b8c00b0a72) (w 0x21cc0b88817033a 0x20c443c87cb0c1e 0x2f420b8c00b0166 0x2c0b88b2103ba)))) (q (q (q (w 0x1f2c43c80b31062 0x5c624f82ce8167 0x18145aa832f04c6 0x20a416c87b2833b) (w 0x2fe4025846c8397 0x2fb411481628097 0x4ee2ea80130276 0x188c386871b1749)) (q (w 0x17bc56a86110b76 0x1dc43b380b70632 0x5142ec84430026 0x72c42041638166) (w 0x77600282068397 0x7de41482a7116d 0x20a43ab819d0671 0x676003844310ba))) (q (q (w 0x2ee40e58239004d 0xd5460c877103ee 0x35c0ce85f30482 0x1c2c059800b039e) (w 0x20420e5c7170d8a 0x94c034831909e2 0x41a034c631103a 0x9c2f28b57013a)) (q (w 0x1842013cb410b76 0x4c0ce81cb0be6 0x2762ec800b0166 0xc5416786a51049) (w 0x30c308835104da 0x1d5c03485830e1a 0x2c221885d0026 0x150c04e85d90166))))) (q (q (q (q (w 0xb241ae87aa80d3 0x30c1a88237107a 0x110c42e8bb90b06 0xd542f980b30016) (w 0x1d6416487648187 0x30e2f980b30186 0x196c45d8239004d 0xd54061821d0db2)) (q (w 0x184438b86c50482 0x4c04e80690be6 0x35c221885d0c0a 0x150c059800b039e) (w 0x2092013c4810bb2 0x1df414f822f041e 0x4ec3d640698a52 0x20f411f863904b2))) (q (q (w 0x183c5dc85490fce 0xf140e0852907a2 0xb3c18a841713ca 0x1b1436a849916ae) (w 0x1c2c4b186ed0e2e 0x184438688df0aa2 0x114c24a85d50026 0x1ef442e89250bd6)) (q (w 0x2cc221800b0c0a 0xdcc01e409d800e 0x183c04e82f50ece 0x1b54034870b0a52) (w 0xc5413686110e2e 0x12040e0807f0baa 0x12645ab82cf07a2 0x217449285eb08a6)))) (q (q (q (w 0x9c22186050f7a 0x4c059800b0a86 0xcfc3b3403d800e 0x1b54034803d0042) (w 0x1fc2ea86110e2e 0xb3c18a848104da 0x114c5ab81c10932 0x150c01385eb124a)) (q (w 0xf44221885d0026 0x2cc302800b0f7a 0x1c12d4027800e 0xaec157876c807b) (w 0x58c3ac4069828a 0x144404683e10846 0xf430287bd00d2 0x73c07f80d10a86))) (q (q (w 0x2dc005844310ba 0x1a60598027028a 0x24945ab82370ed9 0x1ef405b80690bd6) (w 0x217401381450c0a 0x1c059800b0886 0x51401e82890902 0x9e00580b3004e)) (q (w 0x2d5a000c0c50001 0x1a62f58443018e 0x10342dd85fd0655 0x6ac2288b570a36) (w 0x30408880070182 0xecc3c4409d8966 0x2de18c8317113e 0x2e01384cb0015))))))) (q (q (q (q (q (q (w 0x16b42d5898703f9 0x278a013c1d90592 0x60c3cf40c38632 0xcc2062c2010efe) (w 0x1c302826316aa 0x864206863c820f 0x233447681e110f2 0xdb40484111800e)) (q (w 0x8f209dc443016a 0xcbc47681e109aa 0x15a449d4163800e 0x78428e821902f2) (w 0x17842ff80df11da 0xa920bcc163000e 0x2692080c93f0202 0x51c1ae85f7003a))) (q (q (w 0x762ee83190506 0x66422985b9108d 0x110c3b780c101ea 0x170409a80d08333) (w 0x114c5f189bb04aa 0x1dbc06080f506da 0x48209ac6090886 0x209c07d87b918d6)) (q (w 0x6241c9835506ba 0x6620cec3190cce 0x6a40ce87b1026a 0x1b3c34e89130e8e) (w 0xf144548541105e 0x30422984510b82 0xc64333847d0ede 0x66643d87910886)))) (q (q (q (w 0x72e0ec8a8f122d 0x85c2e5804b1909 0xdec08188e50cb6 0x1d9a025c5ff01be) (w 0x1e2a081c78d0182 0x40c0e587650182 0x18f40e283c5014e 0x72081c0df0632)) (q (w 0x21c200ec6670312 0x25440948817115e 0xc640cc847d0206 0x2322094c495092e) (w 0x233c24a88d1020e 0x22ca0ccc87b0252 0x22e20f0c19901be 0x125445b81e102c6))) (q (q (w 0x7860cc80df0252 0x4a424a81111195 0x58c43f41118332 0x194c46941f790fa) (w 0xa044a685d110b2 0xbe0e5802f0616 0xf3401782571159 0x2fd40828ae10786)) (q (w 0xf1405380c1002a 0x2e9c2f180b91286 0x110c119863d038a 0x5242ff80df03ee) (w 0x125400ac387000e 0x4a40cc81e10222 0x7145d38100805f 0x2e62ff80df0886))))) (q (q (q (q (w 0x22ac1c381791159 0x125405c81c88203 0x1ff466581ca820b 0x18f40e283c5014e) (w 0x31b443f85010a6a 0x4461c385e102f2 0x7141e280a70395 0x44443e87c70c7a)) (q (w 0x12540178101020a 0xbe0f081990252 0x52025c4df0095 0x141c44a40158c62) (w 0x15b200ac0df002a 0x40643c80df0a8e 0x560178495002a 0x41644984cb1159))) (q (q (w 0x14bc0d7854b0e85 0x1adc5f4801b0d42 0x7640e5829b112a 0x178c1e280a7020a) (w 0x37c119863d038a 0x21fa082c0070632 0x5a4167843512ea 0x41443781118b32)) (q (w 0x4a60b4826e820b 0x66644a81cb1125 0x22b20f0c3c50632 0x132c45c81f78396) (w 0x8cc18c80df03c2 0x714053863d078a 0x9fa0f0c073000e 0x132c27a841d03f2)))) (q (q (q (w 0x78443c41f985d6 0x54082c073020a 0xb3a00ac02f092a 0x7e20f0c433086e) (w 0x5e443f41f981be 0x21e20fdc0b9070e 0x2e443781118222 0x13d453d812883ff)) (q (w 0x7fa094c4cb03f2 0x7e600a802f092a 0xf1405b80df0331 0x21bc31e81c5014e) (w 0xf1405381f6816f 0x22e418b863d038a 0x4a406f879510fe 0x125400a81f9016e))) (q (q (w 0x55400d4015805e 0x2ec205bc1c102d6 0x25d4046843503de 0x234426588c914fa) (w 0x55643d8443092a 0x560178015113a 0xbe43d81ad0035 0x10d416786a504f1)) (q (w 0x22a0b5c97514fa 0x1d920ccc0490692 0x185c3ab852f05e2 0x178c1e280a70cda) (w 0x1d643af863d038a 0x5424a847d0ece 0x2e20f7c5ff01be 0x7bc450886f00ee)))))) (q (q (q (q (q (w 0x11f43b74077892a 0x1de03b81ef913a 0x28e05180d3104d 0x1da069c16b11a1) (w 0x6c43d415582aa 0x125405c811083ef 0x21fa088c07702aa 0x289c16784050c7a)) (q (w 0x4440d88acd09fa 0x1dc24a81550252 0x55409480151086 0x209a03bc49500ee) (w 0x15428085350ffa 0x4ec04883c5116a 0x2e9422780a7016a 0x21ec34b844308a6))) (q (q (w 0x5441f8077092a 0x2342048c8cf1152 0x232428d832b04fa 0x6ac22985b90b76) (w 0x21ec3c884430182 0x125444e8091092e 0x1c00a883f00ee 0x21ec00d88c88123)) (q (w 0x5441f8077036e 0x5e442140918122 0x12543bf84971082 0x2440188015106a) (w 0xee4418411180ee 0x24401884950222 0x210a088c01500ee 0x24401881110252)))) (q (q (q (w 0x5624a801500ee 0x1de25984a1059d 0x2461978ca5020d 0x2342083c4b5020d) (w 0x4ee43d81118122 0x36c0b08261010d 0x4bc02b8065021e 0x21e26d849080af)) (q (w 0x16942418c3d09f9 0x50206dc1b90a7a 0x50619280ab0fe6 0x253a0aac00706c9) (w 0x1c3e14161800e 0x6e600383f482f3 0xb420fcc00710b5 0x1c54941ff800e))) (q (q (w 0x81e0038b208403 0x1e0a107c0071265 0x1c1194217800e 0x876003858a8433) (w 0x7a112c0070521 0x1c085401f800e 0x13e003804e8217 0xe2114c0070851)) (q (w 0x1c0cf4039800e 0x8ce00382c0833f 0x320cdc0070335 0x1c125400d800e) (w 0x8f600382848473 0xa3a064c0070191 0x1c133423f800e 0x5340428056800f))))) (q (q (q (q (w 0x19e434486830296 0x3b40f386b70d72 0xc94055805b03b2 0x6c43a387911152) (w 0x6c06d87b102fa 0x218445f8015034e 0x232405188cf0ede 0x15e43d81ef107e)) (q (w 0x2160f784a901a5 0xf60f7803d11a1 0x5840dd82770239 0x8dc2f6882706f6) (w 0x35c25284830282 0x23440e7816b0036 0x21ec01e88cf1192 0xe1c0f78791040a))) (q (q (w 0xf63b7805b00ae 0xf4464808510f5 0x1e440488172807b 0x234441388b51192) (w 0x4ec464405790f6 0x19c0328552810b 0x46c2088cd480cb 0x6cc21c80930b3a)) (q (w 0x16403289c880cf 0x167411d815480cb 0x10e403383af0762 0x4bc03287470366) (w 0x25e40a58063025a 0x1adc3508861117e 0xc9465d86b90d06 0x552032c18311a2)))) (q (q (q (w 0x2be42dd88c30112 0x1ec41678065014e 0x81c5dc8bf7084e 0x110c45488d10ae6) (w 0x23243c8803d002a 0x21443d88cf113a 0x15e41f882700ae 0x232402a817f11a1)) (q (w 0x20fc02b887b007a 0x15c0db81f680af 0x15e464803d107e 0x2b431286af1625) (w 0x39407081f50d9e 0x59c46a81470ff2 0x2ee43d8835d172e 0x5433385dd11a2))) (q (q (w 0xc5c01e8861117e 0x1960c985f70506 0x23240328111119d 0x19602b887b0f22) (w 0x19e464813d11a1 0x19c468806b0119 0x15c1c388c90886 0xf445a8065113a)) (q (w 0x444464406590f6 0x1ec217813080cf 0x1b3c1af814b09d6 0x2bc06a86830dce) (w 0x199c0c983170e46 0x58432a89aa80d7 0x6f402685490872 0x1ac053884710ce)))))))) (q (q (q (q (q (q (w 0x2ee419887b10802 0x12fc03388cf11a2 0x110c3908145172a 0x1e4443088bf002a) (w 0x183402b83871192 0xf4032882701f6 0x2352026c87b113a 0x2443d888cf0cce)) (q (w 0x1b3c468887b1772 0xf44548cbb1296 0x22743c883171192 0x7b4029407b80ae) (w 0x2b41c9830f10ce 0x1b3c34e80a70152 0x22a4200880500d6 0x5143d884bf0662))) (q (q (w 0x22fc43080151772 0x18243c88193062e 0x1ec41380fb009a 0x2144678667007a) (w 0x21ec468889d00ae 0x1340e788d0809b 0x209c43d803d01f6 0x29bc413405380ca)) (q (w 0x285c02c82691152 0x8f447087470a5e 0x23442b984cb13aa 0x15c18b804d00a6) (w 0x1364648791007a 0x3bc16380710401 0x110c04e88470662 0x66c30281ab0182)))) (q (q (q (w 0xf441f88d110f6 0xf141be4053809a 0x1d1c22888a904d2 0x211c19881a90966) (w 0x62441380fb028a 0x1ec43338319003a 0x3042218bb9119e 0xf4086887b020e)) (q (w 0x1814029804d0292 0x232445a853b11a2 0xd74349401d913a 0x2322029c5f703e2) (w 0x13400e802f805e 0x2f8c56c401d807a 0x18244dd8443026a 0xf443d80f5021a))) (q (q (w 0x212a02bc01d009a 0x15cc5fb809d084e 0x7446884430c12 0x232441f803d009a) (w 0x6a40ce406590f6 0x244c42b87470b82 0x2344367869d17ee 0x199c18c85410fe2)) (q (w 0x30422188cf1152 0x1ec4032887b0766 0x13401e889d00ae 0x13401e802f003a) (w 0xbe11081b8803b 0x4201ec5e303a5 0x40400e401181be 0x3ec3db8156809b))))) (q (q (q (q (w 0x2c440b40578886 0x14e0c4805280cb 0x1bdc01dc6250075 0x1c640282b30abe) (w 0x168a03dc15916b1 0x6c405c84ef03ba 0x178c22181a70036 0x21fc3cb88a1010b)) (q (w 0x210c026801d12ba 0x168c34485208113 0x2d5416740918d72 0x143db4093865e) (w 0x178c2218b0f14d6 0x2d7a04ec0df04f2 0x1d9c3b2875707d6 0x19c404e80a708fa))) (q (q (w 0x37c2f189430022 0x28e0e4801d0112 0x206c44a82b91125 0x37c0088797010a) (w 0x6541d089308023 0x37c26581590456 0x1d8c008886e810b 0x13400e80a3010a)) (q (w 0xb343db40118112 0x20d2051c943010e 0x2fd4051808d08fa 0x1d6441884431286) (w 0x7406f80890022 0xc1c0264011809a 0x2dc25381fa8113 0x742548104815f)))) (q (q (q (w 0x2ac04881e6816f 0x2dc05c879509de 0x2bc0ec817d00e6 0x2284456805b0036) (w 0x224008801d009a 0x2f8c535408990fe 0x22604487728123 0x234055c47d0315)) (q (w 0x110c4a18bf50146 0x724057c38701be 0x7402680110112 0x1ee06f807a816f) (w 0x26bc25684130421 0x15dc2c78003001e 0x172c47082a90b0e 0x8741668a5d148e))) (q (q (w 0x65430d813d17ea 0x4a4265807b02b2 0x2bc05b886f02d2 0x441c385ff01be) (w 0x1ee00e804d0112 0x1ac3a684b30205 0x12fc3b180a70802 0x8b40468a6b059e)) (q (w 0x12c05187710e9e 0x250c13c8bf50126 0xe1c06f84430bc6 0x1ec3af8769017e) (w 0x7400a80110112 0x5bc0754011809a 0x210a025c2e718e2 0x22c13d407b8062)))))) (q (q (q (q (w 0x113c325840f091e 0x57c2b187a10232 0x30401880df122a 0x1e2044c5e316ae) (w 0x64c0a6843900c6 0x77a031c77d0e6e 0x18c0c888b90a76 0x1c8c36786831226)) (q (w 0x234c2ee86670d02 0x304044804b0f8e 0x1240078b57014e 0xa9415f8be307a2) (w 0x110c2f185a3172a 0x3d403d85ff01be 0x276a007c87f09ae 0x5ec4564049998a))) (q (q (w 0x1bbc45c882b0f6a 0x21fc007807b01be 0x45c08c8090801f 0x17fc0b4801b0dba) (w 0x2284025c5e30886 0x2002007c00f10fe 0x268446d83c507a2 0x178c22180c110ae)) (q (w 0x204441b80df1072 0xa72031c0570062 0xa0c03180c307d6 0x204442085df03b2) (w 0x37c0188839106e 0x624485406380ae 0x228c141835d0cce 0x1e640f88b70f5a)))) (q (q (w 0x7c43d980491155 0x157c01d40498bee 0x76428582470566 0xc6433380530f56) (w 0xee14180490bba 0x29c060806b0ef9 0xb3c53584bf0802 0xe4c1aa8087032a)) (q (w 0x199c0c487f10d9e 0x20a43ce881d0632 0x18c03c803b0ce6 0x15c2b680930a5e) (w 0x116c2218bb90bc6 0x3c13c810d017e 0x3b81be 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,959350843269857414),(2,819742003801809029),(3,9408979020803177168948),(4,119860593524789),(5,17114521721),(6,9408979022454189727959),(7,76775977109563377915232309),(8,118207701516341),(9,1056889),(10,118205553811509),(12,14362001472),(13,1085491219684565152),(14,136353871233077),(15,8892344059559383654452),(16,12953264180),(17,139104932773974),(18,117658012811350),(19,35393230988590393768075375439738535989),(20,139103322161207),(21,2080933),(23,968387730009636996),(24,16711688345),(26,990909030104014900),(28,990909028292042804),(29,616566985277810460842426859573),(30,1121531563253481685),(31,7674638256168252833927),(32,1108003720128438407),(33,57430765657760713921446034),(34,74357424376948687874711686),(35,113260906135695),(36,76168156365351913230098485),(37,9187564039927041269913),(38,131955824721973),(39,1148555359906357420),(42,7933059324530891366535),(50,136903425990710),(51,1139547059596730488),(52,968391031631585332),(56,11693407053131262581672122041646335493745888608292),(57,138555176222816),(58,596749970605233053198351302801),(59,121510330744989),(63,138546787024920),(64,6715317461001022382108),(66,9408961006405338980545),(73,9408979020803378700501),(74,130879429445378483172073525),(75,8302039252997881725087),(76,1148554810553278516),(77,1148541613997547665),(78,631424683600874269346578497684),(79,9408852907918848819360),(80,31435871780650793260474421),(82,968374535534575763),(85,1835033),(88,136903426236569),(89,17114497145),(93,117107988783156),(94,707149264204210309),(95,548888),(97,864776898751209525),(98,864778000343506977),(99,117108257234996),(100,5172623577999204670755744953442356),(101,140202766180448),(102,117108525670452),(103,117107988668468),(104,9798992004),(111,2040039),(113,5172638444463937297455912613806228),(116,3800484190579314843701),(118,3726512548007251181576),(120,38689463443203528367276049),(121,136903560691895),(123,8302030245798761136152),(126,7859159749997756579892),(132,963857191877664901),(133,9003024534996757225625),(137,14362271799),(138,1085491219885859020),(142,77078171670987138959794352),(143,117112150016204),(149,123709756276891),(153,1148541615004664012),(155,136896043286552),(156,1144037465621373086),(162,999917329071923353),(167,1130498624762978356),(168,117660630065216),(169,123709957972128),(173,5111711971772292256281481385705525),(177,9408979025202968756439),(178,1148541614333091997),(181,1148550411231920343),(184,1139532216055480524),(186,7896075758891352981590),(187,9408852901867776254038),(188,9408979020803848446100),(194,136902151184436),(197,1835104),(199,3062960798467169325983717952733216),(202,1148544363716599998),(204,69520577152638178315796614),(207,9408807852128613900340),(223,120960574455949),(224,1139534415213011092),(225,136903559790678),(226,1121517267924459668),(227,1085491220153835665),(229,3800484180133954363412),(230,1148554808472821812),(231,1148541614467752086),(232,711654513232584737),(235,71946818293835833033059999594930405382),(240,123709689569425),(241,1085491219550281888),(242,11544076420),(245,71946919730654741556730848150372474884),(252,9408979020803176914996),(254,1387164214594281522),(255,9408924967160811806772),(257,8782600306698821966944259918979125),(261,31434469665966105446055953),(262,117659958976566),(263,77078356138423477672861748),(265,8892402623948134940845),(266,30528586971505176942649375),(267,1148550411030290604),(268,1121518367771648213),(269,140204443902004),(270,9408924968811555643564),(271,1400675013476409397),(274,1148550410560438431),(275,1032479775533247791200620224529),(276,1148550410023567519),(277,9187564039927511048352),(278,1121518367436087502),(279,11806492736650255507473),(281,9408979023553701191732),(283,9408924968811555815614),(284,9408970013605063614672),(287,77078356160951922378596404),(290,8892344075504248692889),(291,888914700541158318260628193333),(292,123709890871453),(294,309521884346505321572083163165),(296,3800484190579650388021),(309,1139543211977130070),(311,1085491219885859022),(312,1139534415145648214),(316,140203169374423),(323,262474420603564631530274086916),(325,1022574139672391735670175088644),(326,12282388532),(331,1148536115768320153),(332,42374274424413263212052018733197262901),(333,1387141674136010772),(336,16643981417),(337,1098995417000075396),(340,631424987086797864001653383302),(341,7932969247039242313863),(342,959370087005102132),(345,2596457951153752716572166793347108),(346,9002839868169239298100),(347,1148541610708820031),(350,1396149973036613654),(353,1835129),(354,11474343244840013709367),(356,64379912125497863817404469),(357,66801047699485813583093813),(359,14631420108),(361,10921017483820177743889),(363,968375087236694163),(366,106115288719412),(367,101717107744820),(368,136901614297140),(372,631424684744581424510665957526),(373,1148554810285105371),(377,1116998273120780341),(381,1333121018596032520),(386,1148524020133707828),(387,17047625825),(388,1148524020133584948),(394,1040455223410835663),(400,14027366532),(406,1085491215523258463),(407,1148557009375387855),(408,9408956492909435781240),(418,139100905775156),(419,13134604257418516668452),(421,1135012671898640437),(424,1013427027905290373),(425,126038634221541425678876725),(448,5152281742740121736583994464714894),(458,1148555359033942175),(460,1148550411231813792),(461,1396172513494884405),(481,1884387),(522,9371891827838632796279),(544,1013427027301343385),(548,140201759989823),(550,316949224417000704401096286225),(552,120960574849172),(556,1130537661654278292),(569,131955757424665),(577,9150598491986426708088),(578,7895909108658213396501),(580,990909029701288068),(589,959367336950964276),(599,1121486477437599796),(611,1013430326977101983),(624,1612420065151197271),(630,14363033625),(645,486445391383289909),(649,1612349146651205719),(660,1013428127953821748),(674,7896071240446439505981),(677,1333122668668682257),(679,1013430326977044532),(682,990909026278645893),(683,2150098845719631791801134525636612),(694,136904768676053),(696,4095654608808867905580),(710,7932969247590541836447),(722,1013430327111753888),(731,9335065929424986906676),(745,1148548761964232863),(757,16443416628),(758,140203236450511),(778,16711843942),(782,1121531562715979828),(784,869283245211238424),(789,1612345298226176055),(793,16644833367),(795,1612349146651205687),(806,9335178530960543547549),(821,631423173033904585663990440084),(825,7181353014),(826,76473634987712128990503090),(827,15237542063728671211558),(834,3547445),(836,3514649),(840,16644751385),(847,31133566412667302313074696),(848,3481897),(849,3547433),(857,1333121018595950617),(866,3547447),(872,316949224343213728106392313873),(875,131954281414705),(878,136905708183736),(880,103669226418631032005124134),(881,1085491220019617937),(886,3416421),(887,136903493345433),(888,3481957),(890,3800484190578844942344),(892,3481959),(910,75566940623001156706558099),(919,9408960997608574615735),(920,1013398437112299536),(921,968391031027605556),(924,9408852908469007302810),(949,9408924972110761615519),(957,1013428127954034847),(971,136903493427383),(973,140204712927451),(989,9002839868169843277876),(995,1134992872366907445),(998,11437373174605322534943),(1000,1108009218089869462),(1002,26296534901074886576562205),(1004,1121530463741468825),(1006,14295392308),(1008,2596448046424512667958534423838752),(1009,1148557009576632508),(1011,9408974517204690936015),(1013,1121528262906273945),(1014,117657945514070),(1016,1032506372786831118273872363573),(1020,37783433390982034291671069),(1028,604184562939365055085472792724),(1029,1139527817807241268),(1033,968361341596360756),(1046,1108007568822427798),(1047,15385052987364913676341),(1063,1148557009375043636),(1067,9002970490153437733012),(1070,1148541614467727495),(1083,74356059178275094828253334),(1111,463926290983346229),(1132,1612345298226176038),(1133,1148536116574019782),(1134,3383607),(1136,140203706269907),(1148,108203214782563847118823494),(1149,1148557009576755388),(1150,2596448045819606860650316225044509),(1155,136905708339413),(1156,136903627317300),(1163,1603338098971279413),(1168,139102516387892),(1172,77078356052838589326934068),(1174,16980549684),(1175,139647976374296),(1182,16711606324),(1184,10201726985),(1186,86321931657268),(1187,136903627644980),(1188,11437373174605322436639),(1189,3416373),(1192,14228062310),(1201,3383655),(1202,16712130585),(1207,140204444647608),(1209,1148541613997547673),(1213,1098995421160972436),(1237,1085498367650955437),(1247,2596448046424512667958534558154784),(1252,1333121018595950600),(1253,62870636653085369849487502),(1263,9076897086833086128283),(1266,1098996520874180756),(1268,1144032513120985220),(1270,1333122667527847961),(1271,16712114228),(1274,89770933429067899971493926),(1281,118210789040275),(1288,10330847735215691055112),(1290,31133566489222998084861974),(1296,1085491220154278048),(1300,828750302635278469),(1304,1135030266232430748),(1309,9002970490149880799365),(1313,26296534901074885435695121),(1322,1121518367436087494),(1323,1085498366040080493),(1333,9002993009801110864020),(1342,1148550411231920335),(1354,13221855397),(1355,262474420603587145679784525828),(1368,139650191532151),(1371,108203214755541699464314935),(1376,136353804632183),(1382,123709823770784),(1396,107598678076773038438522948),(1402,11437274089914821238809),(1404,623995532539951397781544075412),(1405,9408979023553701355727),(1412,3800484181233130405896),(1415,1098995421160833156),(1416,9371954918371362455710),(1417,262463237744553761983627837444),(1420,609133602644441514852582883474),(1450,1148557009375371469),(1452,140204444647656),(1478,828750302635262087),(1493,1139534415078768788),(1496,1148555360108077278),(1500,1148536116774953113),(1507,1148550411231813822),(1521,1108003719927685270),(1525,45037209692120539946475573),(1530,864792845495762997),(1531,1148544913002610895),(1552,16108011625),(1561,1013398437112283152),(1568,888917421989464634468352843829),(1570,9408956494009484279928),(1574,74962293160180313788874872),(1575,1085491220020043936),(1576,126456051982423),(1585,136347495342117),(1590,136905573720217),(1593,1013430876397346969),(1604,1035911480870232088),(1629,1387164214594297909),(1644,1400679964164792375)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2733710 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1852029c0311061 0x310431b40578076 0x1f8c14c856f10e2 0x58c1678407096e) (w 0x17fc2f0832f0c4e 0x282031c0df04f2 0xa5c0ca83d106aa 0x199c038406b89be)) (q (w 0x142c03580490632 0x177c28081d90a6a 0x37c141806310e2 0x3c01d80530062) (w 0xee01d806500ae 0x3ec63685bf05d1 0x87c1cd40498bfe 0x20d440d835d0632))) (q (q (w 0x1ea403988951126 0xc45dc80930096 0x12602480df04f2 0x21ba025c0df10e6) (w 0x15e02485e1001a 0x192031c04910e1 0x1cc18c8063115e 0x124418804b00ae)) (q (w 0x44018800f0076 0x3e00a801d009a 0x2232008c5bb08b1 0x563b7800f08ee) (w 0x13a400786331119 0x605a8000803b 0x13dc27e84051889 0x78c2638c4c8077)))) (q (q (q (w 0x1102024c1a312e6 0x1d1a01dc4a90076 0x68c0da87b11486 0x227400a800f111a) (w 0x3114122404b803a 0x1d1a026c1b703c6 0x78c1348c45038e 0x3c446804b0faa)) (q (w 0x13441f80490f62 0x12600a801d113a 0x1243c881ad0075 0x7444e801511a2) (w 0xee43d88c9104e 0x13dc27e84c503c1 0x277c38e813e8093 0x181c222862d0e72))) (q (q (w 0x272c01f80828097 0x56c1a5823100da 0x13443d403f82ba 0x7444e88c9002a) (w 0xbec1a9869c809b 0x1e4418b88a900af 0x13441f826900b2 0x14ec43d806391a2)) (q (w 0x85c2a489aa80d7 0x120c26784310aee 0x1ac468803b1192 0x21ec00e889d116a) (w 0x78c62281c680d7 0x1b63a3887b036a 0x7444e801500d6 0x18a035c8c911a2))))) (q (q (q (q (w 0x318c10540638542 0x2ec41aa82390a5e 0xc5c2678431178e 0x1ac3b587b10302) (w 0x7444e88c90076 0x1e44468804d107e 0x21ec24180628077 0x1b400e889d0076)) (q (w 0x7444e801511a2 0x313c622403b9192 0x6b446888c909ee 0x5400e889d0076) (w 0x54254887a802b 0x5600e889d0076 0x2c200ec46f0fd9 0x3c445403b8dde))) (q (q (w 0x18e44d846f009b 0x1ae42180310ee5 0x1b63b28031106d 0x132029c0530ebd) (w 0x943b0404d88ee 0x20f4018876c804b 0x1e600a804d00e3 0x784252813309f5)) (q (w 0xe6a03dc1b50092 0x23740a9843f0892 0x1a6c0d184d312e6 0x1643ea82090f5e) (w 0xbac03d87450dae 0x21e461081f1119a 0x5406f88b3070e 0x3c02680250eda)))) (q (q (q (w 0x21e2031c06300f2 0x1db403188250fd6 0x1363c78015009a 0x11ca011c023111d) (w 0x229a031c89b001e 0x1f64412407984a2 0x9406f88b300f2 0x178c3b6800f00e2)) (q (w 0x1d3a031c063002a 0x1d5a03dc79f0062 0x1c2041c0310f2e 0x1e4412407188ee) (w 0x11dc3b6810b05ce 0x13403185e300e2 0x222c00a80df1166 0x1d7a026c879001e))) (q (q (w 0x3c00c406380ca 0x3c086801c80cb 0x1cf421d817680e3 0xc64254805704d2) (w 0x221429d804d0046 0x15e007801501be 0x23e454b85a90499 0x1e9c2b780d90aae)) (q (w 0x10ec2ad809b0b3a 0x1cf43598347021e 0x258c35086f10d12 0x1ae412e826504d2) (w 0xf8c1e486b10d6e 0x72c14d80ed031a 0x224402b84850f0e 0x221c424853b00b6)))))) (q (q (q (q (q (w 0x7642ee80df110a 0x19401183191106 0x21b40388881021a 0x8e007804d002a) (w 0x131c04b8a21059d 0x11dc011405783c6 0x8c03580148047 0x20ac12888ac80cb)) (q (w 0x22e400780250076 0x54011877301be 0xa8c068406b80ca 0x1e6128887080e3) (w 0x1d62043c1a300ad 0x1eb2044c8110dde 0x5406f88a3042a 0x22e0078023004a))) (q (q (w 0x2d5457d879b059d 0x174c12384e0811b 0x941ca837b0b96 0x2d64297800f0046) (w 0x1152048c0150bc6 0x13bc053857711c2 0xd4c14d83c501ee 0x2d64297894b105e)) (q (w 0x543b281d90bc6 0x2c4a049c023009a 0x7cc05480ad044e 0x3b434e835f06b2) (w 0x9a42a5820b0dea 0x6d4040873700b2 0xc6405f817d035a 0x3c01180251042)))) (q (q (q (w 0x207c40e850103b2 0x1ce202cc01501be 0xb3c08f84990256 0x1e7402c81e30732) (w 0x18c03c805280b3 0x3c01280df10e6 0x9ba031c0150046 0x13dc2628c73159a)) (q (w 0x6b41cc8249035a 0x1ec310805680f3 0x39c50a876480f7 0x20c14181f100f6) (w 0x1d64237818b00a6 0x4dc0078025009a 0x1ca03dc023002a 0x22404680e90186))) (q (q (w 0x1e40368031026e 0x942fd846f0316 0x1ec032800f0046 0x540298015009a) (w 0x11bc01240318046 0x196007802300a7 0x172c12e8213009d 0xf141f3844f05f6)) (q (w 0x54026806b0bc6 0x8c012846f0316 0x88c143406d801e 0x1a1400881fd009e) (w 0x72c37980a7015a 0x144c2b7806d122e 0x1a7437b82cf11b2 0x2fc53e83530096))))) (q (q (q (q (w 0x178c29987690786 0x23403983190122 0xc41c386dd17ea 0x17ec3b280df0ece) (w 0x1d7c00a804d00d6 0x3c012846f0316 0x15c2025c0230e9a 0xe3c126851304be)) (q (w 0x88c31182470d9e 0x195c470809306aa 0xe645e38577042e 0x12c07b8417099e) (w 0x14cc3b4874d03a2 0x2443a781d90bc6 0x2fd404680730632 0x1d9c01883870dba))) (q (q (w 0x1ac2fd876501be 0x62c3af8015009a 0x8c007802508de 0x1cb40d780488097) (w 0x12a41a9869d0a96 0x1cc0ec83190096 0x14cc0c5875f011a 0xc4007802508de)) (q (w 0x1d9406f87670bf6 0x8c026801500d6 0x16cc196845e8093 0x9a405086e10e82) (w 0x1eac3ea80e706ba 0xf4c07481f10102 0x9401d8c510116 0x241c297808701be)))) (q (q (q (w 0xc42fd808d0f8e 0x8c032818b00f2 0x134024806b001e 0x14bc0398059002a) (w 0xc40438907011a 0xec032818b0bf6 0x54024804d00d6 0x70443f400f80c6)) (q (w 0x8e00588cc802b 0x222a018c481001d 0xee23a80238046 0x21fa014c029111d) (w 0x2c41540498166 0x223a026c8190097 0x1ed2027c8d30016 0x20ca02cc7a70016))) (q (q (w 0x2282031c8430016 0x1ae44080658016 0x452036c77b10fd 0xa5443b4073886a) (w 0x5c203cc60d01fe 0x2c3b9407b8962 0x3c01880818ec2 0x220a018c00f08ea)) (q (w 0x1e1a041c8ad0016 0x223a043c7950016 0x3a044c18b04d6 0xe64167408b88ea) (w 0x2360d184c703c6 0x3a048c1eb00b1 0x194007409388f6 0x21fa04bc09300cb))))))) (q (q (q (q (q (q (w 0x26e007800b0182 0x1f8438b824303ad 0x105401b8611137e 0x176400984430002) (w 0x3c005810d017e 0xaec339803101f6 0x21fc18b80a708b6 0x2314048804c806f)) (q (w 0x3bc07a80d1002e 0x18440918b8d0e2e 0x4c3078ab105e6 0x116c08680bf0bb2) (w 0x25c0d6800f0016 0xfc03040178062 0x2f8c0df85550642 0x12a42208bab0082))) (q (q (w 0xc40d681210886 0x1834007800b10fe 0xc404b801701f6 0x3c005801700da) (w 0x2c43f4017812e 0x26c00b403f801e 0x4c22640178062 0x7f40414041801e)) (q (w 0x10436785ad1296 0x21c18b8013045e 0x2722020c00f08b6 0xb6c3f881e90d3a) (w 0x2940a183030106 0x17c068887f052a 0x4c090805100ba 0x1f44007845b0016)))) (q (q (q (w 0xc40da80fb0c1a 0x604020874b006e 0x176400988fd1056 0x116c02c8087062e) (w 0x52020c00f0016 0x13c01b800f0016 0x23f40c0882b0082 0x4c02c8087062e)) (q (w 0x3c005845b0bb2 0x48a00ac017012e 0xc4179804d17d6 0x1b400780130c1e) (w 0x3d40d18087062e 0x2c22d8017002a 0x210c0188097001e 0x3c2a1800f0016))) (q (q (w 0x22e404a8082802b 0x1c34376871708b6 0x2ac4308870b12c6 0x3c00985d90016) (w 0x5c025800e802f 0x240f188cc802f 0x1824007800b0fa2 0x110c18a8015036e)) (q (w 0x169416740378062 0xc5401b89e906a2 0x5422d806b036e 0xc400b800f0016) (w 0x5e01f80930886 0x424485550249 0x1545f181391622 0x18341718443028a))))) (q (q (q (q (w 0xc4274887f01f6 0x5c00a800f0016 0x163414a80428003 0x19201bc1a106d2) (w 0x1bc04740018002 0xf5c13980470012 0x280c022807905ae 0xaac03080d103c2)) (q (w 0x6dc3e88a29024e 0x183400a82e30002 0xdc018801701f6 0xc400b82e301f6) (w 0x60078543002a 0x400784750f4d 0x40a8800e8013 0x447d8890802b))) (q (q (w 0xc2c165888f0bce 0x1b141ae82030f9a 0x4c2ec86110e2e 0x5e141800f0002) (w 0xde469808d1195 0x3c01b847504e1 0x24c0c580010062 0x2b0400a80170012)) (q (w 0x3c000820d0c1e 0x423a80188013 0x260048387001e 0x20cc18c8cbb1105) (w 0x22c38b86850002 0x2400985d90c22 0x4007860f1582 0x2044164881c802b)))) (q (q (q (w 0x43078ac1002a 0x62004c009001e 0x11d41c380158002 0x3c024800f0012) (w 0x4044888a8013 0xde049818a802f 0x5e01b84e9002d 0xc6400785d9004d)) (q (w 0x5c22083c51106 0x13a40ba88330f0e 0x40188009006e 0x1cf2004c00110da) (w 0xacc11784950dc6 0x1fc42d685a90d9e 0x222c44181d90592 0xc9400785d90026))) (q (q (w 0x24c0c580170012 0x21b400a80310002 0x600784750002 0xb3a004c05d01a1) (w 0x561cc81e3013e 0x200bc1b50876 0xe02000c00f0a86 0x1932007c07d00ea)) (q (w 0x3f2013c001068a 0x3341a2880b0b9e 0x4401340318002 0x4600080cd096a) (w 0x30cc29480151121 0x3a013c001010e 0x1344448874b01ea 0x23f402c8731011a)))))) (q (q (q (q (q (w 0xaec0138149063e 0x8403185d50026 0x42a782cf0862 0x204c0178076801f) (w 0x9e0008443006a 0x445080991069 0xd60cb80f0805f 0xe4c36685b10ced)) (q (w 0x64c18f86670ff2 0xfe00082b4806f 0xb72020c0010309 0x406640438002) (w 0x11e00080ba808b 0x27ba025c001019d 0x4496404f8002 0x15600085ea80a3))) (q (q (w 0x187202ec0010519 0x4182405f8002 0x196000873280c3 0x213a035c0010f75) (w 0x40fc406d8002 0x1d600087dc80df 0x248203bc00103fd 0x449440798002)) (q (w 0x21e000820e80fb 0x14a2044c001125d 0x449e408b8002 0x2460008946811f) (w 0x126a049c0010611 0x403f40958002 0x25e00085b680ff 0xb7a04dc0010a9d)))) (q (q (q (w 0x4170409f8002 0x28e00089448143 0x7a052c001018d 0x4257401f8002) (w 0x2a60008908814f 0x732010c0010041 0x401c40ad8002 0x2be000819e8073)) (q (w 0x86a04cc0010131 0x411940b18002 0x2d600082ac8167 0x53a05bc0010191) (w 0x400340b98002 0x2ee000823e800f 0x22000c00100d1 0x260518121017a))) (q (q (w 0x21ea034c18701e1 0x2232048c8310122 0x12443d40a38386 0x18e031883e817b) (w 0x11e023804b01a1 0x12e10c8a310459 0x35c1e882c50579 0x2fe0f8846708c6)) (q (w 0xc422885651529 0x792008c4b50022 0x26c404403180d6 0x30602a8443014a) (w 0x2c62061c9f51611 0x20fa063c44300ea 0x27b2064c0210152 0x69439d82690186))))) (q (q (q (q (w 0x254411581f100b6 0x1dba061c4cd10f6 0x10c00f40c98192 0xc6018803e803f) (w 0xfe41f80210edd 0x19d2033c0670049 0x2cc32a82cf00fa 0x14405d8007065e)) (q (w 0x136404340078c0a 0x1b4114807b059e 0x1bc003405196aa 0x2be405b8a6a800f) (w 0x9e404e897b161e 0x183c06f80250886 0x1b63af85fb009e 0x2282027c04f12dd))) (q (q (w 0x199c01a406f860e 0x1fc2a0835d03e2 0x209c3d88747116a 0x32c05880111152) (w 0x110c3354011808a 0x2c40088633004a 0x3222008c04500aa 0x199c1ae806901be)) (q (w 0x1d3c3b7872d0a82 0x443b287630eae 0x662008c07900fe 0xb407c88db17ee) (w 0x2458788571476 0x94221806500ea 0x15405881a90c66 0x72004c011008a)))) (q (q (q (w 0x243b1876f013a 0x19c0714009808a 0x62c02a846f004a 0x16c42d4818e8023) (w 0x176c18f87f9105a 0x1fc57c83310cce 0x9403384430002 0xd74008860308de)) (q (w 0x209c3d88791018a 0x294058818b1152 0x46004838700aa 0x1c03f85db006d) (w 0x7c42fb846f004a 0xd7406f83c30ece 0x1d5c3a6874f0ede 0x2400887650ec6))) (q (q (w 0x14c0c54007870e 0xaa452a40099772 0x15b426f80b90006 0x940368225004e) (w 0x11bc3b7804500a2 0x12a001c0090ec6 0x1d8c3b7801d09be 0x1c02880030012)) (q (w 0x14a001c06f0586 0x2d411a818b015e 0x23c3b74007812a 0x1bc00182c3000e) (w 0x2643ac40038156 0x154161803f0162 0x62003c00300de 0x46005800988ee)))))))) (q (q (q (q (q (w 0x4423e802f1139 0xc0378055000e 0x2f4058875e8007 0x21bc23e887f000f) (w 0x37c2a340038006 0x8c30288c900be 0x11bc3b688cd1116 0x226c23e80031136)) (q (w 0x1a8c16940038006 0x175c308800f0e2e 0x1fc45c80131562 0x25c060800111a2) (w 0x20ac3b988910152 0x2342000c8ad0a82 0x2240008475014e 0xc43f802b0ee6))) (q (q (w 0x1cf436880588003 0x20c00b808d0bae 0x2c2a1804d0102 0x29c2a4400b8026) (w 0x17b43f38033000a 0x8dc16789e502da 0x129424c804700e2 0x340b5801b10ba)) (q (w 0x2c0128443039e 0x2e23a800580aa 0x1b340ea81db0515 0x1e4418f838f0416) (w 0x150413480e706ba 0x1d1c3d8817d035a 0x22a44138ac1119e 0x5e40398015117e)))) (q (q (q (w 0x26c0588017011a 0x1a7a006c45b014a 0x15c0d2872d1282 0x1bec36289490e9e) (w 0x1d9c0f8862b07a6 0x1d943ab876f01be 0x1c002800b001a 0x1dca000c0030002)) (q (w 0x1643f802b012a 0xe410b84ef0029 0x26c04f806b00e6 0x2e02a805d014a) (w 0x2c3b784750101 0x40028007015a 0x8442140018006 0x11d403140058ee6))) (q (q (w 0x1401080b1007e 0x20404280c8800f 0x2e3ac80050032 0x11d401f8041009d) (w 0x1400387590016 0x2842000c0030002 0x13bc36181c50d12 0x1ed458c8af501ba)) (q (w 0x37c45c81f1021a 0x160be84431056 0x29543a583d10d3d 0x6c00284cd034a) (w 0x22e423b80751122 0x120446880df12ca 0x16456805b1056 0x14240808f11a1))))) (q (q (q (q (w 0x16000800310fe 0x31c252816d046d 0x132c302816b0036 0x10ec52b4007839e) (w 0xf8c2b7873d15d2 0x2adc31b825d04d2 0x1bb435086f90412 0x16c57a86bf0d82)) (q (w 0x176c0f885330226 0xe3a005c8830052 0x258c3698637056e 0x9a44f6869b0d42) (w 0x15140be81a50e7a 0x2c3d3816500ae 0x220c014853303e2 0x1c1c388190146))) (q (q (w 0x2e2408477021a 0x238457a856f19b1 0xd5406180bf0f4a 0x14040f884cb032a) (w 0x13b406f85fb0a66 0x1244a88871102e 0x14000800b017a 0x1204000400b8006)) (q (w 0x9dc2f6811c801b 0x5ac00d81bb0906 0x2b4045821d0ef6 0x434056800d0d22) (w 0xc00283870002 0x284397400d8016 0x2c00680bd01e6 0x1b72002c003000a)))) (q (q (w 0x120446889650082 0x14000887f1086 0x43400380088017 0x12404884ec800f) (w 0x4001800b000e 0x4240184007800a 0x1dc00f80470996 0x20fc02180610126)) (q (w 0x43402a80ad0902 0x244079400980ba 0x2c00480bd0092 0xc0008005000e) (w 0x37c2fd803c8003 0xc01d88c88007 0x88cd10f2 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h36 h42 h44 h56 h63 h114 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2733710 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4042 u114 114),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z986 u84 84),Z1905,(R u121 Z3029 121)⟩,⟨⟨(R Z348 u69 69),Z4124,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1235,(R u44 (R u36 Z2243 36) 44),Z3331⟩,⟨Z556,(R u85 Z1482 85),(R u57 Z2490 57),Z3825⟩,⟨Z780,Z1601,Z2852,Z3947⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4059,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1995 101),(R (R Z3104 u108 108) u128 128)⟩,⟨⟨(R u65 Z449 65),(R Z4140 u63 63),(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1312 u28 28),Z2362,Z3512⟩,⟨(R Z613 u108 108),Z1517,Z2627,Z3876⟩,⟨Z809,Z1638,(R Z2911 u128 128),Z3967⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4077,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1130 21),(R Z2086 u42 42),Z3184⟩,⟨⟨Z498,Z4157,Z498,Z498⟩,(R Z1364 u28 28),Z2389,Z3577⟩,⟨(R Z666 u69 69),Z1543,(R u36 (R u20 Z2663 20) 36),(R Z3910 u114 114)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1703 65) 101),(R u121 Z2934 121),Z3988⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4097,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,(R u20 Z1188 20),Z2209,Z3263⟩,⟨Z524,Z1424,Z2428,Z3721⟩,⟨Z735,Z1580,(R Z2777 u56 56),Z3930⟩,⟨Z926,(R Z1815 u100 100),(R u121 Z2973 121),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4046 u56 56),(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R u20 Z1014 20) u28 28),(R u101 Z1934 101),(R u121 Z3039 121)⟩,⟨⟨Z400,Z4128,Z400,Z400⟩,(R u57 Z1248 57),(R u101 Z2310 101),Z3395⟩,⟨Z560,Z1496,Z2562,Z3854⟩,⟨Z787,Z1608,Z2888,Z3952⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4063,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1083 21),(R u101 Z1999 101),(R u121 Z3137 121)⟩,⟨⟨Z465,(R Z4145 u114 114),Z465,Z465⟩,Z1326,Z2368,Z3524⟩,⟨(R Z617 u108 108),Z1527,Z2642,Z3888⟩,⟨Z814,(R Z1654 u128 128),(R u57 Z2919 57),Z3972⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4083,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1144 21),(R u121 Z2102 121),(R Z3207 u128 128)⟩,⟨⟨Z502,(R Z4162 u56 56),Z502,Z502⟩,Z1368,Z2413,Z3604⟩,⟨Z671,Z1547,(R (R (R Z2697 u84 84) u100 100) u114 114),Z3916⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1728 36),(R u121 Z2939 121),(R Z3995 u42 42)⟩⟩,⟨⟨⟨Z284,(R Z4101 u63 63),Z284,Z284⟩,(R u20 Z1199 20),(R Z2220 u108 108),Z3283⟩,⟨Z532,Z1432,Z2435,Z3763⟩,⟨Z751,Z1585,Z2799,Z3934⟩,⟨Z936,(R u36 Z1841 36),(R u121 Z2979 121),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4050,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1061 85),(R u101 Z1939 101),(R Z3074 u28 28)⟩,⟨⟨Z404,(R Z4132 u63 63),Z404,Z404⟩,(R u121 Z1271 121),(R u101 Z2322 101),Z3437⟩,⟨Z593,Z1506,Z2594,Z3861⟩,⟨Z791,(R Z1628 u28 28),Z2897,Z3958⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4068 u42 42),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1104 85),Z2045,Z3158⟩,⟨⟨Z486,Z4149,Z486,Z486⟩,Z1336,Z2372,Z3563⟩,⟨Z622,Z1533,Z2649,Z3897⟩,⟨Z819,(R Z1658 u128 128),(R u57 Z2925 57),Z3978⟩⟩,⟨⟨⟨Z141,(R Z4087 u114 114),Z141,Z141⟩,(R u85 Z1166 85),(R Z2165 u108 108),Z3251⟩,⟨⟨Z506,(R Z4166 u63 63),Z506,Z506⟩,Z1388,Z2417,Z3616⟩,⟨Z700,Z1551,(R u37 (R u21 Z2720 21) 37),Z3920⟩,⟨Z883,Z1765,(R u121 Z2945 121),Z3999⟩⟩,⟨⟨⟨Z290,(R (R Z4116 u42 42) u114 114),Z290,Z290⟩,Z1218,(R u44 Z2229 44),Z3318⟩,⟨Z543,(R Z1441 u84 84),Z2470,Z3780⟩,⟨Z762,Z1589,(R (R Z2830 u56 56) u63 63),Z3938⟩,⟨(R u20 Z945 20),(R u101 Z1891 101),(R u57 Z3002 57),(R Z4016 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4055,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1066 85),(R u101 Z1985 101),(R Z3100 u128 128)⟩,⟨⟨(R u65 Z434 65),Z4136,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1288,Z2356,Z3467⟩,⟨Z603,Z1513,Z2619,Z3866⟩,⟨Z804,Z1633,(R Z2907 u128 128),Z3962⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4072,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1109 85),Z2053,Z3179⟩,⟨⟨Z492,(R Z4153 u63 63),Z492,Z492⟩,Z1340,Z2376,Z3569⟩,⟨Z648,Z1539,(R u20 Z2656 20),Z3904⟩,⟨Z823,(R u37 (R u1 Z1677 1) 37),(R u121 Z2930 121),Z3984⟩⟩,⟨⟨⟨(R u36 (R u20 Z160 20) 36),Z4092,(R u36 (R u20 Z160 20) 36),(R u36 (R u20 Z160 20) 36)⟩,(R u85 Z1171 85),(R Z2169 u108 108),(R Z3259 u128 128)⟩,⟨Z513,Z1392,Z2424,Z3658⟩,⟨Z718,Z1556,(R u101 (R u85 Z2746 85) 101),Z3925⟩,⟨(R u20 Z898 20),Z1809,(R u57 Z2950 57),Z4003⟩⟩,⟨⟨⟨Z331,(R (R Z4120 u42 42) u56 56),Z331,Z331⟩,Z1228,(R u44 Z2233 44),Z3323⟩,⟨Z547,Z1470,(R Z2485 u128 128),Z3789⟩,⟨Z773,Z1597,Z2841,Z3942⟩,⟨Z980,(R u101 Z1896 101),(R u57 Z3015 57),Z4037⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4043,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u20 Z990 20),(R u37 Z1911 37),(R u121 Z3036 121)⟩,⟨⟨(R Z352 u69 69),(R Z4125 u114 114),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u57 Z1239 57),(R u37 Z2281 37),Z3337⟩,⟨Z557,(R u85 Z1487 85),(R Z2537 u114 114),Z3830⟩,⟨Z781,Z1603,Z2855,Z3948⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4060,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1076,(R u101 Z1996 101),Z3105⟩,⟨⟨(R u65 Z450 65),(R Z4141 u114 114),(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1314 u28 28),Z2365,Z3515⟩,⟨(R Z614 u108 108),Z1518,Z2630,Z3878⟩,⟨Z810,Z1640,(R u57 Z2914 57),Z3968⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4078 u63 63),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1131 21),(R u121 Z2093 121),Z3201⟩,⟨⟨Z499,Z4159,Z499,Z499⟩,(R Z1365 u28 28),Z2409,Z3578⟩,⟨(R Z668 u69 69),Z1544,(R u36 (R u20 Z2667 20) 36),Z3911⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1704 65) 101),(R u121 Z2935 121),Z3990⟩⟩,⟨⟨⟨Z247,Z4098,Z247,Z247⟩,Z1190,(R Z2217 u108 108),Z3276⟩,⟨Z528,Z1426,Z2430,Z3724⟩,⟨Z745,Z1582,Z2793,Z3931⟩,⟨(R (R Z931 u84 84) u114 114),(R u44 (R u36 Z1820 36) 44),(R u121 Z2975 121),(R Z4009 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4047,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R u20 Z1015 20) u28 28),(R u101 Z1936 101),(R u121 Z3040 121)⟩,⟨⟨Z401,(R Z4129 u56 56),Z401,Z401⟩,(R u57 Z1251 57),(R u101 Z2311 101),Z3412⟩,⟨Z564,Z1500,Z2563,Z3858⟩,⟨Z788,Z1610,Z2889,(R Z3953 u114 114)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4064 u63 63),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1085 21),(R u101 Z2000 101),(R u121 Z3138 121)⟩,⟨⟨Z471,(R Z4146 u114 114),Z471,Z471⟩,Z1328,Z2369,Z3525⟩,⟨Z618,Z1529,Z2643,Z3892⟩,⟨Z815,(R Z1655 u128 128),(R u57 Z2920 57),(R Z3973 u114 114)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4084,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1156 85),(R u121 Z2106 121),(R Z3208 u128 128)⟩,⟨⟨Z503,(R Z4163 u56 56),Z503,Z503⟩,Z1372,Z2414,Z3613⟩,⟨Z694,Z1548,(R u37 (R u21 Z2710 21) 37),(R Z3917 u63 63)⟩,⟨(R u85 (R u65 Z868 65) 85),Z1756,(R u121 Z2940 121),(R Z3996 u42 42)⟩⟩,⟨⟨⟨Z285,(R Z4102 u63 63),Z285,Z285⟩,(R Z1206 u56 56),(R Z2221 u108 108),(R (R Z3288 u56 56) u63 63)⟩,⟨Z539,Z1433,Z2459,Z3775⟩,⟨Z753,Z1586,(R Z2802 u114 114),Z3935⟩,⟨(R u20 Z941 20),(R u37 (R Z1888 u5 5) 37),(R u121 Z2982 121),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4051,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1062 85),(R u101 Z1940 101),Z3087⟩,⟨⟨Z405,(R Z4133 u114 114),Z405,Z405⟩,(R u121 Z1274 121),Z2325,Z3447⟩,⟨Z594,Z1507,Z2615,Z3862⟩,⟨Z793,(R Z1629 u28 28),Z2898,Z3959⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4069,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1106 85),Z2046,Z3162⟩,⟨⟨Z488,(R Z4150 u56 56),Z488,Z488⟩,Z1337,Z2373,Z3564⟩,⟨(R Z643 u5 5),Z1536,(R u36 Z2650 36),Z3898⟩,⟨Z820,Z1659,(R u57 Z2926 57),Z3979⟩⟩,⟨⟨⟨(R u36 (R u20 Z151 20) 36),(R Z4088 u114 114),(R u36 (R u20 Z151 20) 36),(R u36 (R u20 Z151 20) 36)⟩,(R u85 Z1167 85),(R Z2166 u108 108),Z3253⟩,⟨⟨Z507,(R Z4167 u63 63),Z507,Z507⟩,Z1389,Z2418,Z3617⟩,⟨Z701,Z1552,(R u101 (R u85 Z2736 85) 101),Z3921⟩,⟨(R u20 Z894 20),(R u36 Z1773 36),Z2946,Z4000⟩⟩,⟨⟨⟨Z291,(R Z4117 u42 42),Z291,Z291⟩,Z1222,(R u44 Z2230 44),Z3319⟩,⟨Z544,(R Z1442 u84 84),Z2476,Z3783⟩,⟨Z769,Z1591,Z2837,(R Z3939 u63 63)⟩,⟨(R u20 Z946 20),(R u101 Z1892 101),(R u57 Z3003 57),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4056,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1068 85),(R u101 Z1986 101),(R (R Z3101 u108 108) u128 128)⟩,⟨⟨(R u65 Z437 65),(R Z4137 u56 56),(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1309 u28 28),Z2358,Z3508⟩,⟨Z605,Z1514,Z2620,Z3868⟩,⟨Z806,Z1634,Z2908,Z3964⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4074,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1111 85),Z2057,Z3180⟩,⟨⟨Z495,(R Z4154 u56 56),Z495,Z495⟩,Z1341,Z2379,Z3570⟩,⟨Z651,Z1540,(R u36 (R u20 Z2657 20) 36),(R Z3907 u42 42)⟩,⟨Z824,(R u37 (R u1 Z1678 1) 37),(R u121 Z2931 121),Z3985⟩⟩,⟨⟨⟨(R u36 (R u20 Z161 20) 36),Z4094,(R u36 (R u20 Z161 20) 36),(R u36 (R u20 Z161 20) 36)⟩,Z1180,Z2170,(R Z3260 u128 128)⟩,⟨Z517,Z1393,Z2425,Z3666⟩,⟨Z719,Z1558,Z2753,Z3926⟩,⟨(R u20 Z899 20),Z1811,(R u57 Z2951 57),Z4004⟩⟩,⟨⟨⟨Z334,(R Z4121 u42 42),Z334,Z334⟩,(R Z1229 u84 84),(R u44 (R u36 Z2240 36) 44),Z3325⟩,⟨Z548,(R u85 Z1475 85),(R (R Z2486 u108 108) u128 128),Z3792⟩,⟨Z775,Z1598,Z2842,Z3944⟩,⟨(R Z983 u84 84),(R u101 Z1898 101),(R u121 Z3026 121),(R Z4039 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4044,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R u20 Z1011 20) u28 28),(R u101 Z1932 101),(R u121 Z3037 121)⟩,⟨⟨Z369,Z4126,Z369,Z369⟩,(R u57 Z1242 57),(R u37 Z2291 37),Z3339⟩,⟨Z558,(R u85 Z1490 85),Z2548,Z3833⟩,⟨Z783,Z1605,Z2858,(R Z3950 u42 42)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4061 u56 56),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1078 21),(R u101 Z1997 101),(R u57 Z3112 57)⟩,⟨⟨Z455,(R Z4143 u114 114),Z455,Z455⟩,Z1319,Z2366,Z3517⟩,⟨(R Z615 u108 108),Z1519,Z2639,Z3879⟩,⟨Z812,Z1644,(R u57 Z2915 57),(R Z3970 u42 42)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4081 u42 42),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1133 21),(R u121 Z2096 121),(R Z3205 u128 128)⟩,⟨⟨Z500,(R Z4160 u63 63),Z500,Z500⟩,(R Z1366 u28 28),Z2411,Z3579⟩,⟨(R Z669 u69 69),Z1545,Z2678,(R Z3914 u56 56)⟩,⟨(R u21 (R u1 Z847 1) 21),Z1712,(R u121 Z2937 121),Z3991⟩⟩,⟨⟨⟨Z258,Z4099,Z258,Z258⟩,(R u20 Z1193 20),(R Z2218 u108 108),Z3277⟩,⟨Z529,Z1427,Z2432,Z3756⟩,⟨Z747,Z1583,Z2794,(R Z3932 u114 114)⟩,⟨(R (R Z932 u84 84) u114 114),(R u36 Z1822 36),(R u121 Z2976 121),(R Z4010 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4048,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1937 101),(R u121 Z3041 121)⟩,⟨⟨Z402,Z4130,Z402,Z402⟩,(R u121 Z1265 121),(R u101 Z2317 101),Z3432⟩,⟨Z565,Z1501,Z2565,Z3859⟩,⟨Z789,Z1615,Z2891,Z3954⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4065,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1102,Z2011,(R u121 Z3143 121)⟩,⟨⟨Z476,(R (R Z4147 u63 63) u114 114),Z476,Z476⟩,Z1332,Z2370,Z3528⟩,⟨Z619,Z1530,Z2646,Z3895⟩,⟨Z816,(R Z1656 u128 128),(R u57 Z2922 57),Z3974⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4085,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1157 85),(R u121 Z2109 121),Z3209⟩,⟨⟨Z504,(R (R Z4164 u56 56) u63 63),Z504,Z504⟩,Z1373,Z2415,Z3614⟩,⟨Z697,Z1549,(R u37 (R u21 Z2716 21) 37),Z3918⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R Z1761 u100 100) u114 114),(R u121 Z2941 121),Z3997⟩⟩,⟨⟨⟨Z287,(R Z4114 u42 42),Z287,Z287⟩,Z1216,Z2222,(R Z3290 u56 56)⟩,⟨Z541,Z1436,Z2463,Z3776⟩,⟨Z756,Z1587,(R Z2804 u114 114),(R Z3936 u56 56)⟩,⟨(R u20 Z943 20),(R u101 Z1889 101),Z2999,Z4014⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4052,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1064 85),(R u101 Z1941 101),Z3093⟩,⟨⟨(R u1 Z408 1),Z4134,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1277 121),Z2329,Z3454⟩,⟨Z596,Z1511,Z2616,Z3863⟩,⟨Z796,(R Z1631 u28 28),Z2901,(R Z3960 u63 63)⟩⟩,⟨⟨⟨Z87,Z4070,Z87,Z87⟩,(R u85 Z1107 85),Z2051,Z3166⟩,⟨⟨Z489,Z4151,Z489,Z489⟩,Z1338,Z2374,Z3566⟩,⟨Z645,Z1537,(R u20 Z2651 20),Z3901⟩,⟨Z821,(R u37 (R u1 Z1666 1) 37),(R u57 Z2927 57),(R Z3980 u63 63)⟩⟩,⟨⟨⟨(R u36 (R u20 Z157 20) 36),Z4089,(R u36 (R u20 Z157 20) 36),(R u36 (R u20 Z157 20) 36)⟩,(R u85 Z1168 85),(R Z2167 u108 108),Z3257⟩,⟨Z510,Z1390,Z2420,Z3619⟩,⟨Z709,Z1553,(R u101 (R u85 Z2742 85) 101),Z3923⟩,⟨(R u20 Z896 20),Z1784,(R u57 Z2947 57),(R Z4001 u114 114)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z4118 u42 42),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1223,(R u44 (R u36 Z2231 36) 44),Z3321⟩,⟨Z545,(R Z1445 u84 84),(R (R Z2482 u108 108) u128 128),Z3784⟩,⟨Z771,Z1592,Z2839,Z3940⟩,⟨Z954,(R u101 Z1894 101),(R u57 Z3013 57),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4057 u114 114),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1069 85),(R u101 Z1987 101),(R Z3102 u108 108)⟩,⟨⟨(R u65 Z441 65),Z4138,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1310 u28 28),Z2359,Z3509⟩,⟨Z608,Z1515,Z2623,Z3874⟩,⟨Z807,Z1635,(R Z2909 u128 128),Z3965⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4075 u56 56),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1128,(R Z2059 u100 100),Z3181⟩,⟨⟨Z496,(R Z4155 u56 56),Z496,Z496⟩,(R Z1362 u28 28),Z2380,Z3572⟩,⟨Z654,Z1541,(R u36 Z2661 36),Z3908⟩,⟨Z827,(R u101 (R u65 Z1692 65) 101),(R u121 Z2932 121),Z3986⟩⟩,⟨⟨⟨Z172,(R Z4095 u56 56),Z172,Z172⟩,Z1182,(R u44 Z2179 44),(R Z3261 u128 128)⟩,⟨Z518,Z1421,Z2426,Z3668⟩,⟨Z723,Z1559,Z2770,Z3927⟩,⟨Z901,(R Z1813 u100 100),(R u57 Z2953 57),Z4006⟩⟩,⟨⟨⟨Z335,(R Z4122 u42 42),Z335,Z335⟩,(R Z1230 u84 84),(R u44 (R u36 Z2241 36) 44),Z3327⟩,⟨Z551,(R u85 Z1478 85),(R (R Z2487 u108 108) u128 128),Z3817⟩,⟨Z777,Z1599,Z2849,Z3945⟩,⟨(R Z984 u84 84),(R u101 Z1901 101),(R u121 Z3027 121),Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4045,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R u20 Z1013 20) u28 28),(R u101 Z1933 101),(R u121 Z3038 121)⟩,⟨⟨Z378,Z4127,Z378,Z378⟩,(R u57 Z1245 57),(R u101 Z2304 101),Z3341⟩,⟨Z559,(R u85 Z1493 85),Z2560,Z3835⟩,⟨Z785,Z1606,Z2886,Z3951⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4062,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1081 21),(R u101 Z1998 101),(R u121 Z3132 121)⟩,⟨⟨Z459,(R (R Z4144 u56 56) u114 114),Z459,Z459⟩,Z1325,Z2367,Z3521⟩,⟨(R Z616 u108 108),Z1524,Z2641,Z3881⟩,⟨Z813,Z1646,(R u57 Z2918 57),Z3971⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4082 u42 42),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1142 21),(R u121 Z2100 121),(R Z3206 u128 128)⟩,⟨⟨Z501,(R Z4161 u63 63),Z501,Z501⟩,Z1367,Z2412,Z3589⟩,⟨(R Z670 u69 69),Z1546,(R (R (R Z2696 u84 84) u100 100) u114 114),Z3915⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1724 36),(R u121 Z2938 121),Z3992⟩⟩,⟨⟨⟨Z261,Z4100,Z261,Z261⟩,(R u20 Z1194 20),(R Z2219 u108 108),Z3280⟩,⟨Z531,Z1430,Z2434,Z3762⟩,⟨Z749,Z1584,Z2795,Z3933⟩,⟨(R (R Z933 u84 84) u114 114),(R u44 (R u36 Z1833 36) 44),(R u121 Z2978 121),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4049 u63 63),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1060 85),(R u101 Z1938 101),Z3052⟩,⟨⟨Z403,Z4131,Z403,Z403⟩,(R u121 Z1268 121),(R u101 Z2320 101),Z3433⟩,⟨(R Z586 u28 28),Z1504,Z2567,Z3860⟩,⟨Z790,(R Z1627 u28 28),Z2892,(R Z3957 u56 56)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4066,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1103 85),(R u36 Z2016 36),(R u121 Z3144 121)⟩,⟨⟨(R Z481 u42 42),Z4148,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1335,Z2371,Z3545⟩,⟨Z621,Z1532,Z2647,Z3896⟩,⟨Z818,(R Z1657 u128 128),(R u57 Z2923 57),(R Z3977 u56 56)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4086,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1159 85),(R Z2164 u108 108),(R Z3210 u128 128)⟩,⟨⟨Z505,Z4165,Z505,Z505⟩,Z1375,Z2416,Z3615⟩,⟨Z698,Z1550,(R u37 (R u21 Z2719 21) 37),Z3919⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R Z1762 u100 100) u114 114),(R u121 Z2944 121),Z3998⟩⟩,⟨⟨⟨Z289,(R Z4115 u42 42),Z289,Z289⟩,Z1217,(R u44 (R u36 Z2228 36) 44),Z3317⟩,⟨Z542,Z1439,Z2465,Z3778⟩,⟨Z760,Z1588,Z2806,Z3937⟩,⟨(R u20 Z944 20),(R u101 Z1890 101),(R u57 Z3001 57),(R Z4015 u63 63)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4054 u42 42),Z35,Z35⟩,(R u85 Z1065 85),Z1958,(R (R Z3099 u108 108) u128 128)⟩,⟨⟨(R u1 Z415 1),Z4135,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1282,Z2345,Z3456⟩,⟨Z597,Z1512,Z2618,Z3864⟩,⟨Z797,(R Z1632 u28 28),(R Z2906 u128 128),Z3961⟩⟩,⟨⟨⟨Z88,(R Z4071 u114 114),Z88,Z88⟩,(R u85 Z1108 85),Z2052,Z3175⟩,⟨⟨Z491,Z4152,Z491,Z491⟩,Z1339,Z2375,Z3568⟩,⟨Z647,Z1538,(R u36 Z2655 36),Z3902⟩,⟨Z822,(R u37 (R u1 Z1672 1) 37),(R u57 Z2929 57),Z3983⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4090,(R u20 Z158 20),(R u20 Z158 20)⟩,(R u85 Z1170 85),Z2168,(R Z3258 u128 128)⟩,⟨Z512,Z1391,Z2421,Z3620⟩,⟨Z710,Z1554,(R u101 (R u85 Z2745 85) 101),Z3924⟩,⟨(R u20 Z897 20),Z1808,(R u57 Z2948 57),(R Z4002 u114 114)⟩⟩,⟨⟨⟨Z305,(R Z4119 u42 42),Z305,Z305⟩,Z1224,(R u44 (R u36 Z2232 36) 44),Z3322⟩,⟨Z546,(R u21 Z1449 21),(R (R Z2484 u108 108) u128 128),Z3786⟩,⟨Z772,Z1595,Z2840,Z3941⟩,⟨Z956,(R u101 Z1895 101),(R u57 Z3014 57),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4058,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1073 85),(R u101 Z1988 101),(R (R Z3103 u108 108) u128 128)⟩,⟨⟨(R u65 Z443 65),Z4139,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1311 u28 28),Z2361,Z3510⟩,⟨Z612,Z1516,Z2626,Z3875⟩,⟨Z808,Z1637,(R Z2910 u128 128),Z3966⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4076,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1129,(R Z2060 u100 100),Z3182⟩,⟨⟨Z497,Z4156,Z497,Z497⟩,(R Z1363 u28 28),Z2382,Z3574⟩,⟨(R Z665 u69 69),Z1542,(R u20 Z2662 20),Z3909⟩,⟨Z830,(R u101 (R u65 Z1698 65) 101),(R u121 Z2933 121),Z3987⟩⟩,⟨⟨⟨Z178,(R Z4096 u56 56),Z178,Z178⟩,(R u20 Z1187 20),Z2196,(R Z3262 u128 128)⟩,⟨Z522,Z1423,Z2427,Z3703⟩,⟨Z724,Z1561,Z2771,(R Z3929 u42 42)⟩,⟨Z903,(R Z1814 u100 100),(R u57 Z2955 57),Z4007⟩⟩,⟨⟨⟨Z344,(R (R Z4123 u42 42) u63 63),Z344,Z344⟩,(R Z1231 u84 84),(R u44 Z2242 44),Z3328⟩,⟨Z554,(R u85 Z1481 85),Z2488,Z3823⟩,⟨Z778,Z1600,Z2850,Z3946⟩,⟨(R Z985 u84 84),(R u101 (R Z1904 u69 69) 101),(R u121 Z3028 121),Z4041⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
