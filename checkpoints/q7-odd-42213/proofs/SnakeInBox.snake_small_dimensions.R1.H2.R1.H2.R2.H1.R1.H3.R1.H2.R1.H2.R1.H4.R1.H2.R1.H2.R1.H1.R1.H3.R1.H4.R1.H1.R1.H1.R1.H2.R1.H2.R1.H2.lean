import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2517491 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 117659019165736) (lf 155653) (lf 155653)) (lf 101716168319113) (lf 16040730831) (lf 141304291655872)) (node (node (lf 900799099506311300) (lf 17046683715) (lf 900799099506311300) (lf 900799099506311300)) (lf 11879653521) (lf 1810525) (lf 3424567)) (node (lf 100615985488007) (lf 34638307647519) (lf 13134568224772871192612) (lf 3211631)) (node (lf 35736342732825) (lf 98530627489893313900199942) (lf 1153052362329948336) (lf 105563585773596))) (node (node (node (lf 4630585349) (lf 15435874356) (lf 4630585349) (lf 4630585349)) (lf 1053944579064430754) (lf 15101206735) (lf 3178761)) (node (node (lf 113810124972175) (lf 14362280022) (lf 113810124972175) (lf 113810124972175)) (lf 11437512784544503480342) (lf 69825498701911) (lf 3178821)) (node (lf 32437673631771) (lf 140200551866527) (lf 57731273498665) (lf 3539321)) (node (lf 864779649745649808) (lf 99135754491495030974873608) (lf 8523800631) (lf 10603626526))) (node (node (node (lf 4764917767) (lf 12214796342) (lf 4764917767) (lf 4764917767)) (lf 3288719399) (lf 1810581) (lf 3440925)) (node (node (lf 5570207763) (lf 15435915366) (lf 5570207763) (lf 5570207763)) (lf 12819341499) (lf 123710025097375) (lf 3178833)) (node (lf 51129237020685) (lf 106115691323553) (lf 1941739) (lf 109960827043856)) (node (lf 95119098552453) (lf 1794253) (lf 14020102025499227553852) (lf 426019))) (node (node (node (lf 13745036271621) (lf 13423370312) (lf 13745036271621) (lf 13745036271621)) (lf 35737416605737) (lf 5839069209) (lf 3195179)) (node (lf 10537312389) (lf 68723570745373) (lf 106390194929471084095471648) (lf 3514795)) (node (lf 86441664369572614550765582) (lf 811075) (lf 16040911055) (lf 13422362648)) (node (lf 127005875298439) (lf 14027432133) (lf 140203706269886) (lf 1335396)))) (node (node (node (node (lf 1204357) (lf 15771959336) (lf 1204357) (lf 1204357)) (lf 8560081976655523119240) (lf 14966972559) (lf 3227907)) (node (node (lf 42333143965709) (lf 13422592072) (lf 42333143965709) (lf 42333143965709)) (lf 3557187603) (lf 68725987057693) (lf 3440955)) (node (lf 819742003734659206) (lf 96111964126363120197550110) (lf 108203214782563847118798886) (lf 3482023)) (node (lf 35736342700049) (lf 127008023060679) (lf 974899) (lf 117658213859356))) (node (node (node (lf 78582687194285503361908741) (lf 1015860) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 3288702989) (lf 114912724066449) (lf 3457297)) (node (node (lf 44533509398541) (lf 126458870415456) (lf 44533509398541) (lf 44533509398541)) (lf 104465954168998) (lf 69825364451359) (lf 3227975)) (node (lf 120407194837147) (lf 140200551768223) (lf 66527500738633) (lf 3391869)) (node (lf 319523) (lf 128106595147913) (lf 8658034793) (lf 13087522846))) (node (node (node (lf 10134560903) (lf 13087801408) (lf 10134560903) (lf 10134560903)) (lf 7449468967) (lf 6376054867) (lf 3440927)) (node (node (lf 10403094675) (lf 139653412798566) (lf 10403094675) (lf 10403094675)) (lf 1548349) (lf 140202699612319) (lf 3359063)) (node (lf 103914654638235) (lf 106115288670369) (lf 68726792429613) (lf 15771762704)) (node (lf 56628003282983) (lf 1794243) (lf 2089087) (lf 12885426211))) (node (node (node (lf 40134925950981) (lf 15033983072) (lf 40134925950981) (lf 40134925950981)) (lf 11215841098488869093392) (lf 8120967193) (lf 3326251)) (node (lf 30238247673875) (lf 103916332482716) (lf 1153045214564942032) (lf 3424613)) (node (lf 8191210140627843104918) (lf 55530505183301) (lf 9372022478413690945710) (lf 15435874328)) (node (lf 1384489) (lf 15906480269) (lf 70927023841345) (lf 1335403)))) (node (node (node (node (lf 1335431) (lf 12214255668) (lf 1335431) (lf 1335431)) (lf 385069) (lf 44535523123217) (lf 3350935)) (node (node (lf 112710479126669) (lf 13422755912) (lf 112710479126669) (lf 112710479126669)) (lf 1387141674136125460) (lf 123709890977949) (lf 3350935)) (node (lf 18143619768341) (lf 106115691372719) (lf 131407143297191) (lf 3539315)) (node (lf 106113677910173) (lf 127008023044231) (lf 679987) (lf 10469859356))) (node (node (node (lf 10000375941) (lf 13087719478) (lf 10000375941) (lf 10000375941)) (lf 7315365933) (lf 123709085524113) (lf 3375385)) (node (node (lf 82209907429036952849072136) (lf 15033401440) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 106115288719529) (lf 105784551419033653416149022) (lf 3162443)) (node (lf 981886983818403986) (lf 11806208975238779502624) (lf 15638257865) (lf 3539325)) (node (lf 1368227) (lf 1044945627757707400) (lf 8389615675) (lf 10604019742))) (node (node (node (lf 13355901063) (lf 12885721152) (lf 13355901063) (lf 13355901063)) (lf 12819226791) (lf 122609976533143) (lf 3227943)) (node (node (lf 15944596496403) (lf 1925244) (lf 15944596496403) (lf 15944596496403)) (lf 68723570860061) (lf 9371954918371161129118) (lf 3178845)) (node (lf 1302559) (lf 9445602264933595545760) (lf 130307833036972) (lf 286744)) (node (lf 56628540203047) (lf 5436448837) (lf 115457138711704186634616894) (lf 1597603))) (node (node (node (lf 40134926082057) (lf 15436636262) (lf 40134926082057) (lf 40134926082057)) (lf 106114751783057) (lf 6241869907) (lf 3375413)) (node (lf 30238247673863) (lf 35738356211759) (lf 1153045214564843680) (lf 3408231)) (node (lf 35736342749213) (lf 112713432342661) (lf 17248936145) (lf 1015832)) (node (lf 10920940888539839889416) (lf 6376005711) (lf 70926889590881) (lf 1015843)))) (node (node (node (node (lf 873787397950718084) (lf 13422362676) (lf 873787397950718084) (lf 873787397950718084)) (lf 1532077) (lf 12396576851988690042896) (lf 3514795)) (node (node (lf 17043571204103) (lf 14362116182) (lf 17043571204103) (lf 17043571204103)) (lf 11437260579116744491030) (lf 123709890863261) (lf 3473729)) (node (lf 2214797321) (lf 140200686117039) (lf 1071984270166769830) (lf 3424633)) (node (lf 106113677893777) (lf 1646665) (lf 8121147479) (lf 139648446742556))) (node (node (node (lf 1105927) (lf 12214632502) (lf 1105927) (lf 1105927)) (lf 15906218149) (lf 5839151123) (lf 3490073)) (node (node (lf 7674638256168252850312) (lf 1925220) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4228358203) (lf 123710025162959) (lf 3342667)) (node (lf 51129237069837) (lf 11806492703664571285536) (lf 128108541313192) (lf 3441023)) (node (lf 55528894308389) (lf 745551) (lf 70926889607277) (lf 10604183582))) (node (node (node (lf 40133315338247) (lf 12885884992) (lf 40133315338247) (lf 40133315338247)) (lf 16040452239) (lf 14430027926) (lf 3424553)) (node (node (lf 29138736029701) (lf 17046683768) (lf 29138736029701) (lf 29138736029701)) (lf 68723839311917) (lf 53332690051105) (lf 3244383)) (node (lf 34636696870927) (lf 1597507) (lf 69826438094895) (lf 12214255640)) (node (lf 100617059377319) (lf 7315497029) (lf 140754603065566) (lf 14362632278))) (node (node (node (lf 110510650499205) (lf 983107) (lf 110510650499205) (lf 110510650499205)) (lf 106114751766673) (lf 14967087323) (lf 3506485)) (node (lf 47832447049751) (lf 69823350956063) (lf 59930162274341) (lf 3178861)) (node (lf 35736342749201) (lf 1630279) (lf 15638077617) (lf 10940022812)) (node (lf 97318121824393) (lf 5302181903) (lf 17249067233) (lf 100066832859176))))) (node (node (node (node (node (lf 286739) (lf 123156577386536) (lf 286739) (lf 286739)) (lf 101716705222793) (lf 14966972615) (lf 3162371)) (node (node (lf 1155085) (lf 17047249022) (lf 1155085) (lf 1155085)) (lf 12953460881) (lf 68725987057755) (lf 3473719)) (node (lf 118208171532423) (lf 69823216672815) (lf 13134568226422339960868) (lf 3285391)) (node (lf 53328528777241) (lf 118211393167559) (lf 1153052362061512880) (lf 10469531676))) (node (node (node (lf 4630618117) (lf 876596) (lf 4630618117) (lf 4630618117)) (lf 1417261) (lf 123709085573265) (lf 3178765)) (node (node (lf 783713206245908614) (lf 14362312790) (lf 783713206245908614) (lf 783713206245908614)) (lf 105015777091735) (lf 69825498701903) (lf 3227973)) (node (lf 50029859676187) (lf 105015642808479) (lf 66527500755017) (lf 3187075)) (node (lf 1008894837821505680) (lf 128106595147973) (lf 7986798679) (lf 100066161770526))) (node (node (node (lf 4765048839) (lf 12214829110) (lf 4765048839) (lf 4765048839)) (lf 4228259887) (lf 1613973) (lf 3490077)) (node (node (lf 1812127763) (lf 15772467302) (lf 1812127763) (lf 1812127763)) (lf 12685107355) (lf 140202833862815) (lf 3211601)) (node (lf 51131384569877) (lf 141300197744817) (lf 1958123) (lf 117657408552976)) (node (lf 94569074278532) (lf 1925325) (lf 14020102025499227422780) (lf 1335348))) (node (node (node (lf 40133315338245) (lf 14362001475) (lf 40133315338245) (lf 40133315338245)) (lf 26941055115281) (lf 8120885273) (lf 3244331)) (node (lf 85771907383428) (lf 106115557187741) (lf 141302345490653) (lf 3539297)) (node (lf 88521357615255) (lf 1614019) (lf 17114718415) (lf 14362001432)) (node (lf 8486322024707362447522) (lf 14832771277) (lf 2105473) (lf 15435874339)))) (node (node (node (node (lf 1335429) (lf 11275272232) (lf 1335429) (lf 1335429)) (lf 8560118005452542083208) (lf 16040714383) (lf 3252619)) (node (node (lf 9887797121270329483268) (lf 126457259802696) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3691405331) (lf 68725718491165) (lf 3522875)) (node (lf 963857191810515078) (lf 96114251522628260181950494) (lf 108203214755541699262988326) (lf 3359091)) (node (lf 53330676293657) (lf 118210990497927) (lf 1007715) (lf 123155772080156))) (node (node (node (lf 10000343173) (lf 17046683700) (lf 10000343173) (lf 10000343173)) (lf 7315267629) (lf 15101206733) (lf 3522833)) (node (node (lf 82208726765350394861289480) (lf 15033262176) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 104465954168982) (lf 69825364418639) (lf 3293511)) (node (lf 120407060603027) (lf 9371810785588751483038) (lf 66527500738601) (lf 3416479)) (node (lf 417827) (lf 114912455598217) (lf 1693423836756623464) (lf 109961766567966))) (node (node (node (lf 11208302727) (lf 109964048269376) (lf 11208302727) (lf 11208302727)) (lf 7449600047) (lf 6376054807) (lf 3490079)) (node (node (lf 10403111059) (lf 983147) (lf 10403111059) (lf 10403111059)) (lf 68723839311931) (lf 140202699579599) (lf 3490135)) (node (lf 8117288054694580748428) (lf 141300197695649) (lf 68726792233005) (lf 9664659472)) (node (lf 30239321546759) (lf 1925339) (lf 70927023726655) (lf 12886237248))) (node (node (node (lf 22541666230281) (lf 819267) (lf 22541666230281) (lf 22541666230281)) (lf 11215908654132681342992) (lf 8120770585) (lf 3178801)) (node (lf 17044108140551) (lf 1564735) (lf 1013431976714698912) (lf 3457381)) (node (lf 1318945) (lf 55530236715013) (lf 16040960233) (lf 876568)) (node (lf 26940786663461) (lf 8707854109071898083468) (lf 70927023808609) (lf 1925283)))) (node (node (node (node (lf 1597575) (lf 12885426228) (lf 1597575) (lf 1597575)) (lf 368675) (lf 53331750412305) (lf 3391749)) (node (node (lf 112710479093893) (lf 13422788680) (lf 112710479093893) (lf 112710479093893)) (lf 1387137825643986964) (lf 14832853149) (lf 3375425)) (node (lf 1677910037) (lf 106115691372703) (lf 130857454854342) (lf 3252619)) (node (lf 123705863954589) (lf 8486430125394151096454) (lf 13651140118577370775602) (lf 15771861020))) (node (node (node (lf 13221601413) (lf 109963377180726) (lf 13221601413) (lf 13221601413)) (lf 7315234829) (lf 14027399313) (lf 3408153)) (node (node (lf 7674566190327676371080) (lf 139653010145376) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12886417590) (lf 123710025195735) (lf 3195211)) (node (lf 981886983952621714) (lf 11806492703664705601584) (lf 15638257833) (lf 3359103)) (node (lf 1351717) (lf 1044949476249747592) (lf 8523833435) (lf 126454441230366))) (node (node (node (lf 13356032135) (lf 126456722931776) (lf 13356032135) (lf 13356032135)) (lf 11745419407) (lf 14899929286) (lf 3309863)) (node (node (lf 29138736029715) (lf 17046683755) (lf 29138736029715) (lf 29138736029715)) (lf 35738221977645) (lf 9371950412022486253726) (lf 3244381)) (node (lf 17044242358287) (lf 9445602264933595480224) (lf 1957999) (lf 1335320)) (node (lf 56628540137479) (lf 6241787981) (lf 115457138711704186097745982) (lf 13422362659))) (node (node (node (lf 79791760605864921497911300) (lf 1925187) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12953460911) (lf 6376087635) (lf 3391797)) (node (lf 47830433718279) (lf 35738356211743) (lf 1153045214430625952) (lf 3424615)) (node (lf 18144022437905) (lf 13490495621) (lf 17248936113) (lf 17046683672)) (node (lf 10920940892388331929608) (lf 7449747535) (lf 70926889590849) (lf 1335420)))) (node (node (node (node (lf 1089541) (lf 14362001460) (lf 1089541) (lf 1089541)) (lf 1532079) (lf 123709085573321) (lf 3547567)) (node (node (lf 25840603766799) (lf 126458199326806) (lf 25840603766799) (lf 25840603766799)) (lf 11437512784544503578662) (lf 14832738461) (lf 3506497)) (node (lf 10330320810210796666888) (lf 140200686117023) (lf 1908841) (lf 3449251)) (node (lf 123705863938193) (lf 4899528773) (lf 8121147447) (lf 10603487262))) (node (node (node (lf 2617319431) (lf 126456051843126) (lf 2617319431) (lf 2617319431)) (lf 12684992653) (lf 6107586579) (lf 3522841)) (node (node (lf 7674638256168252833928) (lf 983140) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4094124083) (lf 140202833862871) (lf 3391821)) (node (lf 51131384569883) (lf 106115691421873) (lf 893035) (lf 3539327)) (node (lf 55528088969221) (lf 12175328519692063703106) (lf 70926889492573) (lf 10604216350))) (node (node (node (lf 22541666164743) (lf 12885917760) (lf 22541666164743) (lf 22541666164743)) (lf 1450033) (lf 8120967255) (lf 3457321)) (node (node (lf 29139004465157) (lf 17046683772) (lf 29139004465157) (lf 29139004465157)) (lf 68723839311901) (lf 6510338081) (lf 3318163)) (node (lf 86440483642843358226989070) (lf 565315) (lf 13503516619794991923246) (lf 12885426200)) (node (lf 100616656707719) (lf 7315628109) (lf 140754603065534) (lf 15033172003))) (node (node (node (lf 110512261111941) (lf 1597560) (lf 110512261111941) (lf 110512261111941)) (lf 12953460909) (lf 14832853147) (lf 3522869)) (node (lf 100615985488019) (lf 34638576148511) (lf 13134568226422340206660) (lf 3260781)) (node (lf 53328528793617) (lf 43435608825863) (lf 1153052362330144976) (lf 92369446043676)) (node (lf 128104984289447) (lf 7449862223) (lf 17249067201) (lf 11274838056))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 11275108392) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6789194545579406164104) (lf 16040714439) (lf 3187075)) (node (node (lf 15944059559941) (lf 117661166649416) (lf 15944059559941) (lf 15944059559941)) (lf 3691421747) (lf 68725718605853) (lf 3506487)) (node (lf 118209782210711) (lf 69823216672799) (lf 1892455) (lf 3309935)) (node (lf 35736342732817) (lf 127007486189767) (lf 1153051262549885104) (lf 13087506460))) (node (node (node (lf 2483200005) (lf 1925172) (lf 2483200005) (lf 2483200005)) (lf 3288703013) (lf 123709085556937) (lf 3244301)) (node (node (lf 927837191354310790) (lf 139652339056726) (lf 927837191354310790) (lf 927837191354310790)) (lf 105015642742935) (lf 69825498701855) (lf 3293509)) (node (lf 10404369013426501148690) (lf 140200551833775) (lf 66527500754985) (lf 3219847)) (node (lf 1335331) (lf 110514274869385) (lf 7986798647) (lf 105563719991326))) (node (node (node (lf 79187223900077411688054791) (lf 139650191573046) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 7449485359) (lf 14765555860) (lf 3522845)) (node (node (lf 82814444134824463330082835) (lf 15436021862) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12819325083) (lf 140202699612375) (lf 3227987)) (node (lf 85837127663781805736280084) (lf 106115557171361) (lf 1941613) (lf 123154966773776)) (node (lf 1368103) (lf 1794255) (lf 14020088513050138345532) (lf 12214255651))) (node (node (node (lf 22541666164741) (lf 14362894422) (lf 22541666164741) (lf 22541666164741)) (lf 35737416572945) (lf 8120967241) (lf 3260715)) (node (lf 1237015) (lf 106115557073053) (lf 123710025212065) (lf 3375461)) (node (lf 105014032031895) (lf 1630403) (lf 17114718383) (lf 15033171992)) (node (lf 8486285992611741450374) (lf 15906513101) (lf 70927023841401) (lf 15436374118)))) (node (node (node (node (lf 1597573) (lf 11275305000) (lf 1597573) (lf 1597573)) (lf 8560118009301034123400) (lf 8781650092566125265038) (lf 3293443)) (node (node (lf 9887797121271134789636) (lf 13422649416) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 33538661834773) (lf 12839366271999406604316) (lf 3211583)) (node (lf 963870386419851410) (lf 106115691405495) (lf 108203214782563847118569510) (lf 3391859)) (node (lf 53330676293649) (lf 127007083520135) (lf 1007667) (lf 10469802012))) (node (node (node (lf 11074084997) (lf 105565330604086) (lf 11074084997) (lf 11074084997)) (lf 4094009381) (lf 123709085556881) (lf 3522835)) (node (node (lf 82209907429028706310520840) (lf 15772418144) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 101167352037526) (lf 69825364418591) (lf 3342663)) (node (lf 837756402579759250) (lf 9371806279240076607646) (lf 57731139051561) (lf 3441021)) (node (lf 811043) (lf 1044949476249747652) (lf 8523849851) (lf 117658348077086))) (node (node (node (lf 13355786375) (lf 117660629778496) (lf 13355786375) (lf 13355786375)) (lf 7449468943) (lf 5839052823) (lf 3522847)) (node (node (lf 84672462880915) (lf 1925240) (lf 84672462880915) (lf 84672462880915)) (lf 33539064504349) (lf 122609976598687) (lf 3539287)) (node (lf 8117414157133615939732) (lf 7121298999747529801888) (lf 13429720636300764741676) (lf 10469212184)) (node (lf 56628540153895) (lf 1053962173398220994) (lf 115457138711704186634747998) (lf 1597475))) (node (node (node (lf 40133852274697) (lf 1597540) (lf 40133852274697) (lf 40133852274697)) (lf 106114751783081) (lf 1794139) (lf 3309873)) (node (lf 30238650343447) (lf 35738356244535) (lf 1153045214564941984) (lf 3539301)) (node (lf 18144022470681) (lf 11953832472922519257092) (lf 17248936169) (lf 1925144)) (node (lf 57727649128485) (lf 1695823) (lf 70927023808577) (lf 983075)))) (node (node (node (node (lf 1335443) (lf 548916) (lf 1335443) (lf 1335443)) (lf 10994736881380318609442) (lf 44535388905489) (lf 3416479)) (node (node (lf 112711552966797) (lf 139651399532616) (lf 112711552966797) (lf 112711552966797)) (lf 1387141674136010772) (lf 15101305037) (lf 3408193)) (node (lf 2214797335) (lf 140200686117047) (lf 130857454854310) (lf 3375481)) (node (lf 123705863954577) (lf 8486466154191170060422) (lf 8523817079) (lf 10469965852))) (node (node (node (lf 11074183301) (lf 117659958689846) (lf 11074183301) (lf 11074183301)) (lf 11879686285) (lf 15101206673) (lf 3424537)) (node (node (lf 7674638247921714299016) (lf 15435874404) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12886417576) (lf 140202833862875) (lf 3244363)) (node (lf 1286173) (lf 11806492703664705601568) (lf 128108608430249) (lf 3383707)) (node (lf 29140078370853) (lf 1044949476249731208) (lf 8523833403) (lf 10604077086))) (node (node (node (lf 1122313) (lf 12885778496) (lf 1122313) (lf 1122313)) (lf 16040452263) (lf 122060220711062) (lf 3375401)) (node (node (lf 29139004465171) (lf 17047576702) (lf 29139004465171) (lf 29139004465171)) (lf 35738221977629) (lf 1843297) (lf 3342685)) (node (lf 34636696870935) (lf 9445602264933327044768) (lf 69826438291535) (lf 11274616856)) (node (lf 88858040197222780681601030) (lf 5436448781) (lf 115457138711701987074490430) (lf 13423108168))) (node (node (node (lf 110510650499207) (lf 1597547) (lf 110510650499207) (lf 110510650499207)) (lf 106114751766697) (lf 6107586587) (lf 3424565)) (node (lf 47832447000599) (lf 69823350956087) (lf 6913040483) (lf 3457383)) (node (lf 35736342749209) (lf 13758931077) (lf 17248919785) (lf 86871887822876)) (node (lf 10920940892388331913224) (lf 6375989319) (lf 70926889394241) (lf 17046683683)))) (node (node (node (node (lf 872488965) (lf 15033172020) (lf 872488965) (lf 872488965)) (lf 1925295) (lf 14027448521) (lf 3383707)) (node (node (lf 43432789811215) (lf 14362173526) (lf 43432789811215) (lf 43432789811215)) (lf 11437512784544503578646) (lf 1826911) (lf 3522881)) (node (lf 1269787) (lf 105015911309471) (lf 66527500755045) (lf 3473785)) (node (lf 123708011454621) (lf 40136939708425) (lf 8523800679) (lf 10940039198))) (node (node (node (lf 4764803079) (lf 12214689846) (lf 4764803079) (lf 4764803079)) (lf 15906349229) (lf 12470404365078690807826) (lf 3293467)) (node (node (lf 1204243) (lf 1015908) (lf 1204243) (lf 1204243)) (lf 4228341787) (lf 123710025162911) (lf 3490125)) (node (lf 51129505521685) (lf 106115691389105) (lf 909419) (lf 9663873040)) (node (lf 55528894341157) (lf 1695949) (lf 68726792364093) (lf 139648580960286))) (node (node (node (lf 40133852209159) (lf 139650862661696) (lf 40133852209159) (lf 40133852209159)) (lf 35737416622121) (lf 6510272537) (lf 3522857)) (node (lf 10182728842672787832836) (lf 68723570810925) (lf 6510321697) (lf 3408225)) (node (lf 86441664234464075638292494) (lf 581699) (lf 13503584176538449985582) (lf 548888)) (node (lf 127005875314855) (lf 7315496973) (lf 140754602934462) (lf 15033720928))) (node (node (node (lf 110512261177481) (lf 1015875) (lf 110512261177481) (lf 110512261177481)) (lf 106114751733905) (lf 14967070875) (lf 3359031)) (node (lf 118208171532435) (lf 69823216705591) (lf 13134568226422340206628) (lf 3309933)) (node (lf 53330676293663) (lf 56629748359175) (lf 1153052362330144944) (lf 10469408796)) (node (lf 101716168335497) (lf 100949364644900102929432590) (lf 141304358772929) (lf 13087604776))))) (node (node (node (node (node (lf 1106053) (lf 126455112319016) (lf 1106053) (lf 1106053)) (lf 8560118009301034123428) (lf 16040845519) (lf 3195139)) (node (node (lf 24740957921293) (lf 123158724870216) (lf 24740957921293) (lf 24740957921293)) (lf 3959857203) (lf 68725987057741) (lf 3522871)) (node (lf 118209782145159) (lf 69823216607263) (lf 108203214782563847118798918) (lf 3342703)) (node (lf 53330676293661) (lf 113812943986823) (lf 1007735) (lf 109961632350236))) (node (node (node (lf 4630683653) (lf 983092) (lf 4630683653) (lf 4630683653)) (lf 4094042157) (lf 14027432137) (lf 3293453)) (node (node (lf 26939175837705) (lf 15033204832) (lf 26939175837705) (lf 26939175837705)) (lf 855785096552431766) (lf 69825364451415) (lf 3342661)) (node (lf 87421711769747) (lf 140200551833759) (lf 57731273269289) (lf 3375485)) (node (lf 303139) (lf 114912455614601) (lf 7986667575) (lf 10603749406))) (node (node (node (lf 9597689991) (lf 12885450816) (lf 9597689991) (lf 9597689991)) (lf 4228243495) (lf 1761367) (lf 3359007)) (node (node (lf 10134659219) (lf 15436054630) (lf 10134659219) (lf 10134659219)) (lf 104466222637210) (lf 122610245099679) (lf 3277139)) (node (lf 85837127663781805736230924) (lf 106115557105825) (lf 68726792429645) (lf 126453501706256)) (node (lf 30239724216359) (lf 1925327) (lf 14020102025498287898684) (lf 12215148598))) (node (node (node (lf 40133852209157) (lf 15033172035) (lf 40133852209157) (lf 40133852209157)) (lf 11215908654132681343016) (lf 6510157849) (lf 3309867)) (node (lf 17044108140563) (lf 105565801365676) (lf 123710025113761) (lf 3391845)) (node (lf 122606218076311) (lf 1613893) (lf 140203773452495) (lf 819224)) (node (lf 8486322024707295297670) (lf 15906611405) (lf 70927023841377) (lf 1925155)))) (node (node (node (node (lf 1204359) (lf 139649252048936) (lf 1204359) (lf 1204359)) (lf 8560118009301034107016) (lf 1712209) (lf 3326211)) (node (node (lf 95118293082253) (lf 15772221512) (lf 95118293082253) (lf 95118293082253)) (lf 1387141674136125476) (lf 15101305051) (lf 3277119)) (node (lf 963870386419851398) (lf 140200686117051) (lf 128108608413863) (lf 3506547)) (node (lf 88521357631633) (lf 127008023109831) (lf 811059) (lf 126454307012636))) (node (node (node (lf 13221568645) (lf 12214362166) (lf 13221568645) (lf 13221568645)) (lf 7315234853) (lf 15101206729) (lf 3178773)) (node (node (lf 82209907429036952849072140) (lf 15033368672) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 104465886920854) (lf 69825364353055) (lf 3457353)) (node (lf 981871590655615122) (lf 1581121) (lf 66527500509225) (lf 3506557)) (node (lf 1351843) (lf 936859236700815496) (lf 8389615707) (lf 123155906297886))) (node (node (node (lf 11208417415) (lf 123158187999296) (lf 11208417415) (lf 11208417415)) (lf 11879702695) (lf 103367511432038389123694614) (lf 3211559)) (node (node (lf 1220629) (lf 1015915) (lf 1220629) (lf 1220629)) (lf 68723570860085) (lf 140202699579551) (lf 3440987)) (node (lf 8117414157133615890572) (lf 9445602264933595545776) (lf 15906480301) (lf 10603446296)) (node (lf 56627600613383) (lf 1679437) (lf 115457138711704186634747966) (lf 1335363))) (node (node (node (lf 40134926016521) (lf 15435874371) (lf 40134926016521) (lf 40134926016521)) (lf 11879702697) (lf 6376104027) (lf 3326257)) (node (lf 47830836387863) (lf 69823350956091) (lf 9445746397716005126304) (lf 3359079)) (node (lf 18144022470673) (lf 13758963909) (lf 16040927409) (lf 983064)) (node (lf 10920940892388331929636) (lf 5436465223) (lf 70927023611969) (lf 1335416)))) (node (node (node (node (lf 1597587) (lf 1597492) (lf 1597587) (lf 1597587)) (lf 1433773) (lf 12396644407632502292552) (lf 3457285)) (node (node (lf 918828892453707908) (lf 123159664394326) (lf 918828892453707908) (lf 918828892453707908)) (lf 1499191) (lf 15101304989) (lf 3440961)) (node (lf 2214797333) (lf 106115691307167) (lf 1071984270166769830) (lf 3408249)) (node (lf 123708011454623) (lf 8486466157489704943750) (lf 8121147495) (lf 10469998620))) (node (node (node (lf 13221666949) (lf 123157516910646) (lf 13221666949) (lf 13221666949)) (lf 15906250925) (lf 6107619411) (lf 3473689)) (node (node (lf 7674638256168252850316) (lf 876644) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1531963) (lf 123710025195679) (lf 3293515)) (node (lf 18143888236565) (lf 11806492703664705503264) (lf 15638012073) (lf 3408255)) (node (lf 55528357437477) (lf 647245) (lf 8255135803) (lf 15771877406))) (node (node (node (lf 13745036271623) (lf 15772155968) (lf 13745036271623) (lf 13745036271623)) (lf 16040583343) (lf 14899929238) (lf 3408169)) (node (node (lf 29139004497941) (lf 1015928) (lf 29139004497941) (lf 29139004497941)) (lf 68723839311925) (lf 6510338141) (lf 3211615)) (node (lf 52228882915351) (lf 9445602263833815416992) (lf 69826438291503) (lf 426008)) (node (lf 88859811120685952352403462) (lf 6241755205) (lf 140203773386943) (lf 14362001443))) (node (node (node (lf 110512261111943) (lf 1925315) (lf 110512261111943) (lf 110512261111943)) (lf 11879686313) (lf 104576584825608357357961242) (lf 3473717)) (node (lf 30238650327047) (lf 69823350956079) (lf 59930430971941) (lf 3539303)) (node (lf 53328528793625) (lf 918844288368394372) (lf 17248886961) (lf 10469269532)) (node (lf 101716705222823) (lf 7449731143) (lf 70926620958785) (lf 17046986878)))) (node (node (node (node (lf 1409359877) (lf 819252) (lf 1409359877) (lf 1409359877)) (lf 1925307) (lf 114912858284177) (lf 3522823)) (node (node (lf 87420906365063) (lf 15772336214) (lf 87420906365063) (lf 87420906365063)) (lf 11437512780695877238806) (lf 69825498701915) (lf 3547567)) (node (lf 17044376608787) (lf 140200551866551) (lf 57731273498697) (lf 3506553)) (node (lf 123708011454609) (lf 4899528713) (lf 8523800663) (lf 92369580261406))) (node (node (node (lf 2617434119) (lf 15772074038) (lf 2617434119) (lf 2617434119)) (lf 15906218125) (lf 1810629) (lf 3391773)) (node (node (lf 1543675923) (lf 17046683748) (lf 1543675923) (lf 1543675923)) (lf 94905178124558541550665754) (lf 140202833862863) (lf 3539279)) (node (lf 51131384602653) (lf 106115691389089) (lf 1007723) (lf 9663963152)) (node (lf 55528894275589) (lf 1679555) (lf 14020102025499227553884) (lf 11275624488))) (node (node (node (lf 40134925950983) (lf 13422362691) (lf 40134925950983) (lf 40134925950983)) (lf 26941189333009) (lf 8120885321) (lf 3162411)) (node (lf 10537312403) (lf 68723570810909) (lf 8657838161) (lf 3490145)) (node (lf 86441664369572614550798358) (lf 680003) (lf 17114718439) (lf 1597464)) (node (lf 127004935774343) (lf 100344827939109294114897932) (lf 1153061708313116862) (lf 819235))) (node (node (node (lf 756683911430455428) (lf 1597564) (lf 756683911430455428) (lf 756683911430455428)) (lf 12953460905) (lf 122060556427418) (lf 3408183)) (node (lf 118209782145171) (lf 69823216705567) (lf 13134550210374361710628) (lf 3342701)) (node (lf 18143888220177) (lf 47834057990151) (lf 1071986469257216176) (lf 100066027552796)) (node (lf 128105521160359) (lf 14027448519) (lf 17248821441) (lf 109962437656616))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23760b882f30669 0xc1446fc5ad0ba1 0xc6411048e18b42 0x17f4279430f861e) (w 0x1b9e39586e691c7 0x1b22472c4cb08a5 0x163c14f48e78e6a 0x1cd433e48e98a16)) (q (w 0x12942f388e091d7 0x23be395872891db 0xb0c09948f18dba 0xa72099c14b029e) (w 0x23d607c88f3850a 0x115247bc7350e65 0xa4247cc4b90706 0x164416a88fb81ae))) (q (q (w 0x23f627a85068b23 0x1c5231fc72b0c7d 0x216247fc7330e6a 0x240645787b9032e) (w 0x1aca481c72b0d29 0x1c0c37d49058e4a 0x241e21784e88df7 0x1c2e30e870b0b25)) (q (w 0x19d2484c5ed0ba1 0xc6c2ee46758e36 0x23ac338490b899e 0x1d54158875a921b) (w 0x1b8436f490f8eb2 0x244648186728dbf 0x1152489c38908b1 0xbd42e849158716)))) (q (q (q (w 0x246625d8914922f 0x229a48dc7350d25 0x23ac349491d8a3a 0x1a5c33a8294923f) (w 0x9d411043318662 0x248e1b784449243 0x13ca33ec67d0535 0xa141494925885e)) (q (w 0x186630c8642924f 0xeec33386db0d6d 0xe2c00c4643842a 0x85430886689253) (w 0x19cc39587168cd3 0x24b62c784fe9257 0xeca497c59f11b1 0x19ca498c3b107c2))) (q (q (w 0x21ec00c49338e56 0xe2c22c487b8fde 0x126c06f8444926b 0x764153493786de) (w 0x24ee18f82209273 0x1d9a399c91b0e65 0xd9449445018a02 0x24f638d87189253)) (q (w 0x25062d5893f8d2e 0x12cc48a4943866e 0x1bbe39a86ee928b 0x8522d9c5b30ba1) (w 0x11ec27646678cce 0x14d40ef820c928f 0x252e20285689293 0xab24a6c5ff0b05))))) (q (q (q (q (w 0x4ac23f494f83ba 0x254e13f858292a3 0x19cc14e86150cfd 0x25562cd8927050a) (w 0x1ea63ce87a90031 0x255e0d882ad0f8d 0x25661c783851109 0x1cb248fc91f0669)) (q (w 0x170c14886758cea 0x256e06b848905be 0x170a4aec71b0e59 0x170a4afc2950cea) (w 0x126c49149618912 0x259617a829a92c7 0xa6a4b3c6930669 0x25a62d082f5123e))) (q (q (w 0xcd4481c9030e51 0x19cc395865692d7 0x196438d869692db 0x113c30d86cc8cb3) (w 0x109c1da46cd8d0e 0x5f43a7496f86de 0xeec482870092e3 0x1a024bac55b12e7)) (q (w 0xa6c340c7390e36 0x1bc39e49778ba2 0x198c389860880df 0x1ca42e14979800a) (w 0xa14147497b8c2a 0x25fe2c584fc92fb 0x183a4c0c2850535 0x1b84365460f8c22)))) (q (q (q (w 0x1b2e0dc81ee8c23 0xd424c1c5450af5 0x25ac2e14985861a 0x26264888334930f) (w 0x8dc2bd498b8522 0x169c47a498d8b06 0x15ec4c6855091eb 0x240e48185c0931b)) (q (w 0x1231dc61b0c75 0x19f2304c60b0c12 0x93c1a7460b8c3a 0xf642df425184a2) (w 0x197630d865c8c3b 0x19ea33ec61b0d0d 0x25e410a461b8c36 0x198e33182148cf7))) (q (q (w 0x1782343c58f0535 0x1ad41dd497985d6 0x263e094847e8d6b 0x1aba4b2c5a112c9) (w 0x3b415046af8e12 0x16342e849918b42 0x181430180049327 0x181618289908c07)) (q (w 0x176a32dc7090cb5 0x1ac3a14991862a 0x18d638d8634932b 0xa6615085890531) (w 0xa7a150c91b0d91 0x49c0a646c9850a 0x265e04780b69237 0xa444ccc58d0b85)))))) (q (q (q (q (q (w 0x185433987291337 0x37c09380cc8c2b 0x1cbc33c899a8ce7 0x1cbe094814c8e53) (w 0x1b5a4cdc989051d 0xb9a36bc3bb120a 0x99419c42e78586 0x26764868290920b)) (q (w 0x11124cfc4bd09d5 0x60419c49a186ce 0xbe42e849a385b6 0x163c27e49a5895a) (w 0xf942be49a78526 0x4408543e58b06 0x10c41d7457d802a 0x48409186429353))) (q (q (w 0x26b621783ae9357 0xcaa4d7c71b0e71 0x42a4d8c2170432 0x1ba24d9c009000e) (w 0x26de2e089b592ba 0x114a4dcc4b908a5 0x3fc22c49bb8966 0x26fe07f887a937b)) (q (w 0x270618a84bb0bb9 0x270e038806b0e81 0xb8e17182e50441 0x882172c4c30bb9) (w 0x14c15649c584f6 0x155c32149c780a2 0x10bc1da49c98aaa 0x273625688e09397)))) (q (q (q (w 0xd541ab831105c5 0x8841718984939f 0x26164e7827b04e6 0x1ba24e7c42509e5) (w 0x26d427e46e98e36 0x6de2a481b70b8a 0x1bd24d7c9af0de5 0x12f427846f58e12)) (q (w 0x6de17081b693a3 0x274e21084b909e1 0x2756259849109d9 0x143e22c850f0559) (w 0x2712375c7090dd5 0xd441ab830d0622 0x1c664ae8718938b 0xde4285495d8b86))) (q (q (w 0xc3411049d789ea 0x27062fe89c093b3 0x276e29785251115 0x124eec55f0bb1) (w 0x21c4d5460f8c1e 0x277e0b78145028e 0x27404d89ab05c2 0x1904324816102be)) (q (w 0x784156409d82de 0x786192893a82c3 0x1602320c2550551 0x13d428446498a8a) (w 0x278625d84569277 0x142a34ec69f0d39 0x17a42e149e389ea 0x14c41d949e58b5a))))) (q (q (q (q (w 0x118444849e7885e 0x43c007810c88c3 0x43e38d86f2821b 0x1bce10b821b05d1) (w 0x173a326c69f0c99 0x1664497471b8b5a 0xe361c689e6925f 0x17724d2c5ad1349)) (q (w 0x163414e89e785d6 0x88419085dc93d3 0x27b625688de93d7 0x15a20f1c1b103c5) (w 0xd941cb45698a86 0xe4e1b28392872f 0x79a1bbc36306ed 0x6c40f241e78362))) (q (q (w 0xe561b2839483cb 0x70a2a8c5410aa1 0x150c4a541af835e 0x153629d854c8387) (w 0x75a0eac1a903a9 0xd7c21e41d78352 0xe061ae8380887b 0xdb22aec53d0ab9)) (q (w 0x14f42ad436d86b6 0x252603b89488ab7 0x245a484c5951211 0x167c4d249178b42) (w 0x26962cf89ec9297 0x27224bbc5a112ed 0x161c4f449c98a7a 0x1836306800493d3)))) (q (q (q (w 0xa2002c6070009 0x185c01446078c26 0x11630f80448053 0x852062c62d0189) (w 0x198410a46138cbe 0x85633282148c2f 0xafa30fc689057d 0x1ac41dd42bf8d16)) (q (w 0x197e35983ba8c5b 0xeea330c6b70775 0x1aec1ef43bb8d72 0xf7e35e83de8ccb) (w 0x10f21fec6bf07f9 0x1b1c21e46898d8a 0x11de3678476887b 0x164a345c70d0b25))) (q (q (w 0x1c3c2c946b18e22 0x191e39a86468b27 0x1992303c72b0c0d 0x1cac34546658e56) (w 0x18a638486288d17 0x18e2014c7090051 0x1b8432546398dc2 0xf7e37083de8c97)) (q (w 0x18aa322c69f0c89 0x1a7c022462b8d3e 0x31634f80c4808b 0x184a15fc69f057d) (w 0x1c8c31646138e46 0x1639280048c5b 0x197a30bc7250c2d 0x1c4c328465f8e4a))))))) (q (q (q (q (q (q (w 0x1a7e38986a28ca3 0x1a22351c7130d51 0x1c0c10a46898e26 0x189e36d8626842b) (w 0x1a9231ec6db0c79 0x1b6c35546a58db6 0x183636d860c8d53 0x19ba330c6db0cc1)) (q (w 0x21dc00c466f8d22 0xd8e1b180188d23 0x62355c7cd0031 0xd6400c46b390ea) (w 0xd961b2801886b3 0x621dfc3bf0031 0x1ff400c43c98792 0x1ae643680188d6f))) (q (q (w 0x6235dc8610031 0x21fc00c46bd9092 0x1b1644180188d7f 0x62363c8650031) (w 0x21c400c46cf9062 0x1b863af80188db7 0x62381c8690031 0x1e1400c4709902e)) (q (w 0x5e00b83cc8033 0xf32386c7d10799 0x4c1e6400d801a 0xf363f5870c8027) (w 0x1aaa348c7eb0d21 0x1fa435941a5834a 0xd663e783588d57 0x1ae2359c7bf0d6d)))) (q (q (q (w 0x1f5435d46b78fc2 0x1aee3e586bc8d73 0x1b1235ec7f30d7d 0x1f6436346bf8fee) (w 0x1b1e3e386ce8d8b 0x1b82367c7e50db5 0x1f7438146db8ea6 0x1c0e3e187088dc3)) (q (w 0x252a00cc7790031 0x6e44d347098bd2 0x1c3e4a083388e1b 0xa3a281c1b90a05) (w 0x250a388c1b9125a 0x1e5a389c5ed05f2 0x2222391c2d505ae 0x19ea392c52f0a56))) (q (q (w 0x1c42395c289050e 0x21ea388c9330dce 0x23340068013002e 0x1cec33e829c8e6b) (w 0x3e41428305139a 0x4a3afc5e50b32 0x23d23bcc4b5097e 0x24ac1484785860a)) (q (w 0xaaa3dfc2850b56 0x24fc19a47c783c2 0x17b417c87cd8b56 0x22420a86648f9f) (w 0x10562a3848b06d2 0x236a332c94111b9 0x1df23e8c5f30bda 0x13a23f4c2d705b6))))) (q (q (q (q (w 0x1fde25f87eb8842 0x1ff640c8529103d 0x23d240bc36709f5 0x20c61798285133a) (w 0xd44138827913b1 0x154c2e7427186ae 0x6ec350836c84f3 0x162c2df41bb8c5a)) (q (w 0xd4637388ef09fa 0xd5e0e481cf0cf5 0x16ca350c0e90c11 0x73449d45b3893e) (w 0x3a4145829c9093 0xa2e32d871c81d3 0x142a430c10508ad 0xe0c4724865839a))) (q (q (w 0x1334263873490d3 0x4c00b86ba90db 0x4c35f4871801a 0x174243ac8d5001a) (w 0x3c4350487785fe 0x1e1c1c4878e81e3 0x21fe076829c8d43 0x233a441c1031229)) (q (w 0x237629d853f0b82 0x170a472c1031269 0x245616888f58b62 0x24b607e810310f5) (w 0x173a49fc107137d 0x16024a0c243048a 0x41422c49438aa6 0x9ac309866a9297)))) (q (q (q (w 0x106431686c0934f 0x1b061c484528833 0x26fe1b6860f0d4d 0x142a4ecc35b004e) (w 0x10428549ed8b1e 0x914120893a8083 0x27c6375871c93df 0x160a020c03f0081)) (q (w 0x13d427d49f38abe 0x27de2af85de93eb 0x1024fcc3890a25 0x165c4f149fb89ea) (w 0x152411385c093c7 0x27fe177833493fb 0x25fe2a4897f13f9 0x1ada4fec02503e1))) (q (q (w 0x280600680170026 0x7d2501c5971275 0x157c28c428b8516 0x281e08282ae940b) (w 0x1742438c85710e1 0x3b414f4a098946 0x283637a871c9417 0x1532507c01706c9)) (q (w 0x156a508c6610dfa 0xc3c2ed47078e0e 0xb2e16589fe9427 0x98612e82610ccd) (w 0x5c00680130d89 0x16742ad49ff913e 0xc2a50ac5d10ba6 0x19640f9430b8d1e)))))) (q (q (q (q (q (w 0x157c2894659866e 0x24fc22b468f8712 0x28660838458942f 0xdbc1d74a1b8716) (w 0x12439a8a1d884e 0x21a42298459098a 0x1a7419a4a1f8716 0xabc0e281f09443)) (q (w 0xbbc2da8a149447 0x285632f86430e02 0x174e2ea85870ba5 0x1756496886d08a9) (w 0x284a512c5a51091 0x1742509c5fb04f6 0x119c4484a2791ee 0x14c43474a2988d2))) (q (q (w 0x250e2a289428d1f 0xf442df89b509f5 0xfdc28543d18a8e 0x169427a85211092) (w 0x157c1f243f7839a 0x17ec2af8a130a62 0x26d6378850a9093 0x28ae29883890765)) (q (w 0x28b620e84270e69 0x2792517c68111d9 0xca42ee496b92d6 0x122416d89869463) (w 0x240c19a49878bea 0x128c24f86b49207 0x182e3058654893f 0x21d646a801710e9)))) (q (q (q (w 0x1e9a519c8f711bd 0x46a51ac881099e 0x28e63428a378c72 0x88251dc6350235) (w 0x235251ec27b04e6 0x1d2251fc5430bb2 0xe2c5074a418506 0x16944324a0f8706)) (q (w 0x1a4c475829c90cb 0x29161b883b49487 0x291e1c184cd08a5 0x29261d9802f0759) (w 0xeba525c049075d 0x293603c83710852 0x2632527c5ad0b99 0x15942ed4a518ac6))) (q (q (w 0x294e07687ac8acb 0xda61b4854709f5 0x295607682f30539 0xa7a52bc0430701) (w 0x18340788a5983a6 0x141a52dc6670cc6 0x15721f7c3f307de 0x1314229455d8e02)) (q (w 0x296e2d28a5a94bb 0x13c252fc2d70b81 0x1cda530c4c10836 0x100c1cb4a638d16) (w 0x299e2af8a1294cb 0x1382534c04d0725 0x25ec39b48f191e2 0x122416f88df0b5a))))) (q (q (q (q (w 0x95428881e492f7 0x100c1c9451180a6 0x201a535c45908ae 0x1902536c7ff0a46) (w 0x13c0f2464184ae 0x29c6139834e94df 0xa9c539c24f03c9 0x29de217858494eb)) (q (w 0x13aa4d7c9af0b9d 0x12e420d84e90696 0x29e621784f08697 0x25aa53dc8eb0e29) (w 0x32c084496b8bd2 0x11f427689e1032e 0x118c4314a7d88f6 0x178c3ae8a7d14ff))) (q (q (w 0x21f443c85e51102 0xb7c28e87be94fb 0x1e0c06b887d10d6 0x2a063ae859b102a) (w 0x2a0e07083730889 0x21bc540812b06b2 0x218c235885f0d82 0x11ec23e8a7d08c6)) (q (w 0x29f63ae882f10f2 0x27a418d80ed0f4d 0x11a44334a818bba 0x21e43ae8a7d150b) (w 0x16b4540888094fb 0x2a1e234875c9503 0x27c62d589f109f5 0x16b417a870b12cd)))) (q (q (q (w 0x13a40b585f91102 0xa141b0835f09d6 0x11ac3ae496785ae 0x259c217885f1513) (w 0x11f443c85f30b36 0x211c43e882f08f6 0x13aa53ec81514fa 0x2a1c4334a8b885e)) (q (w 0x4ca53ec87914fa 0xd64097800d0126 0x106c275409390e6 0x5c04941338972) (w 0x13cc3fb84c30856 0x177a049c87309da 0xd62546c563097e 0x1084547c017001a))) (q (q (w 0x2a4e38b85aa9523 0x2a562d685e50d16 0x2202548c42b1521 0x17c42f2886705ca) (w 0x4c409782c510fa 0x4c607085e30192 0x217c43783890761 0x1efc28d85290a3a)) (q (w 0x3843c1887d05be 0x33c2cd846310c6 0x1d74098802b006e 0x3241ac886b102a) (w 0x422064c82f14fa 0x1b0448980cb02ce 0x14a428e885f10de 0x2a0425d8a848263)))))))) (q (q (q (q (q (q (q (w 0x21f42d688810bf6 0x1c8433e846310c6 0xd842d587170d16 0x218c098835f0b36) (w 0x20bc142875d08c6 0x24a162c86b102a 0x219c440819d092e 0x21f42f185f10bca)) (q (w 0x16e42d484fa8127 0x19c433b870b0dd6 0x35c43e82df0522 0xd6c1af80930f06) (w 0x1d742cd8a7d06c2 0x21ac40a882f050a 0x81a049c2c50192 0x17840e285730ada))) (q (q (w 0x3940b2829f13d2 0x6cc4408a3508ae 0xa3c2d687fb0f4e 0x186c345871114aa) (w 0x16ac39087170cfa 0xacc14282d70262 0xd841ad835f102a 0x17cc435846310c6)) (q (w 0x166c3ae8093108e 0x13c2049c87d105e 0x186c37640c98846 0x115c20184588263) (w 0x1c2c338829082cb 0xb96142887e858b 0x141a1acca430669 0x21cc54844038aa6)))) (q (q (q (w 0x16b42f489168adb 0xd7407a844e8b73 0xc14172478386be 0x218c25e87a70ff7) (w 0x1ac4308867d0f06 0xd841af82850b26 0x164e24e85ad0b42 0x115a049c09310f1)) (q (w 0x1a12028c45300a2 0x13c22c46118c96 0x1a1621584f28c97 0xa423c1c2850521) (w 0x2a1c43c487f85aa 0x27a6231875c922f 0x28d623e84bd025d 0x57e0af86110539))) (q (q (w 0x205416b891f05c9 0x18463d382f302ea 0x184448fc4bd1105 0x218c2cd846b10be) (w 0x21f43ae85f308c6 0x24c48b886710f2 0x11f44a34611905e 0x13b42128778928f)) (q (w 0x251a3bcc5fd11c6 0x3c09788e38bfe 0x245c4338611108e 0x220c53f49478126) (w 0x21e43ae894702ce 0x17fc48341678126 0x4340978a3508f6 0x211c0078167032e))))) (q (q (q (q (w 0x24c48b88670c22 0x11ee4a28a7e82cf 0x118c4318a351105 0x3c0b3847b025e) (w 0x21e448b88670eba 0x247c53f41678126 0x22042c9881488f7 0x218c1c5891908aa)) (q (w 0x13aa48cc75d08c6 0x4c4408593084a 0x125c0998779102a 0x29e2099c19d10e6) (w 0x4cc43e45938976 0x6743ae810d11c6 0x184442381671232 0x21e448b886710fa))) (q (q (w 0x1d7423d8093105e 0x24c43c891710ce 0x24c235885e8127 0xcd2049c8790eba) (w 0x4c2b6410d82ea 0x59e25d84e88267 0x4ca23dc013151d 0xf8c099c42110e6)) (q (w 0x11ee439847a8adb 0x1d7423186c110c5 0x1de64f488628c23 0x15844c684e30c21) (w 0x25aa271c51d10de 0x28342d5461185ea 0x245e26084ea91c7 0x21aa48cc4b508fd)))) (q (q (q (w 0x123c23d887309c6 0x26e2271c51b092a 0x21bc431886b871e 0x138c42f852308be) (w 0x138e24a848f08f6 0x21ce1b0835f1529 0x158c3bc84b90bb1 0x138c43988810bf2)) (q (w 0x123c24a887d08f6 0x15b2271c2850b36 0x114a271c4e3091e 0x118c431856d8706) (w 0x1de6544885f0eba 0x218c07c86cd0f09 0x12fc25c87a71102 0xd743bc849d0982))) (q (q (w 0xd7640a859b06be 0x16b42f28a6311c1 0x21f42cd836106be 0x12f425d87a71102) (w 0xa1424e89e910c6 0x4ca366c82f102a 0x21cc440842b1232 0x178c2d484e910fa)) (q (w 0x13a42ff88468267 0x11ec2cd842b12ce 0xd74366813308fe 0x166c40a828509c6) (w 0x24e43e8093105e 0x14d4099c3890a31 0x11ee17a829c86bb 0xa3a049c09310f1)))))) (q (q (q (q (q (w 0x39414e44e385ae 0x1b3620e85828a33 0x24e43c80931509 0xeca29cc1e90a71) (w 0x24c3ae4779870a 0x1e161c984528127 0x142a3d3c2eb055d 0xf04268482f838a)) (q (w 0x21f625d85d890e7 0xcd2095c12b0199 0x1e41d7488185ae 0xef42108a5080f3) (w 0x9b449049198bf2 0x1014026839684db 0xeea48fc3ad076a 0x190a490c3db08de))) (q (q (w 0x7524a2c2fd0606 0x251e283850b0492 0x1b6a4b3c18b12e1 0x1db40068013002e) (w 0xd4015820492e3 0x1cae3958290806b 0x25862d682df12c1 0x171a4f4c2dd0b85)) (q (w 0x24cc16e828f045e 0x6ac2714a0d91de 0xb5c4c484e3834e 0x4143cd49898f82) (w 0x294623587d2946b 0x295616d81710f99 0x298e3f684690ea1 0x1fb2528ca510ea1)))) (q (q (q (w 0x5c419a4a7d88c6 0x2a0603581f094ff 0x69253dca7b0b55 0x6960068013002e) (w 0x2a160d581a912c9 0x173a3efc51d0fbd 0x11a43ed4a878d02 0x138e27187c09513)) (q (w 0x83a366c5630d99 0x33c4d04a8f8382 0x24ae49585aa9343 0x69253eca7d0ea1) (w 0x10d44e841a58fce 0x6140b8873f0f36 0x1f0416a833502d6 0x13c239fca7d0fae))) (q (q (w 0x279c4c447e7886a 0x1f5c25d8a7902d6 0x1fc43f685f314fa 0x16aa4f3ca630fb6) (w 0x1c5c2f985970fbe 0x1fc43f684e31266 0xbe451a89128fbf 0x1234294873f0fa6)) (q (w 0x1a2437d86d30a9a 0x1f141ed8471087a 0x27942d585c10e16 0x6ac2ca85ad150a) (w 0x1f5c10981ad0006 0x1f0416b85f314fa 0x1c5c34a867111d6 0x138c30d87311266))))) (q (q (q (q (w 0x298c3ed87f10fda 0x2942001c7df0fc6 0x1fb400187f513ce 0x125424781a48007) (w 0x12cc21581a4835b 0x1f5c4e984ed09e6 0x1f5c4e981ad14fa 0x69653187db14fa)) (q (w 0x170428d85531305 0x16542d685ab0b9a 0x127425d87f50bca 0x1f4c2178a7d0fae) (w 0x19c447b875108d6 0x186c39889330e2e 0x6743bb82df051e 0x1f2453187db034a))) (q (q (w 0x1fb40d387f10006 0x6b2001c1ab0f82 0x10bc00184e90ada 0x1f6c3a8846b0fa6) (w 0x1fb453e87d714c6 0xc2ff8a888007 0x1e6a0d2c7ed0ea2 0x180446f84bd05f2)) (q (w 0x23dc22b849d0fe2 0x1f242e480030bc6 0x29f43eb87ed0b2a 0x19c427187f0834f) (w 0x5d44c487f0835b 0x1f14082879b05f2 0x6b447581a712ca 0x1f5c0d581a90ea2)))) (q (q (q (w 0x1f2400185e314fa 0x17e43ed41a5834a 0x1fd400187ed08d2 0x1fda001c751034a) (w 0x14744f141a58bf2 0x6a628e8a02834f 0xb2a0d5c53b1241 0xf1c48c41ad8bd2)) (q (w 0xb2e2cd87be8427 0xf4221ec187130d 0x16543e743d187a6 0x11c62cd866487a7) (w 0x25fa271c5950e25 0x179c4bd4665844a 0x1bee2908a248da7 0x2122389c5e712c1))) (q (q (w 0x14ac45a473f8786 0x1dc43d47518a4a 0x31c22c47779016 0x13d40dc84fe8f37) (w 0x1f064ed8a6c8f7f 0x1be4e1806f0ec1 0x159c3e2c4bf0bb1 0x2fc020867a8f93)) (q (w 0xa4c14782430572 0x186c4c0829f03de 0x1694142867d0cba 0xa3a33dc003039a) (w 0x186c33d81ef044e 0x89e0e682850cba 0x27bc125860b03dd 0x1bec0e685a50a42))))))) (q (q (q (q (q (q (w 0x10405f860c8c17 0xa4c27f829f004e 0x195449986e711d6 0xa5c04982850cae) (w 0x14840dc85a509ea 0xa4a33dc003039a 0xa1430d8227003e 0xdb2113c2970126)) (q (w 0x13f4010839d07b2 0x7c411386ed09fe 0x142c33386a50cf6 0x13d42d281cd0a42) (w 0x14f40dc82850c16 0x1ac2305c0030df6 0xdb22dbc5b70876 0xf6433dc6b50d3e))) (q (q (w 0x1a942db89be8d4b 0xe741ec822b0c16 0x89c37684ff09fa 0x14f41fb82970126) (w 0x7c401e81ef0df6 0x16940e685210a16 0x7c21cec00309ea 0x13ca0e7c1cf00b6)) (q (w 0x4c427f45b78862 0xaec14d46a58526 0x1a1c28442b98572 0x1a1e45c8a008577) (w 0x10bc24b819d09e5 0x166c41a46b18bfe 0x169c45047cf8b32 0x1c323e9c7cf1082)))) (q (q (q (w 0x1c5c30d870d8dce 0x290c19947d78e42 0x1f6e17a85a1050a 0x23843efc8ff0b55) (w 0xe244dd47e38b2a 0x1e61b980788fdb 0x2723f8c0031355 0xc4ef409d8006)) (q (w 0x1fde00189c88feb 0x180a1abc00306ad 0xc00246038006 0x183e001860e800b) (w 0x1832304c0030c11 0xc333460d8006 0x19a600186688ccf 0x184a331c0030cc5))) (q (q (w 0xc30b46138006 0x85600182148c2f 0x190a424c0031429 0xc13046438006) (w 0x23fe00189a684c3 0x3c248cc00313b1 0xc52d40f18006 0x251600189449243)) (q (w 0x432001c0030e55 0x16244c9410d85f2 0x25861b983b08e57 0xbe425288df0ee1) (w 0x11a446b497b8bde 0xbe425288df12f6 0x11e4268497b8bde 0x260e306866692ff))))) (q (q (q (q (w 0x261e40581b91335 0x28a24c4ca290edd 0x261c0ee876f06ba 0x228446288411176) (w 0x167c2ce85950b42 0x174c395855312f6 0x5f425285ef05f2 0xd74510873a86bb)) (q (w 0xd760be85ef05f2 0x1ce03986030c41 0x756331865103a9 0x5c00680130dc1) (w 0x2a1c4c045ef915a 0x18860e885570606 0xa4a328c0ff08ad 0x1ec36d42938372))) (q (q (w 0x252629a8949041a 0x25ee106802d040d 0x261e2ca85971191 0x18b631686d10919) (w 0x8de11e823706a5 0x1782368c2450ab5 0xac1d7499383c2 0x26ae1b98445134f)) (q (w 0xa142d380f50539 0x14ac13f88088b4f 0x27fc29889f89377 0x150c217857a937f) (w 0x119444749c38a82 0x19f414e80e51226 0xa142cd85ab0e42 0x223c23589709393)))) (q (q (q (w 0xc4c26889d98d82 0xf2c1e183c7062a 0x13444e4883e89a3 0x2334175845b13fe) (w 0xf2c1e183c70bde 0xf1c1e185ef0be2 0x134646888cd0796 0x115c4f084bd0659)) (q (w 0x1c8433e829d01ca 0x20fc142859b0b56 0x87e175821f043a 0xf2c1e383c313b1) (w 0xcb424e88de865b 0x16542d5871511ee 0xbac10f831511aa 0x170c16f8792843f))) (q (q (w 0x1cdc240849711de 0x134c2d689a509da 0xc5418988d50f6e 0x227c17583cb078e) (w 0x19f42d3876c865b 0xcb441f85ab0e42 0xbac10f889f0b32 0xcb6235876c843f)) (q (w 0x14c44e149a5911e 0x12ec44f845f111e 0x87c2f288d5147e 0x2344466834109a2) (w 0x26ec45c421f8686 0x7d210fc8cd043e 0x11ac44744d18372 0x87e10f88249377)))))) (q (q (q (q (q (w 0x26024e4c45f113d 0x3b414c49d9839a 0x1ac52049df839a 0x27fc2c9888e93c7) (w 0x11a4231846b115a 0xf2c4b883430682 0x17ba2c9c3c3078e 0x12742bc84f108d2)) (q (w 0xd0c1a082eb11be 0xf0c1e383cb12e2 0x179410f88c30b2e 0x17943ef859311aa) (w 0x230c2cb859311aa 0x87e468851b043e 0x11ac45689c3111d 0x25c41a1821f08d2))) (q (q (w 0x87e1e183c70796 0x173c46f84a90fed 0x87e10f88cc8687 0x164e2d6895d0b55) (w 0x227c4aec4630ed9 0x150c10f85da93cf 0x7340f9421f8bf6 0x2806069891893f3)) (q (w 0x14840fa81b91049 0x1db44f188089407 0x16ac2f288d093c7 0x278c501865b0e3a) (w 0x1674404852104b6 0x87e45c821f11aa 0xa3c17e82310c15 0x24cc2ce828513b2)))) (q (q (q (w 0x13f432a86ef11d6 0x13d40dc86570dce 0x29bc155460b8a42 0x87c46649e38552) (w 0x280e30581ee843f 0x87a50ac46312e1 0x26fc447421f84fe 0xf0c2a1846b08c6)) (q (w 0x23344dfc3cb078e 0x13ca10fc21f1186 0x17942df4a21833e 0x19a43834a258b5a) (w 0xf2c10f89708e0f 0x1a2a10fc3c3078e 0x26fc3b643c38872 0x5f43db43c7919a))) (q (q (w 0x5d427143cb866e 0x12ec25e88d50f6e 0x10e610f885704b6 0xa6a271c2810e91) (w 0x1c5433e88f70e56 0x6243b6429b8e42 0xbd419b82810e92 0x1a7410f885704b6)) (q (w 0x62427149bf8e42 0x28d616b88d089c7 0x1edc46a84cf0bc1 0x150c17582f305ea) (w 0x8b411884fc947f 0x87c51f8856845b 0x1a464b086908463 0x21824b0c51d1171))))) (q (q (q (q (w 0x5d445687b70872 0x8c43b6883f08d2 0x1c3c390869d0666 0x96c51a89610b56) (w 0x20941e388c30b2e 0x8c64f3821f10ae 0x272421cc54310f9 0x235445689c3111e)) (q (w 0x8c42f185ed0bee 0xa9a118c21f10ae 0x2444199487d820a 0x8c611888cc9223) (w 0x14840e681b91405 0xa1c14483569387 0x7344f689649393 0x1bbc390867d0b3a))) (q (q (w 0x116c44f49658e2a 0x280e0c5876c93db 0xc9c1e54a41866e 0x87c42b825b05d6) (w 0x96c51f8a408797 0x17dc4f6821f10ae 0xf2c41f821f10ae 0x16ac390869d0bb6)) (q (w 0x150c46685970bee 0xf1c461821f10ae 0x8c42bb82310a36 0x17de2bb82308797) (w 0x27b62a182eb0bb5 0x209221cc43913cd 0x23442f98333146a 0x87c42b89ed04b6)))) (q (q (q (w 0x22b42fb843893cf 0x20fa1e5c8cd0796 0xbe417a87b710fa 0x17b44df45f785d6) (w 0x235410f8857119a 0x8c428d85ab0796 0x17b41e388c30b3a 0x215c46683cb11aa)) (q (w 0x25942d5487d843e 0x1674118851b06f2 0x23542f683c71186 0x202442b88cd0796) (w 0x259643e8455043e 0x259424e829b0b55 0x146c43e8809039a 0xf1c461859d0462))) (q (q (w 0xf2c46a82f50bda 0xa6e10f8857119a 0x1a4c4fc8119066d 0xa6434188eb0cb6) (w 0x138c19b4119839a 0x20242d587210d3a 0xa6c072876d0232 0x1674118851b04b6)) (q (w 0xbd42f683c71186 0x215c46683cb11aa 0x280c4564119843e 0x8c42bc857713a2) (w 0x17b412d833702d6 0x235410f8857119a 0xa66390869d0796 0xa643db81750ed9))))))))) (q (q (q (q (q (q (q (q (w 0x23342f6825b066e 0x1a741e588d510ae 0x1eda14cc21f0e42 0xa6417582f9140e) (w 0xf2c46a821f10ae 0x146c2d58119107e 0xf1c461859d0462 0x235410f88570bda)) (q (w 0x233208cc8cd0796 0x46608c889f12ba 0x20940c48a350e1d 0x96c14089610e92) (w 0x17b41e388c30b2e 0x78a10fc21f10ae 0x223c10f81e51436 0x874231846b113e))) (q (q (w 0x87e3b68119078e 0x8c602581f903c9 0x7940f180531431 0xa66029864a83c7) (w 0x279a14dc9bd0d21 0x230c2cb85ab0bc6 0x1bbc34e8715078e 0xa6c1bc81a70dee)) (q (w 0x258445c829903ce 0x71446181e303f6 0x8741e381190462 0x10e208cc21f11aa) (w 0x227c22d88ad0bf2 0x269410f88d50232 0x7ee02983928233 0x170208cc1191199)))) (q (q (q (w 0x6e4147421f8b5a 0xa664dd88cc8463 0xa6214dc4691199 0x160414d88ad085e) (w 0xcde23488ac8533 0x10bc4dd43c7919a 0x15042a18581078e 0xf1e466876d0232)) (q (w 0x17321e5c287051d 0xcda21cc4a30aaa 0x233442b83c70bfe 0x125c4cf43c78eda) (w 0x138e30986f88947 0xcda196c32d1199 0x150c29b857f085e 0x223c46681190a82))) (q (q (w 0xb5c2fb8334866f 0x8740f18825056a 0x78e46685f3065e 0x1eda10ec0fb0ce5) (w 0x6043c981750946 0x118c44f81e302d6 0x16542d587210d3a 0x15fc46a851b0a62)) (q (w 0xa6c456842f0bf2 0x150c196888f066e 0x17cc3b681190a82 0x150c14c88cd078e) (w 0x23443b681190a82 0x198c0e586088233 0x16c416785c08397 0x16543ef88de83c7))))) (q (q (q (q (w 0xa6e0c588808533 0x53a196c6170c9d 0x10d42c040338066 0xf1e2c58508866f) (w 0x7ae19981eb1301 0x92e123824b0a11 0xa761428a7b0539 0x6e427a822703e1)) (q (w 0x15062a485c0844f 0x75a2a1c5e5149d 0x15e60f881f50482 0x16c60dc82d50529) (w 0x17de16981bd0529 0xeb22a0c2d90a81 0xeb2325c531085e 0x6c411046738a62))) (q (q (w 0xaac156830d0622 0x7c4fe46918232 0x15e632785788df3 0x233a12fc25f0cc5) (w 0x21da387c53b144a 0x8ac0fa45b58b6a 0x97e131825e8e93 0x2ba1e5c2cf0795)) (q (w 0x1c2a057c141027a 0xa243074141850e 0x176e2af85da8edb 0x1772286c7f70a19) (w 0x8bc0fa4793862a 0x50c09e83348f6f 0xc3e08c830e8287 0xb8a110c1190441)))) (q (q (q (w 0x4644c642e38232 0x78608c81e09013 0x27aa412c1191389 0x464006483f8232) (w 0x9c608c8270801b 0x5a009c1190025 0x46450940178232 0x21de08c8a3c90af)) (q (w 0x261243ec11914cd 0x46450748818232 0x9b608c826c911f 0x1f1a44fc1191325) (w 0x65c3a741198232 0x3438147c78eca 0x3400b86c6915b 0x230e00b86bc9173))) (q (q (w 0x3400b80130d9d 0x31608f80c4919b 0x28123f3c19f0fcd 0x4c45648d18a66) (w 0x5c35948ad802e 0x13d427e48d5801a 0xca6194822092bb 0xa3a4b0c041128d)) (q (w 0x4c46149658b1a 0x25942e148c3801a 0x13fe27a84fe92cb 0xab24c2c53714ed) (w 0x13a22bec1b10afa 0x9dc110440f881e 0xc74110426f84de 0x10142ec431d8646)))))) (q (q (q (q (q (w 0x5c00980188647 0x17e44ee498d801a 0x10bc29b85829327 0x31614480c4934b) (w 0x22e246ac01311a9 0xc3411048b98026 0x26fe0ee82a89377 0x9fc29b891f1349)) (q (w 0x26ee18889ba938b 0x279e2e786d10665 0xcca440c5ff1101 0x67444049eb9282) (w 0x40407d887a9103 0x10941b883ae93db 0x108c216873493fb 0x10b626087348847))) (q (q (w 0x79a0ccc1990699 0x6243a04a0380a6 0x283e12485ce940b 0x1cd241fca31107d) (w 0x27aa509c4b5097e 0x26bc49d49eb85ee 0x79e12781e69277 0x1612127c4e30a99)) (q (w 0x74c4c144e3884e 0x11ee142847a9307 0xe724d7c31d055d 0x1bb4372865d0dde) (w 0xa1427a81b909fa 0x15be2b788568dcb 0x946154825113c5 0x160a42bc5610a2d)))) (q (q (q (w 0x14ac3b34a318ac2 0x51c04487f4946b 0x3400986b88feb 0xe1442b4a3d802e) (w 0x28c620e8a3090af 0x1bac4aec52112b9 0x2906399872a947f 0xa3a190c3210651)) (q (w 0x29044c54329836a 0x215e29888569483 0x150a3dfc5210f7d 0x64c25145438b2a) (w 0x11ee2d0847a8947 0x27624fcc52513f1 0x179414c49d98b4a 0x10e62ce84388533))) (q (q (w 0x1882062c0d50189 0x148437246218b42 0xe760dc839c8dcb 0x1f8a14dc5f50535) (w 0x28fc33b47e38bca 0x1bbc32d839c947f 0x10b625b842c9487 0x1bea520ca410669)) (q (w 0x13d44624a518aa6 0x298e39287fe94b7 0x1d44402851d100d 0x28d651a875494cf) (w 0x1c9453185291009 0x201620d89168e4b 0x245e45f851d1191 0x298e40f851d1041))))) (q (q (q (q (w 0x1da248ec91d1151 0x1f92536c7670a3a 0x222a3f0c7e10a3a 0x22d23f2c5290a3a) (w 0x1f963f288890a46 0xa537c0170f51 0x29ee2fb8295037e 0x75a386c9330e19)) (q (w 0x11743b7403b8076 0x25ec11c81ae94fb 0x8541854a85840e 0xc2e225811a842b) (w 0x2902225c45f0ec1 0xa1c1484a8785f2 0x2a4622d87649513 0x1c0a218c4310769))) (q (q (w 0x37c48d470381be 0x2a5606f887a9237 0xb4c14a82250671 0x1186231846085a7) (w 0x209a002c0050af1 0x254400b457988c6 0x180c31780dc952f 0x71c4c040dd8eba)) (q (w 0x27c059462f8606 0xf842008012813f 0x1c444d082948803 0x25b64b682949343) (w 0x8c2488c9110461 0x36c1ce4a99850a 0x24cc32d86f50526 0x2a6e142867f0d06)))) (q (q (q (w 0x1b63a5806d1121 0x3e607c80f50e9d 0x197430d86f90525 0x6e4372895d0dda) (w 0x1b960e682850a42 0x140a376c24111fd 0x118c3b2450386ce 0x2a7623187548df3)) (q (w 0x2772098c1310529 0x118c3ad4a9f896a 0x1be637c88ae9543 0x1d62551c0d70f05) (w 0x118c2254aa588c6 0x2a9e23186da8897 0x13a2554c0c701c5 0x26742d34aab884a))) (q (q (w 0x26762b485808b4f 0x89e32e81cd044d 0x80c2a288171395 0x23f42a989a50af6) (w 0x257240bc42f09ea 0x14c45184aad8a8a 0x2abe1b785ee9463 0xa5201dc03b03dd)) (q (w 0x37209fc13f027a 0x3541654ab1804a 0x107e20f87789567 0x1de61da804d0759) (w 0x3253fc2d514fd 0xb1a55ac41d084e 0x2fc06e4ab7861a 0x2140318606817f))))))) (q (q (q (q (q (q (w 0x18e0df836b01b6 0x240a303c4bb08a5 0x12ec3604ab985ae 0x11a423588ab111a) (w 0x227446088cb0ed6 0x11a44654abb91a6 0x7ee0fd82a6957b 0x16aa55ecabd0ed5)) (q (w 0x17cc47147198e32 0x22dc42a851d11fa 0x181c1bc88cf1382 0x2af445588cb0b2e) (w 0x234c41e889d0a7a 0x179446748d39576 0x147445b4abb9196 0x11ac44686c11182))) (q (q (w 0xcc22248b78b56 0xb7c3c880e1033a 0xbe442a82c91046 0x41408387b50d56) (w 0x1c3c2e784570902 0x1c5447788f70b82 0x14fc29d88b70e2e 0x233c46585950a7a)) (q (w 0x234c55d876b0ca2 0x2ae2019c83d113a 0x2232355c17505f2 0x21543c8846b0d62) (w 0x170441186ab05be 0x232c2a1873711de 0x14f429f853b119e 0x12f43da8abb0ed6)))) (q (q (q (w 0x22744698033093a 0x22ac234876a8067 0x72a019c8cb0066 0x121406e41c7838e) (w 0x3763ae86090d6a 0x72e25b848f09d5 0xa7a045c3dd0115 0x34c06c81c701e2)) (q (w 0x74449d41c7850a 0x1fea29fc5a10606 0x524096470f8b42 0x5260b180cb0586) (w 0xf4a161c0510725 0xac449c479185aa 0x1fee25a87928f6b 0x832411c46b1109))) (q (q (w 0x1602040c97b0102 0x1654452483d880a 0x15b625c856c916f 0x192a460c35703e5) (w 0x344668363111e 0x2262466c013002e 0x233e40088a10a56 0x1772064c4b90191)) (q (w 0xe3c28948d38ae2 0x3fc1b1438f8ace 0xb7c5514513820e 0x24e60cf80b88acf) (w 0xca249dc3130555 0x120c1dd432985ba 0x33607f80cc92f7 0xa62551c36508a5))))) (q (q (q (q (w 0x289c3494ab9893a 0x2aee16a835c944f 0x8121aec2d706b9 0x31c08542058382) (w 0x24160c489048217 0x173a2d3c2850b4d 0x1f7e2d685950fbe 0x12c255ec3db0c59)) (q (w 0x178c16546d78dae 0xfd61fa8642957f 0xe4a33ac6750e25 0x12544e74ac187fe) (w 0x1b1c503879c939f 0x2c00a82f505f2 0x6c617581b10022 0x1e762848a570a0d))) (q (q (w 0xa143388a430ced 0x295e0cb89d09487 0x115c22981091582 0x2b161f184ec9587) (w 0x12cc563c48f09d9 0x2b2e25987849593 0x15145124acd878a 0x125424783cc959f)) (q (w 0x101418a85de95a3 0x17f425d83931586 0x12f43f187a88727 0xc4c1574ac3893a) (w 0xb5c1ac4ad3820a 0x12e40284ad5850a 0x2b66259805095af 0x28862ff84351441)))) (q (q (q (w 0xb8413187b70b81 0x27e03a809e84c7 0x8c23dbc8ef12c9 0x259649988ef1332) (w 0x190a3dbc9330f6d 0x65c53049998916 0x1b260e686c895b7 0x266a56ec4c708ad)) (q (w 0x124c0064adf85ae 0x123c0064ae18936 0x2b96259845695c7 0x77c22c80490419) (w 0x1a120efc5330722 0xb7c14a4685892a 0xa2c2d54ae781ae 0x52c173814e8517))) (q (q (w 0x73454d829e829f 0x61419c42e7850a 0xe24325433985b6 0x2bae24b84ea95d3) (w 0xa140c080d71315 0x16e41fd85ce95db 0x35401f88f701ba 0xd642458693004a)) (q (w 0x184419a8adf1316 0x16842d6828512d2 0xb6c2f482f515da 0x27ce2fc89f292d3) (w 0x38a56fc54f09c5 0x12544d584450f36 0xe0c0064aef86de 0x964052488f911e)))))) (q (q (q (q (q (w 0x2bc617c896a84b3 0x12e4579c4951159 0x40c07e8aa295eb 0x1c0714af788ae) (w 0x19f408782ba95f3 0x2bee43088108577 0x15ee2bd82730ad1 0x161257ec0cf0235)) (q (w 0xaec39c457b8af6 0xaee2d085cf0e76 0x2ba43f6836f1159 0x1ff63fe8a6310d6) (w 0x2072531c4690ead 0x29723feca630ffa 0x11ac40c4aff8586 0x2c0e38c8a249603))) (q (q (w 0xdda12cc40b04b1 0xdde22283e10756 0x11c21d5c5fb13b9 0x1c644f243e18fd2) (w 0x10452c440b8b2a 0x21ce1de88728083 0x1fda52cca63104d 0x11a44134a638b6a)) (q (w 0xe461c88458960b 0xcda583c0ff0559 0xa6219bc2830bfe 0xc144138b098ffa) (w 0x1e8450d88111052 0x14424e89350206 0x2c1440e49359032 0x1d5c49a882b0c0e)))) (q (q (q (w 0x1c0a49ac8190716 0x2bd440e470381c2 0x2c0257ac47914b2 0x12e44568b0586de) (w 0x2bd422287570966 0x11a440e4af5904e 0x209c3ab8af51617 0x209c585875695eb)) (q (w 0x11ac2b68818961b 0x209c3ab848f115a 0x32c1e44b0f961a 0xf26447837308fe) (w 0x114c22b80511602 0x1d5c3e18b0f088a 0x111257acaf5104e 0x209c57a8757160a))) (q (q (w 0x2c3e24a8b0a960b 0x209c3ab8af5160a 0x209c587875695eb 0x2c3e0e281a6960b) (w 0xabc0e288e3034d 0x2c2417583051022 0x115c24e84bd0f42 0x20a441083790bca)) (q (w 0x1ff4489842515de 0x209c586881f0b2a 0x209c3ab81351602 0x1c0c23589349023) (w 0x2044584c77d11c7 0x2046413875715ea 0x1d5a588c5ff0d09 0x1fdc47e48e391c6))))) (q (q (q (q (w 0xb841bc88211627 0x2bbc515848505a2 0x1bbc40c8a250b82 0x1c5c38a846b11de) (w 0x10ac1f585450b56 0xac41485e50b5a 0x1df455480370062 0x1d5c40a881f11c6)) (q (w 0xf3c41385950ffa 0x2c2c57a8811160a 0x263a168c8270eae 0x3c57c42e18926) (w 0x12cc25c88ac9023 0x2aa401b89a6902b 0x206444788f90836 0x1d5c3e188ad08d6))) (q (q (w 0x296440e8af5104e 0x2bea01bc13505a2 0xf4c3e687a105ea 0x5ac2ff881305b6) (w 0x16543fe84eb09d2 0xdc24782d1102a 0x20a42f28a59103a 0x296440e842f104e)) (q (w 0x2c2441387571602 0xde3ab882715ea 0x13a42178b010ead 0xdc41584bb0bfa) (w 0xdbc1e442d1904e 0x24d42298703088a 0xf263e1839908ae 0x106e18d83150211)))) (q (q (q (w 0x13aa381c5fb13ed 0x154c4bc419b8336 0x207c3f488fd0f9a 0x1bbc01b882b0792) (w 0x165c41485ab0e2a 0x1e863fe86c11042 0x1e823f4c48f15e5 0x1df440985f30302)) (q (w 0x20743f483c905a2 0x114c1bc875708d2 0x20a401b882b10d2 0x11ac41342d1904e) (w 0xb463ab82d11032 0xf261b985131225 0x59422c83a914d1 0x27e214809e8753))) (q (q (w 0x1e22214c92f116d 0x206c3bec76301ae 0x1fa6010836c8f43 0x1ff607380eb0c11) (w 0x2284409c44b1045 0x118c3b8481588c2 0x20760ba87749033 0x5020b0c10702c1)) (q (w 0x197c30b835f06c2 0xf6c115855b0e02 0x23741fd846f048a 0x173c19989e514be) (w 0x23dc34a87311212 0x17b433889330c36 0x50616b85ad0b2a 0x9141fd846f12e9)))))))) (q (q (q (q (q (q (q (w 0x165419989090b9e 0x1c5447b87210d3a 0x16b452f83db11ba 0x23bc16b89e50bca) (w 0x125446a435f8e2e 0x99419c4361891e 0x3260cf80c88673 0x17044f383db12e5)) (q (w 0x16b42f285950816 0x1a742d685c308de 0x23dc38b88ef0e42 0xfec2ca85ab0e2a) (w 0x156e2f987df0532 0x4400580150db5 0x106c4f087dc8e03 0x4400a870108d2))) (q (q (w 0x106c55387d88837 0xc3c00a800b0022 0x1c0616b87c28837 0x100e2c584030bc1) (w 0xb64199822b0b81 0x123c24a873485b3 0x1f0e2f489a28b17 0x2182045c2330115)) (q (w 0xc443da4233897a 0x207e24a8aaa8f6b 0x87a410c1051275 0x17943ef421f8bca) (w 0x14f629e87068fbf 0x23321cec2850739 0x17a42054707879a 0xf862f983e08817)))) (q (q (q (w 0x89a020c5a50081 0x5bc3fa42278a42 0xe4e1c9839482df 0x1ec21cac537102d) (w 0x22f23fac7b30a3a 0x27ca40bc8c70a3a 0xac44df4823885e 0xac410348279376)) (q (w 0x17e454f482984fe 0x22b60f085dc90c3 0x25c245bc1e10551 0x27ca466c7730d9a) (w 0x8bc4be48d590fa 0x1c8430d82dd043e 0x22a2471c71711de 0x170a49ac8a70f7e))) (q (q (w 0x43249dc5af08de 0x1cce2f487090e66 0x25604a854f07d5 0x23ea4b9c22509f9) (w 0x24404f48fb85be 0x8400f86a4813f 0x182c4be81f11486 0x6e427a8285039a)) (q (w 0x8625d8050803f 0x1a9624784951479 0x151447b82790afd 0x1f3448186930a36) (w 0x9e62f485ad066a 0x25e625e8ac513a1 0x150a3f5c4b90fd5 0x2b1a1f8c3f307e2))))) (q (q (q (q (w 0x28dc33c43f3896e 0xab428781e4931f 0x114a287c451138e 0xa144c542c38586) (w 0x134629684d0934f 0x24cc14980d90739 0x1a0c37a865b0cfe 0x143a4dfc29f073b)) (q (w 0x143e22c8691042e 0x23a24e8c4971505 0x1c8438a867d0dde 0x4a4248847e91d3) (w 0x19f434e81ea8253 0x124603d8a8e83d7 0x1772132c2650cb1 0x2ad41d744c98992))) (q (q (w 0x147427a89f08cb3 0x26ec136820493cf 0xfa42a84205861a 0x8b410f423f847e) (w 0x8b647786e70a92 0x206a1f4c5f9120d 0xdd42224037806e 0x27c632089e286eb)) (q (w 0x24924f9c07b1489 0xda4fbc5ff032e 0xbac14c40378af2 0x15e62bc881a944b) (w 0x115a40dc481159d 0xb4251bc105099e 0x20ac2bc8b0d0976 0x66a01bc757006e)))) (q (q (q (w 0x64c575419b892e 0x223a2bcc4c305a3 0x12fc4524757879a 0x123c45189ff0bca) (w 0x10bc342892509e2 0x11a444b88150bc6 0x158c4ff482b8ec6 0x291616f87829487)) (q (w 0xbac18d89df0f59 0xa0c4ca89f894b3 0x158444d499584b6 0x29a628d851d0b06) (w 0x2a3e44b84690ec5 0x2356217853111a9 0x20d40358a3914b1 0x123c4ff4a39862a))) (q (q (w 0x158c2eb854f07d2 0x28e440089a5130a 0x178c40a88d51136 0xc3c1a0819f0e86) (w 0xc5441a80ed0fb2 0x65c3d685e5114a 0x228c2f88763112e 0x6743d0882b02d6)) (q (w 0x20ac45185f1112e 0x177c2478a42861f 0x27fa2ebc3e9103e 0x139425f844506de) (w 0x1e8640a85d7096a 0x179445285e3019e 0x17c43b18897061e 0x271251cc82b1146)))))) (q (q (q (q (q (w 0xfdc2ae49c5885e 0x89444c86170a12 0x7c417d83010b1e 0x196c4ef8a0b13f2) (w 0x18c431b88eb0dde 0x200403581cd0236 0x12fc4ff836f138a 0x204c2d485d7096a)) (q (w 0x178c44e80ed1472 0x1d8c2f288a502d6 0x67c3a181970f5a 0x20ac45185f1112e) (w 0x8962cb8505061e 0xe5c1d789ab00fd 0x27fc1b789c51022 0x1e842eb84e5097e))) (q (q (w 0x20ac3b1819f033a 0x20d43fd8505061e 0x179445285e3044a 0x228c2f88897085e) (w 0x226a112c763102a 0x229418782250bb6 0x8962f188a30bca 0x228a180c8130ec5)) (q (w 0x896112884d0be6 0xf5c30e430f8f9a 0x12d425f89fe87ef 0x123c21089fe8abb) (w 0x175e34284ed09e2 0x187656c8ad70025 0x22c23d0c0270cf5 0x1dc2415c77108d2)))) (q (q (q (w 0x118c451489d88d2 0x24cc08b8782938b 0xbd423d83590cfe 0xb5c14285f30b36) (w 0x1cbe249872e93bf 0x237c2e783fb1421 0x186c0f5897c93f3 0xc5e18b82e283d7)) (q (w 0xdd251cc3c90761 0x1ac47f4a43892a 0x26fe0e689be91ff 0x8ac31782b911fd) (w 0xe7400f81f10a76 0x148437289c30c16 0x734142859d0372 0xa141ce89d8803f))) (q (q (w 0xe76078849e8573 0x2b9a0b9c1730235 0x1c3a24fc7ff0372 0xc142d3460b945e) (w 0x151451f8ae68b4f 0x19d633a8ae68c5f 0x1b9614285a5137d 0x4a247fc2df0595)) (q (w 0x25444944129896e 0x125c2764951898a 0x1a0447044ed833a 0x140c22246818e1e) (w 0x260a281c4810b7a 0x166c479829f048e 0x131422b4983850a 0x248e24a8922937f))))) (q (q (q (q (w 0x11da1c3c3870759 0xa241e14437886e 0x14c02583ae8787 0x27cc248855080a7) (w 0xac413f853714ee 0x22b223bc42f0bfe 0x179438c44918976 0xac5214719843e)) (q (w 0x12cc228800d13fa 0x1542456c6910972 0x14c44f849c387ce 0x17fc1a38a770b02) (w 0xe2452449f1885e 0x15a42c149f38a62 0x26e24fec42f0ada 0x10320e1c5690386))) (q (q (w 0x2c0a206c3830972 0x123c2744a2f8bca 0x153c206800d0966 0xc4405181c30b02) (w 0x67c1a089bb062a 0x295c003882504a2 0x10bc4f9800b0bfe 0x70c2c0482588ee)) (q (w 0xc4419d823d0387 0xcee21785ff1376 0xd52139c27313c5 0x241a4f1c5ff13e2) (w 0x17fc11e89c3115a 0xcec13989e2915b 0x27040058251115a 0x17fc23b842f13e6)))) (q (q (q (w 0x94419d882484a3 0x10bc4f9800b1382 0x341f3858084a3 0x23e457284f30ad2) (w 0xa8c188833d067e 0x9ce21789f30bfe 0x67c051840d15c5 0x1c4e183e7046e)) (q (w 0xb7c3a640a394ae 0xcee16f8718846f 0x4bc2a782c70441 0x12cc0ce8345001a) (w 0x28c483834b09e6 0x295c00580090ad6 0x10bc12882730bfe 0x27cc2ff89fd0386))) (q (q (w 0x126400640a3885e 0x6744ea89d309e6 0x207c571412f8bfe 0x69a0e1c5ff09ca) (w 0x22fc163c70d0de2 0xcf653388c9101e 0xb1a1a2c2c71179 0xfac1578545038a)) (q (w 0x290c1bc84510062 0x1e5c45e80d71356 0xdc43b8880d118e 0x1f5c3c642c794ce) (w 0x179419d85ab0ef6 0xcf40e282ae8697 0x26ac19ec37908a2 0x103653389870696))))))) (q (q (q (q (q (q (w 0x290a24cc0cf1485 0x10342a283eb0062 0xdc448382c70932 0x12cc006842f13e6) (w 0xdc23b81c3120e 0x10bc09786f306a6 0x94413985ff0146 0x12cc24a800c8147)) (q (w 0x28c1a484f109e6 0x17fc217856d04a2 0x1fec40f800c8147 0x17fc2b680a30976) (w 0x16642cb889a8147 0x70e13d8ade825f 0x26ac269873f072d 0xf0440f849513ee))) (q (q (w 0x2c21785ff077a 0x32128c0a3000e 0x17fc18a87fb151a 0xac29889ca84e7) (w 0x123c4d58445072e 0xdcc003842f001a 0xdc61c2864a858f 0xd061a0834914e9)) (q (w 0x10a44518a2f1149 0x1dc45178772870b 0x146c2a2838508c6 0x26cc1a085830b02) (w 0x13c448381970902 0x10bc2ff8a65080a 0x11dc1398429000e 0x1e1b982c706e2)))) (q (q (q (w 0x24f432187f1086d 0x6dc17f83070a8e 0xa6451784f50b56 0x1da425685e50b5a) (w 0x1d343b3874f0ee6 0x1dc43b587550ec6 0xda0dbc4290eba 0x22942c9838585be)) (q (w 0x10a445182250f12 0x103423181b6881b 0x26ac28d848115b6 0xfb41b880071492) (w 0x27441b98477058e 0x1e139842f0bfe 0x6de278847909e5 0x1e0518251000d))) (q (q (w 0xc543fd8a8d1429 0x158453340a38bfe 0x15243b342519012 0x170c24584850c86) (w 0xc1c17f871711de 0x1d7438c82990b56 0xe142d685e50ed6 0x1dc43a684ad146a)) (q (w 0x166435884d50f8e 0x8dc01b427387da 0x16ac38b88ef0b86 0x942163c5ad0bca) (w 0xb1c3b842518a36 0x9cc492848104a2 0x1ac421785ff0ee6 0x279c3b342738b32))))) (q (q (q (q (w 0x15143b485e506ce 0x28c44668771123e 0x9fc29b89a5130a 0x17fc50a846304e6) (w 0x9ce0518599085e 0x8e42b481dd1051 0x26944c28551042e 0xb1e2ff827f0a6e)) (q (w 0x1dcc3a68a350675 0x151401b84630ee2 0xf1416385990d62 0x2adc2be887686e3) (w 0xdc453b83470692 0x27dc21781b70146 0x17fc247890708fa 0xf4404483de868f))) (q (q (w 0x1fdc24583f70a8e 0x8b447b85430693 0x1c5c38a871f11de 0xa6427a85ab05fe) (w 0x1cf43b485e50b5a 0x1dc43b9874d0ece 0x14c4231875d0e9e 0x288424e83470a36)) (q (w 0x11b4247890713ee 0x17fc2cc80a304e6 0x13d41a440a38d62 0x154c40485311136) (w 0x23bc47b82630a86 0x1c5c38a871f0cba 0xa642d582ff0e42 0x1d0c40088cf00d6)))) (q (q (q (w 0xb1c2d6849d0f5a 0x241c4fb8a211132 0x123c3b18429114a 0x17fc1e2846d0ff6) (w 0x1e241128863085e 0x6ea139c8a30d62 0x25744fa848b090a 0x2b9c01b41bb945e)) (q (w 0x1ac43c488a309f2 0x20043df8036858f 0x146c4a98250868f 0x170c396893d0b56) (w 0x1204203803705be 0x10bc2ff89250bae 0x10a43588789044a 0xd2645188a50b5a))) (q (q (w 0x17fc13f8a691131 0x10bc2ff8251085e 0x10bc202880884a3 0x215c1a3889a86e3) (w 0xd9c03f804b1132 0x17fc1b883ad0766 0x1204517404b885e 0x26142038545120e)) (q (w 0x1b9c025827f134a 0x17fc12885ab0e2e 0x229421488a3044a 0x6ea025c349033e) (w 0x186c3738347058e 0x226444d87210e2e 0x14dc29885ab1002 0x10a4452804b0a36)))))) (q (q (q (q (q (w 0x89443182970066 0xfb445186b10f12 0xc54546404b8ec6 0x28c13989ff0096) (w 0xeb2025c0070bfe 0x41c07f851306ca 0x5c1b183ac8147 0x28c572888f0026)) (q (w 0x2b9444741bb8ada 0x4a128c0ff137a 0x9ce0838ad911f2 0xd4c01b82c912c9) (w 0x16ac17584810e2e 0xa640cf82830b6e 0x165c35f807f0bca 0x1acc24e84bb135a))) (q (q (w 0x1af435b83650d9e 0x146c29b85311546 0x17fc0dd825106c6 0x241a0ddc273085e) (w 0x15b41e68ad10966 0x17fc02581bb04e7 0x38c222404b800e 0x54358849506de)) (q (w 0x15141a5833c858f 0xcfc15785110b02 0x26f44e5850f0682 0x33c063803714ce) (w 0x288422283bf00fe 0x273c1b78a1b0976 0x17fc358881f092a 0x165c28282c7085e)))) (q (q (q (w 0x21dc2a7899c867b 0xef418689bb0622 0x299c1a2880c8623 0x1114067833d0a0a) (w 0x16041d1854507ce 0xde4539851107ca 0xdc15781c5137a 0x17fc21789e10622)) (q (w 0x141450d83bf01fe 0xc4415582b1058e 0x286c1df80ff13c2 0xb1c21785ff0a0a) (w 0x70c0518690867b 0x10bc2ff82b10a6e 0x1d1c32e8a808147 0x94c2d589390e42))) (q (q (w 0x17940e281e514e6 0x261c18888c9055e 0x1da40dc89e10752 0x22d450d88c7100e) (w 0x10bc2ff851b0a62 0x94e16380a3006e 0xcec279819d0d41 0xefc2a283e7137a)) (q (w 0x261c464857b14ce 0xef42178a1b118e 0x94c0e18491006e 0x244c16380a30bfe) (w 0x41c07f83be84a7 0x94e163833d04a6 0xb1e3588aa91245 0x15a219ec2831271))))) (q (q (q (q (w 0x1ed44d281c30232 0xac413f8537129e 0x264208cc3bd0bfe 0x1cfc15781e504aa) (w 0x38c40880150232 0x248c4fb84d3062a 0xb1c358881f092a 0x12c1de83c104a6)) (q (w 0x2212003c5ff000e 0x28f2025c0070896 0x38e4e986851592 0x209c392892b093d) (w 0x11fc444812d0432 0x22542ca85e5006e 0x2b3425987fb0ca2 0x224c3ea86a5147a))) (q (q (w 0x46630e87870466 0x245412d80d11181 0x23bc2c0811b04c6 0x1c5c2a2863b0cba) (w 0x1bc2d58a2f0e42 0x223442f87ff0f82 0x222c2cb87410ec2 0xcea068c5e50b5a)) (q (w 0x160401b851b0a8a 0x2254068827f0b06 0x101424085970036 0x39444586b90726) (w 0x21ac328845309d2 0x46421084b902ca 0x67c0b588930c3a 0x38c0ce87870ec2)))) (q (q (q (w 0x192419d40d18bfe 0xd3c37980370ad2 0x16541de83110fca 0x20208cc27f0562) (w 0x4640ef853303ba 0xda040c2b104fe 0x16ac390861b093e 0x16542f280810e4a)) (q (w 0x13a444484bb112a 0x1e1c068842b092a 0x38c0ce819f0ec2 0x224c3ea85ff0096) (w 0x8bc14a4007800e 0x173a025c2dd043e 0x73c48c40818bd6 0x35c27e878f07b2))) (q (q (w 0x1c4414a858f0512 0x186c32e81b90462 0x34638b86e70e42 0xc22071c3d91231) (w 0x297a08cc6170d1a 0x33c28141df8b1a 0x6e437383510e1a 0x77e0ef8290845f)) (q (w 0x8c60dc89331341 0x94e118848112c9 0x27aa12ac2d70e65 0x5d454342638bd2) (w 0xc2611e8550858f 0xcfe0068ae106e9 0xeca1a0c2d70f05 0xd161d885170802)))))))))) (q (q (q (q (w 0x15321a3c3fb12e9 0x1bf4108825d1222 0xf6c1fd866112ea 0x297c2dc85cf08de) (w 0x1cc439d89e511ba 0x16842d685e903d6 0xb5c14282970126 0x3d4529425d85ea)) (q (w 0x124027834481eb 0x2cc11a8096868b 0x120c2e140978172 0x2e616a8aec8167) (w 0x198a11ac67d0e1d 0x24c1948783038e 0xb0a0e3c285052e 0xa42191c4530646))) (q (q (w 0xa144b489e5027a 0x12f444c434985b6 0x17a456a434b8f62 0xbd44c5435185ea) (w 0x5ec2704353850a 0xdd6234875486e3 0x20021c2c46b0ea9 0xdd44014393953a)) (q (w 0x4ce298813286eb 0x159a1d1c0d711fd 0x208a1e6c2e5121a 0xe143ff43d18a62) (w 0xf7e267883e870b 0x2bfa200ca330d25 0x262a206c3c5098a 0xb5421e81870b1a)))) (w 0x10de19384c88853 0xb4e0c080d705a5 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,51177427936563469212387987540404125700),(2,402911604467305548626650698080924291088388),(3,1013416031312355400),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(15,314467903544872230031234244633),(16,140202833797255),(20,128450877253388956818538501),(25,7181353014),(26,6789194545579406041221),(27,52),(29,49187399129987718660769329979488239625),(32,886458763716739102561779728391),(34,130868802688602808906743815),(37,940927521831035346569444827156),(40,14899929223),(41,936859236566360199),(49,126034243265919892595023877),(54,900799098364567561),(55,109960826789897),(57,178283314408939000453610389508),(60,936859236700397701),(64,945824577910353848917839061054),(69,1207024624592855044),(73,1491011),(74,8117504253867792375965),(75,515044717463179285298995593348),(78,38365811920806453636391324482660539411576364630033),(79,61964864567030738534408327),(81,4564074537003383274569059345383556),(87,673467491848248150193405566990),(89,114852675792889671383212092),(92,38688024583651132856049689),(95,1033125767164584837124),(98,130869245478019521155612691),(100,9445746393866841890961),(102,968374535534575763),(104,62644534641841728449704636761982181401),(110,20771337599837721755763337266649415684),(113,4021714505176413519878),(116,11437512784544503373843),(120,14647012062339038109700),(122,963857185367072791),(124,86867257516055),(133,963857191810539654),(134,96718788507646094452449305),(135,3449191),(140,262462633466165444101101944862),(148,123709756268701),(149,986374640124461203),(151,126458199482487),(152,1607818055877165076),(153,1071983719337238694),(159,11363613213309903577117),(160,765085332285368784425711026229),(161,96718788354523707256053781),(164,103914654621847),(167,66498004403236016451911820),(175,2393557084698662332589892580884502),(176,1040449723772100743),(178,14430101654),(179,9445881507354093740240),(183,386578382959305066761281567924922548912145),(185,84625951183758698876117000),(204,58337681405931764137042065),(205,1013431975908974737),(210,140202833838287),(211,13208413748962578186278),(212,13208413752811003355174),(213,15053034108739421585474),(214,11806488233050628382752),(215,11544076420),(216,968363538605678655),(219,1153045214363517088),(221,4564074536701151819665401581699193),(225,9445777913566272692397),(227,3457034754419874204058988976873740450589384729),(229,1013430326641557663),(231,89464348038143194538647559),(234,262460819745340580137078677510),(235,10847144912193109417990),(239,7708078259142072955460352238592020),(240,1148522920622260386),(241,14020102025498287628341),(242,1035923583082487942),(243,1035927981732978822),(245,8782600306696940385536842815414313),(253,569514685130579030131716055190),(258,3914978002217119378890358059499653),(265,140203303641295),(266,311992928758686608703401328670),(270,100615985537171),(271,14020097521899533074492),(272,102266259734690),(274,117656402206806),(275,1072164276793168497290850508841),(278,1032480380771010924905849700397),(279,8458081755155720452243351612596265),(280,126038633730647414276530217),(281,123709488029855),(282,15975452355225274540057),(283,702630265440608280),(287,1941645),(293,108203214755541699262930991),(295,32947139744644019507281964),(296,68010010372119423368839315),(297,1032480683002389265717458804777),(298,38388006850631808950984729),(300,131402243891334),(302,38388006918185803495940137),(303,14610298719827592028177),(304,14905446628855839596585),(305,7748672788608087753610719203393583),(306,2596405940442917323033768846565384),(310,869296994543542434),(311,102266461036706),(312,633883637721715641268445642897),(313,9445746393866640629923),(316,34563497908972608764486671601632772128),(325,316949224417000695054442201096),(329,11363649242107862130708),(332,4686036011203080994878),(333,96718677692073663508422681),(334,316949224417000702751963258902),(336,2810177),(348,31133566376633007601950745),(349,2596462902913688551228468728619046),(351,130870721258093759498174490),(353,1035949974515990728),(354,302093036513242585241462652948),(355,2596462894449547408773557170413588),(357,38690090808141321588875284),(360,1013431975908991133),(361,792374717153412948367394447385),(364,940931148645387679154949308461),(368,122060488827037),(369,869298643609600157),(370,93696104730988573517668377),(371,292184982837694851586086641686),(384,117661166936150),(388,15906472125),(389,84628312646228808489402376),(391,4340735272338113521495435846844448),(392,5192925801595693998430025105727650),(395,7121303503895436451997),(398,860288145685758111),(400,1148522919883980959),(401,9445881510103007027400),(404,11363757328498919055401),(406,1328620168083259436),(408,160950945671151468505186172948),(411,1071986468787331217),(412,96718788498638893922623505),(413,314474553374993096960435986461),(414,8301971688004395319432),(415,981897979001733253),(416,11363757335096324431892),(417,34894779011852227190011069044398328064087014342687),(418,70126220915305778919956615),(419,274854729019137891185208082478),(420,7708078258839841491549495354630173),(421,1013432518416449566),(424,314474553264073912597447180310),(425,316951035850177090650483458068),(427,2150190453584585897409895756611588),(428,2596440602764017399259205999001622),(430,4686035998006323879967),(431,7646782895130054670844387771531317),(432,1013431426019033128),(433,887298196832829572),(434,896305396087570564),(436,107599010100150317097787465),(438,1459208065542299652),(440,871548476862227120910103732241),(442,123156577591336),(443,990906826919846020),(448,12027664488512367419398),(450,109962438058024),(451,8560226112736668975239),(454,1040455222470705287),(455,1148545463832207567),(456,127008022642823),(457,117659019452456),(458,3992317995167336863692809822423279568167936070),(459,1035945575865442438),(462,21103644608692608973194863281422131204),(465,316950433453500777974970163225),(468,1049465171444154505),(469,140203236507841),(477,15053020595190753755202),(479,923326993851793540),(481,126035018231857714532098067),(483,108203399286036679835312166),(484,8523364146487838040226),(485,1387177408666705956),(486,309520675420667692544063414297),(488,1148544913673625776),(489,38387859353240413409640479),(495,9445881501853313941663),(496,386275075653482078867013492765),(498,1153052362061488304),(500,1148541614937571529),(503,108203214755541699263078479),(504,14093884498194371059791),(505,1153045214363123871),(506,2150170653798176453410861072367660),(507,14020102025499227299909),(510,130568047225458517709733902),(512,97021019962582740987789374),(513,7261734054629726861080875672330310),(517,38388007003775639375847484),(518,1148544363515273416),(519,1153045214564941905),(522,126035128835749417312296977),(524,262470492148165809933201719312),(525,1148524020670759033),(527,8560329695528098078856),(529,1013429776952729720),(532,316950432567881425899734933524),(534,1013432525396369528),(536,8560302670631463428232),(539,1153061707037728927),(540,115457138711704185628008527),(549,13422764119),(560,13422485529),(568,316949223900316227203116556317),(571,8301940162809554083973),(573,11437553318590417379350),(593,1013428127618293917),(612,1153061707037786271),(616,89464237222577361335427080),(625,9445795942808457650352),(630,1153045214564720797),(639,13134550211474074664996),(640,13134568223121590222872),(646,3992006273587599942543473592109929952285392934),(649,7932987261437885997188),(652,11437661434119002185778),(668,128108541313065),(670,4095636594410358423596),(671,2596462902913688551228471345864751),(672,114852675792889671651434541),(673,14093884498194371297374),(678,1639370194458083372),(680,15906472108),(685,21104030033899525819814915468903825468),(686,9408852910117939150934),(690,140754602672303),(691,11363757329598631878681),(692,1144045712428351662),(694,123709488226505),(695,1148546011037573282),(700,1148541613997547677),(701,633902075611568394063201288385),(709,123709890871416),(712,11363568183911840456729),(723,314463066328920223972717699092),(728,93091014645392451370721300),(729,115457138711701986202050622),(730,115457138711701986000461855),(732,14093884498192558989367),(745,14093889002892771967038),(746,7933018794881413316728),(749,140754603008190),(759,1008926177124515936),(763,11363649248705133256724),(769,1751936540138848260),(770,11437553313091718209561),(771,140202833797318),(772,1787965337157812228),(773,38388006895662307666550809),(774,1823994134176776196),(775,1842008532686258180),(776,38388006873149807557795872),(777,1751958533056086060),(778,126035239624308496091488276),(779,1769972931565568044),(780,3514653),(781,3547445),(782,123709488201863),(783,126941712344346214680379418),(784,38690312250158638896160815),(787,3318029),(788,3481873),(789,3547409),(790,262472305979671133941301526556),(791,4807240592208833571637136569114649),(794,3449113),(796,3514649),(797,3547417),(798,3318043),(799,3416349),(800,131403989049519),(801,262470492037476332793191841836),(802,3547421),(803,3383583),(806,3547423),(808,122060220588179),(812,8043685748527271575685),(813,3481897),(814,3547433),(815,14499618272979467206722),(816,14942340130748496445506),(817,1783483730447679532),(818,940942028977764200924332826669),(819,1819512527466643500),(820,1842030525603495980),(823,3350833),(825,1040445876622377156),(826,38388006895661207014055961),(829,262470492037476336092465086468),(830,3547447),(832,316951038063939501882960240665),(834,140752589529248),(835,119860593524836),(836,1787978535861379090),(837,15385134061506068627506),(839,140203236450505),(840,869295895434592406),(846,3547457),(847,3252549),(849,3252551),(852,3318087),(853,2596462903820825655790716823265305),(855,3481929),(856,123708548587677),(858,14610298737421724516418),(859,80273342496868),(860,900800198816596040),(861,864771401797632064),(862,80273342496892),(863,1143994578694602878),(864,127008492937417),(866,963850593599782998),(867,819735405523927094),(868,93696104915636158239940630),(869,89464348029142593159110694),(870,9445881511201511907504),(871,1035908187637710950),(872,1648378493358686257),(873,314474553264218049226603929629),(875,2150173131189928875084353894891550),(877,80273342496792),(879,3514721),(880,1008886589873487968),(882,31133566345106709893292054),(883,3416421),(884,3449189),(885,3481957),(886,32038895664264827327799312),(887,3383655),(889,12685009052),(890,3481959),(892,15033172055),(893,13208364209366676987945),(896,89618586804285),(897,1148544913472233662),(899,68010121102126211715899494),(900,14093884498192089227295),(901,15237560108916392214578),(903,11437553313092724842521),(905,14020097521897922011165),(908,38388007003783337031303228),(909,115457138711705835902189630),(913,85766269542453),(916,129359785628248726321930260),(917,14093889002891697963059),(919,8080520668986331078804),(922,119860593524856),(927,9408879921819226218658),(932,89464532510089730620424200),(936,126451958226985),(939,8043748803320638677191),(943,38388007003766291043885087),(950,15089733919010300411908),(955,7416248718502241697832),(956,1044949476249731207),(958,963856087936049173),(961,1387141674270367764),(962,8486502191234996043910),(968,314473343821745462803484106781),(969,1153061707239137463),(973,118210788761747),(974,59489565169092874325779411905010057288),(976,262470492037476336092465086485),(979,100616455241791),(980,711649014467035166),(987,126035239624308496091488292),(991,13134545706772720951337),(993,96718751605150746973282329),(994,1153061708313141455),(995,869283245211238424),(996,1153061707843379407),(998,316949224417000704401700519968),(999,117659958976631),(1000,139646634762305),(1001,14362787959),(1005,316951035850177090650483589142),(1007,4686036011203483729982),(1008,126454776930409),(1009,38388007003775639509983263),(1011,1153045214564720785),(1012,1459208065542299657),(1013,1153045214430683343),(1014,1040455223679312073),(1016,2150128559605231334346751075393563),(1018,1035914783834841118),(1019,314470321470415540720478142508),(1022,14647012049144898576388),(1026,8302025738900263403679),(1028,1153052362061512908),(1032,10470203527),(1033,117661166936089),(1034,14362935321),(1035,126452159684713),(1036,8322490455),(1037,14020592970635504754809),(1038,5829873724570430832665),(1039,1153045214564819145),(1040,968380035106267295),(1045,15033401465),(1047,108205022599511867673821254),(1048,26296534923593984560586772),(1054,9445795929614452318384),(1060,4259616578594857141790073091914923799635935276),(1067,127007486189734),(1072,140203236532443),(1074,108202698242201285109932073),(1076,140202162643145),(1077,127008694264015),(1078,1004420928095117432),(1080,981897982156210240),(1081,1144037465621373086),(1082,1144034165945630846),(1083,106115355779234),(1085,80273342496888),(1086,1148544911525945506),(1087,11363487112521276694548),(1088,8301904129064732737693),(1089,999917328266420359),(1095,8043748802220925706402),(1102,8322490465),(1103,9408911456361258516642),(1115,9408668240540165521570),(1116,981897982156128310),(1121,119860593524860),(1127,117659019321430),(1128,1148544911861424294),(1129,1148549311518875838),(1130,9408879932814342496418),(1135,115457138711705835902058558),(1136,115457138711705834291126303),(1137,113945944534689999508381741),(1138,118210990170247),(1139,3383639),(1140,933442456770242035414397665302),(1141,3383607),(1142,14093884498192760234015),(1143,3416445),(1144,115154907121677145612091424),(1145,11437512784544503603222),(1146,14020102025497213894715),(1147,3383679),(1148,1013428127551529110),(1149,11363757328498918924313),(1150,108203214782563847118823494),(1152,725145517147291678),(1153,316950433490412286019061121056),(1154,96718788228420167501291537),(1155,1153045214564942025),(1156,115457101795697489711996990),(1157,1153061706769375391),(1158,2548021),(1159,833201119059836952),(1161,127008023060630),(1162,14020102025497213886493),(1163,1144040757646008425),(1164,2804229396311583113222),(1165,8117414157133750182035),(1166,1035951067718557792),(1167,72241878047169870420320452),(1168,3456759802610970293228846808983953707041439748),(1169,123708817088660),(1171,1387138925356941332),(1172,7933005284632488460420),(1174,968361341193584760),(1175,17046626391),(1176,1044947826982305928),(1177,3416373),(1178,107602884456835000595554345),(1179,112713432014995),(1181,14020102025497415475260),(1182,3449209),(1183,968374535333118072),(1184,115457138711704186634248239),(1185,1153035865628205165),(1186,2576128490155799620174094440783916),(1187,59488916131983744046680402108340305926),(1188,571989053461475867698830393368),(1189,118210789040287),(1190,8781695137908314874032),(1192,5172559208745083154613084496306308),(1194,36572293687334791498874900),(1195,101166009729078),(1196,1040445326731427912),(1197,316950433490362739825284718617),(1198,13134568225872583925796),(1199,316950433490340225675639947284),(1200,59488916131983744046680402108340305943),(1201,112713432014996),(1202,1032480683002375749970774368297),(1203,86867928686625),(1204,314474552821352054828417941533),(1205,38388006873149807692054560),(1206,1337602078234935316),(1207,127557107785864),(1208,119860593524760),(1209,107598382910851810972803117),(1211,316951037953259041289128001574),(1212,9445746393866707402911),(1213,1010196854899879905402200621122),(1214,1387141674270367780),(1215,9371954918371362455710),(1216,11437512784544503603238),(1217,3456780220052196516919280683034774613589639172),(1219,139653412757623),(1220,13422755937),(1221,316932297389292598356305248276),(1222,981897982155915292),(1223,11400231966485950660616),(1224,1153061708312879287),(1225,140203236532446),(1226,49185776757595423351162303276212625433),(1227,62870636653085369849487502),(1228,20771337599841348607198328976205774877),(1229,316932297389292598356305281056),(1231,8302025743298779676831),(1233,96718788498638894392385561),(1234,9445804946159153053865),(1235,316932297389292599456018202644),(1236,8301940165559205372040),(1237,990906280721301637),(1239,6752283041383941660822),(1240,1144019871287582878),(1242,125732639139953822296227878),(1243,13171551798108588179516),(1244,123709488226502),(1245,869299743725289634),(1246,118210789040275),(1247,140202431144086),(1248,1148541614467588279),(1249,15906611372),(1250,117656066662425),(1251,109413756493959),(1252,2150190453584401461496005454520324),(1253,1044958822098567304),(1254,115457138711705833821364255),(1255,1153045213423935648),(1256,123708548292741),(1257,1153045214095073440),(1259,108206203191132585085149222),(1260,11437445230550093045801),(1261,1035937873579024425),(1262,140754603008222),(1263,314474553374754377039704432662),(1264,140202833797270),(1266,14020097521897586565180),(1267,38690090871218107872747588),(1268,114852675792889671047356461),(1270,824246153117728888),(1271,108203214755541699464142895),(1273,1040449725382860933),(1275,1013430875927879839),(1276,285858029665093445140570692476059773077381537992261676),(1277,108203214755541699463929863),(1280,22972247214602081519443974),(1281,1035937327917416615),(1282,7379346187416942944281),(1283,968378385771577503),(1284,945824880326280696910983061566),(1285,93696104699460626340372505),(1286,126035239624308495621701677),(1287,945824880326280696908633989159),(1288,269902968788186869195566759980),(1289,1148541615004549240),(1291,999917327058239608),(1292,118210789040263),(1293,118210990366855),(1294,112713432350856),(1295,1148536115969450104),(1296,123709823656081),(1297,732917933985560745725237952520),(1298,7047228262037322530910),(1299,97021019962581091720347710),(1300,13422567449),(1301,1040449725382860936),(1302,119860794826872),(1304,1153048512093036720),(1306,92367097765912),(1307,140202162446495),(1308,574474001627504476472174985352),(1309,15532302638996890222600),(1312,2596462894449547417784606192304148),(1313,123708816654469),(1314,11363757329598631878676),(1315,118211393167519),(1316,1044949476249747589),(1317,7674750867053080666247),(1318,923348437818286213),(1319,115457138711705835902189662),(1320,13208945173718607781929),(1322,2596457950851595102688000470147101),(1323,9445746393866908999839),(1324,51512757381011095783039947850805223449),(1325,126451891085411),(1326,140202431144134),(1327,114852675792889672121196597),(1328,9445746389468392456351),(1329,4259616578595100572799207846935554309153456159),(1330,1035950524204638342),(1331,126455112474729),(1333,1035946125218201734),(1334,126451958226968),(1335,65894058146376852752597022),(1336,9445602264933595545775),(1339,9445795942809799827632),(1340,1153045214564786336),(1341,51177428023221085793878941840464576518),(1342,8053858391),(1343,96718788228421267818274845),(1345,120959769223301),(1346,8744801627218759721126),(1348,1387141674538803220),(1349,1013431976714641568),(1350,1153061707440578750),(1351,123159664599126),(1352,123153423196184),(1353,1873567821851443304),(1354,707147064107106424),(1355,8191345273908451582099),(1356,11363649245956488470569),(1357,93997782959210404992327709),(1360,105561237151808),(1361,8191322731717166416004),(1362,100063679012918),(1364,85772041625732),(1366,13135149190224514719780),(1367,8265123243003834048608),(1368,1365185175439622160390),(1369,316949223900293706456066400275),(1370,119860794826885),(1372,8227819882754733834302),(1373,4685909879623765975069),(1374,269902968640626434001976442908),(1375,77677948490713112473149460),(1376,1035942826683719814),(1377,306291186820306705427460282050743223779383),(1380,1153045214363574432),(1381,69521536649080876564021382),(1382,8486515704233505390726),(1384,123709890871459),(1385,968380035039019167),(1388,123709756727431),(1390,120410952949910),(1391,9445777913566272553133),(1392,121509860581509),(1394,123709756727446),(1395,11363757328497979400217),(1396,1040455223410761924),(1397,1013431975908999325),(1400,38388006873149807557607455),(1403,999917325649174660),(1406,10330847735215691055112),(1411,968375087236694163),(1415,13208620924441176350790),(1416,123708817023136),(1417,3992006273587599942546798654649728043707744300)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2517491,get4 s2517491 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2517491 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x263446182db10e1 0x10f606389e085b7 0x1b12248c1b50529 0x1d8a080c10101f6) (w 0x256a24cc00708d6 0x273c2ae449f8b5a 0x13962fe84ed033a 0x140e009800d14dd)) (q (w 0x1c4a1e3c587078d 0x143e2f3848911e2 0x77a288ca831529 0x1ec20efc93311de) (w 0x277c076878d0946 0x179417a87670172 0x127434087668173 0x17fc52b84e90f62))) (q (q (w 0x2e62f280b910a2 0x20e228bc4bb07d1 0x22ec01b86510172 0x20e405c80368ac3) (w 0x145c45f88bd1176 0xa04533456b885e 0xb5c0d083d304f2 0x1adc17c803713a2)) (q (w 0x15ac1198a1b0f62 0x5ac45e88510ac2 0x13ac45d89870bfe 0x22fc21786c1120e) (w 0xb1c53645618a2e 0xbe416b856b8532 0x179441c800710a2 0x2ba406788bb0172)))) (q (q (q (w 0xdbc49188bd006e 0x12e4259834b0d0e 0x111c45f8561093a 0x2e628b842f0732) (w 0x114410181f90559 0x154c1da83ad0afe 0x1e7c2e6836f0a6e 0x151412988f70a06)) (q (w 0x1c6438b871505f2 0x127416b85ab0532 0x7e62f285950b5a 0xc4101c0df077d) (w 0x151424283eb0f02 0x17942ca87190c2a 0x80a156c0cf0f96 0x145c42e42039506))) (q (q (w 0x146c2a285970676 0xe241da83eb10a6 0x10944d5802b0062 0x216c1b78859006e) (w 0x248c3e582030f02 0x71428645619436 0x152415782ad0dde 0xbac17f87170e2a)) (q (w 0x147414c85ab0676 0x21744c388530bca 0x10f424e83790712 0xefc328879b018e) (w 0x80c3c082df0ac2 0x21643e587a510b6 0x286c1198851108e 0xdc4918425079e))))) (q (q (q (q (w 0xe6400342ad86de 0x71411889b4887b 0xc4440582af0a42 0x13d42ce85ff0146) (w 0xb7c21e88bb118a 0x244e08037084a 0xe241bc80c7002a 0x235a051c9230f36)) (q (w 0xe64051850d800e 0x28c00388d88147 0x1e52051c9c10732 0xe6449b80a3000e) (w 0x21ec4e887948147 0x158650d8399000e 0xe6400389c111b1 0x14361cc850c8afb))) (q (q (w 0x3432b83111445 0x114403581b90462 0x1d2c405851b0966 0x288423b89cb09d2) (w 0x15b41c4842f0bfe 0x22ec3f7857d0b92 0x158401b82df0ede 0xdcc222802b0a1a)) (q (w 0xc4650d843d10f6 0x21ec188842f1355 0x942188ca1b087a 0x28e18880150146) (w 0x1ee43b785e9058d 0x7e2188c8d911ae 0x8cc223834b0fea 0x15aa0fcc4b30ada)))) (q (q (q (w 0x7e624e81f905f2 0xbac3778b0f055d 0x5c42d587cd0e2a 0x22fc3de88c9122e) (w 0x1dc21a5c9870f32 0xd2c0fc87bb058e 0x33c39183110fa2 0x109449182ad126e)) (q (w 0x127425d83790712 0x19444de80ff04a2 0x28c1198015006e 0x1e4428b88da84a3) (w 0x1e5c1c48171102e 0x1af43dd82031356 0x94450d82330fe6 0xab401b8923084a))) (q (q (w 0x77c38b434b8146 0x245c4c385450b56 0x26ac018838907d6 0xdc16b80cf0d7e) (w 0x13a221ec5f306de 0x7e41da83eb0aea 0xb5c067802b0062 0x10f42f9836f006e)) (q (w 0x28c15685170696 0x286c12884251246 0x1d4c0ba83d283f3 0x7e41df87a90fc2) (w 0x10f401b82d70466 0x28c15685170696 0x286c12884251246 0xd2e1b78ae883f3)))))) (q (q (q (q (q (w 0x1dbc1f585450d55 0x21ec2f485ad0062 0x7e446c88d70f72 0xab401b85170696) (w 0x8cc212836f1246 0x7e612880a31436 0xed40d085770169 0x29421784e909d6)) (q (w 0xac018812d0436 0x3422284b308fe 0x286c11989d106e6 0x7e412880a30ada) (w 0x12743808aa28437 0xbe428e829907a6 0x21ec36d86bd02ea 0x1b3c35d85170d7e))) (q (q (w 0x8cc10d86b70f52 0x28e12880a31436 0x28c28287ed0e0d 0x214a051c56d03f2) (w 0x23242ff816b06a2 0x10bc28b890709d6 0x20ec25988c50b36 0x39446380a30fda)) (q (w 0x1fb42598457006e 0xb5c358885283f3 0x24cc52287830f1e 0x65c4cf421b8cfe) (w 0x11ec18288530f66 0x1f8a128c59b11e6 0x12f43d9870f14da 0x9440728457093a)))) (q (q (q (w 0x1094051883b0436 0x248c0678037118e 0x86c28b88c88437 0x15b40fc87068437) (w 0x7e410d88c483f3 0x7e60fc836f15d2 0x86e1c58a4b08b1 0x1f8c16582df0ee9)) (q (w 0x1bd458942518bca 0x1a0c0de81230242 0x3b40b6895502be 0x1dc43cb83050e1e) (w 0x14742cb82510f76 0x7145424251850a 0x9fc50583950af6 0x23ac37786eb0a6e))) (q (q (w 0x19c433b880f0bfe 0xf842b386e510ba 0x1dcc3de879901da 0x1414142825111b6) (w 0x1fe2128c51d0b2e 0x3442ff857b0a6e 0xb7c2d5882d0a8a 0x17940b687910676)) (q (w 0x21143bf87590f46 0x24c1cc82511086 0x34628e85970a0a 0x1b1c35f8ac30d79) (w 0x248c0518a8301be 0x145c212836f0436 0x9460fc80b90a3a 0xab622c89ab1551))))) (q (q (q (q (w 0xc41da857507d5 0x115c018caa90056 0xde406884bd103e 0xf3c1de80a3055a) (w 0x2e428b80cf006e 0x7e4491842506de 0x94408484568173 0x28c05c84a301be)) (q (w 0x248c212836f0436 0x1ee44fb88588173 0x23ac47b870f0b72 0x1e5414288fb0ce2) (w 0x1dbc46c88410a22 0xdc05180b911ae 0x10941b7821b0a2e 0x128c01840b99246))) (q (q (w 0x207c22b80c70212 0x248c10d80b9093a 0xc6051842506de 0x2aa40b1847f0019) (w 0x2a2c018856d08ae 0x2b943ab84588173 0x3462b6861d0212 0x5a10dc0310146)) (q (w 0xc406388f915ca 0x86c25e80b884a3 0x10bc25140b984a2 0x2e406f80d181a2) (w 0x5a05cc0310146 0x34210dca970966 0xc42b6821b0146 0x9cc06b8abe81a3)))) (q (q (q (w 0x6428e82df0ea6 0x1b1c43d86bd06c6 0xdcc0fc80a30d6e 0x2e430e8037088a) (w 0x11fa00cc0d10062 0x5c25984570196 0x66018856d0032 0xb7c2d586150e2d)) (q (w 0x243447d403181ae 0xd0a051c2850e1e 0x223c4dc40b98b5a 0x12542478017002a) (w 0x181428140d18032 0x22e452b8971039a 0x170c16d81bb0bfe 0x1c8438b867d11de))) (q (q (w 0x16b42f283610b56 0xeb443a851b0a6e 0x165c1b283630c0e 0x4c568800d1186) (w 0x10bc2b6858b0e0e 0x123c24a849701a2 0x25ca00cc0190902 0x13142ec40d18456)) (q (w 0x7bc115821e8377 0x12c20f7c1b505ba 0x174423986890db2 0x1a0fcc8f70e16) (w 0x6d43a4421b88be 0x297c1ed854c836b 0x29c2128c2d70b86 0xbd415d42738bf6))))))) (q (q (q (q (q (q (w 0x34c07142ad839a 0x147427e892709fe 0x5fc04640e389ea 0xfbc1fc80b1015a) (w 0x1ab4133879d076e 0x1824307866d0c4a 0x1d0c36280bd0c1a 0x15403d807d00ee)) (q (w 0x6cc0de81bf0412 0xe6429b803701c6 0x7140e881d30602 0x1b9c37781a911fa) (w 0x1c5c38a861b0c56 0x147427a85ab0e42 0x20d43e7822510c6 0x213413f81e90ec6))) (q (q (w 0x22642af889b0aa6 0x11a44d28896811b 0x9fc04687631026 0x2bf2046c84d0bf6) (w 0x3d4491805502da 0x130c2ae83af0f5a 0x29640d385df06f2 0xd9c33e863b0dde)) (q (w 0x279c3c487210e2a 0x226c27285ab039a 0x11a429888971132 0x160428d85451026) (w 0x1f3c11285fb0b06 0x2b64008763106a 0x204c234842f112d 0x1c742d540f58ec6)))) (q (q (q (w 0x233c44d89950cb6 0x1f3c11287d910fa 0x16aa0d3c801106a 0x1bec44c41a9844a) (w 0x233c0d487150dde 0x2b446a85531136 0x204c23480f5112e 0x200441a87cf0fb2)) (q (w 0x21340468763034e 0x213424c8a8e811b 0x1852046c8a1011a 0x10a2056c2df0912) (w 0x1e4c41b40f58bea 0x6a62f3849e834f 0xe1a0d9c1550235 0x1de2133c013083a))) (q (q (w 0x1d8a133c267084e 0x179445942bb9522 0x17c446d42db9162 0x228216dc2db0bd6) (w 0x17ec2b2430194fa 0xd2e2178aea8687 0xd8625484af0c59 0xe121b1c19509d5)) (q (w 0x2a321c2c3930032 0xe141ba43878bf2 0xe1625285b486eb 0x7521bac3751015) (w 0x12bc1dd40438086 0x9041e341d58952 0x23ca120c59d1282 0x1cd201fc981007e))))) (q (q (q (q (w 0x283c4c0438b8966 0xc0c2d088eb11ee 0x248c0e589708607 0x11943b04393900a) (w 0x12b422b8762872b 0x1dbc51a8299093a 0x1dcc17582b10546 0x1dc4189874f062a)) (q (w 0xefe55c84568547 0x1dc418a8a250ee5 0x1fc414382be878f 0x13d42ab83690c86) (w 0x23dc37487690b9e 0x1cc4393872d10d6 0x120424785c312e2 0xbc16f8a43088a))) (q (q (w 0x9b41028037006a 0xc34175876b0eba 0x26ec11183130e9e 0x165415185ad0ea6) (w 0x1dc418a87730bca 0x1d9c00c87610a52 0x13a440d8580805f 0x1b442688036806b)) (q (w 0x1c1401a8ac10a0a 0x1cf403784150cc2 0x197447788770fce 0x1f7c39087170aa6) (w 0x1d3401783750b56 0x12bc254845309da 0xa9436d83c7093a 0x14a41df80ff020e)))) (q (q (q (w 0x1d4c3ae80190ec2 0x1d3c18682eb0ed6 0x17942ca87670626 0xbe3b883150ee6) (w 0xbe017821b0ec5 0x7743b08b071291 0xd63b38a6d0a52 0x2c1c36d807b0409)) (q (w 0x275c3b442058ea6 0x71415281dd08b2 0x11943b08a1b040a 0x9b422d8763006a) (w 0xa8c3b38753061a 0x129446f8739021e 0xc4c3a7802f0eca 0x16543b885e505d6))) (q (q (w 0xa6201ac3150ee6 0x1d942528035146a 0x1dcc175876f005e 0x1dc4189874f062a) (w 0xd622d876e805f 0xd4102c5ff0ec9 0x1d942528298806b 0x29b43b187610032)) (q (w 0xbc17580350ede 0x1dcc189874f0ee2 0x1194102421b862a 0xbc3b7821b040b) (w 0x4cc2b883ac8437 0xf241c482a50a62 0x86c10287611226 0xbc01a87630ede)))))) (q (q (q (q (q (w 0xb5c01b402f8ea6 0x1d6c2f985c3006b 0x29b2099c5ad005e 0xd43ad42058a0a) (w 0x9a42d880368437 0x19bc31681850286 0xf6c0d58a1109b2 0x86c3e687190666)) (q (w 0xb642aa813308de 0x186c47787df0aae 0x16ac39087170d3a 0x1dac3ae82050532) (w 0xbc3ad85f305d6 0xda099c5950b5a 0x17cc3ae85ab06be 0x1cf20a1c5950eb6))) (q (q (w 0x10bc057857f0502 0x28d43b08417052a 0x13dc3b2862d0d86 0x284426b865f0a52) (w 0x279449d854507b6 0x23bc314890914be 0x1a4c34a869911ee 0x91412685590666)) (q (w 0x17cc3b5875d0422 0x154c16b851b0b5a 0x6ae27b8766815f 0x240c3988137057d) (w 0xf2c43f81ab14be 0x4de16b85f3050e 0x279412884f7027d 0x1a74477833514be)))) (q (q (q (w 0x1bfc484873b0e6e 0x4dc29e866907f6 0xb5c2d685f30ed6 0x14a43b041378282) (w 0x1d941a5821b8ece 0x23dc484849d09b6 0x297c481872702d6 0xb5c2d685f30356)) (q (w 0xcd426e848c849b 0x1cec39b869d0f6e 0xee41fd86d51212 0xf2c29e8669076e) (w 0x1dac09b874d049a 0x50405782d70b5a 0x1ba428041378be6 0xccc16c822b0e5a))) (q (q (w 0xf6c1fd862c8457 0x1edc4848a5f1276 0x1a4c34a88f711de 0x125c22283670456) (w 0x17cc3b5875d0e9a 0x8ae3b282d70b5a 0x121424583471211 0x5c43498af111ee)) (q (w 0xb5c2d685f314fe 0x163c067822a84a3 0x1d34126828f052a 0xc743a7835d04a2) (w 0x1d4c05781370446 0xdc0a082d70ed6 0x1d74017875b0286 0x532057c13305d6))))) (q (q (q (q (w 0x25c4195847d0582 0x66c2bf840704ae 0x1cf40a784350122 0x1d6c0a881791362) (w 0x10bc1c9409182d6 0x1d3c11987630896 0x1d94067874d0122 0x120426e8295027e)) (q (w 0x96c0b585450356 0xccc19a8a5f13ca 0x1cec39b869d11de 0xb5c0a080af0b9e) (w 0x4cc0a1851b006e 0xbc3ad85f305d6 0x2462ca85ad0b92 0x1d841e883890575))) (q (q (w 0x14a40ee826f11a2 0x29b43a98767146a 0x2be0488773063e 0x1f12099c5f314a9) (w 0x2ec02380a504b2 0x10d42fc808f132e 0x5e412d87650e7a 0x1f34199816b12ce)) (q (w 0x17cc2d587210d3a 0x4de3a781330e9a 0x2bc3b48597006a 0xc9c192875303c2) (w 0x1d6c17580910ee6 0x12ec4ee4035805e 0x11943b2813f8bf2 0x16643b1868f0ec2)))) (q (q (q (w 0xd401b82d7026e 0xc9c19281e1015e 0xbac3a980910ee6 0xd7a01ac02f0eb6) (w 0x14b4129409185ea 0x4de04688a4815f 0xdd20a0c20f06e9 0x1f8c3cc414384fe)) (q (w 0x89a0a6c7750efe 0x25b4268414f8dde 0x12242e3419b8372 0x82c1ba41ab85be) (w 0x83e23587648417 0x132c1d54223915e 0x88e1118886844f 0x6ec11385ef0e7e))) (q (q (w 0x89e3ee85fb0abe 0x89e11386f9112d 0x8ae4538529110d 0x93626684c70bdd) (w 0x2fa01dc03b0515 0x5c43a74025804a 0x20743a640bf8302 0x5f43ba40bf817e)) (q (w 0x62c3a2417d830e 0x6343b241878e7a 0x5d43b7418d8312 0x6043b742518f72) (w 0xfdc4f342578f2a 0x6444a426d8a8e 0x11a4235826f9166 0x59e2fc816684ff)))))))) (q (q (q (q (q (q (q (w 0xdd2145c46310f5 0x12ec2ae428f8a6e 0x40608281008547 0x61a126c4bd0499) (w 0x166c4794187831a 0x27e0c7809e831b 0xcf2070c0e1067d 0xc64139418f886a)) (q (w 0xa9618c834284e7 0x20215dc0191599 0x166c01f40818b2a 0x93e29d824e807f) (w 0x23a215fc5570a7d 0xd6c33d42c18b4a 0xc661ad87a085b3 0x1c6218fc5950675))) (q (q (w 0x4d41f043258b2a 0xcce2cd83cc8657 0x9020b8c1710f21 0xb5c0ef4241848a) (w 0x9162d686aa83bf 0x98a19dc5870805 0x165413c42638b5a 0x8be117825284f3)) (q (w 0xdd213ac27506e9 0x7041ba427784ee 0x9f613e83748383 0xdd219ec53306e9) (w 0xac41ba433f8a6a 0xa0614083748563 0xdd20fbc1f706e9 0x1dc1ba407d80fa)))) (q (q (q (w 0x7fe0ff837480ef 0xdd20ecc1d906e9 0x1ec1ba41dd83ba 0x7f60fe837480f7) (w 0xdd2100c20106e9 0x81c1ba41db83b6 0x8361068374840f 0x792104c20906e9)) (q (w 0x7a403f41e583d2 0x7a60f482b480ff 0x27e205cc59d0171 0x6d410f42b58a76) (w 0x50c106434385ba 0x155c1258080868f 0x2062ca88f70dde 0x6435c846b10f5))) (q (q (w 0xd944a5434b8db6 0x18440d887a90d8e 0x6c635e896b15e2 0xd2c370846910f5) (w 0x1994376434b8db6 0xb8a1adc1f503e2 0xa9c1a6836583b2 0xac4082831312ae)) (q (w 0xa2c36d4375852e 0xd52145c34b0d8a 0xeae0a183938562 0xa040ee833d0411) (w 0xee62358770876f 0xb41008b070695 0x8061dc8892805b 0x23f21a3c2b1068d))))) (q (q (q (q (w 0xb5c18843bf8aaa 0x12e41c5431191ae 0x2ec02380b68717 0x2ee06f828a808f) (w 0xf1e247849512e1 0xf260ed8107054d 0x7ee22c816503f5 0x16340aa81570ba1)) (q (w 0xa4a0aac291028a 0x6d40f889c91402 0xd9c1ec83af00aa 0x1b9c0e7893512ba) (w 0x1c8438b865d0c36 0x22a41cc88ab10ce 0x6d645381b9123a 0x6d40e7c2db0b55))) (q (q (w 0x27cc524891d051e 0x26f4083828b0036 0x73a083c5950b92 0x6d647587150a56) (w 0x127445882db11c1 0x1c3c33e873b08a6 0x20dc3b285c90f5e 0x22a4372828e839f)) (q (w 0x40c14589f31492 0x41c41b81cf01fa 0x40e3b288a701ca 0x73e00f82f50571) (w 0x1b02081c10308b1 0x1ebc0818427049a 0x17242ca81b50e1e 0x229c3b281cf1152)))) (q (q (q (w 0x229c0e788a90712 0x2ec22241038eca 0x31c22240bb9436 0x1ec2f786e108f2) (w 0xec4213841d00ee 0x29742f741b5875a 0x1a040e7c8b310d2 0x144c12688370f5e)) (q (w 0x12740da837306de 0x16a448986c10712 0x1f7428d852b123a 0x221c4538463112e) (w 0x73a15cc46908d6 0x93441b87af0fc6 0x1f741b9836f0a26 0x1b0424e83891226))) (q (q (w 0xac23c8444839f 0x10cc024807f0bde 0xec40da8427083a 0x1b041c481cf075a) (w 0xa3a03fc5311226 0x1c5c16f83b104a6 0x22c42d5878b0056 0x11e416d8a83088a)) (q (w 0xae01b88a7098a 0x6e4072898f15cd 0x22c41d480d702fe 0x1e2c02a807b0e8a) (w 0x38432c8a4d1492 0xdc45385ef156a 0x73c0158452839f 0x118c44b846b110e)))))) (q (q (q (q (q (w 0xae23488a90b2e 0x20dc3d780ed0dc9 0x213a0e7ca1b11ca 0x178c16d85f31322) (w 0x23f42d588370aa6 0x8c4378871710ca 0x1e6c3c5837905be 0xdc0e786e101be)) (q (w 0x22a427a85970882 0x118c44b88b100fe 0x11a42358887114e 0xd9e18a8392839f) (w 0x178c2f9884f0286 0x6f4124832c8727 0x142c47e8961050e 0x1bbc08d88fb15ce))) (q (q (w 0x1c8438a863b0c36 0x1f40d183930b56 0x109c0b683b500aa 0x26fc267888f0f5e) (w 0x111406788ab0fba 0x1fc45484f50b2e 0x225c01b88b10572 0x11ac44388a708c6)) (q (w 0xde4234878b106e 0xabc377882e865b 0xa642d582eb0e2a 0xde419688b305b6) (w 0x31c328879b093a 0x165c22286e10176 0xae403f88a909ea 0x118c44b80371162)))) (q (q (q (w 0x20dc2358887114e 0xa1c3fb40c788d2 0x1bbc23688fb11fa 0x1c5455a83790c36) (w 0xed41d888a90e42 0x1fc2d585470a92 0x31c15c831f00f6 0xa3c4538867006e)) (q (w 0x11ac44388371436 0x16542318469112e 0xdc15c8030865b 0xcb62ca832d0902) (w 0x223c23e84430199 0x144c22b86e108b2 0x286c3ee837306de 0x22cc16d832c8727))) (q (q (w 0x221c41b83931162 0x11a4231889708d6 0x227c10c812c865b 0x23f4262855308fe) (w 0xac1da8379156a 0x1bbc063800900f6 0x16ac01887150902 0xae403f88a90b2e)) (q (w 0x20dc50d8a37006e 0x4d414788a70fba 0x221c231889710d2 0xe8a018c46908d6) (w 0x225c1c48037123a 0x11a4235888708c6 0x11640da84528433 0x118c44b80310432))))) (q (q (q (q (w 0x11a42358887051e 0xb7c15c82ca8063 0xc4196803701ae 0x7e417e89208063) (w 0x25120fcc8ab10ce 0xefc0fc80e90876 0x238c345870f04da 0x219c23185ad0c42)) (q (w 0x6fc47784691156 0x1c54377804101c6 0x186c27a867d050a 0x16ac38b86e70e42) (w 0x2a0a071c46b0b36 0xa3c49840e995c2 0x24a403b8a5d0bde 0x21a407487dd0dc2))) (q (q (w 0x11ac4438463112e 0x14ac0e741bf88d2 0x258c49b81bf114e 0x118c44b886901d2) (w 0x25420dfc46b110e 0x21a40748a5d0926 0x73c0df85ee839f 0x11ac44b888710d2)) (q (w 0x2a4a0dfc7dd08c6 0x14ac16b85f304a6 0x6fe0df876483f3 0x269a10cc2f30f99) (w 0x132c22a42f385e6 0x26fc3ee888f0bde 0x6fe0df88ae85fb 0x1bbc14f844d10c9)))) (q (q (q (w 0xa7e0e685a311d6 0x19c21d1c2df1161 0x13d41428a99053e 0xe2451c429f8a42) (w 0xccc3d743a9867e 0x22c441b82eb0636 0x17bc26287930bba 0xdc2fd828f12de)) (q (w 0x213c45787650f16 0xbf21e6c88710d2 0x1e0c07280c707ce 0x1bdc31d861b0236) (w 0x16142c1855311fa 0x1541bc83a5074e 0x1d140bf807700f6 0x221c453828f00fa))) (q (q (w 0xe8c06b859708d6 0x31e3b281bf0f16 0x11642298aaf0369 0x5fe147886914ba) (w 0x24740bf80c7006d 0x17ec11381431152 0x1d94457846b110e 0x6fc457846b079a)) (q (w 0xd5a063c84f0eca 0x46c01181210186 0x16ec0b68147028a 0x20dc51b88b10f5e) (w 0x13fc2d580d1039a 0x1c5c0fa81f112ba 0x196c37586390c32 0xa5433b86791266))))))) (q (q (q (q (q (q (w 0x229c2cb81b909ea 0xe8c11388a90ea2 0x22bc455886701ae 0x30e01b8055109e) (w 0x1bac47e894312b9 0xa5433886770dde 0x109c453856f0372 0x14943ee85fb12de)) (q (w 0x116445483790b2e 0x35c06182fd1226 0x34642788af0746 0x17ec45386e5034d) (w 0x213c1c484511152 0x17ba068c0d101ca 0xdc0688a5d143a 0x30e3c588690186))) (q (q (w 0x346443846b115d 0x1d940df80c70186 0x22bc15c87648187 0x1e2c1c98030818f) (w 0x17cc1118765037e 0x31c16588370186 0xb543b280d70be6 0x22bc0df878b0186)) (q (w 0x7e2018c0371162 0x22bc45380c78b2e 0x244c45488b102ff 0x24cc2d888a6834f) (w 0x69c072811b0c66 0x1d9406b818100aa 0x22a20d3c78b006e 0x5fe2198a2b02fe)))) (q (q (q (w 0x1d1448285f3115d 0x24cc34a88b102fe 0xb540d388a70b62 0x88c018803701ae) (w 0x1d940df878b0186 0x225c23188ae8063 0xc63b280310187 0xa3a0bfc7e30f5d)) (q (w 0x69e2c2858114a2 0x5fe24e824d02fd 0x220c22a80fd0dc1 0x22c415c807e836b) (w 0x23ea0dfc037115e 0x1e2c285832d1392 0x6c01580e906f2 0x22cc2ca88ab10ce))) (q (q (w 0x22a427a891d0062 0x298c52741f5914e 0x194456e849d0f5e 0x11b40fa86e101fe) (w 0x286c14b8867078a 0x8b4390861b0726 0x1c5447b86ef09ea 0x16ac38b88ef04da)) (q (w 0x229c2d688a9123a 0x88e01888b30b2a 0x223c20e810702c9 0xc445987dd0bde) (w 0xde44178ad2820f 0x1b8432889bd10e6 0x88c08383bd03ea 0x1c5430d822d0dde))))) (q (q (q (q (w 0xb6c2d587210e2e 0xa5c50d83931162 0x247401888b30b2a 0x229c45484f5115e) (w 0xeb41bc80e283eb 0xdbc21388b105b6 0x22cc081828f114e 0x8d43d742278062)) (q (w 0x5fc2d581b50e42 0xc445985950bca 0x107452488b102ff 0xa3c3ee85ef111e) (w 0x89c01888b30206 0x22a448e81f5106e 0xdc42788af037e 0x5fc1b9802a8207))) (q (q (w 0x22c416d80e306f2 0x20dc1138103078a 0x6fc454891d03ea 0xc445988a7115e) (w 0x3440618037109e 0x17b4457402b8eca 0xac01888b301c7 0x4544ef88b08207)) (q (w 0xdc01580311166 0x1f320bfc765115e 0x5fc45882d70572 0x22cc2d082f5115e) (w 0x1d9401580370062 0x25bc083417f8206 0x1fc0fc8223051e 0x22cc2ca82b9114e)))) (q (q (q (w 0x1d9401580370062 0x22bc0bf88370206 0x3443b280c31162 0x44c1ac407f8eca) (w 0x34614282f506a6 0x40e01582d71161 0x1f6c16581ed00f9 0x45408b818712aa)) (q (w 0x1d9401b810301a2 0xbd4457859500fe 0x34601580311166 0xac45381f91161) (w 0xdc01888b30b2a 0xaac0fe82ae820f 0x24743e6811385d6 0x1b840c380ff1226))) (q (q (w 0x41c081807b00fa 0xac0688837006e 0x22cc457859500fe 0x83c44340d18062) (w 0x992068c8af01a2 0x7342928745030e 0x11ac443807700ea 0x286441b82f50eca)) (q (w 0x1241c8804d1152 0xc445988af01a2 0x12603f80550056 0xac01888b301c6) (w 0x82a015c7650186 0x832026c14103ce 0x1b2a03ac1dd067a 0xb3c544407f8a56)))))) (q (q (q (q (q (w 0x3461ed824e8187 0x38e17b85570e35 0x23f4527824b07e9 0x167427a87f70b9e) (w 0x6f427e41038b5a 0x15244db81078a92 0xffc41e411585ba 0x1a4402781e4822f)) (q (w 0x9cc0a1827b116e 0x13e1588315069e 0x506390814f0e29 0x1dc14781db068d) (w 0xac2f8889c829f 0x61e0ec82a882ff 0x9ca0dac4690055 0xa3c27141bd8de6))) (q (q (w 0x76e08b8452837f 0x8625d80210f09 0x7960bf80190401 0x17cc425846b0eb5) (w 0x7960bf801903ca 0x17cc0f288190449 0x794550822483cf 0x101401041e583ce)) (q (w 0x79e25d84530bbe 0x3400b80130515 0x1da42b3878e801b 0x12ec1914013918e) (w 0x89200bc17f0bc6 0x13ba00bc0170896 0x16020f6c48f096a 0x320fac42b0a9e)))) (q (q (q (w 0x106c13d81f50f92 0x5c430855f0bb6 0x5e0f2817f0bc6 0x5400580110515) (w 0x4656c8aca8017 0x5c44a85e51125 0x1eec18289d8802b 0x7f646d88c71086)) (q (w 0x8063b885e50ee5 0x802105c6850019 0x274c006420f88d6 0x88e0cb897907e6) (w 0x89e42185e51089 0x5600a8017041d 0x5e4e98ac90415 0x82e1f984c10019))) (q (q (w 0x7b427884bf0019 0x178c0f6c9cf085e 0x32107c01502fe 0x273c53c81b7080e) (w 0x178c14781430b06 0x540bf842f03ca 0x231c54d88bc845b 0xa7a0fec79703fa)) (q (w 0x53445f88c905be 0x146c29881fd0bca 0x82c00684071012 0x1ac411281b7093a) (w 0x8b400c89cf14f2 0x83c2178007044e 0xe640f2817f0bc6 0x12d4483414d802a))))) (q (q (q (q (w 0x247c1b7800d091e 0xa3c0a186cd0b06 0x178c00c842f11aa 0x2c00a81e502fe) (w 0x1da4173876683fb 0x2a9407c84630e9a 0x89446a8599000e 0x541cc81fd0032)) (q (w 0x5340cb819d0016 0x89207cc17f03ca 0x3e4100801908c6 0x5601b801502fe) (w 0x2024105840709a5 0x3e658884f1036e 0xdf407b81d30581 0x13c0c382e281ef))) (q (q (w 0x9f40cc404f862a 0x5341b2820c829b 0x5fe158827d00fa 0x61e2cb859b1075) (w 0x1ad41668ab30c11 0x320ccc0150c86 0xc6c1ef84c915be 0x16120dbc5fb0d9a)) (q (w 0x10cc03e80b5047e 0x1b340db80a50346 0x7962fd828f0286 0x145207dc0fb055d) (w 0x7f619e855f03ba 0x17ec0dd838f0019 0x157c19e83e50abe 0x17620ddc1430bf6)))) (q (q (q (w 0x8062fc855f0986 0x83636480e508ad 0xca2107c5f90bb5 0x157c3b44225850a) (w 0x89e25d85f90bbe 0x71a116c2cf11e9 0xbb430d867d05ae 0xb5c0f541c785e2)) (q (w 0x8d6195878a83d7 0x178211fc469106d 0xe52125c771006a 0x11a4024424d88d2) (w 0x9340184049802a 0x24a449b888e84cb 0x2c43480e9039e 0x1e5c391847084db))) (q (q (w 0x54421885b0f76 0xb5c0be821884e7 0x543c0877f0eea 0x20ec23887b28433) (w 0x23bc37785c30676 0x1f3438b871505d6 0x61c00a817d0b56 0x260a0bec48905be)) (q (w 0x19f44778a0d122a 0x36c06a87210e2e 0x214c14282cb0b56 0x12240be882d10aa) (w 0x24c00a821905be 0x8d43d7417d830e 0x9cc0be8837109e 0xc842b885e082fb))))))))) (q (q (q (q (q (q (q (q (w 0xed402681c107be 0xacc494837300f6 0xde4136817d01fa 0x115c028845301ca) (w 0x1360058265051e 0xa740bec23f0eb1 0x115c07285dd05d6 0x540c3804d0bf6)) (q (w 0x706360824c809b 0x13601b804d0062 0x13440b82b914d9 0x8ac0e08219806e) (w 0x13610c86c1009a 0x11a401a88d30495 0x8662fd83668383 0xed441581c10061))) (q (q (w 0x1944145837300f6 0x134132828f00a2 0x4fc2fc8322809b 0x13602681c18032) (w 0x7aa009c20d0025 0x1241ca41c7838e 0x186c009817c841b 0x542d587210cfa)) (q (w 0x1d44136804d030e 0x13410686c108a6 0x1d6c06387668027 0x1e4a0c3c4690ed2) (w 0x1b0441581870bf6 0xc40268013049a 0x7e43b34013806e 0x61e2cd804d0eb6)))) (q (q (q (w 0x61c2fe85db03cd 0x1c8433e818d05d6 0x1dc43ac859b0b56 0x27840728019002a) (w 0x11ac026852f0026 0x17f42764187806e 0x71c47d884b0f0e 0x636142888d0c36)) (q (w 0x64026813f13b5 0x63401b413f8026 0x1d8444985ab0e42 0x540c388330b36) (w 0x4fc0098019009a 0x84202824a827f 0x114c00c82270a0a 0x11ac09f80350026))) (q (q (w 0x7e444441878772 0x264c4458597031b 0x640c38893009a 0x270442580370026) (w 0x4c00c813f030e 0x12ec23280308027 0xb2c3ac40318026 0x4cc089817c809b)) (q (w 0x1da43a685970656 0xe24228826d14da 0xdbc213896f075a 0x1d3c3b0875b051e) (w 0x3426784bb0ee2 0xc400984cb098a 0x86416f804c8227 0x11140d1874d019e))))) (q (q (q (q (w 0xeb44e1807d04da 0x70c0df820512de 0x1da4147836f084e 0x17ec0a181bb0ec2) (w 0x12ec00a81130ee2 0x132c262800d099e 0x19ca026c0310026 0x31c3b441138712)) (q (w 0x1dc421381130ece 0x34018876106de 0x1d6c00984cb098a 0x38405d40c7809a) (w 0x1d6416f874d0936 0x16ac38b814104a6 0x1cfc3b487670b2e 0x1dac063804d002a))) (q (q (w 0xc43b0836f0ee2 0x4c26584c5001a 0x1cfc3b441338016 0x31c3b081330a4a) (w 0x132c262800d009a 0xdc00580310026 0x4c25d80488063 0x80c55440138062)) (q (w 0xd1403d83e306ee 0xe2448983b1075a 0xf22018c00b06de 0x11b400640498626) (w 0x31e082874e809b 0x1cf413a817b0d22 0x1d64017814d069a 0x4ce3ad816b121e)))) (q (q (q (w 0xbca09fc7a70e55 0x1cd20a0c0d705aa 0x21a40e7851112c6 0x28a40a6c00b143e) (w 0x120446c817b8ede 0x5f646b84890f2a 0x61e2fa84010535 0x7fc0fb856907c9)) (q (w 0x68e15782ab03b2 0xd440c380d90739 0x17d417a85a106a6 0x21ea0c3c18b05ae) (w 0x61c4208a1b043a 0x1ee44c48a830ede 0x232c240817d06ba 0x12243ca848710f2))) (q (q (w 0xc74155417d91ae 0x4c43df41878016 0x14b445d41318372 0x70e5138334837f) (w 0x9140e183db06c1 0x232c3dc825105f2 0x17a416b876f10f2 0xf6c36b41c78b5a)) (q (w 0x1cc42aa846f0b82 0xbd40f582ad12ee 0x8cc4208285039a 0x17a42d681c702a2) (w 0x167429388d705ae 0x4d443c88cb088e 0x5f445780191122 0x1a5405788ba839b)))))) (q (q (q (q (q (w 0x210411987b9021a 0x64448876f04ba 0x17a416b817d115e 0x820e6c1cd11ae) (w 0x12ec0d285f913ba 0x6424081cd11b2 0x1cd2010c17d115e 0x128c21584210022)) (q (w 0x4d4282859d038e 0x235c0be88af0032 0x154c1b085d28023 0xf6c34988f70a2a) (w 0x1ee417c8245021a 0x21e4465823303ba 0x22bc2f482d70ede 0xb8407041cd82fa))) (q (q (w 0x16840e384bd15ee 0xcf443581cd1082 0x22bc09a8011118a 0x2c46b802102fa) (w 0x236425d81c08023 0x5f445780110043 0x12ec25e83108023 0x1e543b780d7093a)) (q (w 0x25a4119884081c3 0x1e54465817d115e 0x39451d41c78022 0x1ee408684570d2e) (w 0x95c16a85e9038e 0x22bc070876f01ae 0x736008879502fa 0x12bc4c5876d0775)))) (q (q (q (w 0x1743dc831105f2 0x7342f481c700ce 0x640e0889111b2 0x232c46b84850916) (w 0x35c12b82d510f2 0x4407087950ede 0x1032008c17d115e 0x10bc215800d10c2)) (q (w 0x124202ec167034a 0x23dc081406785ba 0x4ec14840e18dde 0xc1433f815f1266) (w 0xa142d0870f01da 0xc5c0b4413b81ae 0x64407e81271236 0x24a422a40fd8016))) (q (q (w 0x3f60058a8301fa 0x21b449b877712dd 0x2a0c147892d01fa 0x57e0c88374824f) (w 0x147c2da81150205 0x1bbc2d6859d09ea 0x4ac39a416791ee 0xd2c288836f02ca)) (q (w 0x210450d80bb127e 0x2a0c09387b90c16 0x4442c84811452 0x22bc46b84890f2a) (w 0x4ae095888e82d3 0xdbc00f80bb1081 0x3f4489886d118a 0x4442c8481125a))))) (q (q (q (q (w 0x14441b7812a81fb 0x2ec49f84590696 0x1ee430588411436 0x28a454188bb01fa) (w 0x1e543b7848102d2 0x2c45788d70912 0x3f608e815c8177 0x235c244817b0f29)) (q (w 0x2ec46c8481115e 0xc34158834e8177 0x32c09681490212 0x1cd422b805108fe) (w 0x5c27487eb0856 0x2ec2ff84810446 0x14600888590286 0x42600582b11101))) (q (q (w 0x14408ec19d002d 0x4442c80bb0bfe 0x1604320856880a3 0x59c39385c10a8a) (w 0x41a095c2df0b5a 0xadc31987f70dce 0xd3c07282e90236 0x154c0fa89bb0d22)) (q (w 0x2c27a83cf0bfe 0x13ec1cd88fc825b 0x18cc31886e70dde 0x11620a4c51f09ea) (w 0x3940b3ca6b138e 0x16ec09681490236 0x4ec42082b10256 0x50c2ff88791196)))) (q (q (q (w 0x10ac1e784b9093a 0x1ee40b6848501ae 0x1e54510806d097a 0x1dbc1cc848111ae) (w 0x231428f88d90b3a 0x2ec028838b1176 0xaa2095c01110b2 0x2c15881dd1376)) (q (w 0x4b409d8840825b 0x4ac19e85850a9e 0x17fc3b7879502da 0x236400888590286) (w 0x10ac25e87b9093a 0x47405d80510716 0x2ec00888590bfe 0x14605d848100ba))) (q (q (w 0x14e40dc862f0af5 0x231416184e71176 0x5c3ca88d70ede 0x4ae2ff87eb00ba) (w 0x46c29682310c65 0x1c422b80e51176 0x1dbc3ca80d71122 0x2141b58028825b)) (q (w 0x46c07380eb000a 0x2b9c31986570cee 0x6fc45d81b90462 0x1414096849d0276) (w 0x5ac46c874b0256 0x5c02e8a210f72 0x1e5406b82df0446 0x17fc46b88790902))))))) (q (q (q (q (q (q (w 0x64448805100e2 0x1dbc05d801110b2 0x4442c85ff023a 0x11f439a40058176) (w 0x61a008c16508ae 0xac40af810504ea 0x21b426380308053 0x1752028c6c1067e)) (q (w 0x1ca05dca2d1492 0x46c00e8921010e 0x7440e982fb023e 0xb940a2814701da) (w 0x18e430c87b91416 0x19c433c81b711d6 0xb7c0d488fb11b2 0x28a4233828f11ae))) (q (q (w 0x232c00282850b4a 0x35c0c1814310f2 0x208200ec00b0f2a 0x5bc20c40738562) (w 0x51c21c812307aa 0x191447b8307028a 0x1cc4393850f0da6 0x1c4c2d6859d094a)) (q (w 0x792073c2df0bce 0x39c46c8219037a 0x119c0a780730f72 0x210415888d71452) (w 0x232c00288c5003a 0x22bc0c1814310f2 0x2c3b7879501ae 0x1ce51488ae803b)))) (q (q (q (w 0xb610381610059 0x210415881dd00ea 0x1c4c398861b0f06 0xcf446c88d705be) (w 0x1e5406b801d0376 0x760a188af0ede 0x126c249888f0175 0x1d6005828f024e)) (q (w 0x2ee16782dd0cc5 0x22bc3b780751451 0x126c0064075803a 0x2c0a68869039e) (w 0x182c46c8a2901cf 0x22bc3b780750f72 0x13a03ac8d7003a 0x2c15885fb0376))) (q (q (w 0x21cc0748a16809f 0xe0c32c40eb877a 0x3a403d8373078a 0x4406f80cc8247) (w 0x3ac091893f10f6 0xa40278a29029e 0x1dbc00e80751082 0x17d446b401d915e)) (q (w 0x1d616b8610809f 0x21b407a82eb0345 0x115c0b288d70c02 0x1ee4420810500a2) (w 0x62c46c8abb06a6 0x216416a88af1452 0x1463b780d7003a 0x46c07887fd0429))))) (q (q (q (q (w 0x19ac13480a7010a 0xaf411486630c26 0x268c0a281470486 0x1ca434a86330c32) (w 0x172446b80f5015a 0x1416a80d700a2 0x21640c588791196 0x1463b788af003a)) (q (w 0x1ee450d821d0361 0xb5c3088af11082 0x48c07388d911ae 0x62c00280510f2a) (w 0x22bc514801d10b2 0x7442c804f0ede 0x1cc3b7401d915e 0x1ad420984e080a3))) (q (q (w 0x21408d87fd02ae 0xd6a039c18300d6 0x2d42c280550a36 0x1cc3a584330506) (w 0xa9448587b9014a 0x21e446588590bf6 0x6cc09240738106 0x18f4045800100ca)) (q (w 0xce44d182610c4e 0x15142d7807301ea 0x24540d585c307ba 0x1bac3988145028e) (w 0x186c30c8869143e 0x195c36e88d90cee 0x2b9c39486950c66 0x235c16f80ad0cea)))) (q (q (q (w 0x35c02888bb0372 0x232c00287950306 0x600e88af0ede 0x286c52380e90515) (w 0x3a44964073843a 0x7c4628913148e 0x7e45d80731082 0xdb40b2801b127d)) (q (w 0x11b434f87bf0e6a 0x293c32180bb0a7a 0x16242a383070826 0xa4c2df872b09c2) (w 0x1b9c47788f70dc6 0x18cc318863b1266 0xb3c25288791196 0x6e42d6895f05ba))) (q (q (w 0x33443d4083800a 0x444bf80e90a22 0x286c075845702ca 0x1d2c041811a8023) (w 0x10741d7807900aa 0x24fc07483730706 0x2104075801101ca 0x1ee40bb88d70c16)) (q (w 0x39c45d88d9003e 0x22bc3b780510732 0x235a041c001003a 0x14039884100ea) (w 0x1ee41ae88d6814b 0x28a407388d9014a 0x1dbc04180a58316 0xd5a041c001115e)))))) (q (q (q (q (q (w 0x195c39b81f1070a 0x191c0ae40a78b3a 0x7c404c84750caa 0xd5c18c89190d16) (w 0xf2c3df828d0a8e 0x24cc3738965045e 0x167427a8115014e 0x146c02a88c50e96)) (q (w 0xeb432c811300f2 0xf141f68383083a 0x39449f80e906e6 0x129430588410022) (w 0x7c2d687b902ee 0x22ec46c88d70372 0x14514839901ce 0x36445788791196))) (q (q (w 0x404180a501a6 0x600e88af0ede 0x9ec2a781a71189 0x1c0c4208a2d0e6a) (w 0x28dc26784c907be 0x4600588bb0636 0x1ff40a9825f0161 0x48403580850236)) (q (w 0x7c40118356803f 0x13d42908131020e 0x46c0728913118a 0x22ec0dc88791196) (w 0x188c045895c8047 0x16c5158603118a 0x10cc011805500ca 0x48408f801f0e96)))) (q (q (q (w 0x5140a380110f72 0x196c37586390c32 0x19e443486ef0c52 0x2b9c46c86710cee) (w 0x216446b82df0bce 0x178c43c88cb000a 0x137c3ca80d70306 0x28a445d81b90002)) (q (w 0x13c00e876f115e 0x2362008c001115e 0x22bc07388d70bce 0x602880110002) (w 0x2b242c5842309e5 0x1e0a008c19f0192 0x7616f80d7131e 0x782011c00b0441))) (q (q (w 0x2c138404f8016 0x16e00589ba80a3 0x2bda03cc00b135d 0x2c46a40838016) (w 0x22e005817e810b 0x5ca005c00b0751 0x3b400e406b80d6 0x1c3c4808016803b)) (q (w 0x19c447585ff09aa 0x216446b828511f6 0x4010876f0002 0x29408e8794814b) (w 0x29600088590bfe 0x55408d801100d9 0x162441087b902da 0x1dbc06b85ff0522))))) (q (q (q (q (w 0x1cc4322861b0c76 0x16b42e1872711ee 0x216446b82df000a 0xcf42c240a78002) (w 0x29a056c1670a9e 0x210408487950562 0x29e0008859014a 0x45c1d0858b081d)) (q (w 0x17142a284f909ee 0x24cc47786af052a 0x46c45d86330c6e 0x115c22980e506f2) (w 0x35c4488143000a 0x2104084879505be 0x5c0b588d7014a 0x21642ff801100da))) (q (q (w 0xff2058c76f0002 0x1fc4001837b0822 0x172c1838159010e 0x18c04e8145028e) (w 0x18ec31a863f1266 0xb7c06b811b0c66 0x39405686908007 0x139c1e788bb0006)) (q (w 0x1b4058849d0716 0x443dc816b0e96 0x232c0028223002e 0x50c2ff876f10f2) (w 0x4243ca82b11122 0x235c2d680a51082 0xe053800110b2 0x11c05b8259066d)))) (q (q (q (w 0xc4c02d823b047a 0x10d40cf805106aa 0xc01040478bfe 0xe00080190002) (w 0x5140a380a9003d 0x19e431486390c32 0x6e40cd8ae70cee 0x22ec16f80d700e2)) (q (w 0x5ac0ce874b0f2a 0x88c00b80110f72 0x1dbc43c88cb000a 0x442c85ff11ae) (w 0x400c88910006 0x210411987b88007 0x232c002896915e2 0x1e5416a82570002))) (q (q (w 0x235c00080210006 0x11ec08880748023 0x1ee411988410682 0x1a7433e861b021a) (w 0x23644f285e90e62 0x4002849700ba 0x235c00182d70ede 0x146422c40018022)) (q (w 0xe24476873b0cfa 0x7ca001c3050b42 0x29aa002c1c90482 0x32008c049020a) (w 0x1f4218401f892a 0x20ec11987b28043 0x10b41b140499152 0x16e217857880a3)))))))) (q (q (q (q (w 0x1763b780011029 0x3e2031c0010601 0x1b62ff842f03da 0x17fc4fb8a610b15) (w 0x17403188af1202 0xeca038c85902a2 0x7402a82091406 0x241a00ec16d1082)) (q (w 0xc542b48407087e 0x8e400e82b1069e 0xdbc2a88309042e 0x235c03887b9123e) (w 0x160c53b86b10f2a 0x22bc2ff842f0286 0x1184147885900c6 0x763b780011142))) (q (q (w 0x210415881dd040d 0xf042a882390b4e 0x23642c5890709a6 0x29dc00e80851462) (w 0x1c43dc828f0286 0x1e5416f80d70bfe 0x445084610d62 0x18c45788d70ede)) (q (w 0x10242c5401d90b2 0x63c0cf8a2114f2 0x46c03580550e96 0x6e457386790c72) (w 0x1e5406b816d003a 0x235c23086b11176 0x3bc03188af0bfe 0x228442c80710f72)))) (q (q (q (w 0x266200ec76f0002 0x12ac4f2826305a6 0x23bc16b85e9094e 0x18e434d863111ee) (w 0x23ec2c480d70186 0x51a035c6331266 0x1ad424587290c32 0xb5c2f484a70956)) (q (w 0x279455e85c080e3 0x1c203ac5e90b5a 0x1c630483bb0112 0x14404b80a10b15) (w 0x1e2043c74b032a 0x183c038407983ba 0x296a038c4ab094e 0xa2443d82c5071a))) (q (q (w 0x7416a805d017a 0x1c2044c76f01ae 0x1ac185805700c2 0x22ec044808701ae) (w 0x11244e5836f06e6 0x10bc25687b90b3e 0x1ac18580550b5a 0x17425088af11ae)) (w 0x1e5406b88791196 0x22843b7801d04ae 0x618002 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14429388853),(1,4685768993413637053083143352238111),(2,63477898634267033798282776829694910472),(3,1013416031312355400),(5,8523364146486898130984),(6,14631420108),(8,569517405213646138150992732200),(9,17114521721),(10,1056889),(11,140752589611168),(12,15101255881),(14,8053588021),(15,123709890969806),(16,8560302670631463428136),(17,12483674284),(18,1365185175439756402694),(20,7932969247039175237672),(21,1835104),(22,4706091021331889414403708922437672),(23,106115691372568),(24,70126220915313475971522600),(25,7181353014),(26,860288142531305496),(27,52),(29,3300910482716133644886300157511244886921519140),(31,11437526295343385714695),(32,886458763716739102561779728391),(33,262464748901864310168371920935),(34,130868802688602808906743815),(35,8301904129064732852369),(36,8486470603907814309918),(37,940927521831035346569444827156),(38,13826097243),(39,140200551833772),(40,68010194857576206630527096),(41,936859236566360199),(45,1148541613527785629),(46,13422755893),(48,8559991881570143952949),(49,8053858357),(51,11363757328498583478292),(53,382498484449131590932300956891655897849881),(54,8560302677778624946336),(55,109960826789897),(57,968384433085472925),(58,517250301749823222766139490846481750392860),(59,110510113611816),(60,8523220015354293174312),(61,110510113595432),(62,110510650499112),(63,89464975218441099283865638),(64,8376949639954820450423059371532335),(65,122060220391556),(66,1148544913673625793),(69,574464933872151079666161164328),(70,140202094542912),(72,7646782895130054670844387771473973),(73,1491011),(74,8117504253867792375965),(79,7564070381167729320071),(81,38388006706510022328950809),(87,1032480683002375739525413904425),(89,114852675792889671383212092),(92,519972726879302066632230407426301267116063),(93,14610384314609596538926),(95,86871888109601),(97,1387177408666705940),(98,130869245478019521155612691),(99,968374535332282392),(102,968374535534575763),(104,4021840619162602684460),(110,20771337599837721755763337266649415684),(112,37726438434180851269477492429181854281590840442924),(113,945824880326294207710267711535),(123,113945095885357028787609607),(125,855784545655709843),(126,86443915016464795191918606),(128,824246153117728854),(129,285879038762283172226437646647798217747787434057744428),(131,107599010100150317097590829),(133,963857191810539654),(134,96718788507646094452449305),(135,3449191),(138,316950433490394291414176800813),(140,262462633466165444101101944862),(142,1153045214094958749),(145,968384431340429352),(148,123709756268701),(151,126458199482487),(152,31133566403657354145243156),(153,4361183577693797820616581507719192),(155,117656200593472),(159,945841504495272542100618199091),(160,316932297131006644580832747545),(161,12953460776),(167,905329640255578152),(184,38387859353240412939870237),(198,495213799110658597301881577513),(204,90552633044032679757586308832677235061417642263887876),(214,11806488233050628382752),(215,11544076420),(218,15033376793),(225,2596462902913983654076761086853152),(229,1013430326641557663),(234,123315119551120690450546719),(235,10847144912193109417990),(237,9445795937311570649264),(238,127005875298344),(239,126035239624317292520054804),(241,14020102025498287628341),(244,12886417449),(246,1153061707440529568),(247,63144333707500738232306340074820542502),(250,9445804946159421489325),(252,37783396506503285150490665),(253,69521167628617264081068182),(254,140203236188200),(256,140203236532383),(258,66527500754968),(261,9445746398264686805151),(263,140203236532414),(265,140203303641295),(269,109959283810328),(270,100615985537171),(271,14020097521899533074492),(273,1153045214094958751),(274,11363757329598632009769),(278,14020102025497213886517),(279,1032480683002407281767987191849),(281,123709488029855),(283,702630265440608280),(290,316951038064002557775301566489),(295,4021840609816753848364),(297,1032480683002389265717458804777),(298,38388006850631808950984729),(299,85769960562721),(305,945882908765635709908103430191),(307,1044954973807870087),(311,1144032511308595272),(315,11879686184),(316,4219176990841382905791989645017120),(319,1144032511308800025),(320,11879456808),(325,9798992004),(327,15638011944),(329,11363649242107862130708),(332,4686036011203080994878),(336,2810177),(337,1148541615004549206),(344,106115288719400),(346,34894779011852227190011070858672609295657010184236),(349,1035951624051941510),(351,316951037953304099828477124655),(353,1035949974515990728),(355,2596462894449547408773557170413588),(357,38690090808141321588875284),(360,1013431975908991133),(361,792374717153412948367394447385),(364,32039854985043498058162180),(368,122060488827037),(377,316932297315483104062122221588),(385,124826313813717558510395439),(388,15906472125),(389,84628312646228808489402376),(391,4340735272338113521495435846844448),(392,76772619257139881505628180),(399,38388007003777839204311069),(402,4686036011203349512252),(404,11363757328498919055401),(408,160950945671151468505186172948),(409,309521582115032403515944443929),(414,15638257704),(415,128108608430120),(416,11363757335096324431892),(417,63144333707500738232306340074820542472),(419,8560158545545769582632),(420,7708078258839841491549495354630173),(425,316951035850177090650483458068),(430,4686035998006323879967),(431,7646782895130054670844387771531317),(436,107599010100150317097787465),(438,1459208065542299652),(440,871548476862227120910103732241),(448,12027664488512367419398),(451,140202833731774),(454,1040455222470705287),(459,1035945575865442438),(469,9445602264933259804712),(475,8523220010955307024424),(479,886403455877005073692398051398),(481,126035018231857714532098067),(483,123709890871320),(484,7932955736791659372584),(485,1387177408666705956),(488,1148544913673625776),(500,1148541614937571529),(504,14093884498194371059791),(517,38388007003775639375847484),(522,126035128835749417312296977),(527,8560329695528098078856),(534,1013432525396369528),(539,1153061707037728927),(540,115457138711704185628008527),(573,11437553318590417379350),(593,1013428127618293917),(648,8117472702278967279736),(670,4095636594410358423596),(672,114852675792889671651434541),(673,14093884498194371297374),(685,21104030033899525819814915468903825468),(692,1144045712428351662),(700,1148541613997547677),(709,123709890871416),(712,11363568183911840456729),(728,93091014645392451370721300),(729,115457138711701986202050622),(730,115457138711701986000461855),(763,11363649248705133256724),(774,1823994134176776196),(775,1842008532686258180),(777,1751958533056086060),(778,126035239624308496091488276),(779,1769972931565568044),(781,3547445),(783,126941712344346214680379418),(789,3547409),(796,3514649),(801,262470492037476332793191841836),(806,3547423),(814,3547433),(816,14942340130748496445506),(819,1819512527466643500),(820,1842030525603495980),(830,3547447),(846,3547457),(849,3252551),(852,3318087),(856,123708548587677),(864,127008492937417),(879,3514721),(883,3416421),(884,3449189),(885,3481957),(887,3383655),(889,12685009052),(900,14093884498192089227295),(901,15237560108916392214578),(903,11437553313092724842521),(905,14020097521897922011165),(909,115457138711705835902189630),(919,8080520668986331078804),(936,126451958226985),(943,38388007003766291043885087),(956,1044949476249731207),(958,963856087936049173),(974,59489565169092874325779411905010057288),(979,100616455241791),(991,13134545706772720951337),(993,96718751605150746973282329),(995,869283245211238424),(1001,14362787959),(1007,4686036011203483729982),(1009,38388007003775639509983263),(1012,1459208065542299657),(1019,314470321470415540720478142508),(1026,8302025738900263403679),(1032,10470203527),(1039,1153045214564819145),(1048,26296534923593984560586772),(1060,4259616578594857141790073091914923799635935276),(1067,127007486189734),(1072,140203236532443),(1085,80273342496888),(1135,115457138711705835902058558),(1137,113945944534689999508381741),(1139,3383639),(1142,14093884498192760234015),(1143,3416445),(1147,3383679),(1150,108203214782563847118823494),(1155,1153045214564942025),(1159,833201119059836952),(1161,127008023060630),(1169,123708817088660),(1171,1387138925356941332),(1175,17046626391),(1177,3416373),(1179,112713432014995),(1181,14020102025497415475260),(1182,3449209),(1184,115457138711704186634248239),(1187,59488916131983744046680402108340305926),(1190,8781695137908314874032),(1196,1040445326731427912),(1199,316950433490340225675639947284),(1201,112713432014996),(1204,314474552821352054828417941533),(1207,127557107785864),(1213,1010196854899879905402200621122),(1214,1387141674270367780),(1229,316932297389292598356305281056),(1233,96718788498638894392385561),(1236,8301940165559205372040),(1246,118210789040275),(1250,117656066662425),(1253,1044958822098567304),(1254,115457138711705833821364255),(1255,1153045213423935648),(1256,123708548292741),(1266,14020097521897586565180),(1268,114852675792889671047356461),(1270,824246153117728888),(1271,108203214755541699464142895),(1277,108203214755541699463929863),(1282,7379346187416942944281),(1283,968378385771577503),(1284,945824880326280696910983061566),(1289,1148541615004549240),(1293,118210990366855),(1312,2596462894449547417784606192304148),(1313,123708816654469),(1314,11363757329598631878676),(1315,118211393167519),(1319,115457138711705835902189662),(1327,114852675792889672121196597),(1330,1035950524204638342),(1334,126451958226968),(1340,1153045214564786336),(1341,51177428023221085793878941840464576518),(1352,123153423196184),(1366,13135149190224514719780),(1368,1365185175439622160390),(1374,269902968640626434001976442908),(1397,1013431975908999325),(1400,38388006873149807557607455)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2517491 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x4c44af83d705b1 0x22ec46280650372 0xc2c0308531051e 0x235c2d685e900d6) (w 0x232c43c84a70956 0x1741cc80011142 0x35c00e82d504ae 0x1602030c76f0f2a)) (q (w 0x19dc12d86eb155a 0x6e42d88331118a 0x1961758531051e 0x158c1c382131176) (w 0x10bc2fc84e90b16 0x18446c845d115e 0x1e5412b82d501ae 0x1dbc00e80011142))) (q (q (w 0xb42030c49d00ba 0x12b445787b9085e 0x18424e88a10942 0xfa2035c00100ba) (w 0x18c4578071892e 0x1274030806b11b2 0xdfc227406180ba 0x151c24280f30c86)) (q (w 0x1a6c2c882d314f6 0x24cc0ef861511ce 0xb5431986310c72 0x14c4462406b81ae) (w 0x12142a2857f0fee 0x297c2a9825b0916 0x293c3e189e50a82 0x186c47b86950e62)))) (q (q (q (w 0x10bc43c86711266 0x17445d8063115e 0x16b400088a1125e 0x23642f48a4105de) (w 0x7416a825711ae 0x1843b7879501ae 0x113c15089a2810f 0x46c02b803d04d2)) (q (w 0x29ec30980f30cd6 0x21c2c885f70b62 0x290417b82ef00d6 0x21e446c892f0bd2) (w 0xb5412b80611196 0x235c3ca80d7003a 0x1dbc00088a11176 0x861478020807b))) (q (q (w 0x158c1c380650425 0x35c00e82d504ae 0x1dbc45d842f0f2a 0x22bc01e85f900ba) (w 0x14c4532405780c6 0x46c02a83b51352 0x20442d886790c72 0xdbc49180ef0042)) (q (w 0x130c50987b90342 0x7b402b858b120e 0x10bc45d803d0bf2 0x95c06b8063115e) (w 0xcbc00088a10f2a 0x8602e876f003a 0x14c14781e9054d 0x21ec216836f04ce))))) (q (q (q (q (w 0x87457581cb13da 0x290442082eb13a2 0x10bc16b832f06a6 0x64c46c85e900ba) (w 0x235c00e80610622 0xf603188af0042 0x1564e8821d0515 0x14404f85111245)) (q (w 0xf40c4874b092e 0x18400e876f0622 0x18c457842f0042 0x7a4154403d80ba) (w 0x13c3bc8053051e 0x20c404a85111082 0x284c3dc836f1246 0xf424b80710af2))) (q (q (w 0xb5c03188af085e 0xcbc00088a111ae 0xf6010805d003a 0x13e0c9842d15d5) (w 0x13c3dc825511ad 0x18c457842f1246 0x7400088a111b2 0xf4067802100ba)) (q (w 0x284c03840018ede 0x403188af1246 0x174010803d019e 0x760c289688003) (w 0x1dcc3ac876b12d1 0x1ec03b828a8043 0x13e0e5800c807b 0xa141488ab112f9)))) (q (q (q (w 0x1d3c1ae877080a3 0xeb43bc839680a7 0x176232802a80af 0x10e28380430a11) (w 0x2112030c3430001 0xd1a031c8350026 0xcf40a182b1005a 0x152410f402d83ba)) (q (w 0x8b2032c00105ba 0x400a81e3157a 0x1eb400987bc80d7 0x2174009884c80e3) (w 0x225c00988b280ef 0x24ec257806a810f 0x400a82cf0b6a 0x2262ff811c80d7))) (q (q (w 0x1d3204ac46b0001 0x1743b88089148a 0x542d587210c36 0x1d6400987730b2a) (w 0x1da43b1875b005a 0xe6410d8001012a 0x1dc204bc0950002 0x542d5875d0122)) (q (w 0x25400987730b2a 0x31c157409d8002 0x1d741af803505f2 0x1dc400080130ee6) (w 0x16ac04e875903ba 0x1dcc2ca8769002a 0x86c00080950026 0x2543b183990002)))))) (q (q (q (q (q (w 0xfc0cc4097812e 0x170c1ed893b095e 0x36c18f87e3060a 0x1d343e3830305be) (w 0x17fc04480170b5a 0x23bc232805d0ee2 0x1c8438b87150cfa 0x1dac3ae80150b56)) (q (w 0x25c00987730b2a 0x1d8c3ad802d0eb2 0x86c00080950ed2 0x25e04a83990002) (w 0x542d588e30ee1 0x1d6400987730b2a 0x86c000802d012a 0x1da41cc875b012e))) (q (q (w 0x25e04a80010ec6 0x1d643a781dd140d 0xd7c04882eb05f2 0x16ac3b4875d0ee2) (w 0x4c3b98595002a 0x404b80950ec6 0x2541cc80010436 0x1dc2048c00108be)) (q (w 0xfc0124097812a 0x1f8c30781d4804b 0x1d3c2e183db01ee 0x291406d831f01aa) (w 0x17fc3a6822305be 0x186c477805d0112 0x542d587210e2e 0x165c291876b0eba)))) (q (q (q (w 0x25c2d6875b0122 0x43b180130ee6 0x1fdc2a1403f812a 0x170c2a3848503aa) (w 0x16b40008015043e 0xda4081409d85be 0x31437786e90876 0x27439887270e5a)) (q (w 0x13d40008523002a 0x10ec3fb8042813f 0x1ce40628415021e 0x148c04f873b0e6e) (w 0x19a427a80010b2e 0x1140e282a8813f 0x16404c837d0e62 0x190c08783be808b))) (q (q (w 0x2742a384850e72 0xdf4022821f0b86 0x199c334809f0c1a 0x42cb8523002a) (w 0x2aa022c2df0b5a 0x23f44f78139073e 0x23bc087815b0b86 0x1cdc39c864d0c56)) (q (w 0xc1c04d871b0e76 0x165c29180150aae 0x16616f85ad0002 0x3418484b903b5) (w 0x11415b80228137 0x26c1de856903ea 0x1bcc00d876700b2 0xd3c39e828b02d6))))) (q (q (q (q (w 0x39407f874d0756 0xaec2ff80470e9e 0x17400881fb0112 0x1d64487802f0792) (w 0x1d6c0a18097007e 0x14143b5875d0732 0x1d8c00987730122 0x25f2008c0950002)) (q (w 0x11ec1a48341004a 0x8e16b800105ea 0x212432184d90359 0x962d684390906) (w 0xbe40b8806b0171 0x1dac3ae82330e9e 0x102c1ed871511ee 0x1dcc2d68a5f05ae))) (q (q (w 0x16ac38b88ef0026 0x1d940008597002a 0x8c3ac8025005f 0xb5c2058a5f07b6) (w 0x23dc04b80e30b5a 0x1a7433e861b11de 0x16ac39087170e2a 0x1dac3ae80150022)) (q (w 0x1dcc04885970a46 0x25400087630026 0x5427a81148023 0x16b43b3803f8002) (w 0x1dcc0488523012e 0x25400087630026 0x46000845f0022 0x1f7a022c4650001)))) (q (q (q (w 0x250403f8249048e 0x1c5447b87210cba 0x400a85950b56 0x8dc05740478b5a) (w 0x16542d587170112 0x5404a80130ee6 0x16600080110a5e 0x342035c0950ece)) (q (w 0x7e4205826305de 0x1d6c16b855b14be 0x16b4022876500d6 0x1a743b5875d012e) (w 0x23dc38b88ef0e42 0x1dcc2ca85ab0e2a 0x14bc00a80950026 0x187a022c0010022))) (q (q (w 0x93c14382ff0242 0x1bc2e183db000a 0x1f1c0cf82df063e 0x22402c80170e9a) (w 0x197449e83990bfe 0x1bbc38b88ef0e42 0x16542d5871511ee 0x114008852f002a)) (q (w 0x400987730b5a 0xbc3ac4005812a 0x174002875b0046 0x1dac022809708ca) (w 0x23bc390861b0cfa 0x1dcc2ca85ab0e2e 0x5404a87630026 0x1600080110a5e))))))) (q (q (q (q (q (q (w 0x3740eb85550a85 0x152c329874f03aa 0xd4306860f140e 0xa240e289e90b82) (w 0xb7402f80690eb2 0x89419481ef0b5a 0x84404b806700c2 0x186c47788f7000a)) (q (w 0x1c8438b87150cba 0x4c3b985950b56 0x1dac3ae80150ec6 0x4008852f012a) (w 0x2262002c00108be 0x2292008c8bf0026 0xf4005401784fe 0x217c4318389137a))) (q (q (w 0x32005c09310de 0x1b0426684c70062 0xc62348000805f 0x10c4a385550701) (w 0x185c32786670d52 0x11600c88628087 0x82a02cc01304dd 0x271202eca79139e)) (q (w 0x1444980010032 0x225202fc0311162 0x1e22030c8850026 0x25ea033c7990026) (w 0x65c02e4069890e 0x16444b88a50bfa 0x12444d406b80c2 0x2014094800c8093)))) (q (q (q (w 0x1e1a037c4971246 0x88a03fc84b0112 0x22642587ab0bfe 0x65c03640918032) (w 0x221442687ad051e 0x1c2048c02b0122 0x242035c07700d6 0x20ca03bc031000a)) (q (w 0x1da048c84b000e 0x203bc00108c6 0x17fc02e409388c6 0x2560a1894c80bb) (w 0x1fa04bc0191069 0x221404883050666 0x64426407f8002 0x1c6c2a980950123))) (q (q (w 0xc14387867d0e76 0xa3c0008595002a 0x1c0484095885e 0x1fc04a8091812e) (w 0x17c00080050056 0x5a03bc0770062 0x403b81370026 0x12d41b7800c80ef)) (q (w 0x118c03b409580ae 0x64c03740778002 0x26e175820e80df 0x643d6806f0ef9) (w 0x12bc03a409d819e 0x14ec0e188ef0952 0x43412282f90d2a 0x35c16b801502ea))))) (q (q (q (q (w 0x27e2d680010b2a 0xb8452189590019 0x1e1c25e808308a6 0x274442888b0f56) (w 0xfa2041c0cf000a 0x125c45289230546 0x286030806700b2 0x40058083013e)) (q (w 0x1dc018805f000a 0x2e06b80cf0126 0x272022c04510bd 0x140498045013e) (w 0x20e02f803100ee 0x12f425184210585 0x20c44287ab0f0e 0x1dc018805f013e))) (q (q (w 0x114005850501ae 0x1405080050126 0x33c04980310002 0x2e018802b01ae) (w 0x12bc477804500e9 0xb1c34a853b0952 0x400a810d048a 0x25bc027407585ae)) (q (w 0x201401e828f085e 0x125c037819301be 0x13e00c87890f5a 0x20cc1a984351409) (w 0x1eac3c384a30466 0x5403a804f110a 0xad2027c2d70002 0x23bc14a804b09ee)))) (q (q (q (w 0xf6c25488f71266 0x5c457886930d2a 0x43412282f9058e 0x42ca82d7002a) (w 0x11fa025c1810b5a 0xbac13c407582c6 0x1d403c82af04ee 0x60427581dd001a)) (q (w 0x24c005804f05ae 0x1402f803100ee 0x1e9c13c40758002 0x145403d85730202) (w 0xcfc274807512de 0x1240ee842f10ae 0x25c02580190f5a 0xb5c00a818106a6))) (q (q (w 0x1dc005804f008a 0x4002805f0062 0x40415740758126 0x34175896f00f6) (w 0x5424e84b70386 0x7a03cc0010b2a 0x1e403a801f891e 0x12419f81dd10ae)) (q (w 0x6041a980970b5a 0x1eb416b8001002a 0xc4027804b0032 0x2c0028093008a) (w 0x382024c05f00ee 0x1214245871505de 0x102c2d5830f007e 0x165416b80150a3a)))))) (q (q (q (q (q (w 0x12444c85ad0002 0xd4c01980450032 0x14018804f0302 0xb5c0058001002a) (w 0xce049805f00ee 0x22143d582331065 0x6041a9804b0066 0x400a8045009e)) (q (w 0x2c16b8031000a 0xac02f80770126 0x84c00f402b8062 0x130c00fc28f07d2) (w 0x21c00c88a500e2 0x400280610062 0xa8a019c0930056 0x7c0fe805706de))) (q (q (w 0x64147842f0426 0xcc0a0804580c6 0x18400a8019114a 0x24c0158087000a) (w 0x1dc0c080010062 0x5d417980448067 0x64452805b0f5a 0x19c00082d7002a)) (q (w 0xac03080870066 0xc403b80930016 0x2e02f8001000a 0x42ca81f91131) (w 0x65c02e402b8032 0x2c015884d0f5a 0x242018c01900be 0xac00080050146)))) (q (q (q (w 0xc6018805f0016 0x213401886b10f11 0x2c02f80190056 0x42ca818c8057) (w 0x221403f80888063 0x17c005802b0062 0x414489402b800a 0x14ac3a887b11072)) (q (w 0x237c1e581188063 0x1e3424e81b9008e 0x54082807308ae 0x23dc390861b0b2a) (w 0xce00080310e2a 0x151c2d98a090cc1 0x8bc1e581190cce 0x1ec4022c1b9008e))) (q (q (w 0x16b42ca80150066 0x23dc390861b0e2e 0xce00080310e2a 0x5401980451071) (w 0x186c38b85ad0b2a 0xc438a88f70e42 0xac0da40318002 0xae00084630002)) (q (w 0xc9c40f83870019 0x5c2fc84c3086e 0x1f4c0fc80108067 0x184019806b00b2) (w 0x17c000807109aa 0xce01580050016 0x1624097809b1335 0x5d400881b903f2))))) (q (q (q (q (w 0x5c02c808d05ae 0xcc00084d5002a 0x14015800b00be 0x42318001036a) (w 0x2c00c87608017 0x2040124011800a 0x1c8438a869d11ee 0x102c2d5803f090e)) (q (w 0xbc3b48a6d09ea 0x1d7400a80530ece 0x1d8414785950ed6 0x4c3b985ad000a) (w 0x2c00887650002 0xbc53685aa802f 0x4c3b98595002a 0x2c3b0828f0002))) (q (q (w 0x1cb449e8019800a 0x4c3b9874d0e26 0x142012c00b0002 0x1bbc020870b0182) (w 0x13d4165867d0c36 0x1da453687210e2a 0xa143b3802f0032 0x9409a80290eb2)) (q (w 0x1d841478595002a 0x4c3b985ad000a 0x1d6c00887650002 0xa012c00b002e) (w 0x1d840168759050a 0x40098773000a 0xe005874f0eca 0x1bbc47b80b30205)))) (q (q (q (w 0x1c542a382ff11de 0xfc19282990e2e 0xc3b48a6d0b56 0x16543b5875d002a) (w 0x1d943a784a50b5a 0x1d9c00080130ee6 0x5c3ad80110016 0x13200bc0250016)) (q (w 0x15fc0818427083a 0x16fc2a985450a8e 0x10e435180690f3a 0x1bbc47b80bb0cd2) (w 0x1c5415f84f511de 0x1d643b48a6d0e2e 0x54014802f0032 0xa3c2ca876b0eba))) (q (q (w 0x1d8c00987730b5a 0x1d3416782dd0002 0xb5c3ad814305be 0x1400587610ece) (w 0x37c07e80cc8033 0xa2c39e89fb0132 0x1bbc0a7808b0086 0x4cc17583070c9a)) (q (w 0xa6439087150eb2 0x29b427a85ab0fc6 0x1dac00a80030ed2 0x1d9c3ad828f0b2a) (w 0x129400287610246 0x4c3b987650e9e 0x6400580010ec6 0xb3c16e82c90eca)))))))) (q (q (q (q (q (w 0x2c16f874d05ae 0x2c3b18011002e 0xa2a001c00b0ee2 0xf44e5838d06e6) (w 0xd407d4017851e 0x25bc006401983ba 0x1cf40e5807d083e 0x1dac010801d02d6)) (q (w 0x1d6421785c9051e 0x143b080170032 0x6600580010ee2 0x1ba00ec7c700d9) (w 0x1d6c00c874d01be 0x5c1478151003a 0x1d843b28003088e 0xeda00cc0050016))) (q (q (w 0x1cf4047807d035e 0x5ac0bc80bf0296 0x70c1e3810b0196 0x215c15782f905ae) (w 0x1c0ee80350eb6 0x1d3c256875f0eb2 0x5c004800f0032 0x143b080150eca)) (q (w 0x16b40008599088e 0x116c00580030ee2 0x682004c0030002 0x340f68281126e) (w 0x2141e880170426 0xa3c43085f90402 0x400487731522 0x1400587610006)))) (q (q (q (w 0x30c09e81ac8013 0x400a84850206 0x3e005876b0eba 0x1bc01c80cf14f5) (w 0x151c007874d00aa 0x98c4f28a5f0e9e 0x1c3ad870905ae 0x143b0876b0eba)) (q (w 0x23bc390861b0d3a 0x41c38a88f70dde 0x542d587170dce 0x1dc42d684f50b32) (w 0x142003c0010016 0x743ad82d70692 0x1d6414289cd0082 0x1dac2d683c3000e))) (q (q (w 0x19f43b384f50ee2 0x1c5c47787210c36 0x16ac38a88f70dde 0x1d842238765040a) (w 0x166400a800b000a 0x84c04a40078002 0x10bc0038773003e 0xa3c00184470eca)) (q (w 0x243b480050ec2 0x4001845b0016 0x2c00887648007 0x1ac411b8252800f) (w 0x7e42d5875b0e2e 0xc00a87670a56 0x1c3b187710b32 0x1d9400287610002))))) (q (q (q (q (w 0xdc413540078016 0x197429e803b07e2 0x184c335871f0dbe 0x19402386170c9e) (w 0x186c1e5871711de 0x2c3b581b90e42 0x23dc00384a50a86 0x5429585ab0e2a)) (q (w 0x2600085950006 0xa4c0e280ff027d 0x6c01381f10516 0x243df836d0fd2) (w 0xc42a385bd094a 0x7e4129822f1436 0x197400287610eba 0x1c4c38a88f70dce))) (q (q (w 0x11c33486a7000e 0x1c8430d83cb0ed6 0x1c5c47780650372 0x543b3852b0b56) (w 0x4c3b985950006 0x2614b80010016 0x258c3978a470019 0xb243ad874f0322)) (q (w 0x25f401188ed019e 0x1d340048759124e 0x143b0876b0e26 0x186c33e81b9000e) (w 0x23dc38b88ef0e42 0x1d9c29585ab0e2a 0x1dcc2ca8003002a 0x400587630026)))) (w 0x422d800b0ee2 0x37000e 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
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
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h76 h106 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2517491 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4024,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1029,(R u101 Z1987 101),(R (R Z3313 u124 124) u126 126)⟩,⟨⟨(R Z189 u76 76),Z4101,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u120 Z1227 120),Z2329,Z3575⟩,⟨Z555,Z1570,(R Z2566 u58 58),Z3820⟩,⟨Z789,Z1787,(R u120 Z2909 120),Z3946⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4043 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u120 Z2045 120),Z3351⟩,⟨⟨Z335,(R Z4130 u124 124),Z335,Z335⟩,(R Z1366 u28 28),Z2388,Z3632⟩,⟨Z621,Z1595,Z2651,Z3864⟩,⟨(R Z824 u76 76),Z1841,(R u57 Z3012 57),(R Z3964 u90 90)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4062 u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1130 21),(R u122 (R u106 Z2162 106) 122),Z3454⟩,⟨⟨(R u1 Z415 1),Z4148,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u85 Z1475 85),Z2417,Z3689⟩,⟨Z689,Z1640,(R u101 (R u85 Z2736 85) 101),Z3906⟩,⟨Z921,(R u101 Z1891 101),(R Z3180 u58 58),(R Z3983 u90 90)⟩⟩,⟨⟨⟨Z152,Z4080,Z152,Z152⟩,Z1193,(R u44 Z2232 44),Z3519⟩,⟨(R u106 Z503 106),Z1520,Z2459,Z3763⟩,⟨Z749,(R u37 (R u1 Z1678 1) 37),(R u120 Z2838 120),(R Z3928 u76 76)⟩,⟨Z982,(R u101 Z1932 101),(R (R Z3263 u123 123) u125 125),(R Z4002 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4029,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1038,(R u101 Z1999 101),Z3321⟩,⟨⟨Z262,(R Z4106 u114 114),Z262,Z262⟩,(R u57 Z1245 57),Z2345,Z3593⟩,⟨(R Z559 u76 76),Z1574,Z2616,Z3830⟩,⟨Z794,Z1799,(R u57 Z2922 57),Z3951⟩⟩,⟨⟨⟨Z61,(R (R Z4048 u90 90) u126 126),Z61,Z61⟩,(R u21 Z1079 21),Z2050,Z3395⟩,⟨⟨Z369,Z4134,Z369,Z369⟩,(R (R Z1389 u89 89) u123 123),Z2398,Z3645⟩,⟨Z648,Z1599,Z2661,Z3874⟩,⟨(R u21 (R u1 Z842 1) 21),Z1854,(R u44 Z3069 44),Z3968⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4066,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1142 21),(R u44 Z2171 44),Z3463⟩,⟨⟨(R u65 Z437 65),Z4153,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1500,Z2424,Z3716⟩,⟨Z700,Z1649,Z2771,Z3913⟩,⟨Z943,(R u101 Z1898 101),Z3211,Z3987⟩⟩,⟨⟨⟨Z157,Z4086,Z157,Z157⟩,(R Z1205 u56 56),(R u44 Z2242 44),Z3525⟩,⟨Z515,(R (R Z1551 u90 90) u126 126),(R Z2482 u108 108),Z3778⟩,⟨Z773,Z1724,Z2858,(R Z3933 u76 76)⟩,⟨Z989,(R u101 Z1941 101),Z3268,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4034 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1044 21),Z2018,Z3328⟩,⟨⟨Z288,(R Z4111 u124 124),Z288,Z288⟩,(R (R Z1311 u28 28) u58 58),Z2359,Z3613⟩,⟨Z566,Z1584,Z2639,Z3841⟩,⟨Z806,Z1811,(R u57 Z2928 57),Z3955⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4052,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1085 21),Z2055,Z3432⟩,⟨⟨Z378,(R Z4139 u126 126),Z378,Z378⟩,Z1425,Z2404,Z3661⟩,⟨(R Z669 u69 69),(R Z1627 u28 28),(R u120 Z2679 120),Z3879⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1868 u108 108),(R u57 Z3112 57),(R Z3973 u114 114)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4071 u114 114),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1166 85),Z2214,Z3501⟩,⟨⟨Z460,(R Z4159 u126 126),Z460,Z460⟩,Z1510,Z2432,Z3742⟩,⟨Z724,Z1655,(R (R Z2804 u114 114) u126 126),(R Z3920 u76 76)⟩,⟨Z954,(R u37 Z1906 37),Z3234,Z3992⟩⟩,⟨⟨⟨Z161,Z4090,Z161,Z161⟩,Z1216,(R u37 Z2281 37),Z3563⟩,⟨Z520,Z1558,(R Z2486 u108 108),Z3786⟩,⟨Z780,Z1751,(R u120 Z2893 120),(R (R Z3938 u76 76) u126 126)⟩,⟨(R Z1013 u28 28),(R u37 Z1960 37),Z3276,(R Z4013 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4038 u90 90),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1062 85),(R Z2034 u56 56),Z3337⟩,⟨⟨Z305,(R Z4125 u114 114),Z305,Z305⟩,(R Z1362 u28 28),Z2370,Z3617⟩,⟨(R u44 Z583 44),Z1588,(R Z2645 u123 123),Z3860⟩,⟨Z817,Z1818,(R u57 Z3002 57),Z3960⟩⟩,⟨⟨⟨Z88,(R Z4057 u114 114),Z88,Z88⟩,(R u85 Z1109 85),(R u57 Z2080 57),Z3437⟩,⟨⟨Z404,(R Z4143 u114 114),Z404,Z404⟩,(R u21 Z1449 21),Z2413,Z3670⟩,⟨Z680,(R Z1632 u28 28),(R (R Z2697 u114 114) u124 124),Z3883⟩,⟨Z898,(R u37 Z1879 37),Z3160,(R Z3978 u124 124)⟩⟩,⟨⟨⟨Z148,(R Z4076 u124 124),Z148,Z148⟩,(R u85 Z1171 85),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3510⟩,⟨⟨Z473,(R Z4166 u124 124),Z473,Z473⟩,Z1515,Z2439,Z3753⟩,⟨Z738,Z1659,Z2826,(R Z3924 u76 76)⟩,⟨Z967,(R u37 Z1911 37),(R (R Z3258 u123 123) u125 125),Z3998⟩⟩,⟨⟨⟨Z180,(R Z4097 u124 124),Z180,Z180⟩,Z1222,(R u101 Z2304 101),Z3569⟩,⟨Z531,Z1563,Z2560,Z3810⟩,⟨Z785,Z1765,(R u120 Z2904 120),Z3942⟩,⟨Z1021,(R u37 Z1971 37),(R u120 Z3298 120),Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4025,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1032,(R u101 Z1995 101),Z3317⟩,⟨⟨Z247,Z4102,Z247,Z247⟩,(R u120 Z1228 120),Z2332,Z3577⟩,⟨Z556,Z1571,(R Z2567 u58 58),Z3823⟩,⟨Z790,Z1796,(R u120 Z2910 120),Z3947⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4044 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1076,Z2046,Z3372⟩,⟨⟨(R Z347 u69 69),(R Z4131 u126 126),(R Z347 u69 69),(R Z347 u69 69)⟩,Z1373,Z2390,Z3635⟩,⟨Z622,Z1596,Z2655,Z3866⟩,⟨(R Z825 u76 76),Z1847,(R u57 Z3013 57),Z3965⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4063 u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1131 21),(R u122 (R u106 Z2163 106) 122),Z3456⟩,⟨⟨(R u1 Z417 1),Z4149,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1481 85),Z2418,Z3690⟩,⟨Z690,Z1641,(R u101 (R u85 Z2742 85) 101),Z3908⟩,⟨(R (R Z934 u90 90) u114 114),(R u101 Z1892 101),(R Z3181 u58 58),(R Z3984 u90 90)⟩⟩,⟨⟨⟨Z154,Z4083,Z154,Z154⟩,Z1194,(R u44 Z2233 44),Z3521⟩,⟨(R (R Z506 u76 76) u90 90),Z1529,Z2464,Z3764⟩,⟨Z751,(R u101 (R u65 Z1692 65) 101),(R u120 Z2840 120),(R Z3930 u76 76)⟩,⟨Z984,(R u101 Z1933 101),Z3264,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4031 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1039,(R u101 Z2000 101),Z3322⟩,⟨⟨(R Z270 u5 5),Z4107,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u57 Z1251 57),Z2349,Z3596⟩,⟨(R Z560 u76 76),Z1579,Z2618,Z3833⟩,⟨Z796,Z1800,(R u57 Z2923 57),Z3952⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4049 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1080 21),(R u120 Z2051 120),Z3399⟩,⟨⟨Z374,Z4135,Z374,Z374⟩,(R (R Z1390 u89 89) u123 123),Z2399,Z3649⟩,⟨Z651,Z1603,Z2662,Z3875⟩,⟨(R u21 (R u1 Z847 1) 21),Z1857,(R (R Z3074 u28 28) u58 58),Z3969⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4067,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1144 21),(R u44 Z2177 44),Z3465⟩,⟨⟨(R u65 Z443 65),(R Z4156 u124 124),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1504,Z2425,Z3722⟩,⟨Z719,Z1651,Z2773,(R Z3915 u124 124)⟩,⟨Z944,(R u101 Z1901 101),Z3220,Z3988⟩⟩,⟨⟨⟨Z158,(R Z4087 u114 114),Z158,Z158⟩,(R Z1206 u56 56),(R u44 Z2243 44),Z3545⟩,⟨Z517,Z1553,(R Z2483 u108 108),Z3780⟩,⟨Z777,Z1728,(R u120 Z2886 120),(R Z3934 u76 76)⟩,⟨Z990,Z1957,Z3270,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4035 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1045 21),Z2020,Z3330⟩,⟨⟨Z291,(R Z4112 u126 126),Z291,Z291⟩,(R (R Z1312 u28 28) u58 58),(R u106 Z2362 106),Z3614⟩,⟨(R u44 Z569 44),Z1585,(R (R Z2641 u113 113) u123 123),Z3854⟩,⟨Z807,Z1814,(R (R u57 Z2929 57) u58 58),Z3956⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4053,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1086 21),(R u120 Z2056 120),Z3433⟩,⟨⟨Z401,Z4140,Z401,Z401⟩,(R (R (R Z1443 u76 76) u90 90) u124 124),Z2409,Z3663⟩,⟨(R Z670 u69 69),(R Z1628 u28 28),(R u120 Z2680 120),Z3880⟩,⟨Z883,(R Z1869 u108 108),(R u57 Z3117 57),Z3974⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4072,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1167 85),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3505⟩,⟨⟨Z462,Z4160,Z462,Z462⟩,Z1511,Z2434,Z3745⟩,⟨Z735,Z1656,Z2806,(R Z3921 u76 76)⟩,⟨Z956,(R u37 Z1907 37),Z3235,Z3993⟩⟩,⟨⟨⟨Z164,Z4092,Z164,Z164⟩,(R u120 Z1217 120),(R u37 Z2287 37),Z3564⟩,⟨Z521,Z1559,(R Z2487 u108 108),Z3787⟩,⟨Z782,(R u106 Z1753 106),(R u120 Z2894 120),(R Z3939 u76 76)⟩,⟨(R Z1014 u28 28),(R u37 Z1961 37),Z3277,(R Z4014 u126 126)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4040 u90 90),Z35,Z35⟩,(R u85 Z1066 85),Z2042,Z3339⟩,⟨⟨Z308,Z4126,Z308,Z308⟩,(R Z1363 u28 28),(R u106 Z2373 106),Z3618⟩,⟨(R Z586 u28 28),Z1589,Z2647,Z3861⟩,⟨Z818,(R u44 Z1820 44),(R u57 Z3003 57),Z3961⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4058,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1110 85),(R u57 Z2083 57),Z3439⟩,⟨⟨Z405,(R (R Z4145 u114 114) u124 124),Z405,Z405⟩,(R u21 Z1452 21),Z2414,Z3672⟩,⟨Z681,Z1634,(R u37 (R u21 Z2710 21) 37),Z3886⟩,⟨Z899,(R u37 (R Z1888 u5 5) 37),Z3172,(R Z3979 u126 126)⟩⟩,⟨⟨⟨Z149,(R Z4077 u126 126),Z149,Z149⟩,Z1182,(R u44 Z2229 44),Z3512⟩,⟨⟨Z476,(R Z4167 u126 126),Z476,Z476⟩,Z1516,(R u44 Z2442 44),Z3756⟩,⟨Z745,(R u37 (R u1 Z1666 1) 37),(R Z2829 u56 56),(R Z3925 u76 76)⟩,⟨Z970,(R u37 Z1913 37),(R (R Z3259 u123 123) u125 125),Z3999⟩⟩,⟨⟨⟨Z183,(R Z4098 u124 124),Z183,Z183⟩,(R u120 Z1223 120),(R u101 Z2311 101),Z3570⟩,⟨Z550,Z1565,(R Z2562 u58 58),Z3814⟩,⟨Z786,Z1772,(R u120 Z2906 120),Z3943⟩,⟨Z1022,(R u37 Z1972 37),(R u120 Z3299 120),Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4026 u114 114),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1036,(R u101 Z1996 101),Z3318⟩,⟨⟨Z258,Z4104,Z258,Z258⟩,(R u57 Z1239 57),Z2339,Z3578⟩,⟨Z557,Z1572,Z2594,Z3824⟩,⟨Z791,Z1797,(R u120 Z2911 120),Z3948⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4045 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1077 21),Z2048,Z3375⟩,⟨⟨(R Z352 u69 69),Z4132,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1384,Z2392,Z3639⟩,⟨(R Z644 u5 5),Z1597,Z2656,Z3868⟩,⟨Z830,Z1848,(R u57 Z3014 57),Z3966⟩⟩,⟨⟨⟨Z113,Z4064,Z113,Z113⟩,(R u21 Z1133 21),(R (R u106 (R Z2165 u105 105) 106) u108 108),Z3458⟩,⟨⟨Z429,(R Z4151 u124 124),Z429,Z429⟩,(R u85 Z1487 85),Z2420,Z3701⟩,⟨Z694,Z1644,Z2753,Z3909⟩,⟨Z936,(R u101 Z1895 101),(R Z3183 u58 58),Z3985⟩⟩,⟨⟨⟨Z155,Z4084,Z155,Z155⟩,Z1199,(R u44 Z2240 44),Z3522⟩,⟨Z512,Z1540,Z2465,Z3775⟩,⟨Z762,(R u101 (R u65 Z1698 65) 101),(R u120 Z2841 120),(R Z3931 u76 76)⟩,⟨Z985,(R u101 Z1934 101),Z3265,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4032 u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1040,Z2009,Z3325⟩,⟨⟨(R Z272 u5 5),Z4108,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1294,(R Z2351 u42 42),Z3608⟩,⟨(R Z561 u76 76),Z1580,Z2619,Z3835⟩,⟨Z797,Z1801,(R u57 Z2925 57),(R Z3953 u114 114)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4050,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1081 21),Z2052,Z3410⟩,⟨⟨Z376,Z4136,Z376,Z376⟩,(R (R Z1391 u89 89) u123 123),Z2401,Z3651⟩,⟨(R Z665 u69 69),Z1605,Z2663,Z3876⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1865 u108 108),(R u57 Z3106 57),Z3971⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4069,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1145 21),(R u44 Z2179 44),Z3467⟩,⟨⟨(R (R Z455 u89 89) u105 105),(R Z4157 u124 124),(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1506,Z2426,Z3724⟩,⟨Z720,Z1653,(R Z2776 u56 56),(R Z3918 u76 76)⟩,⟨Z945,(R u101 (R Z1904 u69 69) 101),Z3232,Z3990⟩⟩,⟨⟨⟨Z159,(R Z4088 u114 114),Z159,Z159⟩,Z1213,Z2276,Z3550⟩,⟨Z518,Z1554,(R Z2484 u108 108),Z3783⟩,⟨Z778,(R Z1734 u42 42),(R u120 Z2890 120),(R Z3935 u76 76)⟩,⟨Z1002,Z1958,Z3271,(R Z4011 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4036 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2024,Z3331⟩,⟨⟨Z293,Z4113,Z293,Z293⟩,(R (R Z1314 u28 28) u58 58),(R u106 Z2366 106),Z3615⟩,⟨(R u44 Z572 44),Z1586,(R (R Z2642 u113 113) u123 123),Z3858⟩,⟨Z812,Z1815,(R u57 Z3000 57),(R Z3958 u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4055,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1105 85),(R u120 Z2057 120),Z3434⟩,⟨⟨Z402,(R Z4141 u114 114),Z402,Z402⟩,(R (R (R Z1446 u76 76) u90 90) u124 124),Z2411,Z3665⟩,⟨Z671,(R Z1629 u28 28),Z2683,Z3881⟩,⟨Z894,(R Z1870 u108 108),(R u57 Z3118 57),Z3975⟩⟩,⟨⟨⟨Z141,Z4073,Z141,Z141⟩,(R u85 Z1168 85),(R (R Z2218 u105 105) u108 108),Z3508⟩,⟨⟨Z465,Z4161,Z465,Z465⟩,Z1512,Z2435,Z3749⟩,⟨Z736,Z1657,Z2823,(R Z3922 u76 76)⟩,⟨Z957,(R u37 Z1909 37),Z3236,Z3994⟩⟩,⟨⟨⟨Z174,Z4093,Z174,Z174⟩,Z1219,(R u37 Z2294 37),Z3566⟩,⟨Z522,Z1560,(R u57 Z2490 57),Z3789⟩,⟨Z783,(R u106 Z1756 106),(R u120 Z2896 120),Z3940⟩,⟨(R Z1015 u28 28),(R u37 Z1969 37),Z3280,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4041 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1068 85),(R u120 Z2043 120),Z3341⟩,⟨⟨Z309,Z4127,Z309,Z309⟩,(R Z1364 u28 28),Z2382,Z3619⟩,⟨Z618,Z1591,Z2649,Z3862⟩,⟨Z819,Z1822,(R u57 Z3010 57),Z3962⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4059,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1111 85),(R Z2086 u42 42),Z3447⟩,⟨⟨Z406,(R (R Z4146 u114 114) u126 126),Z406,Z406⟩,(R u21 Z1461 21),Z2415,Z3677⟩,⟨Z684,Z1637,(R u37 (R u21 Z2716 21) 37),(R Z3895 u76 76)⟩,⟨Z901,(R u101 Z1889 101),Z3178,Z3980⟩⟩,⟨⟨⟨Z150,Z4078,Z150,Z150⟩,Z1187,(R u44 Z2230 44),Z3515⟩,⟨(R Z481 u42 42),Z1518,(R u44 Z2448 44),Z3759⟩,⟨Z746,(R u37 (R u1 Z1672 1) 37),(R Z2830 u56 56),(R Z3926 u76 76)⟩,⟨Z971,(R u37 Z1915 37),(R (R Z3260 u123 123) u125 125),Z4000⟩⟩,⟨⟨⟨Z186,(R Z4099 u126 126),Z186,Z186⟩,Z1225,(R u101 Z2317 101),Z3572⟩,⟨Z551,Z1566,(R Z2563 u58 58),Z3816⟩,⟨Z787,Z1775,(R u120 Z2907 120),(R Z3944 u90 90)⟩,⟨Z1023,Z1983,Z3300,Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4027,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1037,(R u101 Z1998 101),Z3319⟩,⟨⟨Z261,Z4105,Z261,Z261⟩,(R u57 Z1242 57),Z2343,Z3579⟩,⟨Z558,Z1573,Z2615,Z3825⟩,⟨Z793,Z1798,(R u57 Z2919 57),Z3949⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4047 u90 90) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1078 21),(R u120 Z2049 120),Z3378⟩,⟨⟨Z365,(R Z4133 u114 114),Z365,Z365⟩,(R Z1388 u89 89),Z2394,Z3641⟩,⟨Z645,Z1598,Z2657,Z3873⟩,⟨(R u21 (R u1 Z836 1) 21),Z1851,(R u57 Z3015 57),Z3967⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4065,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1140 21),Z2170,Z3460⟩,⟨⟨(R u65 Z434 65),(R Z4152 u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1496 u89 89) u125 125),Z2421,Z3703⟩,⟨Z697,Z1646,Z2770,Z3911⟩,⟨Z941,(R u101 Z1896 101),(R Z3184 u58 58),Z3986⟩⟩,⟨⟨⟨Z156,Z4085,Z156,Z156⟩,(R Z1204 u56 56),(R u44 Z2241 44),Z3524⟩,⟨Z513,(R (R Z1548 u90 90) u126 126),Z2470,Z3776⟩,⟨Z763,Z1712,Z2849,(R (R Z3932 u76 76) u114 114)⟩,⟨Z988,(R u101 Z1939 101),Z3267,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4033,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1041,Z2011,Z3327⟩,⟨⟨Z287,Z4109,Z287,Z287⟩,(R (R Z1310 u28 28) u58 58),(R u106 Z2356 106),Z3610⟩,⟨(R Z563 u76 76),Z1583,Z2630,Z3840⟩,⟨Z805,Z1808,(R u57 Z2927 57),Z3954⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4051,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1083 21),(R u120 Z2054 120),Z3412⟩,⟨⟨Z377,(R Z4138 u124 124),Z377,Z377⟩,(R (R Z1393 u89 89) u123 123),Z2402,Z3656⟩,⟨(R Z666 u69 69),Z1606,Z2667,Z3878⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1866 u108 108),(R u57 Z3111 57),Z3972⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4070,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1156 85),Z2196,Z3500⟩,⟨⟨Z459,(R Z4158 u126 126),Z459,Z459⟩,Z1507,Z2427,Z3737⟩,⟨Z723,Z1654,(R u120 Z2795 120),(R Z3919 u76 76)⟩,⟨Z946,Z1905,Z3233,Z3991⟩⟩,⟨⟨⟨Z160,Z4089,Z160,Z160⟩,(R u120 Z1215 120),(R u37 Z2278 37),Z3551⟩,⟨Z519,Z1557,Z2485,Z3784⟩,⟨Z779,(R u106 Z1749 106),(R u120 Z2892 120),(R (R Z3937 u76 76) u124 124)⟩,⟨(R Z1011 u28 28),(R u37 Z1959 37),Z3274,(R Z4012 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4037 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1060 85),(R Z2032 u56 56),Z3334⟩,⟨⟨(R Z298 u69 69),Z4124,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1341,(R u106 Z2368 106),Z3616⟩,⟨(R u44 Z578 44),Z1587,(R Z2643 u113 113),Z3859⟩,⟨Z813,Z1817,(R u57 Z3001 57),(R Z3959 u126 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4056,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1106 85),(R u57 Z2076 57),Z3436⟩,⟨⟨Z403,(R Z4142 u114 114),Z403,Z403⟩,Z1447,Z2412,Z3668⟩,⟨Z672,(R Z1631 u28 28),(R u120 Z2692 120),Z3882⟩,⟨Z896,(R u37 Z1873 37),(R u57 Z3124 57),Z3976⟩⟩,⟨⟨⟨Z146,Z4074,Z146,Z146⟩,(R u85 Z1170 85),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3509⟩,⟨⟨Z471,(R (R Z4165 u124 124) u126 126),Z471,Z471⟩,Z1513,(R u44 Z2436 44),Z3752⟩,⟨Z737,Z1658,Z2824,(R (R Z3923 u76 76) u90 90)⟩,⟨Z962,(R u37 Z1910 37),Z3257,Z3997⟩⟩,⟨⟨⟨Z177,Z4094,Z177,Z177⟩,(R u120 Z1221 120),Z2299,Z3568⟩,⟨Z529,Z1562,Z2554,Z3792⟩,⟨Z784,(R Z1761 u114 114),(R u120 Z2903 120),Z3941⟩,⟨Z1020,(R u37 Z1970 37),Z3283,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4042 u90 90) u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1073 85),Z2044,Z3349⟩,⟨⟨Z331,Z4128,Z331,Z331⟩,(R Z1365 u28 28),Z2385,Z3620⟩,⟨Z619,Z1592,Z2650,Z3863⟩,⟨Z823,(R u44 Z1827 44),(R u57 Z3011 57),Z3963⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4060,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1112 85),(R u122 (R u106 Z2160 106) 122),Z3452⟩,⟨⟨(R u1 Z408 1),(R Z4147 u114 114),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1470,Z2416,Z3688⟩,⟨Z687,Z1638,(R u37 (R u21 Z2720 21) 37),Z3898⟩,⟨Z903,(R u101 Z1890 101),(R Z3179 u58 58),Z3982⟩⟩,⟨⟨⟨Z151,Z4079,Z151,Z151⟩,Z1188,(R u44 Z2231 44),Z3517⟩,⟨(R u106 Z492 106),Z1519,(R u44 Z2452 44),Z3762⟩,⟨Z747,(R u37 (R u1 Z1677 1) 37),(R u120 Z2837 120),(R Z3927 u76 76)⟩,⟨Z972,Z1931,(R Z3261 u125 125),(R Z4001 u114 114)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4100 u126 126),(R Z188 u76 76),(R Z188 u76 76)⟩,(R u120 Z1226 120),(R (R Z2325 u105 105) u125 125),Z3574⟩,⟨Z554,Z1569,(R Z2565 u58 58),Z3817⟩,⟨Z788,Z1783,(R u120 Z2908 120),Z3945⟩,⟨Z1024,(R u101 Z1985 101),(R u120 Z3310 120),Z4022⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
