import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2731184 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125354526933016) (lf 57349) (lf 57349)) (lf 1044931881915957384) (lf 14430150867) (lf 958563)) (node (node (lf 95118293082253) (lf 136352327729216) (lf 95118293082253) (lf 95118293082253)) (lf 846776247694688404) (lf 123709622493385) (lf 8389615707)) (node (lf 47830836371475) (lf 1581121) (lf 69825364418591) (lf 3326231)) (node (lf 1318945) (lf 128107668906121) (lf 9076870067985174806694) (lf 3490145))) (node (node (node (lf 11074117765) (lf 136349911810076) (lf 11074117765) (lf 11074117765)) (lf 15906349229) (lf 8117540287063797563540) (lf 2007219)) (node (node (lf 7674638247921714299016) (lf 139652204838996) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1405189057927249944) (lf 14967087323) (lf 16980353213)) (node (lf 88520954929289) (lf 55530236715013) (lf 53332689952801) (lf 3227955)) (node (lf 123705863954589) (lf 6241755205) (lf 15638257865) (lf 3342703))) (node (node (node (lf 11208417415) (lf 109962437656616) (lf 11208417415) (lf 11208417415)) (lf 16040452239) (lf 8191327264458147414166) (lf 8389566517)) (node (node (lf 46731190509587) (lf 138553901154406) (lf 46731190509587) (lf 46731190509587)) (lf 35738221912093) (lf 53332555702301) (lf 2072825)) (node (lf 120407194837147) (lf 56630687899719) (lf 59930162520133) (lf 3408201)) (node (lf 10773132750418941878276) (lf 5302181903) (lf 68726792429645) (lf 3391869))) (node (node (node (lf 110511187370119) (lf 139650057355316) (lf 110511187370119) (lf 110511187370119)) (lf 106114751733905) (lf 66526963769429) (lf 8121147479)) (node (lf 99516339658901) (lf 103915996946589) (lf 9298167940976811278492) (lf 3326211)) (node (lf 8117288054694580748428) (lf 963883583378350214) (lf 61029942616135) (lf 3424597)) (node (lf 127004935774343) (lf 14027448521) (lf 16040911023) (lf 1179664)))) (node (node (node (node (lf 1204357) (lf 139648178307096) (lf 1204357) (lf 1204357)) (lf 1532077) (lf 14430134419) (lf 974931)) (node (node (lf 918828892453707908) (lf 123158724870216) (lf 918828892453707908) (lf 918828892453707908)) (lf 9002857884217955877012) (lf 119311307448473) (lf 17114816731)) (node (lf 87421443301511) (lf 11806208975238779502624) (lf 140202833862871) (lf 3522847)) (node (lf 53328528793625) (lf 8560262138234951729288) (lf 66527500755017) (lf 3391845))) (node (node (node (lf 13221798021) (lf 1294366) (lf 13221798021) (lf 13221798021)) (lf 4228259887) (lf 9003002018649834291348) (lf 2023603)) (node (node (lf 1204243) (lf 136353804124246) (lf 1204243) (lf 1204243)) (lf 12819341499) (lf 9224371956933029675162) (lf 14093884496544902529118)) (node (lf 119307817394313) (lf 117111747322053) (lf 12986944728738600452128) (lf 3227961)) (node (lf 106113677910161) (lf 15906513101) (lf 128108608430249) (lf 3424627))) (node (node (node (lf 1122313) (lf 126455112319016) (lf 1122313) (lf 1122313)) (lf 35737416605713) (lf 9076798001593970114710) (lf 16712114405)) (node (node (lf 46732801155093) (lf 139654889193596) (lf 46732801155093) (lf 46732801155093)) (lf 68723570810909) (lf 68725718556701) (lf 16980385985)) (node (lf 120407194820755) (lf 12027736546106405347334) (lf 107598678058756990325784612) (lf 3162443)) (node (lf 125906229469349) (lf 13893165199) (lf 16980484325) (lf 3539325))) (node (node (node (lf 92919001325701) (lf 1753174) (lf 92919001325701) (lf 92919001325701)) (lf 3557187603) (lf 66526963769417) (lf 17114800375)) (node (lf 117110136316053) (lf 9298023808194401632412) (lf 69825498701915) (lf 3514795)) (node (lf 34636831121431) (lf 44535120453701) (lf 61029808136231) (lf 3408215)) (node (lf 126455515504774) (lf 14027432137) (lf 1958125) (lf 125353990062096)))) (node (node (node (node (lf 2483101701) (lf 1277980) (lf 2483101701) (lf 2483101701)) (lf 7315234853) (lf 102762974726248130400632900) (lf 1007667)) (node (node (lf 96217938927759) (lf 138551887888456) (lf 96217938927759) (lf 96217938927759)) (lf 8120705077) (lf 136904298930329) (lf 2072701)) (node (lf 118208171532423) (lf 12953559201) (lf 140202699612319) (lf 3227943)) (node (lf 53328528777233) (lf 181425459019852) (lf 66527500738601) (lf 3424615))) (node (node (node (lf 2617434119) (lf 117658348077086) (lf 2617434119) (lf 2617434119)) (lf 7449600047) (lf 103367511432038939215151126) (lf 1728691)) (node (node (lf 10134659219) (lf 136354475212896) (lf 10134659219) (lf 10134659219)) (lf 9224227824150620029082) (lf 53332555816989) (lf 14093884494345342271550)) (node (lf 972861642219094152) (lf 125907571875973) (lf 15101206689) (lf 3350935)) (node (lf 106113677893777) (lf 15906611405) (lf 136904835899593) (lf 3408249))) (node (node (node (lf 40133852209157) (lf 109963242962996) (lf 40133852209157) (lf 40133852209157)) (lf 106114751783057) (lf 66526426882133) (lf 16980549845)) (node (lf 83417800140907063963435012) (lf 106115557187741) (lf 121510733455517) (lf 1144052860462039232)) (node (lf 33537319477275) (lf 113812943986823) (lf 130307497435301) (lf 3293515)) (node (lf 125906229436549) (lf 1712209) (lf 1135037413527748780) (lf 3441023))) (node (node (node (lf 110511187435657) (lf 2031736) (lf 110511187435657) (lf 110511187435657)) (lf 12550824083) (lf 119311441764553) (lf 17114783959)) (node (lf 117110136283269) (lf 69823350956063) (lf 53332690001951) (lf 3522833)) (node (lf 86441664369572614550765582) (lf 99135164195684672269221896) (lf 128108608413863) (lf 3391835)) (node (lf 92919941079177) (lf 14027399313) (lf 1941681) (lf 85772107743256)))) (node (node (node (node (lf 9463472261) (lf 117658213859356) (lf 9463472261) (lf 9463472261)) (lf 12684992677) (lf 102762974726248130400518164) (lf 2023669)) (node (node (lf 44533509398543) (lf 125358553464916) (lf 44533509398543) (lf 44533509398543)) (lf 4362412057) (lf 9150593986187843240088) (lf 14020088513050675216444)) (node (lf 18143619768341) (lf 46734412161093) (lf 9371954918371161194702) (lf 3162411)) (node (lf 87045020344130017658339344) (lf 14631420108) (lf 136904835916005) (lf 3211631))) (node (node (node (lf 13355786375) (lf 136350046027806) (lf 13355786375) (lf 13355786375)) (lf 11745419407) (lf 122610110881991) (lf 8121131093)) (node (node (lf 12013756563) (lf 136354743648356) (lf 12013756563) (lf 12013756563)) (lf 68723570860085) (lf 53332555767885) (lf 2089209)) (node (lf 50029859676187) (lf 1026932878649892996) (lf 194620404039779) (lf 3211591)) (node (lf 7084274890716363292816) (lf 5436465223) (lf 16712016041) (lf 3539321))) (node (node (node (lf 84122371432583) (lf 125356405981236) (lf 84122371432583) (lf 84122371432583)) (lf 97318390276241) (lf 53332287348761) (lf 16443416757)) (node (lf 99516339626131) (lf 106115557138605) (lf 121510330736797) (lf 3227907)) (node (lf 88521223397525) (lf 127008023109831) (lf 9003056068993060733092) (lf 3293521)) (node (lf 1368103) (lf 53331750395921) (lf 1648378493358686254) (lf 85771570872336))) (node (node (node (lf 7379454313395251101828) (lf 116561118134336) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 33538661720085) (lf 123709622509721) (lf 13872496543863466164312)) (node (lf 1237015) (lf 106115691405471) (lf 69825364451415) (lf 3211543)) (node (lf 8191210140627843104918) (lf 119310502125765) (lf 9076870068535266394278) (lf 3318163)) (node (lf 128104984289417) (lf 6107603027) (lf 1712305) (lf 109961363914776))))) (node (node (node (node (node (lf 155653) (lf 126454038577176) (lf 155653) (lf 155653)) (lf 1044931881915941000) (lf 14698586323) (lf 958547)) (node (node (lf 112710479126669) (lf 138551351017536) (lf 112710479126669) (lf 112710479126669)) (lf 1098981675319574692) (lf 136904298930389) (lf 8389615675)) (node (lf 10256524826167014998022) (lf 35738356260897) (lf 105785658223678075989245982) (lf 3522841)) (node (lf 18144022470673) (lf 8560262142083443769540) (lf 1908841) (lf 3514795))) (node (node (node (lf 13221601413) (lf 138548935098396) (lf 13221601413) (lf 13221601413)) (lf 15906218125) (lf 9003002018649834406036) (lf 2056439)) (node (node (lf 7674638256168252850316) (lf 123159664394326) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4228358203) (lf 16846135515) (lf 9335178535360133824700)) (node (lf 119307817394327) (lf 55531042086981) (lf 12986944728738600517712) (lf 3309875)) (node (lf 88521357598865) (lf 7315497029) (lf 15638257833) (lf 3482023))) (node (node (node (lf 13355901063) (lf 116559507521576) (lf 13355901063) (lf 13355901063)) (lf 8781505959783715618958) (lf 9076798002144061571222) (lf 7852564565)) (node (node (lf 46732801122323) (lf 139653412798566) (lf 46732801122323) (lf 46732801122323)) (lf 68723839311917) (lf 68725987057693) (lf 16980582593)) (node (lf 102814874558611) (lf 47833655336967) (lf 59930430971973) (lf 3424585)) (node (lf 99517413531813) (lf 7449731087) (lf 68726792429613) (lf 3416479))) (node (node (node (lf 110512261111943) (lf 1572928) (lf 110512261111943) (lf 110512261111943)) (lf 12953460905) (lf 53332287332377) (lf 8523800679)) (node (lf 117108525703317) (lf 139100905971885) (lf 9298167940976408625308) (lf 3350935)) (node (lf 8117414157133615939732) (lf 1035941177416278150) (lf 61029942616103) (lf 3473749)) (node (lf 127005338427527) (lf 15101206735) (lf 16040714415) (lf 105562780467216)))) (node (node (node (node (lf 1204359) (lf 86871887822876) (lf 1204359) (lf 1204359)) (lf 1532079) (lf 14698569875) (lf 974899)) (node (node (lf 9961593105863934074886) (lf 125357748158536) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1098981675319459988) (lf 136903762026649) (lf 17114816699)) (node (lf 118208171548823) (lf 12953575613) (lf 123710025162911) (lf 3244321)) (node (lf 53328528793617) (lf 8560262142083443769480) (lf 66527500754985) (lf 3424613))) (node (node (node (lf 7231862348606289805445) (lf 105563719991326) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7449485359) (lf 1761367) (lf 2056371)) (node (node (lf 1543675923) (lf 138552827412566) (lf 1543675923) (lf 1543675923)) (lf 12685107355) (lf 1810525) (lf 14093884496544902529086)) (node (lf 720660063086346376) (lf 125907840344261) (lf 12986944728738332016672) (lf 3178813)) (node (lf 88521223381137) (lf 14832738501) (lf 16712016101) (lf 3506547))) (node (node (node (lf 13745036271623) (lf 139649252048936) (lf 13745036271623) (lf 13745036271623)) (lf 106114751783081) (lf 1777753) (lf 16712114389)) (node (lf 46731190509573) (lf 68723570745373) (lf 105181121531399715726917660) (lf 2040033)) (node (lf 120409073901723) (lf 12027736550504854511622) (lf 107598678076771388835266596) (lf 3195211)) (node (lf 125905424130181) (lf 14966972559) (lf 15906676941) (lf 3359103))) (node (node (node (lf 110511187370117) (lf 1835104) (lf 110511187370117) (lf 110511187370117)) (lf 1378133375302656018) (lf 53332287234073) (lf 16712130791)) (node (lf 99516339626117) (lf 1564735) (lf 53332690034719) (lf 3547567)) (node (lf 34636696870935) (lf 57729796874311) (lf 108203214782563847118798918) (lf 3424599)) (node (lf 1384489) (lf 114912724066449) (lf 1958121) (lf 136349106503696)))) (node (node (node (node (lf 1409392645) (lf 105563585773596) (lf 1409392645) (lf 1409392645)) (lf 7315365933) (lf 102762089264516544363790356) (lf 811091)) (node (node (lf 113810124972175) (lf 139651399532616) (lf 113810124972175) (lf 113810124972175)) (lf 3557105689) (lf 136903761928345) (lf 68727732019293)) (node (lf 711652314142883974) (lf 12953460897) (lf 140202699579599) (lf 3309863)) (node (lf 53330676293661) (lf 1695949) (lf 57731139051561) (lf 3457383))) (node (node (node (lf 4764917767) (lf 123155906297886) (lf 4764917767) (lf 4764917767)) (lf 7449468943) (lf 103367511405016791359471638) (lf 9224480056518695862450)) (node (node (lf 10403094675) (lf 138553498501216) (lf 10403094675) (lf 10403094675)) (lf 1548349) (lf 68725718605909) (lf 9408965512754617893054)) (node (lf 972865490711134344) (lf 125907840311429) (lf 8302034753247350751392) (lf 3522881)) (node (lf 106113677861009) (lf 14832738445) (lf 136904835899561) (lf 3424633))) (node (node (node (lf 40133852274697) (lf 116560312827956) (lf 40133852274697) (lf 40133852274697)) (lf 12953460911) (lf 48934106603545) (lf 16980549813)) (node (lf 86321931657363) (lf 103916399665309) (lf 123709890928845) (lf 3162371)) (node (lf 33537319477269) (lf 127008023060679) (lf 9003074085041039229124) (lf 3342667)) (node (lf 810742502202318980) (lf 53331750412361) (lf 1957999) (lf 3506559))) (node (node (node (lf 110512261177481) (lf 2064508) (lf 110512261177481) (lf 110512261177481)) (lf 1482805) (lf 136903762043093) (lf 16577781975)) (node (lf 6641530511650192507012) (lf 69823216705567) (lf 69825498701903) (lf 3178773)) (node (lf 88521357615255) (lf 99135754527523827993837576) (lf 127008828350631) (lf 3440987)) (node (lf 97318121824393) (lf 8265082710607389065360) (lf 15906513073) (lf 92369177608216)))) (node (node (node (node (lf 10000343173) (lf 123155772080156) (lf 10000343173) (lf 10000343173)) (lf 11611185293) (lf 119311307415701) (lf 2056437)) (node (node (lf 82208726765350394861289480) (lf 126458065109076) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 8120705065) (lf 9150593986187843141784) (lf 14020088513050138345532)) (node (lf 2214797333) (lf 55530505183301) (lf 9371954918371161129118) (lf 3244331)) (node (lf 88521357631641) (lf 5436448837) (lf 128108608659657) (lf 3260783))) (node (node (node (lf 10134610055) (lf 138549069316126) (lf 10134610055) (lf 10134610055)) (lf 16040452263) (lf 119311441649815) (lf 8121131061)) (node (node (lf 7748434236364146507923) (lf 138553766936676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 68723570860061) (lf 68725987057749) (lf 17114800321)) (node (lf 10404369013426366930962) (lf 1026937276964839556) (lf 15504023779) (lf 3227975)) (node (lf 8265006124671624773776) (lf 7449747535) (lf 15638012073) (lf 3187075))) (node (node (node (lf 92918464454791) (lf 126455917625396) (lf 92918464454791) (lf 92918464454791)) (lf 11879686313) (lf 66526426882121) (lf 2023543)) (node (lf 117108525670547) (lf 106115557138589) (lf 139103053717661) (lf 3252619)) (node (lf 121508719730843) (lf 118211393151111) (lf 9003074083391570215076) (lf 3342673)) (node (lf 1324083581899038726) (lf 53331750363153) (lf 1648386740299874350) (lf 86871082516496))) (node (node (node (lf 24740957921293) (lf 117660629778496) (lf 24740957921293) (lf 24740957921293)) (lf 93091568025196665124454420) (lf 136903762043081) (lf 16712114393)) (node (lf 47830433718291) (lf 106115691307167) (lf 52232909938719) (lf 3227927)) (node (lf 8191210140627843104910) (lf 119310502125705) (lf 8781695141208057757862) (lf 3375457)) (node (lf 792726454291169416) (lf 5704933395) (lf 1071986469257216176) (lf 116558433779736))))) (node (node (node (node (node (lf 141838207991812) (lf 136349643374616) (lf 141838207991812) (lf 141838207991812)) (lf 163831125229612) (lf 14295916691) (lf 1007735)) (node (node (lf 918828891648401540) (lf 139650862661696) (lf 918828891648401540) (lf 918828891648401540)) (lf 1098981675319574676) (lf 123709622493337) (lf 8523833435)) (node (lf 87421443301523) (lf 4362592289) (lf 123710025195735) (lf 3326235)) (node (lf 35736342749213) (lf 7969930299079227113608) (lf 66527500755045) (lf 3539297))) (node (node (node (lf 11074183301) (lf 92369580261406) (lf 11074183301) (lf 11074183301)) (lf 8707709976289488437388) (lf 9002984002601856041108) (lf 2023651)) (node (node (lf 7674638256168252850312) (lf 125358687682646) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4094124083) (lf 14832853147) (lf 2089087)) (node (lf 119307280507017) (lf 55531042021381) (lf 106389051217826615441096736) (lf 3424565)) (node (lf 106113677910169) (lf 14027432133) (lf 136904835915977) (lf 3359091))) (node (node (node (lf 13356032135) (lf 123156577386536) (lf 13356032135) (lf 13356032135)) (lf 1450033) (lf 9076770979996205891734) (lf 7852433461)) (node (node (lf 46731190542357) (lf 138555109113976) (lf 46731190542357) (lf 46731190542357)) (lf 68723839311901) (lf 68725718556749) (lf 2072801)) (node (lf 120407060603027) (lf 56630687948871) (lf 107598678076773038304280644) (lf 3457353)) (node (lf 125905692598437) (lf 14027448519) (lf 1639370194458083372) (lf 3441021))) (node (node (node (lf 84122371432581) (lf 1638472) (lf 84122371432581) (lf 84122371432581)) (lf 11879653521) (lf 66526426865737) (lf 8523800663)) (node (lf 99516071190661) (lf 139100905971869) (lf 1826911) (lf 3416479)) (node (lf 8117414157133615890572) (lf 1035945575865442438) (lf 57731273252903) (lf 3490133)) (node (lf 95668787273862) (lf 14027448465) (lf 140203773452495) (lf 109960827043856)))) (node (node (node (node (lf 9798992004) (lf 92369446043676) (lf 9798992004) (lf 9798992004)) (lf 12483674284) (lf 1744981) (lf 1007715)) (node (node (lf 87420906365063) (lf 126457259802696) (lf 87420906365063) (lf 87420906365063)) (lf 4362510377) (lf 136904298930377) (lf 16846119099)) (node (lf 118207768879239) (lf 106115557105825) (lf 140202699612375) (lf 3227941)) (node (lf 53330676293663) (lf 8560262142083443753096) (lf 57731273269289) (lf 3457381))) (node (node (node (lf 1105927) (lf 109961766567966) (lf 1105927) (lf 1105927)) (lf 4228243495) (lf 103367511432038939215151174) (lf 1859795)) (node (node (lf 3422724115) (lf 139652339056726) (lf 3422724115) (lf 3422724115)) (lf 16845873339) (lf 53332555817045) (lf 14093884496544902398014)) (node (lf 7969714099905612644488) (lf 125908377215173) (lf 12986944727638820388896) (lf 3211583)) (node (lf 106113677893785) (lf 15906480325) (lf 15638241481) (lf 3252619))) (node (node (node (lf 40133852209159) (lf 1474612) (lf 40133852209159) (lf 40133852209159)) (lf 97318524493969) (lf 53332287348821) (lf 16712114357)) (node (lf 46732801187861) (lf 95507501207548606221221916) (lf 123709890978005) (lf 2040001)) (node (lf 981886983952629915) (lf 118211393167559) (lf 107598678076773038304034852) (lf 3244363)) (node (lf 99517413499013) (lf 16040714383) (lf 15906676909) (lf 3383707))) (node (node (node (lf 110512261111941) (lf 1867876) (lf 110512261111941) (lf 110512261111941)) (lf 12550840499) (lf 66526963769369) (lf 16712130775)) (node (lf 117108525670533) (lf 69823350956091) (lf 53332690001999) (lf 3383707)) (node (lf 34636696838159) (lf 57729796874309) (lf 108203214782563847118798886) (lf 3473751)) (node (lf 89464347790445215167578120) (lf 14027432081) (lf 1958065) (lf 138548129792016)))) (node (node (node (node (lf 2483200005) (lf 109961632350236) (lf 2483200005) (lf 2483200005)) (lf 11879686309) (lf 102762974726248130400632852) (lf 679987)) (node (node (lf 927837190414786694) (lf 117661971955796) (lf 927837190414786694) (lf 927837190414786694)) (lf 8120606761) (lf 9150593986187843240136) (lf 14020088513050675347548)) (node (lf 963857191810515078) (lf 869299194305052832) (lf 122609976598687) (lf 3326247)) (node (lf 53330676293657) (lf 1794253) (lf 66527500509225) (lf 3178861))) (node (node (node (lf 10134560903) (lf 125354929586206) (lf 10134560903) (lf 10134560903)) (lf 11879702695) (lf 103367511432038939215052822) (lf 8389599349)) (node (node (lf 12013707411) (lf 139653010145376) (lf 12013707411) (lf 12013707411)) (lf 35738222026805) (lf 51133398294557) (lf 2089213)) (node (lf 972865490711117960) (lf 125908377182341) (lf 1859683) (lf 3547567)) (node (lf 123705863905425) (lf 15906480269) (lf 128108474212521) (lf 3449251))) (node (node (node (lf 40134926016521) (lf 117659824472116) (lf 40134926016521) (lf 40134926016521)) (lf 11879702673) (lf 53332287348809) (lf 16443547861)) (node (lf 99516071190675) (lf 139100906021045) (lf 123709890928797) (lf 3187075)) (node (lf 85837127663781805736280084) (lf 118210990497927) (lf 9003074085041039229092) (lf 3178833)) (node (lf 1026915284316102788) (lf 53331750412305) (lf 69826438291535) (lf 3539327))) (node (node (node (lf 110512261243017) (lf 2080894) (lf 110512261243017) (lf 110512261243017)) (lf 33538661834773) (lf 119311441764505) (lf 1144050661371723990)) (node (lf 7822122132367603810436) (lf 69823216607263) (lf 53332689936415) (lf 3227925)) (node (lf 87421577519247) (lf 99135754527527676485877768) (lf 131407143297191) (lf 3277149)) (node (lf 97318121808009) (lf 1728595) (lf 1908945) (lf 1245208)))) (node (node (node (node (lf 11074084997) (lf 125354795368476) (lf 11074084997) (lf 11074084997)) (lf 15906218149) (lf 121510330671253) (lf 2007267)) (node (node (lf 82209907429028706310520840) (lf 136353669906516) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 8120705049) (lf 1794139) (lf 114852565098911132447113276)) (node (lf 1677893641) (lf 55531042054213) (lf 1843297) (lf 3309867)) (node (lf 88521357631633) (lf 6241787981) (lf 128108608659625) (lf 3285391))) (node (node (node (lf 11208351879) (lf 139648580960286) (lf 11208351879) (lf 11208351879)) (lf 12819226767) (lf 135804653068439) (lf 8389566565)) (node (node (lf 1220629) (lf 139653278580836) (lf 1220629) (lf 1220629)) (lf 35738221977645) (lf 53332555767837) (lf 2089185)) (node (lf 87421711769747) (lf 1630279) (lf 15436906723) (lf 3293511)) (node (lf 1351717) (lf 6375989319) (lf 136904835670185) (lf 3219847))) (node (node (node (lf 110510650499207) (lf 136351522422836) (lf 110510650499207) (lf 110510650499207)) (lf 12953460909) (lf 48934106505241) (lf 8523817079)) (node (lf 117110136283283) (lf 139101174472885) (lf 9298167940976811344076) (lf 3293443)) (node (lf 121508719763613) (lf 127008023044231) (lf 9003074085041038983332) (lf 3375445)) (node (lf 96218610196615) (lf 12396576851988690042896) (lf 17114718439) (lf 92368640737296))) (node (node (node (lf 86321394720901) (lf 123158187999296) (lf 86321394720901) (lf 86321394720901)) (lf 103915996995749) (lf 119311441666201) (lf 1121531563521933528)) (node (lf 47830836387863) (lf 140200551866527) (lf 69825364418639) (lf 3277079)) (node (lf 8191210140627843072142) (lf 128107668906181) (lf 9076843046387410583718) (lf 3408225)) (node (lf 1044931881915957412) (lf 6107619411) (lf 974965) (lf 117657945423896))))) (node (node (node (node (node (lf 1106053) (lf 138548666662936) (lf 1106053) (lf 1106053)) (lf 1433773) (lf 14698602707) (lf 974947)) (node (node (lf 918828892453732493) (lf 116561655005256) (lf 918828892453732493) (lf 918828892453732493)) (lf 1098977826827436180) (lf 136903762026697) (lf 8523833403)) (node (lf 118207768879251) (lf 4362575905) (lf 123710025162959) (lf 3522845)) (node (lf 53328528793629) (lf 8560226109437932765320) (lf 57731273498697) (lf 3309923))) (node (node (node (lf 13221666949) (lf 98966650126366) (lf 13221666949) (lf 13221666949)) (lf 1433647) (lf 9003002017000365523092) (lf 2023635)) (node (node (lf 7674638256168252833928) (lf 126458199326806) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4228341811) (lf 14967070875) (lf 69827243663423)) (node (lf 88520954912905) (lf 11953940561512800755716) (lf 12986944728738600517664) (lf 3506485)) (node (lf 123705863954585) (lf 14832771277) (lf 136904835915945) (lf 3391859))) (node (node (node (lf 7305658333200028598407) (lf 125355600674856) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 26941055115281) (lf 9076798002144061472918) (lf 16980582645)) (node (node (lf 46730922074117) (lf 139654620758136) (lf 46730922074117) (lf 46730922074117)) (lf 68723570810925) (lf 51132995575837) (lf 2072769)) (node (lf 102815008776339) (lf 56630687883271) (lf 107598678076773038304280612) (lf 3490121)) (node (lf 99517145063557) (lf 14966972615) (lf 1639378441399271468) (lf 3506557))) (node (node (node (lf 92918464454789) (lf 1736788) (lf 92918464454789) (lf 92918464454789)) (lf 12953460881) (lf 48933972287513) (lf 7986798679)) (node (lf 117108257235077) (lf 139100905906333) (lf 53332690034775) (lf 3449251)) (node (lf 34636831121435) (lf 1646665) (lf 61029808365639) (lf 3359063)) (node (lf 126455515512999) (lf 123709085556937) (lf 1144045712428351662) (lf 116557896908816)))) (node (node (node (node (lf 1409359877) (lf 98966515908636) (lf 1409359877) (lf 1409359877)) (lf 4094009381) (lf 51132995510293) (lf 1007699)) (node (node (lf 113809185431687) (lf 136352864600136) (lf 113809185431687) (lf 113809185431687)) (lf 4362510361) (lf 123709622395033) (lf 1144052860663316666)) (node (lf 118208171532435) (lf 12953559217) (lf 122610245099679) (lf 3211559)) (node (lf 53328528777241) (lf 745549) (lf 66527500738633) (lf 3359079))) (node (node (node (lf 1543577607) (lf 116558836432926) (lf 1543577607) (lf 1543577607)) (lf 7449468967) (lf 103366625961301253300994070) (lf 1859763)) (node (node (lf 3422740499) (lf 126458870415456) (lf 3422740499) (lf 3422740499)) (lf 12819325083) (lf 68725987057755) (lf 14093884496544365527102)) (node (lf 972865490711134356) (lf 117111478853765) (lf 15101304993) (lf 3309887)) (node (lf 123705863938201) (lf 13758931085) (lf 15638241449) (lf 3375481))) (node (node (node (lf 40134925950983) (lf 105565196386356) (lf 40134925950983) (lf 40134925950983)) (lf 11879702697) (lf 48934106603593) (lf 16980549861)) (node (lf 46732801122309) (lf 106115557187765) (lf 139103053766869) (lf 1843393)) (node (lf 1286173) (lf 127007486189767) (lf 128108474179749) (lf 3260747)) (node (lf 125906229502117) (lf 8781650092566125265038) (lf 139104127590573) (lf 3408255))) (node (node (node (lf 92919001391241) (lf 1884262) (lf 92919001391241) (lf 92919001391241)) (lf 12148170899) (lf 123709622509781) (lf 17114783975)) (node (lf 117110136348821) (lf 69823350956079) (lf 69825498701911) (lf 3326223)) (node (lf 86441664369572614550798350) (lf 99135754527527676485877828) (lf 108203214755541699262988326) (lf 3490135)) (node (lf 97318121824421) (lf 15101206729) (lf 1941713) (lf 139647641436176)))) (node (node (node (node (lf 4630683653) (lf 116558702215196) (lf 4630683653) (lf 4630683653)) (lf 12685025453) (lf 102762974708232082422267924) (lf 111830139851395718072385586)) (node (node (lf 927837191354310790) (lf 123159530176596) (lf 927837191354310790) (lf 927837191354310790)) (lf 8120606745) (lf 8265118743802991411352) (lf 14020088513050675347516)) (node (lf 1253401) (lf 1613893) (lf 140202699579551) (lf 3522857)) (node (lf 53330676293649) (lf 1794255) (lf 15638257893) (lf 3309933))) (node (node (node (lf 11208302727) (lf 126454441230366) (lf 11208302727) (lf 11208302727)) (lf 12819226791) (lf 119311441748167) (lf 8121131109)) (node (node (lf 10403111059) (lf 126459138850916) (lf 10403111059) (lf 10403111059)) (lf 68723839311931) (lf 68725718605853) (lf 17114833089)) (node (lf 32437673631771) (lf 954875284611965060) (lf 6913040483) (lf 3227973)) (node (lf 123708011454617) (lf 1695823) (lf 16712016073) (lf 3506553))) (node (node (node (lf 40134926082057) (lf 123157382692916) (lf 40134926082057) (lf 40134926082057)) (lf 106114751766697) (lf 66526963769431) (lf 16443547829)) (node (lf 117108257235091) (lf 139100906021021) (lf 139103053717709) (lf 3195139)) (node (lf 85837127663781805736230924) (lf 127007083520135) (lf 8707908163813707907236) (lf 3211601)) (node (lf 1026919682631049348) (lf 53331750395977) (lf 69826438291503) (lf 83572547584016))) (node (node (node (lf 6198790635083801870468) (lf 109964048269376) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 4094074901) (lf 123709622509769) (lf 2039929)) (node (lf 7822230220957683957892) (lf 11732417495893935505438) (lf 69825498701855) (lf 3326229)) (node (lf 8191075032088930599054) (lf 99135754527527676485861384) (lf 9076870068535266394310) (lf 3211615)) (node (lf 128104447385737) (lf 5839167571) (lf 1908913) (lf 105563317338136)))) (node (node (node (node (lf 13221568645) (lf 126454307012636) (lf 13221568645) (lf 13221568645)) (lf 12684992653) (lf 9003002018649834406084) (lf 2007251)) (node (node (lf 6493974569610265067656) (lf 138552693194836) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8120508441) (lf 104576584825608357357961242) (lf 14020088509751603462204)) (node (lf 84628054144109948558278664) (lf 46734143692805) (lf 53332690051153) (lf 3326251)) (node (lf 106113677910173) (lf 7315529805) (lf 16712016103) (lf 3309935))) (node (node (node (lf 13355835527) (lf 1376296) (lf 13355835527) (lf 13355835527)) (lf 16040583343) (lf 9076798002144061571270) (lf 8389566549)) (node (node (lf 46730922074131) (lf 136354877866086) (lf 46730922074131) (lf 46730922074131)) (lf 68723839311925) (lf 68725987057741) (lf 2089153)) (node (lf 102815008792731) (lf 47834058006599) (lf 1876069) (lf 3342663)) (node (lf 55528357437477) (lf 7449731143) (lf 1941613) (lf 3375485))) (node (node (node (lf 92919001325703) (lf 138550545711156) (lf 92919001325703) (lf 92919001325703)) (lf 11879686289) (lf 53332287332425) (lf 8121147495)) (node (lf 86321931657349) (lf 106115557073053) (lf 9298167940976811344028) (lf 3318163)) (node (lf 6936696433977169445004) (lf 1035945575865450695) (lf 1892455) (lf 3391829)) (node (lf 127005338443943) (lf 12396644407632502292496) (lf 16040911055) (lf 98965710602256))) (node (node (node (lf 95117487743109) (lf 125357211287616) (lf 95117487743109) (lf 95117487743109)) (lf 103915996881045) (lf 136903762043033) (lf 8523849851)) (node (lf 47830433718279) (lf 1144019321196232862) (lf 52232641437727) (lf 3293463)) (node (lf 8191210140077751713934) (lf 119310502109321) (lf 9076870068535266164902) (lf 3440993)) (node (lf 1044928033423917192) (lf 5839151123) (lf 1007733) (lf 123155503644696))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x221a465c29b107d 0x10b2466c46908c2 0x21aa467c34108aa 0x225a468c86908ae) (w 0x228a469c89508ae 0x228e469846108a2 0xa0614086210515 0x1ab2469c0eb038e)) (q (w 0xfdc21848d58cfe 0x1a54307841091af 0x182430786ac91b3 0x23763e1878891b7) (w 0x10be21a8609085d 0x10fa21ac2db0509 0x1d9a46fc6710a26 0x1f0c3e048e18f9a))) (q (q (w 0x1a54472c77d11c7 0x170425f88e78a4e 0x155c30e855c91d3 0x15760f983148aaf) (w 0xe64044808f0141 0x10a430f8420811f 0x10a633884428843 0x39400648eb8216)) (q (w 0x19cc1b148ed81aa 0x1f2a477c4410886 0x1ab43df88f18f9a 0x1994280869911e7) (w 0x189c22348f58cfe 0x141c1a684418882 0x23de30c8284888f 0x3c447cc32f0849)))) (q (q (q (w 0x23f60d3813291f7 0xbe617c82fb0419 0x15aa17dc1a50265 0x124c44348ff8a6e) (w 0x122444e49018916 0x1fea480c901111e 0x240440287f9090e 0x124c24888889207)) (q (w 0x22c4247888e920b 0x12343ff4905920a 0x123648288050ff2 0x24163e587cd0f5d) (w 0x1d72483c0e90845 0x1d2a484c7670f9a 0x694419490b8f7a 0x1f343bd490d836e))) (q (q (w 0x14ac3e5c7cb121f 0x1bb43d286169223 0x244e22b852a8f4b 0x1db248ac355008d) (w 0x152248bc7930f46 0x1f0c3af49198c26 0x154a48ec77d1237 0x243c3b3491f8b6a)) (q (w 0x1e02490c42d121f 0xd4c22249238f06 0x249e3da8760924b 0x1492494c60f0d51) (w 0x18e42308419123a 0x24ae194841e8a4b 0x832483c659120d 0xd54220492d8386))))) (q (q (q (q (w 0x21942448866925f 0x24ce0d6880a9263 0x205a37cc6f90205 0x83249ac80f01d2) (w 0xca4210493784ae 0x24ee0cd81769273 0x24f640a848f1035 0x24fe44380e910a1)) (q (w 0x250642680e910cd 0x217642e80e91139 0x1bfa4a1c60d0a91 0x1de43a846df8dbe) (w 0x1bfe10283910e3a 0x3744a2c26f0509 0x252606e800c928f 0x324a5c5bd0cf9))) (q (q (w 0x70c140494d86aa 0x104c3018418929f 0x814371871e8827 0x254620084228e3f) (w 0x23aa4a9c665118d 0x1eb437d48eb8a2e 0x38407188528df7 0xe941c54935926a)) (q (w 0x1b8c38049558712 0x1e343d187628e03 0x25662a4841712af 0x11124adc91d0a59) (w 0x36c210495d86aa 0x146a4afc32909b2 0x256c20c44a7894e 0x25863c1876492b7)))) (q (q (q (w 0x258e42b81b7109d 0x20ca4b2c2630405 0x1eca4b3c1af0336 0x246c3d849698f6a) (w 0x25b6282892e92d7 0x1ab23c7c7cd0f1d 0x1c74102496f8d0a 0x25c60f082008e3b)) (q (w 0x51425449738b52 0x25ac33c41458816 0x95c0e1820292eb 0x6b4070813484af) (w 0x434083800c92ef 0x16ec131820092f3 0x25f63da87c492f7 0x19f24a4c0f11291))) (q (q (w 0x130c34c497f8c96 0x260e25186329303 0x17ea4c2c4d91271 0x1b3443d49878ba2) (w 0x26261a9886890f7 0x227a4c5c5bf0bf5 0x1a624c6c89108be 0x117c433498f8c0a)) (q (w 0x1b3443c499190ca 0x8dc11a83149327 0x37c069800c932b 0x15c4225897e932f) (w 0x26264c489910cd6 0x4d24ccc44d10cd 0x26644c4499b81be 0x266619685589313)))))) (q (q (q (q (q (w 0xe324cec68d0c65 0x26224cfc32907d2 0x15c4335844b12fe 0x2686243867c9313) (w 0x19ac4d049a38c96 0x1e624d0c64b0ae2 0x26962ec83911216 0x1d0a4d3c7b50ed5)) (q (w 0x26a63bf87438f6a 0x1b624d5c52b06ea 0x1438d89ad8f5a 0xb54171820c935f) (w 0x144d6874c85c7 0x16fc34b49ad8722 0x1b943e086989363 0x26d647286989367))) (q (q (w 0x1efc34b49b78a5a 0x26ee49682869373 0x10b24dec7ad0e99 0x270633289bf89de) (w 0x270e3af87c30e81 0x5f24e2c26d0419 0xb9c10649c7833a 0x1f2c35642d785ae)) (q (w 0x1b8637186e085cf 0x80a371c26f0175 0x27260e485550be2 0x9b431982ad0505) (w 0x272e101825b041a 0x1e2420886130a89 0x7923c4c6e50ebe 0x23843df49cd808a)))) (q (q (q (w 0x1dbe3c1876e939f 0x23524a2c0d91289 0x1f4429386990606 0x1bb4373877b0f7e) (w 0x199421687670ed6 0x12ec31f867f07ee 0x12f406684148607 0x19fc34c49d18c8a)) (q (w 0x2486490852693a7 0x275643f831d10ed 0x149a4dac9b50a4d 0x1a2c10649d7921e) (w 0x1d1e3c1874693b3 0x1042381c6eb0e05 0x249c3e249db863a 0xc5c34a841313bb))) (q (q (w 0x18fc2aa85590b7e 0x1a64307841493bf 0x1b9c37487c50eca 0x12374c7250e4e) (w 0x1ba236cc6db0db2 0x1d8420a46db8c7e 0x19242a946e98dce 0x105448489be8e4b)) (q (w 0x149a393c3f70cca 0x1d9c376877b0236 0x19942778727137e 0xe9419b411b87ee) (w 0x1bb62aa85fb0052 0x8341cc84071339 0x21623b2c5cd0b96 0x1e824dfc851063a))))) (q (q (q (q (w 0xf444c547a18e3e 0x1df43e2852d0d2a 0x1d7c3b086e50dce 0x21924c5c4bb0c7e) (w 0x1a524f0c86d063a 0xf442fd49e38746 0x21340e4883e93cb 0x2784324855913cf)) (q (w 0x15c418b8299051e 0x21324f4c3530ae6 0x834209826d0192 0x17c42e687651316) (w 0x7bc37647658976 0x77c3b287250aaa 0x1d96324840d0cd6 0x1bb632486ed0e49))) (q (q (w 0x13dc3f089c71051 0x1df41b8852707b6 0x1a543e086e50e82 0x31440886ed0b7e) (w 0x8d402b898b0826 0x79441f8239046e 0x11419e88650eca 0x26242b985750ae2)) (q (w 0x10341ac83530cfe 0x10ec0ca84bb0c7e 0x19ac324867d0872 0x1c5a02bc9e90ae2) (w 0xa3c42644398dd6 0x7bc0f989ca8877 0x14b44d4837083df 0x17ec20983d1023a)))) (q (q (q (w 0x21940ef81ef1316 0x65425d8299107e 0x7be137800c823b 0x4720f9c28511a6) (w 0x10ec326867d086e 0x15d42b8866b067a 0xd4c33f89890ae6 0x77c106411d93d2)) (q (w 0x10de17082d306e3 0x6f42c9828b107e 0x21b4408854b0a8a 0x21341a9864d10ca) (w 0x184c05e80c50f16 0x1f1420884130dce 0x16fc2f886951316 0x27a402b828f023a))) (q (q (w 0x26242ba8571032a 0x12ec31f867f0fea 0x476366884e80af 0x222a2a5c6cd10c5) (w 0x812373c325063e 0x15c2a546eb935e 0x1bb61d6833680af 0x218238bc6cd1109)) (q (w 0x1c6c10247658d72 0x262e4ee84148e37 0x21d24d7c60d0a89 0x1d341c849c78d72) (w 0x272e167820c8e9b 0xa0202bc057138d 0x8324f4c549037a 0x7cc170c2e105a6))))))) (q (q (q (q (q (q (w 0xa140e381ee83e7 0xab44dd41ef8516 0x183c34c428b8c56 0x1d7c3e08411055b) (w 0x184c4f447c18dca 0x14440a084a89377 0x12f44ad45118d12 0x27ae2e4855493d3)) (q (w 0x218a4f6c2190509 0x1e8c3a2443b8876 0x1b943af84128e8b 0x173e2e785548dcb) (w 0x10424f7c6110d59 0x1b4c00249f18972 0x1b0443946d38daa 0x105202bc0570dab))) (q (q (w 0x26540f249f3897a 0x27de25e852693eb 0x792181c4ef0605 0x15c43441f383e6) (w 0x218c14c883e80af 0x15c08d89c693f3 0xcf4439863f0976 0x270202bc7f51312)) (q (w 0x15a08dc4ef13ae 0xfdc4e040578d82 0x27ee25e881093af 0x8c42ec82ed0f41) (w 0x324fec6a90d5a 0x18c41378427003e 0x70c10b82870406 0x3210bc94903de)))) (q (q (q (w 0x18cc0e389ff880a 0x85c4e28949050e 0xe4c1cb81f309c2 0xa2c239848706c2) (w 0x19ac0ef81ef0cfa 0x252432685730ae2 0xcd42ac41f3808a 0x9bc0068987042f)) (q (w 0xf141c98949050e 0x261a145c64d06c2 0x10144e2c00d03a2 0xd841e283930c66) (w 0x2684145827d0c9a 0x15cc3608207046a 0x19ac02285710aea 0xa2c35c868e8517))) (q (q (w 0xd841cb820b0d82 0x19f2145c0451342 0x19ac1458a0188e6 0x2802145c64d0ae2) (w 0x280e32685710cd6 0xa14140826f1389 0x25242ba85710c9a 0xa2c11a82070d82)) (q (w 0x280c1b083c50726 0x7cc0f280451342 0x219c36080450a3a 0x1394221405780ae) (w 0xa2e272842883e7 0x15d6217890f0a55 0x2ea4d0c3350841 0xbf435949c5827a))))) (q (q (q (q (w 0x15e02b884c8d67 0x1fd402b828f0a95 0x25fe245897e80af 0x292501c47f0cf9) (w 0x136c2114a0580de 0x28260d18132940f 0x265c505c19b025d 0xafc0c689b4941b)) (q (w 0x12ec27b854b0c82 0x33420c4a0f8cfe 0x278450687611022 0x1f141a9810b0f6a) (w 0xafc181869910d2 0x19fc50788290a96 0xcf443388750976 0x190402b8989008a))) (q (q (w 0x19ec32586490daa 0xb240c389b48833 0x11fc434467b8c82 0x13bc507c67d0ec3) (w 0x106402b85710cd6 0x1e863d085d89423 0xae4509c3bb0462 0x148c35488d50426)) (q (w 0x1dec3e886950d32 0x1dac3e687b50f7e 0x190433289d70ece 0x283c3b5c4bb0cfe) (w 0xcf4335855f1422 0x106402b89890ae2 0x25fc43344198daa 0x283e02b85710cd6)))) (q (q (q (w 0x100422144198832 0x1dae277876a9423 0x1dda20cc41910e9 0x140e28183911216) (w 0x4d2345c68b0d65 0x3e421946b380ea 0x106635c84188eef 0x26d2485c64d0cf9)) (q (w 0x139440782c50326 0x23be08588ef141a 0x1f4c3af88db0821 0x1e043be87830f86) (w 0x13dc178818d0a4e 0x19244df88ef104e 0x12ec022867d0c3e 0x242c430867f0c7e))) (q (q (w 0x242c35c811d08fe 0x25fc429475f88fe 0x11fc1ac890b0ebe 0x26242b8866b06a6) (w 0x1d7e20c86d500ae 0x262419e83030ec9 0x15c4bf88530daa 0x1d7c42a866b0ae2)) (q (w 0x47620c811d0832 0x7bc39289f513a9 0x104415985bf062e 0x1efc3ae86990d2a) (w 0x46c3b381810f9a 0xfdc38b867f1382 0x193402288ed067a 0x18fc25d890b0926)))))) (q (q (q (q (q (w 0x106616c89ca83df 0x26242b981ef10f5 0x15c3358571023a 0x264c35c86d50ebe) (w 0x15c335857112fe 0x21a4181887480af 0x283c4c4833d0d72 0x15e36a875f00ae)) (q (w 0x22d208ec2651409 0x10420f7c0570d96 0xc742b8c69f13ba 0x1c5e20084248ae7) (w 0x1ab20f7c6b903dd 0x28023afc50105e2 0x8e404b47658c96 0x1e062db867c8ecf))) (q (q (w 0x2923c1c0c51021 0x132420a47cd8122 0x4dc09c86fe90a7 0x21564e18376826f) (w 0x21c2430c97d0f15 0xb7c106487b8d96 0x262c34c42d185a2 0xa0a45ac4c905bf)) (q (w 0x236e104826d03aa 0x23be2ea85d70dfd 0x4ca4c4c3ef0719 0x1ed43c5498b806e) (w 0x1e4e3d187928f17 0x1a762a688610d39 0x19f23c6c7a30f19 0x19ac2cc87a38c92)))) (q (q (q (w 0x26fe070828090c3 0x19e434c897d0f65 0x25f631a867f0f67 0x10bc4e1c8e10f5d) (w 0x272e22d83410cf2 0x197422884c912f9 0x2416482867893ab 0x270e33c89c30861)) (q (w 0xac24fac45107ee 0x241446a42b1827e 0x11bc5084a018cba 0x6c00e8280940b) (w 0x25ae4b58414941b 0x162c4464a0f8cf2 0x18e444f4a118b2a 0xe42be4a158c6a))) (q (q (w 0x27d633089f4942f 0xa0a50cc0e90849 0xa1a50dc61d0c5e 0x286250ec61d0c5e) (w 0x1250fc6590802 0x1ec09b46e18dc2 0x1ee0c1815502ae 0x15f209bc5050881)) (q (w 0x55629d85970ce6 0x1d7a0abc05506ed 0xbc447a41838cca 0x288610582e891eb) (w 0x214a511c5370ad9 0x18e41fb845112ea 0x27b64f6828692eb 0x452214c5090851))))) (q (q (q (q (w 0x220a284c009000e 0x19844ba4a258d8a 0x132431f88f492eb 0xa6c4384a27858a) (w 0x14bc09a4a2990c6 0x1cce39a87328a5f 0x28ae36786cb1451 0x199c1a085370add)) (q (w 0x1e463da8790945b 0x28024fac63913e9 0x3344294a018c6a 0x14ec2bb4a2f8c8a) (w 0x28ce00f84249463 0x1c2251ac3410859 0xa5443847098e6a 0x1aaa51cc84d146f))) (q (q (w 0x19844a94a3b8cfe 0x1d7e33f875e92a7 0x28f643982c51021 0x28fe46082c5103d) (w 0xc9c1c889bd0e6d 0x1cde1378114864f 0x86010821b03a9 0x111a3b3c03d0ecd)) (q (w 0x19b43b2444788ee 0x26f623a8a1e8ecb 0x23da21ac0e10869 0x18c4b948f78c52) (w 0x266632a899892e7 0x275a2e7c64f0b9d 0x195410b49d7889a 0x286632c8a18842f)))) (q (q (q (w 0x233a50fc5871459 0x197435648cf8cce 0x214e31f8852945b 0x25f23afc6650ebd) (w 0x1134393497d8cba 0xc0e22683028e4f 0x1daa474c63d11d1 0x130c33d476b889a)) (q (w 0x272e33389ca8cf7 0x272234ec63d0d39 0x1b7400249c98c9a 0x1636b80048dbb) (w 0x9aa102c7190409 0x1c8c13546d78e42 0x1c663a4839084d7 0xe42390c74b0721))) (q (q (w 0x1d441c847238e9e 0xe463a983908e93 0x127a3a5c771093d 0x1e1c29c449f8ee6) (w 0x1d3e3d386168a73 0x185a3a8c7a90c2d 0x1f0c3a546178f56 0x1d3e3e1874e8e97)) (q (w 0x1c1a3a8c7b50ea1 0x1cd437847078e6a 0x8163dd82048de3 0x1238cc7bb0e31) (w 0x1ef439040058f7a 0x1bd63d686f48e43 0x1c42386c7ad0e19 0x1eb439447118f5a)))))))) (q (q (q (q (q (q (q (w 0x1cd63d6873a8e53 0x1e6a36bc7ad0dad 0x1e74391473b8f3a 0x1cf63bc873c8e47) (w 0x1b723a9c7790eb1 0x1de43a446dd8ef2 0x1bbe39886ee8e93 0x1c52382c7310e09)) (q (w 0x1cc437b47158e62 0x1cc62c489ca8def 0x23a3acc5b31391 0x16fc2ad408f800e) (w 0x164444547718d3e 0xcb41c647738b2a 0x1e1e1f787798b5a 0xa1c4f6801d03a9))) (q (q (w 0xfbc198838c8f37 0x1734174479d8b5a 0xa04143855504da 0x16bc0e48657143a) (w 0x72413782868f4f 0xfbc2dd838a8f53 0x1eb6148884c8f57 0x1ed6428834110b5)) (q (w 0x10bc1ff83430db1 0xbc443a47bb8862 0x1f0e0e382868f7b 0x216e449858f1179) (w 0x272641a858f1059 0x272e436858f10c9 0x290644c858f110d 0x290e330845111ad)))) (q (q (q (w 0x291631a86371175 0x216631b863b10b1 0xa0a523c4631139 0x236e46d826d004a) (w 0x86140802102c9 0x29261fd83f91359 0x26ea525c0c50825 0x190c2098411017a)) (q (w 0x11224ddc91b11ba 0x236c1424a4d89ca 0xbac18a48db84da 0x25be274896e949f) (w 0xac2528c4eb0a4d 0x43c05d4a5384da 0x4f41378a558812 0x1f2c2934a5781b2))) (q (q (w 0x12b4274896f14b3 0x296e256841092df 0x297625684e90a4d 0x75252fc5410f49) (w 0xebc0444a61842a 0x2996077842294c7 0x29a533c34d11bd 0xbcc3564a6980fa)) (q (w 0x24be088892e94d7 0xb32536c4bb0a59 0x4444ae42cd8e56 0x257628a84408e57) (w 0xaec537c6830d31 0x29ce197838c94e3 0x1ac247dc65911f5 0x171a114c2290456))))) (q (q (q (q (w 0x1d52115c7190f2a 0x1c661ee85c78e32 0x1d563398353087d 0x1b5e15386d70e35) (w 0x1e2253ac23b05c5 0x29ba53bc5c10646 0x26bc34a4a6f856e 0x15ba4d7c5c10736)) (q (w 0xc8c5244a798066 0x208a53dc4150826 0x29e253ec2dd05b6 0x1b1c4314a798062) (w 0x28b2540c87314ff 0x2212541c2ed0d0e 0x2322442c6b50d8e 0x221644288830d7e))) (q (q (w 0x17742d083530aed 0x2a1e29b8a78950b 0xfc41c34a898cbe 0x14ac1dd86a89517) (w 0xa400643bb89e6 0x2a3e1ed8376951b 0x2a4620084711249 0x1e22549c65f1445)) (q (w 0x1f8254ac39b073e 0xeac2704a9784ce 0x1e5c2e24a99884a 0xb0c3754a9b8e92) (w 0x14ac4d48376953b 0x1ac430286ae9353 0x1762358c8f10d5f 0x10043aa479f8f3e)))) (q (q (q (w 0xd4c1c5475588e2 0xe62550c5a1153f 0xce2551c3e107d2 0x2a9621184250756) (w 0x1a52004c00901ba 0x2352553c4110a86 0x17842bf4a5994b2 0x2aae18b83729553)) (q (w 0x6fc16185c30d39 0x1a7633f89b4837f 0xeac1cc4aad89ee 0x1d22557c423084a) (w 0x1d32558c4f309d2 0x296a559c4f309d2 0x1ac43bd4a5b87f2 0x100423984228d63))) (q (q (w 0x2ade25d8526956b 0x83255cc4c30a4d 0x1f9a129c25d04a6 0x12ec43947e787b6) (w 0x2af61ae84449577 0x2afe4dd82b30f81 0x23ea560c34d0731 0xcec1c44ac38802)) (q (w 0x8ec0f24ac592aa 0xe2a0f2c57d0aee 0xe0a02ec05d07e2 0xe0a563c38b003e) (w 0x3742124ac98676 0x2b3648e84149597 0xd41c24acf8a4e 0x149c3e586a895a3)))))) (q (q (q (q (q (w 0x2b4e33f86a88f97 0x2b5612a80910145 0x2b5e07782e10509 0x1512029c053151d) (w 0xc6e31e831b0b82 0x1a2c12d824f0419 0xd2c1b74a8f8bf6 0x2a3e2ee8a8e8697)) (q (w 0x18f42e0832311b1 0x2a3a46cc8e31236 0x1f40064a8f8b46 0x2b6605280a7011a) (w 0x2afa56dc7990bb5 0x13d42954abf8c7a 0x2b76286843e89eb 0x2a120e0c2110381))) (q (q (w 0x31c2094a858ce2 0x183c3d94adf864a 0x25a433c47b38c12 0x149c4da877f0c0a) (w 0x7be0f7857895c3 0x2b8e33486a50aee 0x137e271839509bd 0x149c271c9230f6d)) (q (w 0x2b9e074828495cb 0x28c05280190111 0x27de23089f68033 0x252574c0e10509) (w 0x2560bc8177047a 0x283a575c64b0849 0x4d2507c45107ee 0x19e2576c06b01ca)))) (q (q (q (w 0x1f1c4c74aef8b12 0x246c3d889610cf2 0x2bc62328678931f 0x14a250bc037142d) (w 0x243c21848e591ca 0x19fc33d490f8a4e 0x26cc3e7467b89ee 0x130c16488d50cfe)) (q (w 0x2bce27186789367 0x28bc164860f1369 0x149c3be891b0c8a 0x19409a4af58976) (w 0x2be6030800c95ef 0xd8a57dc5b10f45 0x111457ec443078e 0x3257fc66d0812))) (q (q (w 0x4240994b0180ca 0x2c1657989f69607 0x2c1e42085891091 0x2c2609780350269) (w 0x4d4585c3110501 0x243a586c01f0052 0x4ba587c9b50c1e 0x28742ac4b118216)) (q (w 0xa1c4f681d49627 0x2c5e32c8284962b 0x2c662e681cf0aa9 0x2c6e2bb80570af1) (w 0x24244edc64313b5 0x14ec2aa4909919e 0x2c7e33288d4963b 0x111255bc463156d))))) (q (q (q (q (w 0x199c46b4b218802 0x292e18e8a4a9647 0x8aa173c2e70a4d 0x3fc37042118422) (w 0xe443dd822b81f6 0x16dc3b247bb8e9a 0x16c423d867c964b 0x1204196841e964f)) (q (w 0x119e2338a4a9653 0x292e22f831d0825 0x108a595c53b0c65 0x192c596c41f004e) (w 0x2cc6034899a965f 0xa04142826f1519 0x2cd62dc82029667 0x149a59bcb33084d))) (q (q (w 0x113427784bd0326 0x5f6120817c9673 0x108259dc485120d 0x1e7259ec0ed065e) (w 0xfbc299479d80d6 0x17941a78576967f 0x72414045e58cde 0x100423a88ea9683)) (q (w 0x2a3e3378a8e9687 0x1ea25a2c2c513a5 0x19cc2224b478cae 0x2d2e10e81d29693) (w 0x4c25a6c1a5025d 0x19cc4924b4f80ea 0x2d461968424924b 0x85a564cac71591)))) (q (q (q (w 0xf1c2224b538b5e 0x11cc2214b558886 0x1bc0954b578cda 0xeac2124b598346) (w 0x2a642114b5b8846 0x237e1ac88de9533 0x110a5aec64d0509 0x5ba5afc43f0086)) (q (w 0xd6c2204b618302 0x10042398b5e86b7 0x4442244b638cda 0x2d9e020844496cb) (w 0x252a571c5dd15c5 0x17c100494b8926 0x2d4632a8b5096d3 0x281e32880e3140d))) (q (q (w 0xc525b5c40108ea 0xf841c64b6d85f2 0x148a19dc33b16df 0x6242934b7187a2) (w 0x2dd6285892e96e7 0x2dde1f3832b0709 0x2de6074832d0841 0x35413784090175)) (q (w 0x25b41cc4b7b820e 0x1014211496d888e 0xd6e086835a96fb 0x4341aa8b7712d9) (w 0x10145a8496d80c2 0x19cc1a9857e96ef 0x2e062038b5e96ff 0x24925c1c5a70cf9))))))) (q (q (q (q (q (q (w 0x24443574b858812 0x1e6e03a879a970f 0x2e2632580e31569 0x20e1f68083014d) (w 0x149a1f6c34f0715 0xd8c21f4b8b89e2 0x13841cb84a1171b 0x13c44904b8f96b6)) (q (w 0x6b407081629723 0x2de62448b789727 0x2546074847512a1 0x110a5cac58f0cf1) (w 0x18b42a94b97880e 0x195c06a87a89733 0x15645a585528f53 0x2dda5a5c61f0c5a))) (q (q (w 0x18e45784b7781ae 0x2e6e2e6855695e3 0x2e760748659050d 0x2e7e00f80270261) (w 0x2e8624780750265 0x15623cdc79b0261 0xbf4529441b8836 0xbf610689d905c2)) (q (w 0xa0a12fc25f04aa 0x24da4ecc1c904da 0x93c100424b8496 0x19bc2bb493783be) (w 0x2a463398a9094a7 0x2e8e2ee866f0afd 0x18fc25d867f11cd 0x15bc11781da974b)))) (q (q (q (w 0x19fc3e54ba78ad6 0xa3c3fa4ba98976 0x30c06786e09757 0x1f0625d87c0975b) (w 0x1b8e20280dd0dc5 0x149a5d7c2a90419 0x101c56e4bb188ae 0xb244c04add8ce2)) (q (w 0xb1c34c49818cfe 0x1d424481349767 0xf6c0c5852a976b 0x4bc0388494976f) (w 0x134c4954bb98256 0x2eee1dc83489257 0xd0450f8917085d 0x130c16289b4922f))) (q (q (w 0x2efe27b8526977b 0x1f0a5e0c48b1431 0x2b0a3e1c65901e2 0x122447d4ac388e2) (w 0x2f161a981549787 0xa1a494c9290861 0x13bc48b4bc78c62 0x2f261d1836e922f)) (q (w 0x2e725e5c0bd13bd 0x1aa25e6c97f0c52 0x2bc25e7c67f09de 0xc742c78abf0f62) (w 0x2f4e1ed852c97a3 0x1122554c1df1551 0x6945b64bd581f2 0x195c16789d897af))))) (q (q (q (q (w 0x19ac2cf897e97b3 0x2f76131831497b7 0x1252359c48f0d65 0x2f7e097812b00ea) (w 0x27024abc95713b5 0xeee1dd83b90c1e 0x1d92571c59f15c5 0x41c5c24be18b72)) (q (w 0x27962e989e4970b 0x2d5a55ac64b1569 0x11dc5ba4b578802 0x2dde2448b7696eb) (w 0x2e124a8c65912a1 0x12043c34b8588fa 0x2a4e2c28a928f0f 0x2c6a544c5851511))) (q (q (w 0x19545944b1b8cd6 0x1e76247879c9653 0x2e4a49bc5a3126d 0x195c4ec4b9385b6) (w 0x2aa62d18aa893b3 0x2362004c6590011 0x11ac02948d9898a 0x2bfe0058afe80a7)) (q (w 0x26024b6c47d12d9 0x190c3c449818c82 0x29de31f8a768f13 0x2b5a54ac6431529) (w 0x19845074ad78cb2 0x263e31a898e941f 0x2c323d9c6030f65 0x196459b4b0d804e)))) (q (q (q (w 0x26be31e89ae966f 0x24a256cc19d15b1 0x18d457049298cca 0x2f462328bd095c3) (w 0x15ee2bd86250afd 0x2f3a004c4050011 0x131453b457f8cca 0x2a561ce8a9494ef)) (q (w 0x26ba507c639141d 0x19044d949af873a 0xe240138ac49367 0x162c2c888b6979f) (w 0x12b425c839097c7 0x2c1e5088b0697cb 0x18ca42ac8550821 0x3ec21946338a7a))) (q (q (w 0x199c1a0845d07fe 0xa42a7833888bb 0x325f3cb5b0a9f 0x199c45f4be980be) (w 0xd042b54beb8cc2 0x2bc25f7c53717db 0x1804303846512d6 0xf1c253496b8c26)) (q (w 0x14b21e3c4450886 0x3da253c67909c6 0x26b207bc00b000e 0x2c8c21680fb068a) (w 0x199c1a08432868b 0x109c1bc842289c7 0x278c20843799292 0x278e471891b098a)))))) (q (q (q (q (q (w 0x104434c80171539 0x2a76471891b082a 0x1bce36986f301a1 0x4ba57bc0e515ed) (w 0x2e3a591c10701aa 0x14240fd841903be 0x2cb409881a5061a 0x1a40038659026a)) (q (w 0xa0416d82dd0c52 0x18c45e180e9038e 0x130c5564b8f8f86 0x224c445882d0c7a) (w 0x129a5f8c891102a 0x71c5854bf387b6 0x13bc4544b0b81d2 0x2fd633f897d136a))) (q (q (w 0x205440c8917103d 0x18f42618bf4922f 0x2914277873097eb 0x224445588c117ef) (w 0x2fd448b4bf9918a 0x22e45fb88b697eb 0x1faa452c88b114a 0x2fd4261819112fa)) (q (w 0x21d45fc88a5122e 0x168c2fa81e915aa 0x80c35f858303b2 0x71c003830f03f6) (w 0x112c16d82dd0566 0x71c140850901f2 0x106411c817a914b 0xecc27084a1094a)))) (q (q (q (w 0x7ec4528023084e 0xbe43188659061e 0xb7416d87c30a12 0x4ac0e3828105b2) (w 0x122c5a9886b1616 0x18c45e18b8f08ea 0x1a40e387c3143a 0x1384213417b81d2)) (q (w 0x10413181fa8f87 0x1964143826f001a 0x245e19c8426914b 0x1afc34783950946) (w 0x1a3e16782dd0cb2 0x2b5627b84f11159 0x2b5441884ef1079 0x2c2e32e88749063))) (q (q (w 0x162449681df116d 0x61c5f84b538b1e 0x2d4c40a8b8f8d7e 0xacc2c189c90402) (w 0x2d4e16d82cf05ba 0xacc40a8b8f1059 0x2b525c7c2db05ba 0x24dc40f4ad58d7e)) (q (w 0xb6c40c84190e62 0x61c2618ae09787 0x2f0e1598ad51786 0x130c35f897d1079) (w 0xb6c1598bc31016 0x24dc33a86329787 0x2f0a319c4190d7e 0x2e3c16e8a4516a6))))) (q (q (q (q (w 0x18f455688c68ceb 0x22e435f81870986 0x1a3c3194b539042 0x229413e84750cb2) (w 0x5ec244848b024a 0x2d4c462427d81d2 0xb6c16e82b31072 0x230456a87308c67)) (q (w 0x291433a883b1156 0x2da45c785a30c66 0x34084804104c6 0x3a4452827d080a) (w 0x11d4244844b02f6 0x49407c82dd0916 0x10418781fa84fb 0x9f43d481c9001a))) (q (q (w 0x4aa13ec17b024a 0x3402f86338622 0x5ec07487a90ceb 0x9bc33a468f84fa) (w 0x5ec0748659050e 0x178c1af80468ceb 0x9f431940478482 0x129448b435f81d2)) (q (w 0x1014371814d072a 0xce43e146338cb2 0x1f0e33088688e63 0x1afc2fd851902f9) (w 0xe4c1d883a702fb 0x1f6426187ec8a33 0xeb41d2817c8fdb 0x1cc41c98519084e)))) (q (q (q (w 0x1b8c319814905f2 0x7dc02f800d080a 0x1064125835f0252 0xb6c13e868f0cea) (w 0x196416c82dd059e 0x11d4244817b01d2 0x19e431b886c82fb 0xd7e3bf896904fb)) (q (w 0x1f0c43843a58a4e 0x4742fa82008a33 0x28045fc411d80de 0x17d618a82eb10ea) (w 0xd041ed818b0ae9 0x240445488bf0fd6 0x160c07c85f51072 0x17c5b489370256))) (q (q (w 0x265411e811d001a 0x1224225840d062a 0x3a4142826f1682 0x1b1c131848b0cb2) (w 0x47623a86bf1062 0xf6c44884c31029 0x1fb43db89230a56 0x21c452283a50cf2)) (q (w 0x340ee8b690b06 0x4740c081ad0366 0x5ec36386bf1062 0x9bc5a084890896) (w 0x83423a848b0a32 0x98c5eb828504da 0x196407482810386 0x7ea08ec86b02fa))))))))) (q (q (q (q (q (q (q (q (w 0x414006417d83ba 0x4ac2fac1090aeb 0x5ec5b4800c8c67 0xc340fa81348ceb) (w 0x19d403a8008861b 0x47418681c90402 0x5f4106430d81d2 0x9bc006805f0496)) (q (w 0xa0414382d9059e 0x5f60bd80e90cb2 0x7c433ac3110269 0x1a3e08e80e902fa) (w 0xa1459989bd0e6d 0x4c40d280410d1e 0x3a432c81f1026a 0x25ea347c17d023a))) (q (q (w 0x1094006833900be 0xa14318826f16b6 0x4740bd80e90cb2 0x5ee347817d0392) (w 0x19d2398c4571385 0x1a3c0bd830d03ee 0x47608e80e902fa 0x5ee3ed81911015)) (q (w 0x5ec0c3818b0fb1 0x5f6161869882f7 0x58c11e821f175d 0x5e60bc893b02c2) (w 0x8f601a80390881 0xc3634284f90d51 0x109a33ac73f0691 0x149a347c61d0c5a)))) (q (q (q (w 0x27ba39fc52b073a 0x1b04438460b8c16 0x201423a88a8914b 0x11cc24587fc9203) (w 0x19ac43749019202 0x191c43949178cfa 0x24ee46a86d48c8f 0x225644a847f0ff5)) (q (w 0x24ee17884f71275 0x21c24e1c5b9107d 0x21ba49dc2911276 0x20fa4f7c86d0b0a) (w 0x128428d4ad5851a 0x1c6412486fe96a7 0x22525b4c52b0e7e 0x3244ac6771202))) (q (q (w 0x187448b4b8f81ce 0x21bc23f85a71636 0x1abc2e987f510d2 0x24ec14786630cca) (w 0x21c456a82f109ee 0x80a2d3c93b0cba 0x21a248bc5bd00ea 0x21944c8845517c2)) (q (w 0x2cd249dc245122e 0x24ec5db87e100de 0x91427b891710ca 0x108c07188109277) (w 0x1b54313865b1366 0x16e4325848b12fe 0x219c25d86d4966b 0x149c25584f7166a))))) (q (q (q (q (w 0x11344344baf89ee 0xcb44a588670cda 0x7a410381d70c92 0xe2c0148057008a) (w 0x15e03a844b071a 0x21a4323866d1295 0x219a323c44d0976 0x14a42558647166a)) (q (w 0x1d4100805707a2 0x1d94434405784e6 0x15c432899108aa 0x2eac49d8baf0b72) (w 0x9143e9892309ee 0x1f543998ad50612 0x21c40c682f10b4e 0x8542fd40578522))) (q (q (w 0x19ac4614215843a 0xcfc1b742458cd2 0x64c55c45a787a6 0x1f562e086fe8c8f) (w 0x230a49dc45b0859 0x15ca55cc65d0cbe 0xdc42bd45738c7a 0x13f419f893a966b)) (q (w 0x1437c493b8cba 0x7841ae857c800b 0x2ac37946f98ce6 0x13b4273874c975f) (w 0x88e11180869787 0x10825f0c3191359 0x2fc619780e70912 0x28621b0c03906c1)))) (q (q (q (w 0xa145998bf58c62 0x2fde32c80e91612 0x2fe63a687350691 0x2c9a5b2c35d16c9) (w 0x2e32593c66d0c92 0x2e363368b630802 0x19d25fdc91b0821 0x19fc34a46758dc2)) (q (w 0x2ffe06f812a97fb 0x262a600ca2b107d 0x35c098498b8082 0x2cc0064c03820e) (w 0x84c2a34c05804e 0x42c095420f841e 0x11f4038838a980f 0x302e08584409813))) (q (q (w 0x303630c86290505 0x149a5b3c04516cd 0x1a5a607c4bb089a 0x19b45014c118cfe) (w 0x304e19283449407 0x1c4e5d386dd0e25 0x2fb260ac4af11dd 0x269c3c888cf0c26)) (q (w 0x198c277857f0fa2 0x30662778522982f 0x276a60dc0e3025d 0x307e34a8c1d93ba) (w 0x2f42610c0590265 0x7042a24c238976 0x175435441c18a92 0x11bc299454589e6)))))) (q (q (q (q (q (w 0xf7a237c4d50a16 0xffc36c43df8b8e 0x27d408c8a0e87ff 0x309625c852c8b8f) (w 0x309e17782ed0e39 0x26824f1c3f713c5 0x1d43d540ed81da 0x30a60708bde9343)) (q (w 0x8b611682310ad9 0x75a615c47d169d 0x6b460d4c2d8b5e 0x246618e89189837) (w 0x2eba617c0cf0db1 0xefc5694c318066 0x132a619c4fd085a 0x1d32265c7230eea))) (q (q (w 0x1cfc5d883b9095a 0xfdc3308913085a 0x170c34b472388a2 0x30d6153826a8eeb) (w 0x1a5a61bc29f107d 0x1b741354c398d06 0x19fc4f183909877 0x1e7a61ec4f909fa)) (q (w 0xb0c3ba473d8e7a 0x38416d80208eeb 0xc7c19f89ac8043 0x1c0400181028f3f) (w 0x12b41d08be5064e 0x860d680208007 0x30fe0d681b30fb1 0x84620c6c71045)))) (q (q (q (w 0x12ac29f88630fea 0x19dc51c84bd0976 0x28ac465886b186e 0x8440e4a39941e) (w 0x12540e88af88043 0x4bc140812b0172 0x3845c981ad086a 0x21cc21586531022)) (q (w 0x27d407c87f50042 0x12ac61b840d0cee 0x218c25d84bd14fa 0x28ac465886b1472) (w 0x213c363885e8043 0x21ac25d80210173 0x865078a2b1196 0x32c25a84c71359))) (q (q (w 0x26b62d08ba2898f 0xe4251cca2b10d5 0x1a1c5354b938632 0xefc342839094d7) (w 0x132a621c6af0d5a 0x28b43578685077e 0xfbc2d68382988b 0x61c0024c47891e)) (q (w 0x312605589f70196 0x1aa461a83bf0e91 0x14aa305c6110c16 0x30d662183b902d2) (w 0x312e34382a30d59 0x30d625c8c3517c9 0x40c1df870117c9 0xcc3438a6b0d52))))) (q (q (q (q (w 0x664114809c8d0f 0x1bec397870b05ee 0xf04081852b0dbe 0x2f9461a8c430772) (w 0x27634384b90066 0x6663fa8bb90fc1 0x8a6114822f03d9 0x22e0458b610331)) (q (w 0x91c1a4856903d9 0x8a438e808b176e 0x662045c51d0d5e 0x26a0ccc7f5187e) (w 0x5a40b6871d048e 0x1c8439c808b05ea 0x22e01980f90e92 0x22c0c583b90a55))) (q (q (w 0x1c0409d81030332 0x1a1c04e86ef0e0a 0x104452d84b910c6 0x3c00b8013002a) (w 0x312405e80ab0de6 0xcc46582950042 0x23844788923085a 0x10e438486f11236)) (q (w 0x1ec43d787b701f2 0x147433c89f50f72 0x18e420686771472 0x11441fb86610856) (w 0x14ec5294013986e 0x14e2045c5970bba 0x26e19f83410e92 0x27626284b30e99)))) (q (q (q (w 0x5a62e485ad0aad 0x1fdc43f8c4710ed 0x2e4c208416d90fa 0x12ec46588848333) (w 0x30c2009ca390026 0x2384208842d002e 0x27d43d887af1236 0xfdc33086390cf2)) (q (w 0xcc62441ed88a2 0x1edc4708923085a 0x18e433c89f50f5e 0x7b422883f70cc2) (w 0xa5401080130453 0x12009ca39186e 0xd0c3cf4021831a 0x69c40542478632))) (q (q (w 0x1b14363887c8693 0xe8e1d185c48783 0x154a21cc0c1098d 0x3c1bb44c78b2e) (w 0x131e29d84c68d0f 0x28a2343c39d0d0d 0x19dc27788750d7e 0x12009c1eb0026)) (q (w 0x4c51c46df8156 0x1bbe35f88748027 0x1bc60d681b71035 0x283a385c0f909c5) (w 0x195c21a47398976 0x1a4e3498a5e8f3f 0x105a102c2050599 0x4c41f42cd8872))))))) (q (q (q (q (q (q (w 0x29ae14b884c94bf 0x2d8643a86bf10c5 0x2e4e03a85bb1311 0x1eac098833d0eed) (w 0x2c4a3bbc48f00ea 0x2c4e0e485af0cae 0x2e6e2d781c51735 0xa0450e82b30ee1)) (q (w 0x1fd23b8c1c90cae 0x92c18a4c31852e 0x6944994c3585f2 0x30fe14e87f49267) (w 0x21bc34f85bf151d 0x1b7c0688a89058a 0xe1c19e84330156 0x21b44f080750b76))) (q (q (w 0x18e41fb882910e6 0x5c18b84510cc2 0x2f441f8b13022e 0x1bd637a8273062e) (w 0x2f0a53cca79174d 0x4c1e8839b0dea 0x238c50784f109ca 0x10443d7878f11c2)) (q (w 0x198433c87b11236 0x30fc228863907ee 0x12541f880a68deb 0x340328af700fa) (w 0x2ee412f81050212 0x97e412880d0fba 0x278403785bb1515 0x10cc19e83170fc2)))) (q (q (q (w 0x97c5898bdf01f2 0x14b40c08193032e 0x4c215840d0dea 0x1ebc47080bd09e2) (w 0x104418b87b71246 0x198433c87b11236 0x283c228863907ee 0x2d8461f851d0cee)) (q (w 0x2d8212fcb610f5a 0x1dc443646f5987e 0x97c43a477190e6 0x14fc3bb89e084bf) (w 0x4c41f886b0ee2 0x23844718a0f017a 0x246c20883170f5e 0xfdc33086790f62))) (q (q (w 0x1bd412f84510c72 0x1aca12fcb610f5a 0x123c4d046f5835e 0x16bc2e485568ee3) (w 0x1f7635a88748eef 0x123c5c9425f84be 0x259c1a4881a901b 0x66c0d187d88693)) (q (w 0x202c0d587da904b 0x1ad44394825904a 0x97c4d0c4bb12cf 0x2a2661f886284bf) (w 0x2112545cc3f0fed 0x97c435484597be 0x123c098425f8d7a 0x93404f4a8f80ea))))) (q (q (q (q (w 0x5840b2817505ae 0xa44431409f80fa 0x218c35b887282c3 0x93612f887482eb) (w 0x303a12fc1c90eed 0x1144330863915e6 0xb5c2e3822885af 0x82114c1750e72)) (q (w 0x2ec400b80330b8e 0x23844918411085a 0x1ebc3db80ab1236 0x19e44fa8a0f0f62) (w 0x198431c83f70452 0x30c412689a108a2 0x8a606786de8043 0x7b2158c6210561))) (q (q (w 0xfdc20a8bb10326 0x5d22e3c4510c72 0x6045ef41758976 0x2f449185270d6f) (w 0x103433c8a0f0f6e 0x198431c86770856 0x297c36fc51d08a2 0x5d60ba89f501f2)) (q (w 0x1b7e4fa80f90dbd 0x5d612681750041 0xee41b4875b07b9 0x171c0cb8bad0736) (w 0x2ec450785230822 0x1edc49187b11236 0x1ebc470842d0066 0x198422886390cf2)))) (q (q (q (w 0x26841cdc9f507ee 0x840ba824d022e 0x5d63c187f48043 0x5e2126c0f913e9) (w 0x3ac0064179827a 0x1d2a2e3c7f101b2 0x1ea4006474b8d02 0x17c03780690fd2)) (q (w 0x1dde35e886a8eb7 0x27823c1c48f11f9 0x1dda3f4c3171626 0x91c16640218042) (w 0x114431c83f7067e 0x2e8444842cd896a 0x12d625d86de867f 0xe42010c02110e9))) (q (q (w 0x297439f822b0772 0x13bc08c80c70a56 0x7b40a9897c818f 0x13bc22884bb05ae) (w 0x46436388068233 0x13bc4fa80c70fee 0x23844e087b71246 0x198431c86790f5e)) (q (w 0x46622883f70042 0x9b42d483710af9 0x194c142886f0c5e 0x70c192834510e6) (w 0x2d0414088f710da 0x114433083f714fa 0x7b63fa886310ca 0x16d44378c1310d9)))))) (q (q (q (q (q (w 0x3403183890b52 0x1fd440888d301b2 0xc5c228866107ee 0xb5e2df85468457) (w 0x1ebc4708a7d0455 0x198422886390cf2 0x12640f6886510c6 0x103433b842b0a3a)) (q (w 0x23844e08033067a 0x1ce427789f50f5e 0x12f425684170742 0x246c1fb8119082a) (w 0x18e401086790f62 0x7b652f866108a2 0x24ec18f87bb0fe9 0x1ebc47084ef03da))) (q (q (w 0x105425684170742 0x1ec448d83f70232 0x114431c80210cf2 0x21aa08cc84d0cc2) (w 0x218c08c81ed8d9e 0x4fe09f8c348233 0x2c4006422b82c6 0x155415989b0868b)) (q (w 0xecc13080848933 0xbe4115815f062a 0x159c29c4085827e 0x30e415386930f4a) (w 0x19fc47886a91896 0x1e942b38bf8827f 0xbdc080860b048e 0x1cbc11880330c72)))) (q (q (q (w 0x23c435483bf0e92 0x198422888e1085a 0xefc3a4813f07ee 0x23c420b842d0d52) (w 0x12cc48d88e311c2 0x27d43d887af098a 0x19fc5008679141e 0x1144330863907ee)) (q (w 0x17d4419415f8042 0xa040e386cf108a 0x4c33b842b081a 0x1b3c40d422b921a) (w 0x8ac15982db13aa 0xa9e01084ef0a02 0x8427785010455 0x10e437081988457))) (q (q (w 0xb7436788b28333 0x13bc05e82a70456 0x26c3d2422b8042 0xa9c07088108137) (w 0x80a115c22b12ea 0x7245ec85b50496 0x13bc1e088b2854f 0x297c367822b0042)) (q (w 0x424095422b8232 0x4140bc43b380be 0x32c060819882f3 0x66611588628183) (w 0x13bc42b86cf109d 0x1b7a0ccc1990042 0x6dc43581ad13f6 0x8ae0cc811914be))))) (q (q (q (q (w 0x12f407c8c291881 0x147436f84b513ea 0x12d633b842b081a 0x7d614081f50629) (w 0x24f425983411349 0xacc16d89d512fa 0x2b4c1df823103ea 0x23c4095812f085a)) (q (w 0x1ebc07c89e311c2 0x19e44fa82eb0f62 0x18e41fb867f1402 0x12d401084510cc2) (w 0x297c08c81990456 0x1034126884483eb 0x14e600986770856 0x14e42a3c6c910e5))) (q (q (w 0x66411584b503ea 0xf020faca5f0232 0x151c25a88b3096a 0x8ac0fa80bd02be) (w 0x7d60cc811914be 0x218a115c4bd0dbd 0x8ac40741f583ea 0x8ae4278963035a)) (q (w 0x10ac206824d17bd 0x7e42bd424d8cee 0xbac2e983150aba 0x217a0fcca0115a6) (w 0x19840fc83c18d92 0x8c425989a483f3 0x2804569897d13c6 0x24ec47887b10cfe)))) (q (q (q (w 0x238421683410042 0x114431c86790f5e 0xf040cc83f70cc2 0xcf43da81f90566) (w 0x2384478812b085a 0x19e44fa87af01f2 0x1144330863907ee 0x9343598851109e)) (q (w 0x297c08c81990456 0x80208cc1f50042 0x2e20fcc1fb185a 0x66408c80bd02be) (w 0xc7c5f040b983ea 0x57e61f80b88233 0x15043d280ad04d5 0x103c1938a6f17fa))) (q (q (w 0x1d2433f8639002e 0xa0450e8498815b 0xc742e241998cae 0x103c056817d17fa) (w 0x1e5c471866107ee 0x18e422889e30e92 0x1acc43240ad8cfe 0x24dc17041f590d6)) (q (w 0x5e4006806911a6 0x20a4408886f0766 0x7d4271834909ca 0x13bc280834911c2) (w 0x40c00080d08457 0x12ac264822b0156 0x1ebc1fb80ad0822 0x13e42808a5f1236)))))))) (q (q (q (q (q (q (q (w 0x30f438086f709fa 0x19e43d8815f022e 0x114433080210172 0x16740cc40018c72) (w 0x138c4f0886f0392 0x114431c83f706ce 0x1fa2056c34903ea 0x2b407c8bdf151e)) (q (w 0x420b89750692 0xfdc215840d0cfe 0x1ec4471891b0cee 0x18e433c87af11c2) (w 0x1404277866108a2 0x60af8a5f0042 0x4d424a86c510e5 0x10341b383770092))) (q (q (w 0x1edc3a386770856 0x198422886390cf2 0xd24265839d03ea 0x10cc0178372815b) (w 0x1d1c3d788e10686 0x69c0fa402f8f6e 0xbc068c86b1052 0xfdc20780ad0872)) (q (w 0x198422886390cf2 0x13f427c850109de 0x40af8a5f0042 0x297c1b387e88003) (w 0x1ec448d80010822 0x18e41fb86610cf2 0x140427780d108a2 0x652f815f0042)))) (q (q (q (w 0x1674095870b10dd 0x2874006855900d2 0xecc32b81c90f52 0x21ac41489e1034e) (w 0x34418b83f706ce 0x246c1fb8001082e 0x19e43d788e10f62 0x13bc33084510c72)) (q (w 0x297c0af80210a02 0xbe4ba88108003 0x3460f0859d03fd 0xd9c4f0825f10e5) (w 0xfdc05e8417062e 0x198433c87b11236 0x1e0a0ccc63908a2 0x123c58141f580ea))) (q (q (w 0x219400681a700ea 0xbc0cc886b1052 0x2f407080d501ca 0x8428084ef0002) (w 0x2a72000c15f14be 0x40c17786fb013a 0x1ec43af867f1402 0x10b401988f11506)) (q (w 0x19e43d788e107ee 0x27d433084510c72 0x8c42ec422b8042 0x1cec1c7830d1886) (w 0x1bf43808411015a 0x14081831f0196 0x23c452f87b11236 0x8ac21683410066))))) (q (q (q (q (w 0xfdc49d89f50156 0x18e433c87af11c2 0x45c010866108a2 0x3112056c0b90002) (w 0x3042088baf0d0e 0x60c17886850232 0x23c43d8891b015a 0x10b401987b70e8e)) (q (w 0x24ec4fa80ab0456 0x19e43d788e107ee 0x8433084510c72 0x2b605c8001022e) (w 0xf6c0c189430eb5 0x3c00a89a90206 0x103c38081310302 0x2f9424a8bdf175e))) (q (q (w 0x2b428e8b390736 0x19dc215840d0156 0x248c47887b111ba 0x10b401980f90f6e) (w 0x297c08b800113ea 0x23841fb893b06ce 0x18e405c86790f5e 0x3e010866108a2)) (q (w 0xfdc33f84b30135 0x3204dc6610c72 0x69c09583b300d2 0x3e400280a91052) (w 0xb346224005822e 0x143af82f10202 0x244a002c03310d6 0xda4002851d0d6e)))) (q (q (q (w 0x283c20b83a1063e 0x19dc215840d001e 0x248c47887b11236 0x23841fb842d0f6e) (w 0x114431c86790f5e 0x44fa80f90cc2 0x1652f80210172 0x2f4070802f0331)) (q (w 0xbe59c8810801f 0x1652f800f0009 0x3e4358a8f10c9 0x27d400280f914be) (w 0x2d0443640ad8002 0x264060c3090566 0xf74306816f0a92 0x1d5c0c182f10276))) (q (q (w 0x2f9439081030e0a 0x244c39183b90df6 0x2ebc2078181002a 0xe6c25c84ad17be) (w 0x2ac056851d1672 0x1ccc33b842b081a 0x1ec446e87b90e12 0x23c454187b71246)) (q (w 0xfdc216803301f2 0x18e433c87af11c2 0x44fa866108a2 0x297c08b80210172) (w 0x3e40074099800a 0x2da41078308801f 0x14dc35785d711de 0x1a9c0ed8a22815b)))))) (q (q (q (q (q (w 0x14dc3a780ad05de 0x23740818003015e 0x302001c4ad0742 0x1abc05685d716d2) (w 0x1c445fc800305e2 0x244c39183b90df6 0x14742568bdf0302 0x283c20b83a1001e)) (q (w 0x19dc215840d0132 0x246c3dc87330026 0x248c3c787b111ba 0x3e44788a830f6e) (w 0x23841fb842d0066 0x114431c86790f5e 0x2e400089f50cc2 0x1452f81170042))) (q (q (w 0x3e5d088648007 0x2664358829034e 0x1f92056c6c5067d 0xcf405681b50ee2) (w 0xb04184824910d6 0xefc0c28bf911de 0xbc434286af188a 0x1ccc04c875f0306)) (q (w 0x3e44788a830f72 0x23841fb842d0066 0x114431c86790f5e 0xe8401089f50cc2) (w 0x3845078417005e 0x246c0028003017a 0x297c3db89230f62 0x2e433c83f70002)))) (q (q (q (w 0x198422886390042 0x2892000c84d02be 0x9a404d40038d9e 0x218a002c31d048e) (w 0x21ac148802f8d9e 0x266000802109de 0x30c06786d90139 0x21aa04dc4170822)) (q (w 0x5b43fa86f1001e 0xb1c07e86970b86 0x4fc148871d05ee 0x1c843a480050e5a) (w 0x238c07c84b30976 0xcf4517867f13c6 0xefc04d83170462 0x10b401988f115a6))) (q (q (w 0x1144330891b11c2 0x1baa002c3f70c72 0x2ecc62580c3019e 0x8c4002897d082a) (w 0x23c42168ad30066 0x1ebc48d88e311c2 0x280433c89f50f62 0x198431c83f70cfe)) (q (w 0x264000802108a2 0x3e1488a80800b 0x4c41f80050002 0x161ce836e8003) (w 0x4ba009c0e10de9 0x10b2010c1af0922 0x1dbc49188d7018e 0x2ab204cc66507ee))))) (q (q (q (q (w 0x84c102409b830e 0xa8c056c231013b 0x235456986990d2a 0x2b32057c67f0976) (w 0x2e61fb8b39097a 0x30633f82c51169 0x15bc306853513bd 0x132460e89d2818f)) (q (w 0x1b3c4404101858a 0x234c4a780848207 0x17842bc408585b6 0x4fe0cb8bd28277) (w 0x57e12781dd0401 0x231a0b6caed0be9 0x1b1c440416f8d6a 0x1afc4634185918a))) (q (q (w 0x6d617289be8333 0x21c20edc5cf0419 0x286c0ed42058002 0x80c11a82e313b2) (w 0x6c418a41db83fe 0x841d985748363 0x1a62115c1a701c2 0x2cc41154247983a)) (q (w 0x1cda115c491034e 0x6bc01082871612 0x124432680e10456 0x8ae36582048043) (w 0x1a0434185c30fa9 0xb841238573044e 0x92607082810566 0xacc175818117b9)))) (q (q (q (w 0x91c58f852710c6 0xfdc33f84ef0202 0x27f405741018976 0x170c35c887509de) (w 0x1534303860d0a6e 0x53c12481bd0a92 0x1d042d387cf040a 0x1e344b087c7157e)) (q (w 0x12ec1fb89db0ec6 0x204408089c6815f 0x2afc3be87cf015e 0x21944f0886b0976) (w 0x8ac29f820510e6 0x406366887c815f 0x15c2124c06917d1 0x155425d83170b7e))) (q (q (w 0x2874159886b0ab2 0x16cc0e48b410042 0x19341fb842b10da 0x86057820501c2) (w 0x9b411086cd05d1 0x2d0450e82870aaa 0x8860e485b30c9a 0x7643338341018d)) (q (w 0x1e3c06881ff10de 0x214c006875d00be 0x132411080bd01ca 0x20442d981c90f52) (w 0x19341fb886510da 0x8605782050042 0x2be07082e10501 0x21ca010c02110e5))))))) (q (q (q (q (q (q (w 0xcea010c0210c7e 0x1141b280c78726 0x71c1278ac50402 0x384574828705c2) (w 0x1140f440d180ea 0x7fc1438235179e 0x124c03a85bd122e 0x19344a5866b0c52)) (q (w 0x256429b886e8443 0xfdc298838d062e 0x93631f866b0926 0x22bc12284bb0235) (w 0xe3418b89590a6e 0x124c1fb824d0bf2 0x93631f81810cd6 0x207443f80c11179))) (q (q (w 0x19a41fb863f049a 0xc5c1c640c18626 0x14dc45989590a62 0x232446086430172) (w 0x30441188831176 0x1e6c0998313017a 0xd9402280430402 0x71c562833d018e)) (q (w 0x1d640688221037a 0x189431486690cd6 0x16f44a580750926 0xfdc215840d0042) (w 0x81436082050c9a 0x30648e89da8043 0x76a063c6c10409 0x1b2c43540d18392)))) (q (q (q (w 0x814010844d03b7 0x8863358b828043 0x15642aa80270dd9 0x18943148287049b) (w 0x9a601087f484bf 0x23c454e82ef163d 0x1dec07f80fb056e 0x2adc48789b50efa)) (q (w 0x18fc33283f7032a 0x152c277867f0976 0x24b2135c87310d6 0xb06142828104da) (w 0x9ac10242cd85c2 0x8144e382690456 0x9ae0c4890e84d3 0x9a610286c104d1))) (q (q (w 0x114c22686cb0ffd 0x86102802104d2 0x2132134c4f104d5 0x92406840218042) (w 0x155a124c7a90b5e 0x932135c5cb0656 0x4ea17bcb411436 0x1562184c20d06e2)) (q (w 0xf72186c6190c4a 0x18144da4313832e 0x274c4e788d6864f 0x21d219dc4bb09de) (w 0x8a4374433f8cca 0x15c4e980330f8a 0xafc32283f70606 0x191443a833b0976))))) (q (q (q (q (w 0xcfc08b8021057e 0x81435c822b10d6 0x8a45d580208453 0xcee1fb89088453) (w 0x7a2114c22910e5 0x2fec3e7433f846a 0x11344354343862e 0x22c2114c22b0452)) (q (w 0xd26000822b8206 0xd24080c6cb0201 0x16cc3d143498452 0xdbe1598a4e86d3) (w 0x1f4c1b8c69911aa 0x6043b4876f11c6 0x13bc48788d704c6 0x19141fb86650cfe))) (q (q (w 0x66446284bb1102 0x8a4440802101f2 0xdc20ccc3490002 0x1d744b088f10f8e) (w 0x10345ef80bd082a 0xdc633f83f70856 0x6040d68af51041 0x231c277826306e2)) (q (w 0x231425d851d0c8a 0xd240cc88050d7e 0x411488810042 0xacc0c083148333) (w 0x98c34c8ab705d6 0x231c33f84ef11aa 0x1df43ae88f11102 0x10544b087c71236)))) (q (q (q (w 0xfdc46284bb0192 0x840cc86bf0c8a 0xd2400082291102 0x218a064c42b0a32) (w 0x32606486cd0452 0x8a4064844d0455 0x32422681010002 0x199c43740c98452)) (q (w 0x4600883728203 0x1bc2fa80df013d 0x31e06380c8813f 0x55a060c0c10a45) (w 0x199c5f640c987b6 0x6662ef857a82af 0x4aa114c06b17fd 0x1d412b422b80c2))) (q (q (w 0xcc40e8855884af 0xdc6020857c8693 0x27aa1b9c295107d 0x162400043778c9e) (w 0xbde0e482f6871f 0x1f320ccc34f0331 0xf841cc425584aa 0xe762cb8b1c8737)) (q (w 0x4ba1d9c6671469 0x8c53143b9892a 0x88e1da82228783 0x662135c5ad04d5) (w 0x11d460141998b42 0x103e32e8ad287bb 0x11ba20bc63517f9 0x195c1a441a18342)))))) (q (q (q (q (q (w 0x10ce3208bb28693 0x2e3221cc66717dd 0x198c2a2445388e6 0x124631f87c088df) (w 0x2e21bcc65906f1 0x113419d40b9889a 0x97e30c825e8677 0x1cc217bc65705ed)) (q (w 0x178402344998cc2 0x9a622c8268808f 0x27a256c64314f5 0x1f0c1d2409f833a) (w 0xdfc1be815e874b 0x83421183ad0672 0x1c10e81d504da 0x18c42138551166e))) (q (q (w 0x136c142862b0d46 0xb9407782810ca6 0xdf62c3843882bf 0x2120bcc0d302f1) (w 0x8ec0234085833e 0x3f607e8268808f 0x4ca11dc2990fe9 0x2eea134c19b0bea)) (q (w 0x113c444437f8e7a 0x17d409743ad889a 0x10e60668810884f 0x2102160c2e30581) (w 0x1614424444f8ee6 0x200a25acbe3108e 0x211a25cc7f30b16 0x113e3b9844f0b1e)))) (q (q (q (w 0x132e425858b1185 0x138e41f859110d9 0x229427ec8cb14fd 0x52e0a584a88a03) (w 0x2294298c7ad14fd 0x14e62b0842c8a6b 0x150649b80e10599 0x1502160c6530581)) (q (w 0x30fc4e5881100ea 0x21ac31c80010172 0x1f7429a86530a02 0x272a05cc8a514fe) (w 0x30fc160893700ea 0x29fc29a85010002 0xb022a0c0bd114a 0x2e22a2c075126e))) (q (q (w 0x229400089ef0a82 0x2e41248c3e8173 0x14d428088a514fe 0x163c2c2888c8173) (w 0x222c2c488b68a03 0xd8459a45018a02 0x82e10585e1126e 0x271205cc6c50171)) (q (w 0xcf45554535880a 0x85c01284208a83 0xefc33a4335866a 0x14ec2cd89988a8f) (w 0x157614788808a9b 0x15c621d86c310e1 0x127a2b9c29110f1 0x127e27c83fd0d0a))))) (q (q (q (q (w 0x15c63fa8a6b0ae1 0x15722d3c5a51345 0x135c1cc455d852e 0x193c1ce44d7899e) (w 0x16b45cc8b508b8b 0x173e32885c9065a 0x19442678403083d 0x182e03a897a8bb3)) (q (w 0x193e103820905fd 0x1f82334cad510c5 0x116c444467587b6 0x1a1605880f28d07) (w 0x1a0a343c3f50765 0x1304296468388ae 0x101457c44c187ae 0x12245f88423025a))) (q (q (w 0x2e2a349cbf10bea 0x136c3494697831a 0x87c00c469381c6 0x6443eb40198146) (w 0x12245fa40a38fe2 0x174c2fd46a795ce 0x10c40198bf88d53 0x29e421746b3885a)) (q (w 0x1ade1d983410c26 0x20a409980e70be9 0x24c40c38075176a 0x1b0e0c0881110ca) (w 0x21ba349c6510d25 0x1a4c43246b78d6e 0x27c5ac46939022 0x1b2641487e1013f)))) (q (q (w 0xb0438a89370d6d 0x21344a0839100de 0x23840f580b90fc2 0x13f433086b78f1e) (w 0xf4c39f8a7f0522 0x1b7e22b852b07b6 0x1f4c0ab81830bb5 0x233c3b6876f0f26)) (q (w 0x1c8449b8799116e 0x3a4160875b044e 0x180430188590c6e 0x1b7c3d786790bfe) (w 0x1cfc53f84fd0cc2 0x115c29583db07a6 0x2af 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(1,15100510272),(2,812120101274010197505650245700),(4,8412688192242479177875),(7,8322490421),(8,812120101089475198925517660165),(9,8301940156211544694937),(12,515044718533180521813973803150),(16,761165517469425716),(23,1843264),(35,72241213829253783685759111),(41,99135754568056224505602065),(43,4685909879624235917343),(46,8560262138234951311495),(61,47189460025189667374672626098035130385),(65,7563957791726800871560),(66,7121258456903845126292),(69,140203236565190),(71,4422080338314117699579800034803847),(74,549707643026093256057979797638),(76,8701468186056464608368411730452501),(77,2576175539736011340464119670366237),(78,32945590042491546430193692),(79,626464157034196879280077701265),(81,5756068777312087449624),(86,274855634311405921422960656412),(87,815247201072816281),(92,16979255381),(96,2048763558749591434808852929445961),(99,92915712581717),(100,812120101421584147895967621137),(104,9335097462316812542088),(118,8449599696438547423365),(123,954862087519248519),(126,35666890761360860283920409),(128,15436013655),(129,136354542321728),(140,27203967239142594794635270),(141,314466089824209518745889587232),(142,8265100717857529208985),(155,8302021240249378193558),(157,9076843046387410395302),(159,106389051208817216156344337),(162,9224371956933029240979),(165,75566055071195379099197599),(170,1040457422433992870),(171,263420783623539841065782517233225407691781413542297631),(175,139102516584605),(176,12885893173),(180,1139536613296603300),(182,65289410665547110829727895),(183,139104864944248),(186,85772108210197),(188,67103500276667713489936531),(189,711654512695975969),(190,114852565098911131373150253),(194,136347764326464),(204,127007486189734),(208,8302003224201131188381),(216,7121298999746992775313),(218,1139510222534189209),(223,2535603289261842402432283144724521),(224,59156568563266547544185103954687098884),(237,2039904),(242,74357498236005667501834374),(246,1581152),(247,616568497283720817802066059390),(249,9076770979996205498463),(250,8301940149613803806870),(252,54408155911284314405404804),(258,136346421878869),(261,574474001590633507421867573417),(263,107598678058756990325727277),(264,4575283472122610548773),(266,1071984268623061157),(267,8560320698775009263749),(272,1121530463137759401),(273,130302598054029),(276,7416311779893550694533),(277,7416311777694326096007),(278,108203214755541699262930991),(285,10201079849),(286,999917878961578119),(290,136905774579814),(291,20771662175343573903664473109309235260),(292,1139536611954204825),(293,106115355779241),(294,604184865318429938479321612437),(297,12953534641),(298,7674633752569565028488),(299,70125113998060368868745369),(303,74659729681894429093699748),(308,7969709598505209757828),(309,125907840344228),(318,13872978430672996466776),(320,103366241058964),(325,9408812373322977427551),(339,8449514115399096279176),(342,14020088509750529646652),(344,75566903486297736943493277),(358,9002826355171669549204),(360,106115557081245),(363,107603142224867673034735652),(367,2535603292888287801877792377241620),(368,103915996954781),(369,139100905971886),(371,2576168112700238546999185020272672),(379,70126147101307335890870441),(380,106115691282591),(381,7969862721992052097160),(382,9408654724793481027741),(385,38388006895679902000398401),(388,74357498236005666696560809),(390,1112516666678870180),(393,831925025839625061987854589985),(397,107599010100150317097787465),(403,2535595865248236584062326535585824),(410,70126147164368727669645445),(413,255046177048825345263880806473),(415,126455716831366),(417,115761915767733925257584722),(418,83023128215684),(420,8560320698774204096645),(421,446504633550722664533097488588155801600006),(429,8191327264457945718919),(431,13024428203282357092440),(432,963883583378350217),(436,1121531562515169449),(439,869291495843684413),(440,74357498236005667501695111),(441,11275280437),(443,1139538264443338916),(444,66498779337646440900370566),(446,13208364209366677250121),(447,274853519318478454370626551814),(455,544992185599828041),(456,224306412503116),(461,119860794851529),(462,1099008066954502308),(465,1639370194458026028),(466,4624919264543238402428341316157472),(470,1008916273667170389),(473,103366958029716727928602697),(476,5030592243528567785179883496456340),(477,520009949623907065356184682592640187359264),(480,108313439338637),(483,5152341173534668555026307715653782),(494,968391028141875336),(495,3542180230654153293840),(502,70126220906302428560302216),(511,1787976886391980036),(519,14093884498194371297374),(521,12544200349672429617172),(523,14020097521899533074524),(524,106115557138606),(525,604184865318429941228973097109),(528,990910679573102740),(531,7969714103204348854404),(532,9408852906269715611798),(535,12617996333166656798742),(537,14020088513049064284205),(538,9002880402216092672153),(539,8523247041900530950301),(540,85767611654165),(541,12886376473),(544,999917878962077846),(547,1013428127551529110),(551,1026930677478531177),(553,75264118773201901591314632),(558,12618036865012607426579),(563,102762421323924269040902169),(567,14093884496543895789647),(582,977347096280104984),(584,126035128817741066922393660),(588,299616552193190518949981863958),(591,15495837029652341907482),(595,2454463750953809599533818548191264),(598,6896269356938044451899889581867012),(602,1035953269896061033),(604,8486258962214796730392),(608,106389051190796770332639261),(611,1099008066954502340),(613,9371981909726180876393),(619,139103053717710),(623,1135030266232471708),(625,125355600846953),(634,106389051190798420002734111),(638,16979918969),(640,1035953272043544681),(641,38084668604606074516504606),(644,117658348609669),(648,9408830389920510238877),(652,16644751479),(658,2454411750822624829774249354067988),(663,8302030247444471775368),(664,16980017273),(666,64381867651527906635710611),(668,6936876271849708409218719309029458),(672,99139259899807235830259720),(674,76473081391710391359447188),(675,33551454954395203388096516),(677,2039872),(678,1040457422299799716),(679,1049450876786745509),(683,1062977070777794724),(686,136352327180313),(696,16980017304),(697,954868682239672373),(698,716156463525970052),(701,1071984270166769830),(703,14093884498193632993367),(723,1121531562649362633),(738,1139540463600836772),(739,6678405983748827086872),(743,9335083944373252595860),(748,1139531116745236676),(754,9408884439714182586569),(762,87421443301508),(773,905329639316308121),(779,129359564235807841105625138),(793,5903674260050381176964),(803,106390084249006641569603613),(807,139650795937950),(820,12886278197),(826,79171347423305),(829,38388006895680449608409117),(833,1008916275814670423),(834,6641530511650326749316),(835,103370942566972344440119369),(837,9408947493956987871391),(839,1022438075987951764),(841,76472417124264057391087644),(843,106389051208817217095868447),(846,2576175539736011349473519827648544),(851,73752334214799069785006233),(852,1062977069368344687),(855,1720444884026638398),(856,1589840494832894014),(857,465525886129820185030955788999480819941448),(859,2531871966025358901794310444965067246756056988822477897744),(865,527413539607523970261977727009),(868,626464157034187869881463193616),(873,213856219611140),(874,2039932),(875,2324523968508660645906),(876,218254266122244),(877,93394131665628081068408852),(878,222652312633348),(881,959366236768223379),(882,15384998937023700566036),(883,1026930671908069381),(885,2140029502323630850052),(887,1581182),(889,15717068780756244143063044),(892,8560329705974398263431),(895,3320765255823988736044),(897,3547417),(899,3547421),(900,3547423),(902,3252517),(905,59485346393230877836646678015892307972),(906,3350823),(907,9002984003701568995476),(908,3320778767723590647824),(909,217707194990636),(910,222105241501740),(911,224854020571180),(912,216060075294796),(914,9187541525778134745284),(915,314471832406338143370275766292),(916,3252537),(917,74356907868128918866485383),(922,3252551),(923,7896021713497137275014),(927,12986944728738331992096),(929,3449161),(930,3481929),(931,3514697),(933,126035128804232467466305562),(934,217709342736460),(936,127243944051482240049889330),(937,3318097),(938,1040453574143418569),(941,6678482547141717557264),(943,14093884498192089227295),(944,136903761535062),(946,136904768676053),(947,113260906135695),(949,314474552673922235021151223861),(953,1026930674324283433),(954,114852565098911131977130029),(955,2089056),(956,8449581680390435315848),(960,1121531563521802441),(963,1031448024021803144),(964,1032474637598514425730978979908),(965,3449189),(967,3383655),(968,3449191),(973,4949472509238332382405489346134164),(974,1031448023216103557),(975,8449478080004806123673),(976,4095636594410358423596),(979,76170776109298042581254292),(981,8302007721203017785480),(982,12080586817),(985,37783396443447944108728380),(990,139642339319839),(997,2576168112700718175857000131002400),(1006,2072702),(1011,7822068058931142991945),(1014,9297861653862831333392),(1030,1013420430231675033),(1042,725163654659670032),(1048,1144031963700273247),(1066,19275915537287626663686616996913905672),(1068,125356406153333),(1069,9371972920119112179817),(1070,9150274193224595308596),(1072,136904701681880),(1085,1843320),(1090,8456732736),(1098,1121515609998917656),(1105,1008923978503233625),(1106,2072696),(1126,954873080286290009),(1127,103366958043230825345597513),(1128,123159664599129),(1129,846776247090651269),(1130,14093884498194169839678),(1131,103367511432038939215175702),(1132,15385147562958430838861),(1133,9003038032051945513128),(1134,3416421),(1135,9408879927867479834831),(1136,3383639),(1137,3416445),(1138,14056855885013754445856),(1139,2535603292888878138225496202870816),(1140,309521885785522518650746675232),(1141,9408812373322977501337),(1142,99516071190662),(1143,38387490413869084560539692),(1144,3383679),(1145,14056991008397483294782),(1146,314474553190408551085539557407),(1147,135802303979668),(1148,73752444949314405024301189),(1149,7969952822025367494789),(1151,108203214782563847118823494),(1152,977398225181523992),(1153,977347095474798616),(1154,14130750960895399886936),(1155,8117540287063797440665),(1157,1121531562716496053),(1159,2393564522011669832017055712542742),(1160,14130642861308324216864),(1162,64987179143083960426365063),(1164,881448370657337257603008897060),(1165,3416405),(1167,73753182891143743537709225),(1168,2393564522011669832017055712854048),(1169,3514721),(1170,8523368657784919367830),(1171,3449173),(1172,945889557857576023181557948438),(1173,73752777004220180550230217),(1175,8191327264457543114887),(1176,119307279958088),(1177,869283249036443676),(1178,689132662241525788),(1180,8117540287063462060180),(1183,7379386762146062336052),(1184,84122639433780),(1186,1098981675319402643),(1187,1098995419684708499),(1188,117110136283270),(1190,968384434159108228),(1192,990910129817165977),(1193,139654620700759),(1194,8560262140434176327816),(1195,107900356057288093106585673),(1197,2352999702199755993894608833871892),(1198,7969961827575153287318),(1199,7969952819276588228755),(1200,3514709),(1202,1044941227764777096),(1203,2089084),(1204,3449209),(1205,36573843412016810471006228),(1206,8449622213886123122823),(1207,314472436869243447634991497248),(1208,8560329678483520290951),(1209,1040442026653720711),(1211,7969862734086948462728),(1212,118207768879236),(1213,905329639316308104),(1214,38388007003775639376035900),(1215,1121531562716471449),(1216,14020097521897922011165),(1217,74357940935342691024781490),(1218,7969952819276588228756),(1219,623993719446414914264226988204),(1220,8560302678878136598664),(1221,972869339471618183),(1222,9298113886230101631065),(1223,103065538353158300222816316),(1224,116561655111769),(1225,136903425425472),(1226,869298093920936096),(1227,86321931657350),(1228,8560320698775009566884),(1229,7969714102104837128325),(1230,74357940935341590908985522),(1231,8560262144832491298952),(1233,1121531562716471497),(1234,4095636601008770613294),(1235,3449175),(1237,2109610787560398836092710112460808),(1238,1148544912062988454),(1239,114861087508177387602452557),(1241,314474553264218049226603929629),(1242,2535603292888472296343975930331168),(1243,2535603292888472287334577115463712),(1244,15200680133768086650940),(1245,8458230324885248585012813404741700),(1246,968391031027835033),(1249,16712015912),(1251,2039934),(1252,8412616104406569263134),(1253,125357748330601),(1254,109413085282471),(1256,102762273731957281459183645),(1257,14020097521899197399100),(1259,12618144956902162473030),(1261,102762421323925919114084425),(1262,3121493),(1263,332154142371945100605128185934290384232468),(1264,125357748035653),(1266,1062977067220328529),(1267,125905154768936),(1268,2352999700990719471290939779293204),(1270,1098977826827509908),(1271,126459139006569),(1272,841834289141892124979080306756),(1273,841834289141892124979079913492),(1275,106389936675054051691593757),(1276,12886278169),(1277,85768417288277),(1278,7748194942241507977804103924850732),(1279,117112149426308),(1280,38388007003775639510253630),(1281,1121530463204860057),(1282,9076811516241478590614),(1283,9335025395928627650713),(1284,7969709596305985249416),(1285,7969709598505209872532),(1286,103366240837765),(1288,1035937873579024425),(1289,4095636596059961507884),(1290,138552693170293),(1291,9076843046387410083975),(1292,7969952822025031950489),(1293,124807187701924),(1294,124806717800596),(1295,13208332683068834390054),(1296,9298023808193663434908),(1299,38388006850642804872568861),(1300,16644571177),(1301,1843241),(1302,14093884496545103724606),(1304,9076870068535266418886),(1305,73752444949314401467441285),(1307,16643432489),(1308,786473),(1309,14093884498194169970750),(1310,138548934615101),(1311,9298194926832661831741),(1312,8412670170691841892436),(1313,12618117933655130808342),(1314,138553766912117),(1315,9150539889658148102169),(1316,3136320334185749331972),(1317,102762421346446116274118676),(1318,9076766473646993752159),(1320,106389051208818866430148639),(1321,9408911461862038323398),(1322,7932901679850289528979),(1323,968373436358566035),(1324,2576175540340474259280834415018016),(1325,102762974748767778006278212),(1326,106390158035981287140532256),(1328,1026918033095172228),(1330,73752592536779443454517405),(1331,9408812373322977894601),(1332,62870636594536924620849285),(1334,106390084249003342833516576),(1335,14020088509750529499195),(1336,14020088509750529450013),(1337,70125667490469417988456581),(1338,1139542110049312935),(1339,126035128849273411341033549),(1340,7261830582517546880698291272876055),(1343,2072640),(1344,1015872),(1346,1148544913740849353),(1347,108203214755541699463929863),(1348,12886147193),(1349,105563317805080),(1350,108312969494662),(1352,1040449725718405270),(1353,13208413752811003355174),(1354,126034354072504369630814285),(1355,12953460752),(1356,5111771402567281864138860839272596),(1357,4021840617514677665836),(1359,70126220906306276918108296),(1360,8523368657784785150088),(1361,14631444681),(1362,604183655912936430039030988932),(1363,517285692445250616277695290870702271012946),(1364,1108012515215138985),(1366,2576175539736011340464119670374431),(1367,73752518749803148616515732),(1368,1824027674583752780),(1369,1783495277937418316),(1370,1121517267924459668),(1372,139653412757623),(1373,138544975421525),(1374,74357461274957479163379847),(1376,981902929958609095),(1377,968391031363379333),(1378,574473094970082794893887996036),(1379,8560262142083443769477),(1380,574473094970082798742581878982),(1381,73752444949314404689027219),(1383,2352999702804366491168061698342932),(1384,65289669010057028514799751),(1385,14093884498194169970782),(1387,959366238379032733),(1388,62870636590033325060661384),(1389,1765480330611507246),(1390,1148538315999994054),(1391,102762421323925919113617413),(1392,2535600813381616266739538607964192),(1393,140204444541154),(1394,13909281932424078098464),(1397,9187451443338951557268),(1398,7969898762884168753285),(1399,113643491687329514750935113),(1400,13872496543862660702281),(1403,7969808679346279424133),(1404,905307647540011140),(1405,1121531562515169481),(1406,4990042280206309504225034221305990),(1407,75264118746180302954217619),(1408,689131017068421254),(1409,7969714103204348756103),(1410,20106967047813608239390048746373120029),(1411,1035937876733272169),(1412,972865490711117959),(1413,17046642807),(1414,7969880755084138324101),(1415,170160791926406762045179126039182974386198),(1416,7969961801734012739732),(1417,1031432078955454612),(1418,73752887527039391577047172),(1419,959370086871089300),(1420,9003056068993060610221),(1421,9187550532977523703905),(1423,14093884498192559169598),(1424,9076770979996407218326),(1425,7969961813278951940243),(1426,136903627808969),(1427,136904567349449),(1428,8449622216635707965641),(1429,75566940623003906559590578),(1430,9003002018649834406021),(1431,9187469459386929922181),(1433,9002898420463094104198),(1434,71939646596761015184359593),(1437,8302025742199402438809),(1438,8117540287063193264261),(1439,8302034753247350694048),(1440,1031427680908943508),(1441,1148536116774953113),(1442,114852638899398225093468189),(1443,1031423831812767891),(1444,8523368657784919343254),(1445,70126147096801536703266948),(1446,7969862721992052097172),(1447,7969898756286629200020),(1448,8449581680390569533588),(1449,9371954918371362455710),(1450,9076770979996205965462),(1451,1121518367436087446),(1453,9002984002601856114836),(1454,1121499673456427156),(1455,9076798002144061571207),(1457,1121518367436087431),(1458,74357461301979076927676551),(1459,9076770979996205637767),(1461,1139528917520195737),(1462,7121289985950399856799),(1463,8560262141533687939208),(1464,12987449133546267705432),(1465,106389051217826615440695321),(1466,1013428127148531847),(1467,1031441426146336915),(1468,8449599694788474871961),(1469,968373436022988947),(1470,9003002018649833898131),(1471,8781695141207319584934),(1472,9076798003793396162695),(1474,1040449724912705683),(1475,314470019017617729175188652064),(1476,9187469458837173674137),(1479,959350843269857414),(1480,2393564521407059343750802237030431),(1482,113643491687329514616717385),(1483,9076798003793396162710),(1485,125907236135081),(1486,959366238378950809),(1487,972885831676248197),(1489,1148545463832068262),(1490,314474552895283167754157989920),(1492,2576175540340953888138649257287712),(1493,10201079861),(1496,106389936675054052161806368),(1498,7859218291844841676948),(1499,106389051217824415410806801),(1502,2535603292888472296341775363342365),(1503,106390158035981836895911967),(1504,9187437930889862357145),(1506,1040457422434017446),(1507,1098994319703179412),(1508,812121612837113087063264665670),(1509,332154142371945100606013643177120267698261),(1510,9187523500931043066009),(1511,574473094970082794893888102536),(1512,448172077617814162800445661257),(1514,9076798001593970114583),(1515,7121289985950399848601),(1516,1031430430090764457),(1517,136904701550745),(1519,5030592243528567645568295047970964),(1523,4949484888639168088682494141178004),(1525,136354877857879),(1528,990909029500002437),(1529,20106967047813608239381041546313072657),(1531,7969952809929397239961),(1536,1843368),(1538,108312298430598),(1539,7932820615056929751176),(1540,70125630574459423940616337),(1541,8191327264457341788313),(1542,135802303979684),(1543,106390084249006641502658592),(1544,14020097521899197530172),(1546,2576175538225075449395465706487852),(1547,314474552969101674194794111049),(1548,106390158035981836896362576),(1549,7969952812676565639318),(1551,20771662175345689855908208085115224137),(1552,7969714099905612619911),(1553,448172077617814162800781205577),(1554,106389051190801168849281056),(1555,1819524072808636460),(1557,7933005268139210096788),(1559,14647097629632178044934),(1560,10201538613),(1561,7748727257969816292311925057536079),(1563,11275280409),(1565,2140056527769685770244),(1567,10201538625),(1568,106113342079004),(1573,14093884494344268259387)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2731184,get4 s2731184 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2731184 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12c4426815f1021 0x149c53f829102ae 0x1b24408415788ae 0x2e435b84b1126a) (w 0x1ebc13e41838956 0xf6c0ab818304fb 0x14ac293873f07a6 0xa4427e84570cc2)) (q (w 0x115c330835f14fe 0x209c04f87de82af 0x24d440884db02be 0x6340c981970522) (w 0x13f405c815714fe 0x29fc12487ac813f 0x2d3a04fc09f09fa 0x222c07480f90912))) (q (q (w 0x180c31b88590862 0x27c43241578cc2 0xfd407c849882bf 0x1eb407489070262) (w 0x55c0af848900ea 0x27c27e845711c2 0x115c330827d14fe 0x25a40ab867882bf)) (q (w 0x2ec43bd877f11c2 0x115c330815f0956 0x1eb20abc09f09fa 0x219403a85b501a2) (w 0x27c27e8a7f02ae 0x2ed407186c281a3 0x1a4c41641578302 0x29fc0c0818d0326)))) (q (q (q (w 0x2e404f80d102ae 0x8bc56d409f89fa 0x3461be8a1f0e42 0x1fd404f84ef0fb9) (w 0x16d41968386813f 0x57e14e8a7e82af 0xcb40b4409f813e 0x21b412481c90ff2)) (q (w 0x27c2c4858509fa 0x60e2988a7f053a 0x9244e580e90a89 0x27c27e87f510de) (w 0x29fc14e81830a62 0x60e3638876813f 0x8be46185891125 0x1442124c0e71695))) (q (q (w 0xe41c1427d8806 0xd1c36e42c1871a 0x27c435435f8e3a 0x1174389409f8d8a) (w 0x115444743878682 0x1e3c1c344319162 0x134028877b11c2 0x199c22a89ab0a56)) (q (w 0x65c3ec404d8682 0x11643fc40518326 0x2b74551438788aa 0x12662ef8a3088bb) (w 0x32258c61f087d 0xb244da44db958e 0xfa42f3821489fb 0x107a288c2070726))))) (q (q (q (q (w 0x14aa124c4210492 0x14541b14531832e 0xac2221c443088a 0x27342bb42b18c36) (w 0xa7443145158af2 0x176e1a6843e8a8b 0x176a2efc65d1159 0x12c22edc50708ee)) (q (w 0x17fc34f44b18c32 0x134413e45e78d36 0x17fe2368a4684fb 0x19ac29d85990aed) (w 0x112c33c89028aef 0x1ac2ba87da8c03 0x414580407180e2 0x2c24038882d0fca))) (q (q (w 0x2d6a038c135025e 0x85a2bac6210c62 0xe42349c1d1143a 0x2e4433469b895e) (w 0x24d4142469f90d2 0x1ade13982b3058a 0xeca361c2bf00ad 0x136a27cc3fd09f2)) (q (w 0x19cc5c2847d16ce 0x17242e244db86a6 0x161d080048b8b 0x27ca19ccb5b0671) (w 0x1bfa1d0c63908c2 0x30c61743bd877a 0x1b763d984148d93 0x1b7236fc4d50841)))) (q (q (q (w 0x196420f46dd8c72 0x1ba6243841e8dc3 0x1b7a376c63f183d 0x141c5af46df890a) (w 0x1bd62828b5e8de3 0x1bde05c863f1189 0x2c5a37dc0e70849 0x13245e846fd81d2)) (q (w 0x16941a78ac88e03 0x2d6c2a78aea8b4b 0xb7a2a7c64d0502 0x1b6c13d86110c2a) (w 0x113434b427b8c7e 0x237448c841085bf 0x2f02308c6431236 0xce6245864b0672))) (q (q (w 0x169a30ac05b12e1 0xd6424c45a78cd6 0x12662d5876486b3 0x2d2a321cbe70849) (w 0x2e5a34bcb51065a 0x2a8c1c646db8a1e 0x196c55e8ab88e0b 0x165c1b881e48e17)) (q (w 0x1364268839886e3 0x101432c8aca8e23 0x18d42618bf28e27 0x86e10d83c08e47) (w 0x1c8a0bcc19b02f1 0x14145cb43c18322 0x1cb623f890a8e47 0x108a37dc32f0df5)))))) (q (q (q (q (q (w 0x38c36f472f89a2 0x101406e84228dbf 0x7bc2bb47318cb2 0x320f7c53b048a) (w 0x27fa05ac025016a 0x2c2409a8423003e 0x9160d784d50dbe 0x138226acab10e39)) (q (w 0x1a722bbc393072e 0x118c536469d89de 0x130c49a84228dbf 0x25a38ec40d0956) (w 0xf941cc40978482 0xf9623f82208483 0x3ca399c10f0019 0xfd40f94739800e))) (q (q (w 0x119e4ee846683e7 0x2b3a39dc03703d1 0x1cf625d863f07ee 0xd621e0c4690781) (w 0x172c26343598ce6 0x2b745c08362898f 0x25e1e680968e7f 0xe6a1e6c0d7171d)) (q (w 0x5f43d0439b874e 0x198c1e1823314de 0x5c446a86af0bfa 0x1dec38488e311e2) (w 0xbc429487850efa 0x2e5a0b8c67f09ee 0x5f6336847f0216 0x62119c98f0db9)))) (q (q (q (w 0x6612881a90122 0x27c2048c06b15f1 0x165c1ac42518632 0x13cc1e9852286b3) (w 0x1a54056840e8787 0x1ebc15188e311e2 0x19e4500897d0f62 0x29a2056c65d0cfe)) (q (w 0x87c044452980ce 0x87e1ae8b488113 0x55e031835102ad 0x3f625d83f701f9) (w 0x175446783ff0e99 0x39c51943ff89de 0x6cc13380a681cf 0x2d8c1a28b568bfb))) (q (q (w 0x51e0a38a54868b 0x2dca357c18f0159 0x65435746dd89ee 0x19e43db89230a4e) (w 0x130c32e846d0c6a 0x1c2600587388d5f 0x1ce620f8c050951 0x47a3a4c61b0951)) (q (w 0x18d4608411f97aa 0x1ba632586e88e9f 0x11cc59783451569 0xf4c27a43458802) (w 0x130c32084fc89eb 0x6945ef44fd8cfe 0x8c1d783368eaf 0x1d6608582fa8047))))) (q (q (q (q (w 0x23c447086650775 0x177a1ddc4ef0a56 0x64c5de45df92a6 0xe4c1e289868edb) (w 0x2b5c1278aa90416 0x16e43b28b1b0c5e 0xffa105c66b0b4e 0x10bc19083fd150e)) (q (w 0x1e4418d85490766 0x1f3c3e888dd134e 0x14dc31e84ef0cc6 0x16e62c38c170682) (w 0xff41ff83210021 0xdf4217831b0062 0x16e42c38a1f0766 0x1f3c46e84ef0682))) (q (q (w 0x1f443c88743134e 0x275c30040118a6e 0x25a433285690ac6 0xa9461d4031934e) (w 0x1a6413c80150156 0x12ec1a384150ea2 0x18042b583f711ae 0x1994277844b0cfe)) (q (w 0x25a43e788e31236 0x1f440188791134e 0x15944eb8902802b 0x9d461d43218b0a) (w 0x1a6419280ab054a 0xd1c2a484150ea2 0x541fb88d70976 0xc419086010ad6)))) (q (q (q (w 0x13bc225863d0cfe 0x238c46e891b0cca 0x1e444d389690f9e 0x1bca00ac5370fa2) (w 0x2ac13a832502a6 0x10543a884110d32 0x303c46b84bb068e 0x18f4300856f07ee)) (q (w 0x1f3c471891b0896 0x1f443c889a712d2 0xc629b87d31246 0x240c1fb84bb154d) (w 0x19fc00a80310b0a 0x1994277844b0c7a 0x443e788e31236 0x184c53c40118896))) (q (q (w 0x1e3c470842f085a 0xc62058982802b 0x2c6213ac40b1339 0xccc2ad42a58cae) (w 0x1c22190c65703a2 0x100c212841f09a2 0xfe4259874a8667 0x276151809c868f)) (q (w 0x2d043d384370af1 0x195c0e4824d04be 0x7ba1d9c5a30a76 0x195459541ef8b32) (w 0xd8e1b1844487ff 0x1420b839f1791 0x1edc3a387b111c6 0x1631a865d0cf2))))))) (q (q (q (q (q (q (w 0x102e58f823115a5 0x10b626684d30731 0x177a21bc6390ded 0x1a0c218455b8cee) (w 0x158e336872c8863 0x251a0f7c55f03dd 0x143c0be45658cb2 0x51e138814682fb)) (q (w 0x24aa2b4c0f10d25 0x101c37a456b8902 0x16e632c86a68adf 0x9422adc70b0ab5) (w 0x3a419c425188be 0x16961c985a48673 0x18422efc44d0e79 0x19541244601863a))) (q (q (w 0x26622680988493 0x272a0b8c18d02e1 0x7d2308c84d0392 0x123c60081a702da) (w 0x178416687a682db 0x21bc29d83b3049a 0x219430886570b12 0x160c206884d1396)) (q (w 0x21d20fac3010522 0x20444148a270d7a 0x21cc426801302da 0x2e460081f50522) (w 0x161441a40138002 0x4c61f416d906e 0x7d636785448027 0x21ba009c01310c5)))) (q (q (q (w 0x4a1d9c8650b12 0xcac26340138d9e 0x15e411a8514898f 0x14e456945158bf6) (w 0xf3e1f183ce8a73 0xf8e44d858b1085 0x3092309c2071441 0x23bc509468387ae)) (q (w 0x103e500840f0a46 0x1562349c1910fc9 0xa022cdc59b0662 0x36c5be46a781ca) (w 0x100c2668b288deb 0x2f6412581fc8def 0x90a125c5af0392 0x165c0f1857b007e))) (q (q (w 0x1c2e1a98c08807f 0x1cb620184cd1675 0x3a4073801d178d 0x187c5e340e78cb2) (w 0x1d0e32e8af08e7b 0x10541fc83fb0231 0x102421441198826 0xf7a214c479020e)) (q (w 0x4d21efc4b3098a 0x83c3a744b381c6 0x83e47188dd0b86 0x149c4be81510159) (w 0x248c4b484af093e 0x2b627784570f6e 0x30020a8c4ef0815 0xe8a24fc329101a))))) (q (q (q (q (w 0x65436f43a38f2a 0x1b7e3328c328b87 0x13162e084c50dd9 0xbc40c684f705cd) (w 0xe4c1cb84dc8ddb 0x2d2c00e899889bb 0x1df4341474f8c5a 0xff4490475191b2)) (q (w 0xb0c477476f89ce 0x19541ce4771856e 0x1dd63ba89fc8f07 0x18e432f846515dd) (w 0x1e361e9852a8f0b 0x1a52351c6210d45 0xe7e25f8523073e 0x21323c8c4af1349))) (q (q (w 0xb7442644198832 0x15bc37883988f27 0x14ec2cb82a48adf 0x286c20d82808de3) (w 0x12f444f441b8cb2 0x1e5e086821e8f2b 0x26da359cc330d65 0x18fc16489d10c1e)) (q (w 0x12ec296877d1236 0x1e8e0308b028f33 0x7ba3d2c4bb0829 0x8dc0f441ef8bba) (w 0x8de27785de83d3 0xae411880330dd5 0x30c06782e7058e 0x19fc34e8ba9121e)))) (q (q (q (w 0x13bc11b86650236 0x30e25d83f70c8a 0x1a2428681451299 0x19c42868b96819f) (w 0xae62698938828b 0x1c5a163c3510705 0x30aa344c6591666 0x2c12375c0d5020e)) (q (w 0x1d415347a788c2 0xec61d885d08f53 0x1eb62d08353158d 0x1ed6330865f114d) (w 0x1eee40c8013102d 0x300215cc4810571 0xb2411947ab8f56 0x1f0e27b88d48f83))) (q (q (w 0xe7c2078167068d 0x13dc5008c4b0a4e 0x248c3d788f10cfe 0x238c20b82130f6e) (w 0x197431c86790f62 0x26a0b3c4bb08c2 0x18e43d3409b8986 0x248c1cf840e8f9b)) (q (w 0x1edc05688e311e2 0xb2c15d87b10f5e 0x197422b897d0cf2 0x2b6261867f0c6a) (w 0x25f20e6c1cd0d4d 0x205a1b7ca0106de 0x95a207c4bb0986 0x11843fd42578b76)))))) (q (q (q (q (q (w 0x6c00647d588da 0x1f6625f8c148faf 0x21aa3eec57f10d1 0x14ec36585e91636) (w 0x1f3c3ee47df8b32 0xafc3fa849107ca 0xc5c0e4884d051e 0x17a443187250aaa)) (q (w 0x192457188750d9a 0x1b0443988610896 0x14ec0ed8b1b0ba6 0x10ea1f2c8670b32) (w 0x19242f485550392 0x166429d81db1636 0x21841f2848b0fea 0x7bc43a43e58d9a))) (q (q (w 0x21341f2866883df 0x1b344fc443b8d9a 0xf94430847f0fea 0x15fc1a1872487cb) (w 0x218422589c70fbe 0x14ec0ed8b1b0ba6 0x1b04439863f0b32 0xf94434886707ee)) (q (w 0x199427787ca8687 0x1fd40ca8ae310ea 0x112c43183430916 0x76c58d85d310c2) (w 0xf9443485990a76 0xd0c33f81ee8687 0x7be36088730d9a 0xb84106826d16b9)))) (q (q (q (w 0x204407785e1054a 0x7bc25d84c310ce 0x76c58d86c110e6 0x7be21d85990a76) (w 0x21a213ac2750731 0x25fc23f8867018e 0xd0e088821e818f 0x21ca1f2c2c30e3d)) (q (w 0xb7615982dd155a 0x13f2060c45f0181 0x18144db443b8322 0x18fc31e88988b33) (w 0xfdc27780c08bd3 0x1d1439a834a8c0b 0x1d8c2798ab3009e 0x131420880c110aa))) (q (q (w 0x19fc18e85930c7a 0x8ea027c4bb0c0a 0x2132060c8690ac6 0xd2e1fb80c1051a) (w 0x30433284ef13f9 0x1f1c34c82bf109a 0x1d744b083d311e2 0x6fc1a58411009e)) (q (w 0x157c33f86cd10c6 0x26442c9863d0b3e 0xc740ed84bb06ce 0x271c0f7886d10ce) (w 0x3065ed87f4809f 0x3040dfc1eb13f1 0x4d2027c04f0d9a 0x68c1fb80bd0ec2))))) (q (q (q (q (w 0x1f844ed841300de 0x1df43e2813f124e 0x1b0c24886991052 0x12ec33f863d057e) (w 0xdac18140c1863a 0x242c43480c70c0a 0x2644060884d0ac6 0x25fc43384bb06ce)) (q (w 0x19ac3fa89c70a96 0x7bc43681db0b3e 0x1e42060c04f107e 0x5441dd852711d2) (w 0x19fc27786650afe 0x1f1c49187bf11e2 0x674294800c818f 0x20a452b802d04ca))) (q (q (w 0x5d41e88a490fc2 0x2b7c09f86dd0786 0x1d4420985c313b6 0x1d9443384bb063a) (w 0x249c49180c710d2 0x11ac08b87c50f8e 0x271c147884d032a 0x185433a895a818f)) (q (w 0x15ec14285ed017a 0x78437c835d0c5e 0x28f44698945001a 0x12ec18e86990566) (w 0x18f4348876510ce 0x193433f819508d6 0x31c4e3828f109a 0x20fc06086cd10c6)))) (q (q (q (w 0x76c0f7886d009e 0x82a063c55f0b3e 0x3bc16682070bc2 0x125c277876d1022) (w 0x193411080c710d2 0x271c33f828f109a 0x21b431e86910a3a 0x13c41f836703de)) (q (w 0x76c060846b022e 0x2042027c6cd10c6 0x169c43240c18eda 0x3e40b840c7809e) (w 0x2b24492882907a2 0xd4c1ca84070a1e 0x1cca0b8c8670976 0x285c006420b806a))) (q (q (w 0x82c222862d0812 0x2a843d685a50a36 0x7bc33581711546 0x218c0ed851d0b3e) (w 0x1ae443a83530d9a 0x13c432886908f6 0x12c433e40c7818e 0x21a423d8353018e)) (q (w 0x13c432859f0cd6 0x1f1c6198774818f 0x1d744b088e111e2 0x12ec1fb844d0822) (w 0x1994277867f0c7a 0x82e4d1886682e3 0x157c1c1831702e2 0x2a8c0f7886d0cd6)))))))) (q (q (q (q (q (q (q (w 0x218c06386b910ea 0x76c02788650d9a 0xc0c10542218b3e 0x167c3358221067a) (w 0x1ae443a86cd10c6 0x13c43281db018e 0x3ec07f85468417 0x65448783251752)) (q (w 0x12ec1fb830302e2 0x121c24988670fea 0x1b3443188650896 0x1aca07dc66509de) (w 0x30643bd88e111e2 0xcf41918ac907a2 0xfdc181844d02e2 0x219443688670976))) (q (q (w 0xe544d1866509de 0x21d407d820b093a 0x167c335855f0d72 0x218c43281ef10da) (w 0x31c0ed804f0d9a 0x11343d2404f8daa 0x2e4439863f07ee 0x9bc06e8288818f)) (q (w 0x3fe586884c81f7 0x91a0b8c1c90835 0x1a2442641ef8c7e 0x886085895c8417) (w 0x1cba123c923176d 0x19fc37642cd8806 0x26ec15984908647 0x64c4f443258976)))) (q (q (q (w 0x2a943188b148697 0x118c2358886872b 0x11ae35885268777 0x14e2138c27104e9) (w 0x9d633188e111e2 0xfdc22684bb0821 0x101c287814a898b 0xb6e16d884c8297)) (q (w 0x101e33684010bb5 0x2d32287cbf71099 0x38c4c2451b8216 0x12ec0b3897c8a53) (w 0xd34110416788c2 0xd1e1a386fe8443 0x92229cc5a116fd 0x2132124c489065a))) (q (q (w 0x12bc3b740ef81de 0x164e276878c8a8f 0xc8a070c0e11099 0x143439f43238cc6) (w 0x9bc426459f872e 0x1a0425789b484df 0x94648d82508b4b 0x2a422d3c6cf1145)) (q (w 0x70c42645c3821a 0x10d621a884c8387 0x2132141c2831099 0xa144264287850e) (w 0xb3e167884c850b 0x213216cc2d91099 0xa2442640e981d2 0xa06140884c8513))))) (q (q (q (q (w 0x2132079c27301e5 0x36442640eb81d6 0x35606a884c81b3 0x213206ec0dd1099) (w 0x3c442640e581ca 0x1816326884c81e3 0x213230ac6531099 0x195c426464d8cb2)) (q (w 0x71e0e3884c8ca7 0x2132136c26d1099 0xb5442642d385a6 0x7260e4884c85ab) (w 0x21320e7c1cf1099 0x9cc0e941d183a2 0x75e13981d683a7 0x213213fc27f1099))) (q (q (w 0x241c42642e585ca 0x19664bb884c8caf 0x2132170c2e11099 0x283442646699216) (w 0x19d650c884c8cd7 0x2132340c9bd1099 0xb8c426468993da 0x1ac650d884c85c7)) (q (w 0x2132359ca1d1099 0x236c42646dd94ae 0x1c7e39b884c8df3 0x2132397cb471099) (w 0x23ec42640098012 0x1cd653a884c8e67 0x213239bcad71099 0x2de4426473f95da)))) (q (q (q (w 0x1d865a0884c8e8b 0x21323b1cb331099 0x23b4426476f96f6 0x1e365ce884c8eeb) (w 0x21323c8c79b1099 0x9cc5a546e38dc6 0x1eb6561884c8f37 0x21323eec9511099)) (q (w 0xde442647df91ee 0x1f965e6884c86f3 0x213208ec11d1099 0x2bdc42647e99646) (w 0x200e5e8884c8fe7 0x3da406c9491099 0x303442640f784e6 0x2066611884c901f))) (q (q (w 0x21323cfc79f1099 0x171c42642a7854e 0x206e589884c8b8f 0x21320fcc27303f1) (w 0x1d6c42642fd85fa 0x216042884c8eb7 0x2132057c0af1099 0x6d4426425f84be)) (q (w 0x209e4a2884c836b 0x213217bc2f71099 0x1bf442643498692 0x15c613985708dfb) (w 0x21322dcc5b91099 0x15a442646b78d6e 0x1a1613986848ad3 0x21322b1c5631099)))))) (q (q (q (q (q (w 0x1cc442643398672 0x1b86370884c8e63 0x21322a7c54f1099 0x159442647138e26) (w 0xc86190884c8acb 0xcca152c2a51099 0x9cc384433384e6 0x1cb6396884c8e13)) (q (w 0x21323a7c2730e9d 0x1a9c426473d8e7a 0x39e073884c8d4f 0x2132380c7011099) (w 0x3ec426441b8836 0x7360e6884c81f7 0x1a5a0b8c1711099 0x1bac426469784e6))) (q (q (w 0x95e12b884c8dd7 0x21323d4c7a91099 0x1bc442642dd85ba 0x92e125884c8de3) (w 0x2132192c3251099 0x29944264395872a 0x92613982489067 0x1f02139c53b0b35)) (q (w 0x1324119459b8992 0x19744828ad28f83 0x210e0de82809083 0xa22422c477153d) (w 0x532423c26d05a6 0x6420c44a5894a 0x212635985588033 0xf92122c4850489)))) (q (q (q (w 0x145c60542b7856e 0x130c472898087cb 0x10042388a668a2f 0x180c307876c9097) (w 0xd545688b208c07 0x2fc406b800c909b 0x213c61886e0909f 0x10042b58619109a)) (q (w 0xae423b83e70652 0xca420086e910e2 0x2cb43a483988573 0x176c502868502e6) (w 0x5ce15c840108ee 0x1a1422387390731 0x11dc30c8623165a 0x2cfa194c2b90802))) (q (q (w 0x86c141417382e6 0xec2fb80a10112 0x8f4314844100ba 0xfbc23b856f06aa) (w 0x1c8c56084448113 0x86e23b856f0226 0x11dc22381370731 0x2240dc413786aa)) (q (w 0xae41f785330d9e 0x11dc200841f165a 0x3cc0068137087a 0x11dc10d8619165a) (w 0x2e5a044c2b90802 0x111c1cc85050652 0x11dc00587310162 0x2cb400641b98572))))) (q (q (q (q (w 0x2dd420084770c32 0x2032194c1b90112 0x142c194817316ea 0x22623b81b90112) (w 0x35c006810d026d 0xe620b9c2b917e2 0x5642f584a9079e 0xec1f785330716)) (q (w 0xd5409b843d006a 0x22415c840108ee 0x2cf4006862302e6 0x5cc04480db08ee) (w 0x86c1f781a08077 0x5cc04480db0076 0x3201dc2b90802 0x18642b78421065e))) (q (q (w 0xae4200803b0846 0x2dc254408988ee 0x2241cc8505172e 0x108c30c861b0bb6) (w 0x100423b82b90076 0xe6420388708077 0x22601d84d3099a 0x41c04481f50fe9)) (q (w 0x134c2668399088e 0x8f43eb40898076 0x1eaa09bc41d070a 0x111c0448113006a) (w 0x3201ac477069a 0x12c4200813711f2 0xd45ba8113869a 0xfbc044803b08ee)))) (q (q (q (w 0xd6c08940358a0e 0xec23b8507006a 0x134c1cc83ef0112 0x2e5201ac03b099a) (w 0xc84043403b8c6e 0x6b40d982d90446 0xcc4140802b0d66 0x2260e8873f00d6)) (q (w 0xa1a089c0b910e5 0x208209bc6190c52 0x61c5df41598f76 0x172c2d6855282e7) (w 0x43409641a18656 0x74a096c06108fa 0x1c945758025043a 0x6e63128627061a))) (q (q (w 0x74e2da81c90aad 0x2a9210dc5ad0e09 0x1b04455421d880a 0xb9407082848447) (w 0xc8613785348573 0x4d2194c26f0509 0xb24439432b81c2 0x12243bc43859022)) (q (w 0x9221e7cb770122 0xe6c1e742498b5a 0xe62124c2490806 0x247c1c483a9078a) (w 0x122419686550b6a 0x2ddc04884030c5a 0x1d12048c249079e 0x100c1e780910736))))))) (q (q (q (q (q (q (w 0x92657c838c8123 0x24437d8b770019 0x7e21cdc6550912 0x19f20fccb9b0bf2) (w 0x92433a81f90372 0x2445bb86550df6 0x12240308389008a 0xe6c438832d0b5a)) (q (w 0x19d430581608373 0x16b41c480450122 0x6e4196848900c2 0x24433a81b906e6) (w 0x1bec006832d0912 0x19545bb84890122 0x19542f7891e8123 0x2bec43841b9865a))) (q (q (w 0x9260488c3083f3 0x1dc0dc862503f2 0xe642018b510036 0xe0c1d383f107c2) (w 0x16b4048832d0712 0x6c3a78b5080ef 0x21c20dcc32d00da 0xd920fcc249164e)) (q (w 0x15721b9c393098e 0xe0e1b285770d9e 0x24440281f900ee 0x19bc1ff439b8492) (w 0x2d4434e80b510ea 0x100c2518459031e 0xd3c21683991162 0x231432082c90736)))) (q (q (q (w 0x195403b83730956 0x22a44108091100a 0x2442b881f90492 0x15340b48382816b) (w 0x2441968805016a 0x2d60fc824900ee 0xd9436586c10aed 0x1dc0fc80b5009e)) (q (w 0x6843c384e080ef 0x173c34b862d00c6 0x1c384833316a2 0x244196865500ee) (w 0xcd407940778b5a 0x107c210862d080a 0x244196865500ee 0x2dbc1cc40778b5a))) (q (q (w 0x1e6c00681a100c6 0x3b437a862d0806 0x16b41968655083e 0xf840ab40b580ee) (w 0x10141cc879b001a 0xb1a076c5ad065a 0x154a079c39907c2 0x36c00641578bde)) (q (w 0x134407980ed16a2 0x16b403b80b509b2 0x6e410d40db865a 0x1dc05a84d101b6) (w 0x3203bc5ad065a 0xb3431680f30692 0x1954077898516a2 0xcb403b87130b5a))))) (q (q (q (q (w 0x1dc389800c816b 0xfa416040db865a 0x18b439940ed81e6 0x3b406d40f38692) (w 0x16b403b80f3065a 0x21c461b87f481b7 0x18d425340ed8122 0x201c25c80a308ae)) (q (w 0x28e3da87fd0ffe 0x3b40e985f30401 0x189433e8039008a 0x1c4c079800d0582) (w 0x195419685ad00ee 0x21c414f80a281db 0x3b41c48063107e 0x189429d8b5f0cfa))) (q (q (w 0x1bdc05a80910caa 0x1b8425084ab0bb2 0xb041f883d10806 0x1c4c07980db001a) (w 0x55c19685ad00ee 0x1c4c079800d0582 0x16b4196865500ee 0x28e201839880ef)) (q (w 0x1a5205ac1e30275 0x77400640db8c6a 0x5c412580dd0832 0x30dc2a285691036) (w 0x1fd403b85ad065a 0x21c40488c310122 0xa1a03bc077090e 0x178c2fd40ed81ba)))) (q (q (q (w 0x2384277892881e7 0x13bc056415791e2 0x5c61ed853082d3 0x4620d0ca270225) (w 0x158a0dcc6450d92 0xbdc52041d38b62 0x221c2ca883f0b06 0x18543c9828483c7)) (q (w 0xa0210dc26f03f3 0x5140a64249838e 0x92e00d8716829b 0x2802160c45b0075) (w 0x219a163c4f708d2 0x1e5441142f79576 0x27ec4334333881e 0x21cc20b8874866b))) (q (q (w 0xd960c88798869f 0xdce433801310d1 0x12943b7438390d6 0x1d8c00682db059e) (w 0x146c34087dd0c9a 0x13821cdc0e908ea 0x2c8425087df0f26 0x306c0db8039047a)) (q (w 0x3a40868b090262 0x1f7434083ab08ea 0xe9e101883e847b 0x21ca1d4c2db0501) (w 0x9b412943c58d8e 0x18743178284879f 0xfa6131883e87cf 0xa121ffc0e70735)))))) (q (q (q (q (q (w 0x32201c61f0c62 0x101e23e81a50fd2 0xcda20cc0e10751 0x15642e5801f0736) (w 0x14ec3398a17073a 0x160c3b98a110ca6 0xe765c2800c866f 0x107606a826f050d)) (q (w 0xe7425a800d0ca6 0x20fc19b806b00c2 0xb3c0a684ca866f 0x1e7c142818105ba) (w 0x9bc3b787e9106e 0x194c203810701aa 0x12d400684610976 0x1841ff839d07c6))) (q (q (w 0x20fc2c5863508fa 0x21920a6c337003a 0x194c14243378b2a 0x20644be886d0566) (w 0x3541378b0b10ea 0x3417b88670d7e 0x20fc19b86910736 0x16621f1c86508d2)) (q (w 0x20441ed83c10322 0xacc34087e1081e 0x19ac00f80650832 0xf8c2348635003a) (w 0x19641f833710ca 0x21521f1c0d50019 0x21b44f088030c12 0x29321ffc8650c6a)))) (q (q (q (w 0x1e7c29187df0c62 0x1edc408892301c2 0xf6c32f87850782 0xf0416d8810880f) (w 0x554437865f080e 0x219c3f083db07fe 0xe4466886505ee 0x43411e8059006e)) (q (w 0x1a4441f833700ca 0xa2c43a40658092 0x197c40881670f4e 0x21bc0c081ad1052) (w 0x10245c287e90a36 0x219c0a683e3020e 0xe6c23e8635001a 0x21a4032806100d6))) (q (q (w 0x162c437406583da 0x18241fa87a7043e 0xd5422084e5159e 0x3544a0800d08c2) (w 0x11f409880bd01ca 0x55616c81cc829b 0x219c27181670ddd 0x3407287ad0112)) (q (w 0x61c0a68107021a 0x20fc40888290986 0x11f43ac86590c6a 0x22603281ed10d2) (w 0x182432f87a51135 0x1dfc48d89690cf2 0x21ba0a6c6350efa 0xe8c06d41cd8cbe))))) (q (q (q (q (w 0xc7c30783fb0da6 0x238c20984151496 0xb2c31a87b11236 0x1afc58540db8466) (w 0xb440880db0cf2 0x3a420780bd0c6a 0x1dd443281ed01c2 0x7b407488cd066e)) (q (w 0x22441f80e910ce 0x87e11e886681b7 0x1a0410f80ff0735 0x129a07fc86708ea) (w 0x18d40c081b30fce 0x8f60d28c06843f 0xa2e43a81671051 0xc7e41681671125))) (q (q (w 0xcdc35f823d0515 0x19404480db01fe 0x19641f81ed10d2 0x207441a84bd02e5) (w 0xf12044c461117a 0x5cc40a406580ca 0x35410d40db905a 0x7460e886a681ff)) (q (w 0x2b120a6c14d0a4d 0x259415381c7129a 0x1bac23e80750b76 0x22844ed88928437) (w 0x263c153c7b3117a 0x160c2d7840f12fa 0x9244b284190566 0x47446680e5038e)))) (q (q (q (w 0x25f415343378a3a 0x29c416588ee854f 0x22dc1fc83190ada 0x104c4b5881d117a) (w 0x238c48d8803082a 0x19e43d7878f0f62 0x13541b743198c6a 0xb2c54985c10bae)) (q (w 0x226c10f841714e2 0xc6445088171132 0x1ec447187af0f1e 0x87e31a840f0cf2) (w 0x11bc01686e71491 0x1054209867f14ee 0x224c445888d001a 0x2f406a821f127e))) (q (q (w 0x23c415382b30502 0x19e43d887af1236 0x168c2d781d9039a 0x2334131896503f6) (w 0x21a410d83370c6a 0x19408e840f0d7e 0x224a0ecc1ed0a3a 0x200c04440db81b6)) (q (w 0xacc5eb80db10ce 0x1edc48d8923054e 0x18d446686790f62 0x7245858089881e) (w 0x86c13181d90386 0x1afc434851d023a 0x80a06dc1ed00ca 0x98c06d85830c22))))))))) (q (q (q (q (q (q (q (q (w 0x19408e88690436 0x4aa06dc1ed0a3a 0x36c07081ad12f2 0x47410d86bf066e) (w 0x21a403281ed0a3a 0xf1c3b740db878a 0xc443ef800d0812 0x69409381210252)) (q (w 0x486034805f0a3a 0xabc04483090a01 0xf9c18a81c303ee 0x86c13187df0502) (w 0x1cbc3b7851d023a 0xb7442d412781aa 0x49c16c80891392 0x47410d88cd04c6))) (q (q (w 0x1cbc31a81210a3a 0x5920eccb0b01aa 0x17ec1d885d1076a 0x14040e684a707a2) (w 0x7dc1068309047e 0x186430e83150386 0x10d416d84190286 0x9bc3b7872f03b2)) (q (w 0x2334131800d01aa 0x1a402f811d0436 0x21a403280db0242 0x18d40f6851d0d7e) (w 0x384042416590e6 0xb644e58088810b 0x86c131872f024e 0x21cc28e8121023a)))) (q (q (q (w 0x3406a80851616 0x21a40f686bf02ca 0x19406d806900be 0x20740c8875a82cb) (w 0x200c349881483b3 0xb640448a4103b2 0x3406a872f024e 0x86c13180851616)) (q (w 0x1a402f851d023a 0x221a044c12100de 0xb1c4174127863e 0x1404093828b1142) (w 0x70c0fb830905d6 0x50c3ef83e7062a 0x1dbc39782db0832 0x224006817b01aa))) (q (q (w 0x86c131887302ca 0x1a402f851d023a 0x1afc06d812100de 0x1b1c43481ed00ca) (w 0xc5417582c68113 0x22840f18887105e 0x12ec16d81ad010a 0x22436388730666)) (q (w 0x47443482630436 0x1afc0f6851d00ca 0x216366887080cb 0x354194406580ca) (w 0x1ac39e83628113 0x3940038131003a 0x36e0d98c2080d7 0x4c401c84030889))))) (q (q (q (q (w 0x140c2934121821a 0x131408941278d06 0x59607c88d68287 0x5ac1df8231068d) (w 0x20e43be821305e6 0x243c490869d11d2 0x303c5d282e70f96 0x18fc25d8181034a)) (q (w 0x19fc4a9844d07ee 0x1e820b5c8c709de 0xa8c1df823106be 0x1f2c490869d0426) (w 0x18fc25d8ba505ce 0x13bc33f844d07ee 0x18fc226869c83b3 0x16042f5857c83c7))) (q (q (w 0x4401c8037117e 0x3445c86ad0256 0x5540e782eb0bea 0x9b41298bd7062a) (w 0x45c2b286fd0a1e 0xf9c3ef8281034a 0x19fc03284ef12a6 0x4646386c7118a)) (q (w 0x4ac09780610929 0x22c42fa800d0022 0x46032842b034a 0x2c2424a81090455) (w 0x280201cc42b001a 0x21ac084c45709de 0x143c43a8489089e 0x19413780110072)))) (q (q (q (w 0xc5417581cf02aa 0xa045eb81c3034a 0xe437e809f10e6 0xa0403281a514c2) (w 0x70c1318bd68023 0xf3c5eb40398502 0x4432981cf050a 0xee2008c0390502)) (q (w 0x22820fbc565020a 0x12d400088970212 0xe0418a81e505d6 0x4ac0978a6106f6) (w 0x4140fb88730ca6 0x2c2b280ff0112 0x19421581a50022 0xe41f387df0502))) (q (q (w 0x22840b488168017 0xac425a8001112e 0x17dc2f685f10a2a 0x185443982530bf2) (w 0x94a008c0650602 0x16e400880ff8df2 0x125432680fe8023 0xbe45eb81350022)) (q (w 0x5540e8866b0052 0x19421581a50016 0xa0401c83e70fbe 0x4606581d88017) (w 0x2042005c00b10e1 0x13c441740398986 0xda441f40ff912e 0x1afc366800a82ab)))))) (q (q (q (q (q (w 0x1634084887083b3 0x4ea084c86510de 0x265451c81090b2e 0xbac32782ff03aa) (w 0x20fc1368253062a 0x125408e86fd10ea 0x1afc1f387df0856 0x740ec86c710e6)) (q (w 0x20f2c0650502 0x7ee43381f79396 0x34044865310e2 0x1940f2850f1612) (w 0x752044c281003a 0xbac327810906e2 0x28e41298043062a 0x20fc136871f0a12))) (q (q (w 0x125408e86fd10ea 0x1b34044812b026a 0x10ac363887303b2 0xa041f387df00ca) (w 0xfcc35440438d7e 0x190c1cb85510f96 0x2a6421285750e3a 0x19fc34886310c42)) (q (w 0x20fc51c883110ce 0x6b40c0842b0ec2 0x254c02181b3034a 0x9b412980650862) (w 0x22614086bf10ea 0x22455281fb1139 0x69421581230a12 0x18c431080650086)))) (q (q (q (w 0x202c12388148213 0x19e426187ed0f6e 0x1a4431a844f074a 0xfc50880ac8247) (w 0x26d447382eb013a 0x89c31a867f05ce 0x3410680470072 0x21c409181d1039e)) (q (w 0x47441f8a391062 0x21d40848131092a 0x6b40c0842b0602 0x254c02181b3034a) (w 0x9bc03284310d7e 0xfe140826d04a6 0x2c1c38f80b50419 0x4c43b081cf0b06))) (q (q (w 0x21c424a81f70002 0x194215803f081a 0x69414083e70fbe 0xfe1e2826d0086) (w 0x22c444e816b1171 0x21cc32981fb008f 0xfc0fc86fd050a 0xfe03286bf0086)) (q (w 0x2d6326811d0729 0x42c18a17160d 0x1d8414280790112 0xf9c3ef80650ca6) (w 0x7402181290366 0x7ea03cc281007e 0x740328079016a 0x10c01f81290502))))) (q (q (q (q (w 0x7636683c510e2 0x6044d3816517bd 0x10ac3568a590fa2 0x24ca01fc4bb0cfe) (w 0x25cc00680a90022 0x8dc41c820502da 0x1e82008c0650302 0x84c15183bf0ac2)) (q (w 0x4417a8047074a 0x2e945d481e30236 0xfc17583150302 0x47443383f70976) (w 0x254c3b0824904c6 0x21ac032842b1062 0x1afc00e86cd0016 0x413a87a08023))) (q (q (w 0x8c43bd82a3077e 0x78c08d88710426 0x29645d28ba9181e 0xfe25d83f70302) (w 0xcc38d80cb0db1 0x84c11882a3013a 0x78c08d890f0156 0x296411b8ba51752)) (q (w 0x8a2021c4bb07ee 0x5ec3cf8a610a12 0x10ac129826704da 0xcc379404780ca) (w 0x275c055801702a6 0x31c262869911ae 0x1f4448d88e3134e 0xc5417586ad0f9e)))) (q (q (q (w 0x12ec01f8043008e 0x19408b8301086e 0xe9200bc67f0d9a 0x21c40c0886d0b22) (w 0x1224318850f0e3a 0x219c32686fd0122 0xa04008883f002e 0x2c435883112a6)) (q (w 0x10ac35f801d0d9a 0x2e35f887500ca 0x1b34032845710e1 0x1b3c1e2800b10d6) (w 0x204404d88288017 0x21443a84570c6a 0xacc03281ed0d7e 0x2c3c9887305b6))) (q (q (w 0x158459a889a8023 0x290c21785d3067a 0x160c3df88e102ae 0x103c07c897d0d32) (w 0xacc215811d0eae 0x1b3c16782d905b6 0x19dc277867f0022 0x2c3c988730c6a)) (q (w 0x6200bc06508ae 0x306426387e107a2 0x21bc49186530322 0x1f1c432886d1022) (w 0x1a642ca858b0b22 0xb6c159869d12fa 0xe422b86350cfe 0x21cc16d8017107e))))))) (q (q (q (q (q (q (w 0x194008800b0f26 0x1b3c43586ef010a 0x460d287a28017 0x194042858b0001) (w 0x2c0748867107e 0x16140c3814c802f 0x20bc07f88730666 0x225c36388990b4e)) (q (w 0x194215885d126a 0x157c07480e1017a 0x2f5c36687a90d9e 0x1d42dd896504fe) (w 0x5c12b82630016 0x2144f780208033 0x1ea42af80650032 0x2b41e24017802e))) (q (q (w 0x162435f88a109de 0x24fc49a830110ba 0x2c0748897002e 0x6636680650d9e) (w 0x44c31f840f0e4d 0x231c1178000803b 0x9d4000888e8043 0x44c00e84ef0682)) (q (w 0x76063875d07ee 0x2c1c02f81c912c9 0x3400085830a02 0x3540728065111e) (w 0x6400b855f0016 0x1afc01040398d9a 0x3a407080bd003a 0x641d6855f0016)))) (q (q (q (w 0x1b343678065002e 0x5c1c788b0802f 0x1b3c00c86cd0072 0x78445b401780ca) (w 0x98c4b282010392 0x3441f805f002e 0x354072858f0b2a 0x21ba00cc5830016)) (q (w 0x7843054017802e 0x16fc54b89e4803b 0x8dc0c8857f1832 0x20440458875069e) (w 0x23c43be87c709c6 0x103c3ae891b12c2 0x160c08980b9018e 0xd5c00e886b08a2))) (q (q (w 0x2c07480e1017a 0x4e00b80650026 0x219200bc05f107d 0x39400680190026) (w 0x814438800b01aa 0x2c074886700ca 0x13dc28b400b8d9a 0x13c0838afe8027)) (q (w 0x244432401988fe 0x38c122401d90da 0x197c1e089668043 0x21ac40887e110ca) (w 0x253443883b310de 0x43436686711642 0xf045404039801a 0x21ac40887e110ca))))) (q (q (q (q (w 0x306c180855b0766 0x21c409981b701b6 0xe43668b21129a 0x4cc0db8c1b01b6) (w 0xfe1ee800d021a 0xf541ec870700f5 0x145c26182f50f92 0x21cc1c289b31302)) (q (w 0x1f8436384f71022 0xfc32d886b1052 0x6dc05e803910ea 0x4cc06d81310302) (w 0x2c006810d1836 0x343cb875907ba 0x7fc41f403987ba 0x10e4bd883e807f))) (q (q (w 0x1f02023c25d0449 0xa74545405f818a 0x21a404f869e80cb 0x1ee2dd883e80f3) (w 0x882042c64d01f5 0x1a340a5408988fa 0x24618181128117 0x44a04dc04f08a5)) (q (w 0x193441940a9846e 0x2b6338859e8157 0xae205ac4890df5 0x198416040c58c2a) (w 0x36e3b581128197 0x44a07dc00b0fe9 0x199420540ff8bbe 0x46e22f86828213)))) (q (q (q (w 0x54207ec0fd0225 0x18fc3d2411d8cca 0x4a622a85928247 0x21020a5c4c302e5) (w 0x194c424414d8c6a 0x54e15f86b682a3 0x1d420abc64d0e39 0x18dc107416588be)) (q (w 0x266277809882d7 0xf7a0b6c2970d5d 0x30c08941738976 0x5633380148187) (w 0x20fa0c8c259107d 0x70c41f41b384b6 0x70e130883e836f 0x20fa0e4c5b3107d))) (q (q (w 0x16bc41f41cf8b7a 0x7662ce883e83a3 0x20fa0f1c5a3107d 0x99441f41e58b52) (w 0x7e6127883e83ef 0x20fa037c06f107d 0x1d441f407380e6 0x1a6034883e80eb)) (q (w 0x20fa033c067107d 0x18c41f405b80b6 0x71e0e3883e80c7 0x20fa0eec1dd107d) (w 0x78441f41df83be 0x7160e2883e83c3 0x20fa0e5c1cb107d 0x7c441f406d80da)))))) (q (q (q (q (q (w 0x7ee0fe883e83e3 0x79a0fec201107d 0x7ac0ea41e783d6 0x7ae2578a5083ab) (w 0xe220ffc6491405 0x3062100c47d00ea 0x255c2a442038956 0xc742c786070c12)) (q (w 0x81623086351032 0x292a107c98f0821 0x246c300849104f2 0x1d92109c31d0976) (w 0x5210dc2931386 0xfbc422421f8682 0x64403380a68443 0x7442fd407f80fe))) (q (q (w 0x89e3608882844b 0x832114c1b3074d 0xe2a0d9c1b303f2 0xea2115c07500f6) (w 0x5c006422f81de 0x8de00b80388463 0x33a11fc7111679 0x212c11f8add09a2)) (q (w 0x7fe0e481fe819f 0x9161ab81e10af5 0xe343b383af0141 0xe4c03d81f703fa) (w 0x7dc1d340a187d6 0x92657e8b20848f 0x76429d81cb042d 0x1c20082368397)))) (q (q (q (w 0x85e4f387e483b3 0x8de07281c70501 0x922127c4091299 0x7c12542498802) (w 0x9bc4f382868497 0x85a129c64d0012 0xcfc01f42178392 0x73c4d14257874e)) (q (w 0x19e0338246839f 0x91e17785d71475 0x23fc569822d0779 0x198c29b88ef0d56) (w 0x1774122422d8cfe 0x6dc1d3425980f6 0x96e0ee8037041a 0x4ee0f181df0275))) (q (q (w 0x9760e889e70aad 0x9863ce896d0019 0xd544c48a8d04ad 0x11dc03d822b00ea) (w 0x7ea131c42907de 0x17343c1425b84b6 0x1a40064265838a 0x21aa13cc01704cf)) (q (w 0x4434427f919a 0x6dc057428b90ce 0x7dc03783a68527 0x21b43f081d113ce) (w 0x206425383db053b 0x1ad443984bb0c72 0x9fc43281cd0522 0xa7432f8818839b))))) (q (q (q (q (w 0x1ad4432887310de 0xecc0e681970522 0x9fe0ca87f4839b 0xe9a0e6c1cd00c9) (w 0x211c0fc825b04ce 0x10740e880e1015e 0x219a133c9e70ca6 0x1af44358863039a)) (q (w 0xa760498398839b 0x166a149c29305f9 0x1afc0e640cd819a 0xa8e0d6899a839b) (w 0x31a153c46110d5 0x71c006427784ee 0xabe086810704ae 0x2f40708a3d0465))) (q (q (w 0x1d423e82af0262 0x21ac17b80650d22 0x6dc11442338d22 0x259c03d82328453) (w 0x218c1538161039a 0x23ac035824e8467 0x19c4044810b07ca 0xabc099406b88fa)) (q (w 0x21a2127c07508fa 0x179a119c0010466 0xac651e88110992 0x15140e682630fe9) (w 0x6bc19542338466 0x4119886884c7 0x38415781308467 0x160c545807508fa)))) (q (q (q (w 0xae60b081cd0466 0xfc40508ac10455 0x93c15781450376 0x2a2c03a847d00d6) (w 0x73411985830572 0xab4091406b82c2 0x28625d891b11c6 0x1ae35e854500d5)) (q (w 0x48e4f7826700c9 0x48a0a2c1f9074d 0x20a2091c23302c2 0x3fc27284f102fe) (w 0xa0c05e82a90556 0x104028826d050e 0x95c01e81f70366 0x21ac434803f074e))) (q (q (w 0x19432989e700ea 0x73409189ef0b06 0x218c035823302c2 0xf6433806b06e6) (w 0x106247807504c5 0x11601f804504ad 0xe9a028c1c30361 0xf2035c1c300e6)) (q (w 0xd7404b403d8d7e 0x1ce3b385790afa 0x79410083310739 0x25e5e281e106a6) (w 0x278417b87b3041d 0x1a4431c89cb10d6 0x11f422e84da8247 0xd4c2ee853903c6)))))))) (q (q (q (q (q (q (q (w 0x9e20d8ca850c5a 0x582082c135020a 0x9b414341618d7e 0x194c09d824d041a) (w 0x78c29d86f113ce 0x81407088428387 0x48c43682b3147a 0x21ac43282f70386)) (q (w 0x21cc15381b110c6 0xf40b0866f0d6a 0x9b414141239512 0x18c036800c8363) (w 0x2040c880a680db 0xb841f34081833a 0x17745d18a5303be 0x77c0fe419183c6))) (q (q (w 0x21a20e6c1e303f2 0xa2a102c1230226 0x19bc0e1820f9396 0x32119c03d02c2) (w 0x4ec2f2820d04e2 0x279c32984c704e6 0x78c337853b0de2 0x2e44414424d84b2)) (q (w 0x6441498307067a 0x150c05e82b10bce 0x246c4718143018e 0x31e1fb84bb0d22) (w 0xa4c27286471021 0x12ec16f88290d16 0x50c063877c8287 0x1d411481cd041a)))) (q (q (q (w 0x78c2ee86390cde 0x21a4032824d10da 0x19dc11985190516 0x48c1538161007a) (w 0x1afc4358863040a 0x28a2063c8670d7a 0x19dc14f812381f6 0x3ec4314143818e)) (q (w 0x31c14a81428323 0x50e1f8870a818f 0x3a435081210415 0x4d2090c4750fba) (w 0x82c006815d0496 0x2d7c12983ab09c2 0x1a043ee80e9015a 0x1934200867108ea))) (q (q (w 0x31c35a82911516 0x2b02056c54510c6 0x8fc067894d12be 0x2a62067c84b08e2) (w 0x33c1bc826f0062 0x10fc29e894d101a 0x11c403b87ad16be 0x193435a84010ce2)) (q (w 0x1afc0638161015a 0x19c0dd81348063 0x3454682cd00d2 0x237c5ad82530732) (w 0x11d43cb868101d2 0x1afc0f1864d0802 0x1dc35f8a8a80ef 0x1afc2a280c70eaa))))) (q (q (q (q (w 0x2a2a018c1610062 0xc42a280c71686 0xa54018c6bd0d7e 0x19dc514803080ef) (w 0xc414f807701f6 0xf745c781348063 0x2b60d5808280ef 0x6040bd806f00ed)) (q (w 0x3a45ad407788ea 0x33e326840108ea 0x14341cc81611512 0x1afc06380310a26) (w 0x1ec03a899e8063 0x105c2198a9a81f7 0x816148888482c3 0x8ce31d84a70976))) (q (q (w 0x8cc11fc0311615 0xb44cb812a8467 0x936275874d0372 0x49c049849d0731) (w 0x1f44bc824d107a 0x7dc05680a7014a 0x147c3f7806f0356 0x8cc1e883db07a6)) (q (w 0x1ec448d80310856 0x19e43db89230236 0x812049c63b047e 0x149c1ed83d302e6) (w 0x1edc49180930a56 0x2284404823f0cf2 0x24e466863b0062 0x18ec25384bb001d)))) (q (q (q (w 0x34c0a340a78cba 0x20456c8255041a 0x20ac3f1806f03ee 0xf12040c14f104a) (w 0x292c20a860f02c2 0x19e43d888e31236 0x2b6279863b0cba 0x1f6c4bc807d0bf9)) (q (w 0x53c412823d0256 0x4f426e809480fb 0x9e43ed897902f2 0x2f403e806f00d2) (w 0xa4404086c7015a 0x147455981b9005a 0x46c52e87b11236 0x197433c87b71246))) (q (q (w 0xf4427984e50c76 0x29c1ed88250a3e 0x24c61884f7029e 0x5cc007407d919a) (w 0x14ac29383db07a6 0x19e43db892300fa 0x233431d80930cba 0x20614e80a480fb)) (q (w 0x20203ec07d10cd 0x1f2040c19d0106 0x21d203ec865052e 0x27ec29640938062) (w 0x2563a187b71246 0x238c33f821302c1 0x13a427987430f62 0x46c04a851f001e)))))) (q (q (q (q (q (w 0x24c3a187b71246 0x204a007c8cd00fa 0xf6c1e981731882 0x14ac4fb85270522) (w 0x1d0c3db8923001e 0x3e03e88cd0126 0x260444f86c70ae5 0x197433c87b111c6)) (q (w 0x205c01888a10c76 0x3e03e88cd001e 0x33444882910305 0x1f40078887102a) (w 0x904040400f919a 0x3203ec1f70106 0x34c06f8119005a 0xbda016c63b017a))) (q (q (w 0xa44040c8630d8e 0x2ec31484488107 0xdd4204813d067a 0x8f4085804904f2) (w 0x148427b88631052 0xdbc540409589ca 0xb404a886307d2 0x1d1c3d8891b0302)) (q (w 0x1d0c3db89230786 0x233400780830126 0xa5c43287f50522 0x3341e2402d90ce) (w 0xa44466881110c6 0x1b1c44f4083805a 0x21e43d888e31302 0x205c32e81930cf2)))) (q (q (q (w 0x3c01680831142 0x3e466863b0062 0x71402380230aad 0x20a4011cbd70b9a) (w 0xc541758a5909ee 0x6b4439813b05a2 0xfa436386730a76 0x23344e583b310c6)) (q (w 0x3c040865d0b06 0xb604982910fea 0x1bc052892316e1 0x62c46a87e10fa6) (w 0x160c414807309ee 0xd6433981810cba 0x8c4e583b30a76 0x4ec168831505d6))) (q (q (w 0x1b1c339853b10e6 0x272c1d9886307d2 0x2040c08583119a 0xb400780930522) (w 0x1f82011c2970fea 0xe9c1b6806f06ca 0x1f140de89270826 0x2a044c082c904f6)) (q (w 0x1fd419a886307d2 0x233443288110872 0x8c14880930b06 0x3e4338297001e) (w 0x8e0cd810b0265 0x2e1a016c19d00f9 0x11e27983d30baa 0x892039c62b0d45))))) (q (q (q (q (w 0x1d9417b407d8b92 0xa3445288711386 0x20e11a81e68103 0x21c4365808110d5) (w 0x1b3410d87f68103 0x220a04ac0811326 0x1b34052c87d0976 0x25604086c1012a)) (q (w 0x21c2052c0a510f1 0x24442374095812a 0x19cc5b240a787a6 0x25643d8094815b) (w 0x61205dc06912f1 0x2ec09740cd8102 0x28dc04a81350177 0x208448080e3035a))) (q (q (w 0x33425d84c3113a 0x25408b842b1162 0x40a066c0811102 0x89a066c0cd0102) (w 0x20443e88130986 0x29206fc0cd0d9a 0x12ac06f8b890d82 0x20404a80cd0d9a)) (q (w 0x1122040c0cd0d96 0xe6204ac409021e 0x35c13c40a58db6 0x33608582fb0a36) (w 0x75a009c1870025 0x34c13c4025804a 0xa8a069c133025e 0x34c083897904f2)))) (q (q (q (w 0x175c12886fe81af 0xad4023860f0efa 0x25bc293846b057a 0x13dc02b82f10dda) (w 0x11e3228663031a 0x11f41f0834d0455 0x37e2a5887080af 0x43e0fd873b074d)) (q (w 0x4c208ccbab01bd 0x42c011844301ee 0x2634023883a8047 0x2304448889f1192) (w 0x3de3618828808f 0x187c011804710ea 0x1b0413c897f0cfa 0x11fc336804f1386))) (q (q (w 0x21ca011c54b0032 0x8a023c8290d86 0x8e0ed854b051a 0x8a08dc28d0a95) (w 0x144401240238d72 0x1cac098839904ae 0x13c07b810b02fa 0x187c02b81ff00ea)) (q (w 0x19b423f85b70cfa 0x21d42a580230daa 0x46435c81db0236 0x12ca011c08110e2) (w 0xc9c58740258912 0x16602c8b008103 0xf6c1a0858d1355 0x248202ac19700aa))))))) (q (q (q (q (w 0x3de0c984c30c06 0x4d208dc06f0059 0x4e43a54127879a 0x414069413389f6) (w 0x743fa40d38336 0x4ee22c886a8273 0x169209ec28f01bd 0x13c437414789ce)) (q (w 0x38c069416190e2 0x5ce36a887081a7 0x122c069c0d31021 0xd0427780f70232) (w 0x21c4434866702e6 0x219c43a81610046 0x1b0443a804701be 0x37a023c87101be))) (q (q (w 0x1ae40238179851a 0x874006404790e2 0x139c27680d082fb 0x21a427788748307) (w 0x1db406941858046 0x1fd4361867f1052 0x6140b9864110ea 0x4f4023890301be)) (q (w 0x5e443886b910ce 0x11c0ed8870808f 0xd040488874808f 0x5ce189852281a7) (w 0x30c4e9830511e5 0x12ec322867f09de 0x21a40238113057e 0x199c43580df0046)))) (w 0x58443a802310d2 0x21c436588710d72 0x8f 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,15100510272),(2,314474553374930035568724746310),(4,8412688192242478899252),(5,12953264180),(7,64987585124560023427915816),(8,7969898769481171411079),(9,38388006895676051561898013),(10,8377363106487111451338147499655208),(11,84121834545192),(12,1121514518138265747),(14,117108256833608),(16,1099002018432000153),(17,14429388853),(18,7859218286896838025352),(22,8043496574799511093288),(23,1843264),(24,17114521721),(26,123709488275657),(28,534855084593347402509719765124),(29,13872496543862459400265),(30,1148544363044741160),(31,1044926384022028328),(32,8301940143016330559528),(33,905329639114735656),(34,8560325187527941095464),(35,8053784629),(38,141574580437472461531079393268393857777689),(39,2040039),(40,7121298999745717608488),(41,99135754568056224505602065),(42,2089328377956747197193959917297681),(43,968387732828266536),(44,84122438606985),(45,79723788034088),(46,8560262138234951311495),(47,309521583664707542089382207513),(49,110510113611816),(50,105563317805121),(51,1044925283235307560),(52,84121834528808),(53,8560194579840212541480),(54,110510717607976),(55,84122371432488),(56,65287897906425674170875920),(57,1139540462862303411),(58,110511187370024),(59,4361245475000170661199032611045409),(60,16980295801),(61,15638011944),(62,9335124483916388761640),(63,7674624745369370665000),(64,20771540433842114880613154476613959702),(65,126455716831273),(66,959370085729984564),(68,968387732828315801),(69,990912328974688415),(71,4422080338314117699579800034803847),(72,4685909891720541683777),(73,14429438073),(74,9076798001593164488851),(75,8523427204579470811176),(76,129661980063560699528552469),(77,9187478466036428816584),(78,32945590051500394952376348),(79,139102516093015),(80,1032479775975951629076266450964),(81,117112150016204),(82,74356907868126720044556438),(83,2576168108166766723442125987979296),(84,4685909891720541372436),(85,8117540287063797243956),(86,8523395679382683246727),(87,783716505653289012),(90,9002970490153102155909),(92,16979255381),(93,65289927079801733493366824),(96,386275075690429627804764799041),(98,1139508572796952628),(99,17114497145),(100,812120101421584147895967621137),(101,1693419987123494985),(102,65289927318514504714887208),(103,968391031631585332),(104,7261414630130764430353781572075593),(105,76770590011705135077072961),(106,84122639949876),(107,65289927228424370091401256),(108,86321663205428),(109,38387158345452511361024053),(110,117107988783156),(111,983104),(112,86321931657268),(114,84122639835188),(115,7969952790684990742580),(116,117108257234996),(117,86321663090740),(118,9002970472558433034292),(119,117108525670452),(120,117107988668468),(121,8707908152267560583343),(123,2535593383625649662643498148962333),(125,7969952819276588195880),(126,4353868498393769435161),(127,3579091736499086163988),(128,15436013655),(129,136354542321728),(130,65287897933450026016735272),(132,14093884498192559169583),(135,8560325174884228694056),(137,8322211925),(140,10201530421),(141,8043496574800048037928),(142,14093884498192760496175),(143,381157129215548774945545736780762153385992),(144,9335160505017161687092),(145,136342931841048),(147,7969952794534355206278),(148,12986944724889437282336),(150,7933005263191407755399),(153,1032479775090480891390486372381),(155,135800693096500),(156,117104699834392),(157,123151275712537),(158,8053497881),(159,106389051208817216156344337),(161,8560329699926144655505),(162,1044931331824353320),(163,309520072249192119220941848608),(165,106390158162085375241347101),(166,38388007003778938716274776),(168,8560320682279046381620),(169,73751042726502088359551037),(170,1121531562515169320),(171,534854480019500388186961190964),(172,9150598488138068492316),(175,16979533849),(178,37782658542155949306093600),(179,38388007003775639711555615),(180,2576175541247426891916886722117661),(181,1032480380771010924905849700397),(182,314474553374930040517667561497),(183,139104864944248),(184,106389051217824415411085329),(185,479173402168130815113231919191026934751265),(186,85772108210197),(189,711654512695975969),(190,604183655912936424537983074436),(193,7261414630130764461883377614159945),(200,4295393304),(204,127007486189734),(208,4685864854623413854237),(216,1098981675722113076),(217,12483698728),(218,1139500876215558196),(219,95118829191208),(223,12885237785),(224,59156568563266547544185103954687098884),(225,74357461333502624379863080),(227,90718635196456),(228,136904835899432),(229,1040457422299242536),(230,127005338173480),(231,1121531561441304616),(232,15638241320),(233,9187509991233014669364),(234,1026915284114505769),(235,1026915284114505781),(236,65289927318514504312086568),(238,96218475716648),(239,127005338427432),(240,127004801294376),(241,15638257704),(242,128108608430120),(243,126455515504681),(244,126456656355462),(245,106390084249004992301891615),(246,1581152),(247,2535603288354815978322932972199996),(248,91820295004200),(249,9076770979992178516051),(250,15100485657),(251,11879456808),(252,11879702568),(253,1044931881714614312),(254,1044931881714384936),(256,70125630542932577147363368),(257,106393626158978431892250704),(261,65289927318511755197464628),(263,1026938377013362809),(264,4575283472122610548773),(266,1071984268623061157),(267,9187509990130280988712),(271,8377363106487111451338147499679784),(272,8560329705424642711688),(273,136903559970902),(276,1044930230432989224),(277,7969930299079226761256),(278,520010942184180883266804128604303265316908),(279,959372834509135924),(280,689131016531509288),(283,846760851511083048),(285,10201079849),(290,8781695141206379520040),(291,115457101809206639930646575),(292,609136020532996767301737037958),(293,9002984003701568512133),(299,8560325168284608544808),(300,1148544912062472232),(301,70124560519167615516966952),(302,1062975419294580776),(303,74659729681894429093560372),(304,8449622213886123122834),(305,8302007697010741805108),(306,1040457422299570216),(307,1031410636598706216),(308,7969709598505209757828),(309,125907840344228),(310,12550823988),(311,12013690932),(314,8376949640860924514815124446044242),(315,12544222867120810598453),(316,84122438541352),(318,1148538315798208669),(319,83569393803297),(320,103365100077108),(322,1098981675118002228),(323,1098976176620339252),(324,9002857882567748780084),(325,117661972242536),(337,7969862720892540354693),(338,1044961022799355956),(339,123153423212629),(347,1842040971433844782),(355,314474553374930040516258545695),(358,9002997515050206601364),(359,106115557187636),(360,106115557081245),(361,103916399468596),(362,139100906020916),(363,107603142224867673034735652),(365,106115556941876),(368,103915527053364),(369,139100905914420),(370,139100905775156),(371,2576168112700238546999185020272672),(379,138552692973661),(380,106115691282591),(390,1112516666678870180),(397,107599010100150317097787465),(400,64381166666242057993084980),(401,314474552710815725917550682143),(402,8458074321168365901035524510482484),(409,1135023664799686749),(410,116558702321757),(412,616563056195096252046170423348),(413,255046177048825345263880806473),(417,8523368657784919023751),(418,1121518367771648213),(420,8560320698774203703348),(421,2352999700990719471290941993885716),(429,8191327264457945718919),(432,963883583378350217),(443,1139538264443338916),(444,66498779337646440899985460),(446,13208364209366677250121),(447,274853519318478454370626551814),(449,117661972242528),(451,900803494868099159),(456,224306412503116),(462,8523364146484884848772),(463,7708187196958725059795520710180941),(464,102763159216205216163799060),(467,1044931881580167208),(472,1135037413527888044),(473,126457259958377),(477,954873078675611673),(480,309521584181288440345229762577),(481,106390158035981836896297033),(482,1581180),(486,117108257235078),(500,12953460776),(502,70126220906302428560302216),(525,70126147123832480853164084),(526,1098968479300739124),(531,7969714103204348854404),(535,12617996333166656798742),(540,85767611654165),(541,314474552489441284032781590545),(563,115153910974974218081640473),(582,977347096280104984),(588,136904567349461),(591,1013427027905683609),(594,995397782834741403),(595,2454463750953809599533818548191264),(598,6896269356938044451899889581867012),(608,106389051190796770332639261),(619,139103053717710),(623,1135030266232471708),(634,106389051190797869844267039),(636,103367843513966311968006217),(638,314474552489441284032781615133),(651,314474552489441279634735104029),(652,16644751479),(658,2454411750822624829774249354067988),(660,7969952819276588228761),(663,8302030247444471775368),(672,99139259899807235830259720),(674,12885893145),(675,309520676712101926535529283616),(677,2039872),(679,5050896936657426440802229793488948),(689,1121523864993734708),(690,117110606028852),(692,1044961021926613044),(699,1135030266232430748),(701,1071984270166769830),(703,14093884498193632993367),(737,8523364153085175996551),(738,139103724937380),(739,5608481308422950846488),(755,1711436585126035516),(756,125358553669749),(762,87421443301508),(767,1117009262330716185),(768,1032473428561973812063675949092),(770,16712114228),(777,1135012671898640540),(779,129359564235807841105625138),(793,5903674260050381176964),(806,16443416628),(809,16443547700),(811,8117540287063797211188),(820,1121531562716495924),(821,103363288014900),(829,38388006895680449608409117),(832,968391031027605556),(835,103370942566972344440119369),(836,1098976177224319028),(839,1022438075987951764),(845,15053106167432971141196),(846,2576175539736011340464121482543136),(847,16980295892),(856,124807187562548),(857,124805576818740),(865,4686035998006323879967),(874,2039932),(875,2324523968508660645906),(878,968361341596360756),(879,945889557857643573877366472783),(881,959351393092788276),(882,15384998937023700566036),(886,314473646569853337156956200991),(887,1581182),(896,309521584181274922949278072861),(897,3547417),(902,3252517),(904,121510330744989),(906,3350823),(908,3320778767723590647824),(912,216060075294796),(916,3252537),(918,1013430326977044532),(920,990910679572701236),(921,7969952822025367101492),(922,1139542110049198132),(923,959364588843016244),(927,7969898751338826735668),(931,3514697),(937,3318097),(940,7969961819875954598024),(943,14093884498192089227295),(945,9002898420460879396916),(946,136904768676053),(950,309521886338924840862033125405),(951,968358592548855860),(952,314474553005990651594350796861),(955,2089056),(960,1121531563521802441),(964,1032474637598514425730978979908),(965,3449189),(966,959364588171894836),(967,3383655),(968,4949472509238332368880946367332404),(977,7969898751339229552775),(982,968391031362986036),(986,126458199482487),(990,139642339319839),(993,115457101809206639527968799),(997,2576168112700718175857000131002400),(998,299617156656100326264434589725),(1002,954846692007223385),(1004,314474553005990655443782287404),(1006,990910129816936500),(1007,135802303709236),(1010,9187523500929902125108),(1017,7969714099905276977204),(1031,135802303840308),(1036,309521584181274929547153317940),(1042,725163654659670032),(1043,1098981673708707892),(1085,1843320),(1098,1121515609998917656),(1105,1008923978503233625),(1128,123159664599129),(1130,14093884498194169839678),(1134,3416421),(1136,3383639),(1137,3416445),(1139,2535603292888878138225496202870816),(1140,309521885785522518650746675232),(1143,38387490413869084560539692),(1144,3383679),(1146,314474553190408551085539557407),(1162,64987179143083960426365063),(1165,3416405),(1169,3514721),(1171,3449173),(1175,8191327264457543114887),(1176,119307279958088),(1184,84122639433780),(1190,968384434159108228),(1194,8560262140434176327816),(1204,3449209),(1214,38388007003775639376035900),(1215,1121531562716471449),(1216,14020097521897922011165),(1221,972869339471618183),(1234,4095636601008770613294),(1235,3449175),(1238,1148544912062988454),(1239,114861087508177387602452557),(1242,2535603292888472296343975930331168),(1243,2535603292888472287334577115463712),(1244,15200680133768086650940),(1249,16712015912),(1251,2039934),(1252,8412616104406569263134),(1253,125357748330601),(1257,14020097521899197399100),(1263,332154142371945100605128185934290384232468),(1264,125357748035653),(1267,125905154768936),(1271,126459139006569),(1280,38388007003775639510253630),(1283,9335025395928627650713),(1284,7969709596305985249416),(1285,7969709598505209872532),(1290,138552693170293),(1300,16644571177),(1301,1843241),(1302,14093884496545103724606),(1308,786473),(1310,138548934615101),(1311,9298194926832661831741),(1313,12618117933655130808342),(1314,138553766912117),(1322,7932901679850289528979),(1324,2576175540340474259280834415018016),(1325,102762974748767778006278212),(1337,70125667490469417988456581),(1344,1015872),(1349,105563317805080),(1350,108312969494662),(1354,126034354072504369630814285),(1355,12953460752),(1356,5111771402567281864138860839272596),(1362,604183655912936430039030988932),(1366,2576175539736011340464119670374431),(1367,73752518749803148616515732),(1369,1783495277937418316),(1372,139653412757623),(1378,574473094970082794893887996036),(1391,102762421323925919113617413),(1392,2535600813381616266739538607964192),(1394,13909281932424078098464),(1412,972865490711117959),(1416,7969961801734012739732),(1426,136903627808969),(1427,136904567349449),(1442,114852638899398225093468189),(1449,9371954918371362455710),(1450,9076770979996205965462),(1461,1139528917520195737),(1462,7121289985950399856799),(1487,972885831676248197),(1492,2576175540340953888138649257287712),(1496,106389936675054052161806368),(1499,106389051217824415410806801),(1509,332154142371945100606013643177120267698261),(1511,574473094970082794893888102536),(1525,136354877857879),(1528,990909029500002437),(1547,314474552969101674194794111049),(1548,106390158035981836896362576),(1555,1819524072808636460),(1560,10201538613),(1567,10201538625)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2731184 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1142e9821503ad 0xf44478822b0afe 0x64c4c085170f7e 0x2d441482691022) (w 0x189c29f80750d86 0x25fc09c886510e6 0x21d427788670c96 0x21ac3608455089a)) (q (w 0x13c4e181190d96 0x8c09e886910e2 0xa3406f80470896 0x8e43886b901be) (w 0x21ba023c46910d5 0x24c43440c38ce6 0x15ec2a0868e8127 0x1e443940df8af2))) (q (q (w 0x466618802280f3 0x228209ec2910045 0x12fc34d4161818e 0x616236886a82f3) (w 0x62e435813d005d 0x6e60f180750441 0xe7206bc0d70231 0xd4c2e18201065e)) (q (w 0x9f408d41c583ca 0x75e0d680248237 0x1bbc0edc13d10c5 0x49e008812683ff) (w 0x2dc1b5820302c5 0x78407c8115085e 0x1f8403781fd0256 0x99417c8829176e)))) (q (q (q (w 0x1f4c4e589a71246 0xbac46a8a010fa2 0x115c215865d062a 0x62c0ff84ef0046) (w 0x38c43283e903c6 0x2de0ed8119035a 0xd841e4830b0485 0x7342f081df0af6)) (q (w 0x10ac40880b705a2 0x2de0ed83e903c6 0x7f409581e10799 0x72c1f485f500de) (w 0x160c4e588290fc2 0x10ec27e897d0302 0x2dc33d84c30592 0x7fc277802308ae))) (q (q (w 0x2de0ed81190316 0x60400883cd00e1 0x19ec21d84fd1052 0x122403a81d71022) (w 0x8c22b80b706ce 0x4640c581ff09de 0x8c04f887303b6 0x1c60d680d68023)) (q (w 0x2de24481a5024d 0x204206bc01110d1 0x20a4234867b00e2 0x35c23a80cd10ca) (w 0x218c0ff818b0046 0xe9a071c119027a 0x78c1f48279151a 0x108c26b8b55020e))))) (q (q (q (q (w 0xf344398651084a 0x11d420081d90186 0x218c2af80e301ae 0x21a206bc119027a) (w 0x46400880d7038a 0x35e13b86988023 0x21d2071c7bf0eba 0x4560118011018e)) (q (w 0x35a093c01110cd 0x8c31d891b11c6 0xdac43240d78976 0x12ec06b877d1832) (w 0x147445188730cfe 0x62c08a80db0022 0x8c09380010abe 0xdfa05cc1270172))) (q (q (w 0x15fc08486df0066 0x1df43e78a431832 0x19fc17b80d70ed2 0x13bc28e88a310e6) (w 0x219c06d83f70046 0x62c05c83670d3e 0x21a408a80110abe 0x42c04480a48067)) (q (w 0x10e4292408988fa 0x1ac151817b066a 0x22441484f703b6 0xe2c18b802907a2) (w 0x219c049820112aa 0x1d40f28353158a 0x30c007847d012e 0x62c00880330856)))) (q (q (q (w 0x4608c80230abe 0x238438784f90e41 0x1ebc2ea8005002a 0x219433c814d0682) (w 0x115c277886f0766 0x62c00880230c76 0x8c0ff80110f6a 0x2042002c02300f2)) (q (w 0x8c22b88290cf6 0x76c05b81d703da 0x464002807503fe 0x16434802300f2) (w 0x44002803d10e9 0x4443740158046 0xfdc13a80e28067 0xcc433828b05ee))) (q (q (w 0x8c31d845709de 0x5433f8691000a 0x8c03c81db03da 0x1c408c400590d2) (w 0x2d401c4015800a 0x1f3443384010ca2 0x2044414818709ee 0x11f403a80150eb2)) (q (w 0x4640ed80111572 0x8c002803110ea 0x13dc2558ae48067 0x1dc41484230cf2) (w 0x19445b58047079a 0x11d420081d9019a 0x18ec019800f10ca 0x4640ed80111572)))))) (q (q (q (q (q (w 0x8c002803110ea 0x29cc01c40338a3a 0xf44433840100f6 0x2044414801302ce) (w 0x11f403a80150eb2 0xc443a811903b6 0xcc4398023000a 0x204427b84fc8027)) (q (w 0x11c00a80771052 0x219423a81d9019a 0xcc4398013001e 0xc443a811903b6) (w 0x3e28e8023000a 0x2044414867b1501 0x219c00a875908c2 0xecc00e847d00ea))) (q (q (w 0xc0400785850b12 0xc443a811903b6 0x444378023000a 0x23ba002c1db03da) (w 0x12007c37d09f2 0xdda002c023052a 0x144f381d10d66 0x4e3608a288023)) (q (w 0x4200ac005042d 0x4a008c00501d2 0x21cc00280110016 0x443638a8a8023) (w 0x46439815f10e6 0x279c196830d039d 0x21c2009c0050392 0xba2008c6d50022)))) (q (q (q (w 0x140e88267054a 0x14190401d84da 0x1acc00e82808047 0x12dc099401d8f1a) (w 0x9bc076403387fa 0xf6002822e8073 0x87a01cc0050071 0x12bc38a89a50b12)) (q (w 0x149c094811d02f2 0x18d4277857f073e 0x23c43d888e308b6 0x19fc3db89230f5e) (w 0x3a4005801c808f 0x144f380110d22 0x7600281230fea 0x7ec2b480370019))) (q (q (w 0x5a4377406b874e 0xfa40354071800a 0x194c4f3803903a2 0x7414f8545000a) (w 0x17c4087401d90e2 0x4dc2aa80ef0c26 0x7240aa880f0c4a 0x44348865313ce)) (q (w 0x1ae002801d009e 0x203c18782cf04b5 0x96a03bc0050cfa 0x1417082d303f2) (w 0xd0427780f71022 0x2d64e3801c814b 0xc8c41284271051 0x11540ab805501ee))))) (q (q (q (q (w 0x15a4435862709de 0x16ac05a86cb0cd2 0xd0407481010022 0x13c437853f0272) (w 0x1400e87f50916 0x3403b806a816b 0x15a432989e70072 0x1ae002801d0392)) (q (w 0x1de00e849910d1 0x21bc43280a5138d 0x106c2b48387001a 0x724009806b0072) (w 0x4432989e7002a 0x7402780770202 0xa6405a4011800a 0x72008c0770022))) (q (q (w 0x4600888630d9a 0x74035848310d5 0x460088a390022 0x171c1e886390695) (w 0x1f440287fb0faa 0x7ec006873501aa 0x2f401381f904b6 0x1acc18b82e305aa)) (q (w 0x17241bb825d0d62 0x140e889e70022 0x262c04581ba8027 0x95c1cc805d0366) (w 0x9ac02283a7007e 0x279c02b809700ea 0x11f4002826703a2 0x340348256802b)))) (q (q (q (w 0x147418086d0803b 0x2f405040278026 0x9b409f82870efa 0xe9c0fb81b30fd6) (w 0x70c22f801d002e 0x208400a82c5111e 0x12ec133841d09be 0x19c444e88050c7e)) (q (w 0x4c4398027018e 0x1474008865303a2 0x1443489e70602 0x5fa009c3011452) (w 0x140c8401589ca 0xb8a009c013004f 0x743588017028a 0x10740e885c506ee))) (q (q (w 0x7600289e70ca6 0x115c277867f0181 0x21cc50a8875007f 0x440638267003a) (w 0x1fd414d80050026 0x4e002819110e2 0x4c02ec117187d 0x209c335800c80d7)) (q (w 0x20a203bc00505b6 0x19fc55689b5002a 0x8e405980b1031e 0x7a4159801b01ea) (w 0x14ec35886b3021e 0x1dc408817513be 0xfa40fd83a7006e 0x45c32989e703a2))))))) (q (q (q (q (q (q (w 0xbdc43380130bfe 0x14439867f0022 0x31c43a8013053e 0x219c31c806b10c6) (w 0x1ac43186c70022 0xa043588bca8027 0x21c200ac0050ca6 0x6e36a80138026)) (q (w 0x282a01bc01110cd 0x1db42fa881101c2 0xc8c33f84ef1052 0xd240c8886f10ea) (w 0x21a4334844d0c4a 0x13c24981d30d72 0xdc25d863f0b62 0x1fd400280130036))) (q (q (w 0x21bc069886480d7 0x21a435c80370322 0x16ac035804f0ac6 0xde3fa80050026) (w 0x6ac58487f30019 0x6c2035c00501c2 0x54203bc00505a6 0xe9c00680eb003e)) (q (w 0x1b7403b81b304b6 0x1de00289e70ca6 0x19fc34e82b30029 0x1ae4593887510d2) (w 0xbdc00985ab13ce 0x44433863f0d22 0x1b5c30b407d800a 0x264161856705de)))) (q (q (q (w 0x24452c8ba9017e 0x19fc27780a90d3a 0xfdc0ca863f08c6 0xa6403e408b800a) (w 0x219c4318463032a 0x4c01b80110d9a 0x7dc3f0407d8036 0x26dc30983db021e)) (q (w 0x5441482b300ee 0x21d424b867f0646 0x279c35c825f0cfa 0x2194027886f0ca6) (w 0x219c31f869105ee 0x4c2d586cd10c6 0xa6400280110a3a 0xeec3668863032a))) (q (q (w 0x4c008801b00fa 0x2c42009c037022e 0x44c111401588fe 0xde00282868037) (w 0xa2203bc0050509 0x14140407d800a 0x25e00280ee8123 0x37204cc00501a9)) (q (w 0x1407240a1800a 0x2a600280f0814b 0xa82058c00504dd 0x1430240b3800a) (w 0x2de002864c816b 0x9b205cc0050ca5 0x1417240bd800a 0x3060028656817f))))) (q (q (q (q (w 0xb82066c0051281 0x1434040d3800a 0x35e002868881ab 0x2206dc0050db9) (w 0x143994009800a 0x38e002873681bb 0x1d8a072c0050e7d 0x143b740ed800a)) (q (w 0x3c6002879081df 0x1eb207ac0050dc5 0x143ee40f7800a 0x42600287de8203) (w 0x1f92087c00506f1 0x1440c4115800a 0x2be00280ae822f 0x6d208cc00504bd))) (q (q (w 0x14413411d800a 0x49e00285628247 0x1cc2094c0050671 0x142a74133800a) (w 0x4f60028156826f 0x27209fc0050ac9 0x140e0409d800a 0x39e00280e6828b)) (q (w 0x82a0a8c0050e01 0x140424155800a 0x55e0028168810b 0x1cb2055c0050155) (w 0x1406c415f800a 0x58e002832481b3 0x3a2070c00501c1 0x1416d40e9800a)))) (q (q (q (w 0x3ae00280ea82d3 0x279a062c0050189 0x14005417b800a 0x5fe00281c68017) (w 0x10720c3c005036d 0x14133418b800a 0x69600282368323 0x98a020c0050081)) (q (w 0x1411441ab800a 0x6c600281c2835b 0x33a090c0050241 0x2640974005800a) (w 0x1e8c07285f5001a 0x39600881b0819f 0x25f2075c0eb0019 0x46423280e50766))) (q (q (w 0x28f413084c910ca 0x644439818b1022 0x2e40bd81d1003a 0x1b2c438801110ce) (w 0x28ac3fa801310d6 0xc042a2801310d6 0x4c43586cb10e2 0x76009886b005e)) (q (w 0x21ea017c16900ed 0x21ac008801d0706 0x31c43d401d8026 0x44435801d10ea) (w 0x2f410640118026 0x760b0889c8027 0x3840d780bb0355 0x2a2c40240b988f2)))))) (q (q (q (q (q (w 0x20c103808e8177 0x18448a81bb03ce 0x7540424061825a 0x3bc25282090556) (w 0x182041c0110202 0x34086835b0796 0x3a407b83e10106 0x1a8403e4061800a)) (q (w 0xa400382490c52 0x135c0308aa501aa 0x3a42008101099e 0x692003c011016e) (w 0x2dc02b8aa50d42 0x40426b80e90802 0x1a840aa40298022 0x4040148007021a))) (q (q (w 0x1974438400781d2 0x6940ae81348053 0x2dc02b8aa501ce 0x1c4423a80e90802) (w 0x274a02bc0110202 0x1860088a45147a 0x22e4410863d1689 0x1f0a030c01100c2)) (q (w 0x20a403ec6a50f7a 0xa403087bf11e2 0x15a030c1010956 0x18401340579452) (w 0x48202bc87300ae 0x15c50380070ce6 0x21a405d840108ea 0x16840a1400790d6)))) (q (q (q (w 0x1e003886680af 0x218c02ec05d10e1 0xb2003c00700c3 0x23402d81770282) (w 0x3c2016c19d0222 0x2e7c55280890c52 0x35400284750216 0x4420080b701d2)) (q (w 0x4aa02dc7f5000b 0x3840cd817f0462 0x20e085811d01b6 0xaa02dc05b10cd) (w 0x17d4043817f065e 0x4c40d6819b0346 0x1d403d80fb019e 0x21a2015c0e90912))) (q (q (w 0x1e003806100b6 0x2dc054817f006d 0x6f416b8072806f 0xcd408e80c5017e) (w 0x149c439860d0956 0x1ef427b807d145a 0x237443686a5031a 0x248c3d788f10f62)) (q (w 0x16e00886790f6e 0x264052894d179d 0x11f403d80750262 0x130410840618022) (w 0x1e2430083c30326 0x21cc04183351022 0x27844328a5b02c6 0x16c414810b00c2))))) (q (q (q (q (w 0x1ec43db891b1246 0x21b431c840d0cf2 0x2bc0dd405b8022 0x4d40e6810b02fe) (w 0x1d40308ac5179e 0x272c02b835308fa 0x30fc02d858313de 0xa9c014840d1452)) (q (w 0x1e4358011000e 0x21c202bc2790255 0x1e4348863000e 0x16e0b4819f16d9) (w 0x242039c301004d 0x774021407d82fe 0x52454c408380c6 0x21605880a114aa))) (q (q (w 0xf40c383e900b5 0x34054807c810f 0x2261e2800680fb 0x2f40c380830419) (w 0x5fc006809700ee 0x2dc0b48123007a 0x1445db87e08107 0xb1c3db82eb1246)) (q (w 0x20c43289cb0076 0x20a440884f702d2 0x440c2865d10da 0x3dc122800c80a3) (w 0x27bc4e585d3027e 0x5b43e582b30b06 0x130c41484f7155a 0x61432e8051031e)))) (q (q (q (w 0x14600886350cfe 0x2042046c17f0019 0x5b2047c051010e 0x24bc1a184e513de) (w 0x21400640998022 0x1a4407b84710132 0x32042c401016e 0x21bc17c80ad00fe)) (q (w 0x6a409f822d062a 0xf441eb878f11e2 0x13a415982cb0576 0x1ebc54b87e109ca) (w 0xf040b6897d094e 0x21443289cb0076 0x23c0c784c310da 0x19742008051010e))) (q (q (w 0x219c0088635030a 0xee00380730112 0xbe05b8097005d 0x21aa028c13f00f9) (w 0xa7c013403b8076 0xec03ec0070602 0x1ec0d6805a8077 0x1fe06d806d07d2)) (q (w 0x10e03181e10085 0x239c3be85430dc9 0xbd404e40638a4e 0x13dc1738aad11ce) (w 0xbdc414867f0312 0xc040a7865d10e6 0x62427b8062810b 0x21cc414867f02ce)))))))) (q (q (q (q (q (q (q (w 0x18e4005886d02ea 0x214008840d0666 0x2160398639081a 0x212043c0d901d5) (w 0x47a042c2a70d8e 0x12b41fa83530096 0x2b7c1d0886f0186 0x246c3c788f1045a)) (q (w 0xaec54a87190e06 0x139427484f30596 0x129c3dc87b10f5e 0x197433c87cd00be) (w 0x63c432886d0c72 0x5fc1d3404b8022 0x139404a806d001a 0x18c33983530086))) (q (q (w 0xfa403d804b13de 0x45c432867f0c72 0x1cc0c7865d10da 0x1fc0ba88110022) (w 0x21cc17b811710ca 0xa9c206865d0016 0x214363801110da 0x1f443580070076)) (q (w 0x19a003c87110d2 0xb6016800d02fe 0xee4e181270fe9 0x161c29381630ef9) (w 0x17e008886c8097 0x21944f081950095 0xbdc439886710de 0x1d94027805f10c6)))) (q (q (q (w 0x19b433e847b0896 0x1c01d80b51386 0xb43f0404b8022 0x36c0b1874100a6) (w 0x21944f088290b0e 0x17c439886710de 0xec02584e509ee 0x1d9433e844b08f6)) (q (w 0x270c05a804f0cda 0xb64348011000e 0x1db455987290165 0x20043fc87f102ca) (w 0x11ec2258677112a 0xee008827f0cfe 0x1df418e858702c5 0x149c40b8815103e))) (q (q (w 0x12e00885e90eda 0x249c3c58adf0289 0x1c3415b89d30f8a 0x13cc2748ab30722) (w 0x14c3e7824680a7 0x198c29b858702c6 0x119c4e94053863a 0x5940298a3f103e)) (q (w 0x17c025886710ca 0xccc027827f0076 0x17a433f847b0896 0x19f443988630022) (w 0x2d43368765024e 0x21a401680071386 0x42c504402d90d6 0x1c360802c8077))))) (q (q (q (q (w 0xd142bb809a805b 0x11cc04b8aa48097 0x14e00880b50802 0xb601686cd000d) (w 0x18e4328b25000d 0x4d4033c1bf0fe9 0x92c3b2813702ba 0x2d404b80ab00a6)) (q (w 0x1c2398401005a 0x2d4a029c06306ce 0x19c00281010aee 0x1c01686a50096) (w 0xd9c00380530d82 0x1600386cd00c6 0x11ec33680b50f01 0x52025c865000e))) (q (q (w 0x20a200ac0e10336 0x117c25d886f0646 0x13c360887310ce 0x560038863002a) (w 0x12c00a823b0059 0x7ca00ac863000a 0x20a40f7876d0216 0x21cc51e881110da)) (q (w 0x19fc191801108be 0x219c437845f10e6 0x17a4199847f0cda 0x4402786c110e6) (w 0x20ac02c803a80a7 0x1df4064814b0fc6 0xc7422f81630e82 0x14c43f88791026)))) (q (q (q (w 0x642c186c110e6 0x441b3847f024e 0xb4025801500ce 0x1c3668005000e) (w 0x32002c86910d6 0x30409980a306a2 0x122407d8bf10456 0x6b400980e2800f)) (q (w 0x1e2009c1e3039a 0x5600288710856 0x3c3a981731761 0x248c1cf8c270fb2) (w 0x238c0b588e10f1e 0x1ebc3db82ed0baa 0x19e4500814d0f62 0x13bc33285850a6e))) (q (q (w 0x21b431a84570cfe 0x11c33c400f8022 0x1f844e58865032e 0x21bc009806f00ea) (w 0x4431a84570cca 0x18d4277876d1022 0x18ca00cc67f08ae 0x20a4057819b02fe)) (q (w 0xbdc03a86ed039a 0x1994215820f10de 0x38422b867f0d22 0x6431a803f0022) (w 0x21c4431800f0fea 0x21c42a28005002a 0x3ca00ac6d5001f 0x7e438883b107c2)))))) (q (q (q (q (q (w 0x38c05580d7154a 0x18a40088037012e 0x2d424381cf0c4e 0x23d441440199386) (w 0x18f4015813d02a6 0x152c3fa86270c52 0x115433e813910ca 0x270c20680b50896)) (q (w 0x204431e876c805b 0xd9c00c8139006f 0x5fc094403b8d22 0x444bf81150c4e) (w 0xfc01d8862807f 0x19fc277802d0fea 0xdc436402d9386 0x443488019006f))) (q (q (w 0x87c2df89b88033 0xf442e987150bf6 0x29c0268c1702f2 0x21bc43285370b0e) (w 0x18f434e867f09de 0x1dc0fc82b30077 0xfe02f809701c6 0xec60b85470ee1)) (q (w 0x21940d985870682 0x23a401f80bd10de 0x2d4027866500be 0x19fc00c81951386) (w 0x4401b401989de 0x19fc2778019006f 0xb409d8863005a 0x6600a800f000a)))) (q (q (q (w 0x20a4249819b019d 0x1db437687f51022 0xcec432402d8cfe 0xb4008886d10de) (w 0x17a402784ef0cca 0x44433844d0976 0x22a01dc863005b 0x1994433886f05ee)) (q (w 0x1401d804f0d22 0x3c00a801910c6 0x1b5400aca29001f 0xee084897e8033) (w 0x189c10c80dd03a9 0x121c4bf81150076 0x16dc3fa801101d2 0x219201dc015001e))) (q (q (w 0x1543f0403f88aa 0xdc432886f00d6 0x44027848b0012 0x13bc01d803f0fea) (w 0x19fc00a800f000a 0x218c00782990032 0x10ac00d88668013 0x1400a8009005a)) (q (w 0x26431800f0532 0x18c4552400f878a 0xacc0218050802b 0x130c0ab869d13de) (w 0xc0431a8811031e 0x1cc43880110106 0xbc0bf80148033 0x4405b803d012e))))) (q (q (q (q (w 0x20444e58070802b 0x2400280110602 0x6424d801510e2 0x2c21580730276) (w 0xa7c00780050012 0x3e438800900e6 0x21c02d81870121 0x63c07f401582d2)) (q (w 0x10c00a881102ea 0x16444f7882907d2 0x219c145886d01fa 0x83c008800b0856) (w 0x4427786650856 0x14007807310e2 0x21ac00486cd0012 0x114083808c800b))) (q (q (w 0x1ec03a806106aa 0x11e401a83ef0456 0x3e082812e8013 0x2202004c1b90011) (w 0x2e200ac00b0d96 0x19443840199456 0x218c00286cf0032 0x1200cc0050d9e)) (q (w 0x7c297401b8d8a 0x7e08080d5154a 0x33443380b70802 0x24408886502a2) (w 0xc045158a8b08f2 0xa4438801110e6 0x6c02f8019000a 0xe00180048037)))) (q (q (q (w 0x2dc20080e9003d 0x204c43b815110f2 0x28ac00584790012 0x1b3c54540098022) (w 0xe00280030012 0xa004c0151009 0x1400d80090cba 0x12001c05f0032)) (q (w 0xc438800983ea 0xe00286cb10d2 0x10ac414875f00f1 0x1214074800e8017) (w 0x1234067400f834e 0x1a00ac805111e 0xfbc07480750a5e 0xc0451580bb0902))) (q (q (w 0x20e40d380148033 0x5641c1889d0342 0x14741b380190082 0x2ec0028a2b0856) (w 0x32a00ac30100ba 0x2c43287d112d2 0x3c438800300be 0x17405d80051456)) (q (w 0x2e00180150602 0x1474005838310e1 0x1b2c00280030856 0x240814003800a) (w 0x1b2c0018027000a 0x1d40124003800a 0x260018092800b 0x24c005c00302dd))))))) (q (q (q (q (q (w 0x27c0b740158006 0x560018873002a 0x5400e81130125 0x2e439800b0006) (w 0x3b200ac00910e1 0x8ac1c6815d06a2 0xb341cc83e1000e 0x1224294800500ea)) (q (w 0x1603d8097016e 0x342003c0b70041 0x6e0c684f503d6 0x60c08d81710fc1) (w 0x7e001882910ea 0xc6c00f80030035 0x1e3c491800510ca 0x1ec43d787b711ba))) (q (q (w 0x8443588d10cf2 0x10ac005863d0a6e 0x7405b855f17d6 0x5402f85850002) (w 0x16001830100ca 0x26bc01580d110c9 0x2374471878f1052 0x1ec43d784f109da)) (q (w 0x19e40a384a715c2 0x18f422b81930986 0x2aba00dc0030b0a 0x3441db84ff0d0e) (w 0xcc470878f0636 0x32c3d887af11ba 0x20a400c886508b6 0x21ac242815f001e)))) (q (q (q (w 0x144088a3d0036 0x14dc1808065019a 0x157c5f5800b0d22 0x1614000801d016e) (w 0x174001801500be 0x38401180568003 0x443840058336 0xe00188748003)) (q (w 0x26b40cc8711021d 0x1b4202803903e2 0x31c05b801304b2 0x13c401588288017) (w 0x291422b84c30102 0x3e409a8181013e 0xd9c49880750262 0x3e008840d019a))) (q (q (w 0x57c1cc83ef07d9 0x28f4007886b093e 0x79403a800b1022 0xd9c43787f51262) (w 0x27c439840d0002 0x2e00180c70012 0x56c41689c901bd 0x49407a81df000a)) (q (w 0x1440be800d01a6 0x4c0248069002e 0x3a405b81e30bba 0x16008866f018e) (w 0x5c43f0806f0025 0x1edc491845b09e2 0x14008886d0196 0x1c3db886b0e8e))))) (q (q (q (w 0x2194408845b0196 0x4436886f0fea 0x2c00180c70012 0x7dc2fd40058022) (w 0xf442df81e30bba 0xf0425385e70fc2 0x1ddc16284c30326 0x32c22d87b111c6)) (q (w 0x21b443789cb10ca 0x2914439800b000a 0x31c0008009013e 0x4400180310a32) (w 0xa000c87100ba 0x1afc43180010d72 0x1614f80018006 0xa6443886bb10c5))) (w 0x1ae451440078002 0x9c00180010602 0x400280068003 0x6)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h91 h120 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have good : Claims4 f s2731184 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3932,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1040 u92 92),(R u121 Z2093 121),(R u57 Z2916 57)⟩,⟨⟨Z287,Z4076,Z287,Z287⟩,(R Z1335 u92 92),Z2260,(R u57 Z3111 57)⟩,⟨Z525,Z1606,Z2401,Z3430⟩,⟨Z777,Z1864,Z2646,Z3762⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3958,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1111 85),Z2165,(R u121 Z2934 121)⟩,⟨⟨Z402,Z4123,Z402,Z402⟩,(R u28 (R Z1418 u27 27) 28),(R u101 Z2304 101),(R u128 Z3200 128)⟩,⟨Z596,Z1728,Z2444,Z3557⟩,⟨Z807,(R u37 Z1910 37),(R u120 Z2679 120),Z3825⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4022,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1171 85),Z2218,(R u57 Z2953 57)⟩,⟨⟨Z466,Z4152,Z466,Z466⟩,Z1514,Z2344,(R u128 (R u120 Z3301 120) 128)⟩,⟨Z648,Z1773,Z2547,Z3653⟩,⟨(R Z904 u17 17),(R u37 Z1971 37),Z2770,Z3874⟩⟩,⟨⟨⟨Z176,Z4049,Z176,Z176⟩,Z1225,Z2235,(R u57 Z3002 57)⟩,⟨Z497,Z1543,Z2379,Z3327⟩,⟨Z719,(R Z1813 u97 97),Z2600,Z3710⟩,⟨Z972,(R u120 Z2043 120),(R u120 Z2839 120),(R (R Z3902 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3939,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1062 85),(R u121 Z2106 121),(R u57 Z2921 57)⟩,⟨⟨(R Z298 u69 69),Z4105,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1339,Z2264,(R u121 Z3143 121)⟩,⟨Z543,(R Z1630 u64 64),Z2414,Z3467⟩,⟨Z784,Z1868,Z2655,Z3776⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3965 u27 27) u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1131 21),Z2169,(R u121 Z2938 121)⟩,⟨⟨Z406,Z4130,Z406,Z406⟩,(R u85 Z1475 85),Z2325,(R Z3232 u64 64)⟩,⟨Z609,Z1749,(R Z2459 u64 64),Z3583⟩,⟨Z811,(R u101 Z1934 101),Z2683,Z3837⟩⟩,⟨⟨⟨Z141,Z4027,Z141,Z141⟩,Z1196,Z2222,(R u121 Z2974 121)⟩,⟨⟨Z475,Z4167,Z475,Z475⟩,Z1519,Z2348,(R u128 Z3306 128)⟩,⟨Z657,(R Z1788 u33 33),Z2565,Z3661⟩,⟨Z924,(R u101 Z1997 101),(R u120 Z2790 120),Z3879⟩⟩,⟨⟨⟨Z181,(R (R Z4055 u27 27) u91 91),Z181,Z181⟩,(R u57 Z1245 57),Z2240,(R u121 Z3026 121)⟩,⟨Z501,Z1550,Z2385,Z3337⟩,⟨Z730,Z1819,Z2613,Z3718⟩,⟨(R (R Z988 u81 81) u91 91),(R u120 Z2049 120),(R u128 (R u120 Z2887 120) 128),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z3945 u27 27) u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1083 21),Z2138,(R u57 Z2925 57)⟩,⟨⟨Z334,Z4112,Z334,Z334⟩,(R u28 Z1407 28),Z2268,Z3158⟩,⟨Z556,(R u128 Z1648 128),Z2424,Z3501⟩,⟨Z792,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2662,Z3787⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3971,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1144 21),Z2193,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z434 65),Z4138,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1496,Z2333,(R Z3236 u64 64)⟩,⟨(R Z615 u92 92),Z1754,(R u128 Z2481 128),Z3613⟩,⟨Z817,(R u101 Z1939 101),Z2687,Z3859⟩⟩,⟨⟨⟨Z156,Z4038,Z156,Z156⟩,Z1216,Z2226,(R u121 Z2978 121)⟩,⟨Z480,Z1529,Z2362,(R u128 Z3313 128)⟩,⟨Z674,Z1798,Z2586,Z3668⟩,⟨Z929,Z2011,(R Z2804 u117 117),Z3883⟩⟩,⟨⟨⟨Z185,(R (R Z4062 u27 27) u91 91),Z185,Z185⟩,(R u121 Z1280 121),Z2251,(R u121 Z3037 121)⟩,⟨Z505,Z1563,Z2389,Z3399⟩,⟨Z749,Z1840,Z2630,Z3735⟩,⟨Z1018,(R u120 Z2056 120),(R u128 (R u120 Z2900 120) 128),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3951,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1107 85),Z2143,(R u121 Z2930 121)⟩,⟨⟨Z363,Z4116,Z363,Z363⟩,(R u28 Z1411 28),Z2272,(R Z3181 u64 64)⟩,⟨Z566,Z1723,Z2429,Z3517⟩,⟨Z798,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2675,Z3820⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3978,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1167 85),Z2201,(R u57 Z2949 57)⟩,⟨⟨(R u65 Z449 65),Z4145,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1507,Z2340,(R u128 (R u120 Z3295 120) 128)⟩,⟨Z622,(R Z1761 u97 97),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3644⟩,⟨Z824,(R u37 Z1959 37),(R u120 Z2691 120),Z3864⟩⟩,⟨⟨⟨Z172,Z4042,Z172,Z172⟩,Z1220,Z2230,(R u121 Z2982 121)⟩,⟨Z491,Z1537,Z2373,Z3321⟩,⟨Z698,Z1808,Z2591,Z3694⟩,⟨Z936,Z2026,(R (R Z2829 u53 53) u56 56),Z3896⟩⟩,⟨⟨⟨Z190,Z4068,Z190,Z190⟩,Z1305,Z2256,(R Z3073 u64 64)⟩,⟨Z512,Z1582,Z2394,Z3424⟩,⟨Z773,Z1846,Z2642,Z3756⟩,⟨Z1034,(R u57 Z2070 57),(R u128 (R u120 Z2905 120) 128),Z3928⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3933,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1041 u92 92),(R u121 Z2096 121),(R u57 Z2917 57)⟩,⟨⟨Z288,Z4077,Z288,Z288⟩,(R Z1336 u92 92),Z2261,(R u57 Z3112 57)⟩,⟨(R Z533 u27 27),Z1609,Z2408,Z3439⟩,⟨Z779,Z1865,Z2647,Z3763⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3959,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1112 85),Z2166,(R u121 Z2935 121)⟩,⟨⟨Z403,Z4124,Z403,Z403⟩,(R u21 Z1449 21),(R u101 Z2310 101),Z3209⟩,⟨Z598,Z1729,(R Z2456 u64 64),Z3560⟩,⟨Z808,(R u37 Z1911 37),(R u120 Z2680 120),Z3830⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4023,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1180,Z2219,(R u57 Z2954 57)⟩,⟨⟨Z469,Z4153,Z469,Z469⟩,Z1515,Z2345,(R u128 Z3303 128)⟩,⟨Z650,Z1774,Z2553,Z3654⟩,⟨Z920,(R u37 Z1974 37),Z2771,Z3875⟩⟩,⟨⟨⟨Z177,(R (R Z4050 u27 27) u91 91),Z177,Z177⟩,(R u120 Z1226 120),Z2236,(R u57 Z3010 57)⟩,⟨Z498,Z1544,Z2381,Z3328⟩,⟨Z720,(R Z1814 u97 97),Z2601,Z3712⟩,⟨Z981,(R u120 Z2045 120),(R u120 Z2842 120),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3940,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1066 85),(R u121 Z2109 121),(R u57 Z2922 57)⟩,⟨⟨(R Z323 u5 5),Z4106,(R Z323 u5 5),(R Z323 u5 5)⟩,(R Z1340 u92 92),Z2265,(R u121 Z3144 121)⟩,⟨Z545,(R u128 Z1636 128),Z2415,Z3471⟩,⟨Z786,Z1869,Z2656,Z3778⟩⟩,⟨⟨⟨Z87,Z3966,Z87,Z87⟩,(R u21 Z1133 21),Z2170,(R u121 Z2941 121)⟩,⟨⟨(R u1 Z408 1),Z4131,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1481 85),Z2329,(R Z3233 u64 64)⟩,⟨(R Z612 u92 92),Z1750,(R Z2460 u64 64),Z3598⟩,⟨Z814,(R u101 Z1936 101),(R u120 Z2684 120),Z3840⟩⟩,⟨⟨⟨Z146,Z4033,Z146,Z146⟩,Z1213,Z2223,(R u121 Z2975 121)⟩,⟨Z477,Z1520,Z2353,(R u128 (R u120 Z3307 120) 128)⟩,⟨Z660,(R Z1791 u33 33),Z2566,Z3663⟩,⟨Z925,(R u101 Z1999 101),(R u120 Z2791 120),Z3880⟩⟩,⟨⟨⟨Z182,(R (R Z4056 u27 27) u91 91),Z182,Z182⟩,(R (R Z1256 u17 17) u27 27),Z2241,(R u121 Z3027 121)⟩,⟨Z502,Z1553,Z2386,Z3339⟩,⟨Z736,Z1824,Z2615,Z3719⟩,⟨Z989,Z2050,(R u128 (R u120 Z2890 120) 128),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3946,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u21 Z1085 21),Z2139,(R u57 Z2926 57)⟩,⟨⟨Z335,Z4113,Z335,Z335⟩,(R u28 Z1408 28),Z2269,Z3166⟩,⟨(R Z559 u91 91),(R u128 Z1652 128),Z2425,Z3505⟩,⟨Z793,(R u101 Z1889 101),Z2663,Z3789⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3972,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1145 21),Z2194,(R u121 Z2945 121)⟩,⟨⟨(R u65 Z437 65),Z4139,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1500,Z2335,Z3263⟩,⟨(R Z616 u92 92),Z1757,Z2483,Z3619⟩,⟨Z820,(R u101 Z1940 101),Z2688,Z3860⟩⟩,⟨⟨⟨Z159,Z4039,Z159,Z159⟩,(R u120 Z1217 120),Z2227,(R u121 Z2979 121)⟩,⟨Z486,Z1532,Z2366,Z3317⟩,⟨Z683,Z1799,Z2588,Z3670⟩,⟨(R Z930 u81 81),Z2016,Z2806,Z3885⟩⟩,⟨⟨⟨Z186,(R (R Z4063 u27 27) u91 91),Z186,Z186⟩,Z1288,Z2252,(R u121 Z3039 121)⟩,⟨Z506,Z1569,Z2390,Z3412⟩,⟨Z751,Z1842,Z2636,Z3737⟩,⟨Z1021,Z2059,(R u120 Z2901 120),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3952,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1108 85),Z2158,(R u121 Z2931 121)⟩,⟨⟨Z374,Z4117,Z374,Z374⟩,(R u28 Z1412 28),Z2274,(R Z3182 u64 64)⟩,⟨(R u28 Z577 28),Z1724,Z2432,Z3521⟩,⟨Z804,(R u37 Z1906 37),Z2676,Z3822⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3979,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1168 85),Z2205,(R u57 Z2950 57)⟩,⟨⟨Z455,Z4146,Z455,Z455⟩,Z1510,Z2341,(R u128 Z3297 128)⟩,⟨(R Z643 u5 5),(R Z1763 u97 97),(R u121 Z2516 121),Z3645⟩,⟨Z827,(R u37 Z1961 37),(R u120 Z2692 120),Z3866⟩⟩,⟨⟨⟨Z173,Z4043,Z173,Z173⟩,(R u120 Z1221 120),Z2231,Z2999⟩,⟨Z492,Z1538,Z2374,Z3322⟩,⟨Z707,Z1809,Z2592,Z3696⟩,⟨(R (R Z957 u17 17) u27 27),Z2029,(R (R Z2830 u53 53) u56 56),Z3897⟩⟩,⟨⟨⟨Z261,Z4069,Z261,Z261⟩,Z1313,Z2257,(R u128 Z3090 128)⟩,⟨Z516,Z1587,Z2395,Z3425⟩,⟨Z774,Z1853,Z2643,Z3758⟩,⟨(R Z1036 u92 92),(R u57 Z2074 57),(R u120 Z2908 120),Z3929⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3937,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u121 Z2100 121),(R u57 Z2919 57)⟩,⟨⟨(R Z296 u69 69),Z4078,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1337 u92 92),Z2262,(R u57 Z3117 57)⟩,⟨Z539,(R u28 Z1612 28),Z2409,Z3449⟩,⟨Z780,Z1866,Z2649,Z3764⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3963,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1128,Z2167,(R u121 Z2936 121)⟩,⟨⟨Z404,Z4125,Z404,Z404⟩,(R u21 Z1452 21),(R u101 Z2311 101),Z3211⟩,⟨Z600,Z1732,Z2457,Z3566⟩,⟨Z809,(R u101 Z1932 101),Z2681,Z3833⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4025,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1182,Z2220,(R u57 Z2956 57)⟩,⟨⟨Z472,Z4165,Z472,Z472⟩,Z1516,Z2346,(R u128 (R u120 Z3304 120) 128)⟩,⟨Z651,Z1782,Z2562,Z3656⟩,⟨Z922,(R u101 Z1985 101),(R (R Z2776 u53 53) u56 56),Z3876⟩⟩,⟨⟨⟨Z178,(R (R Z4053 u27 27) u91 91),Z178,Z178⟩,(R u120 Z1227 120),Z2237,(R u57 Z3011 57)⟩,⟨Z499,Z1545,Z2382,Z3331⟩,⟨Z723,(R Z1817 u97 97),Z2604,Z3713⟩,⟨(R (R Z983 u81 81) u91 91),(R u120 Z2047 120),Z2849,Z3906⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3943,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2117,(R u57 Z2923 57)⟩,⟨⟨Z331,Z4107,Z331,Z331⟩,(R u28 Z1405 28),Z2266,(R u121 Z3150 121)⟩,⟨Z547,Z1646,Z2420,Z3491⟩,⟨Z787,Z1870,Z2657,Z3780⟩⟩,⟨⟨⟨Z88,Z3969,Z88,Z88⟩,(R u21 Z1140 21),Z2191,(R u121 Z2942 121)⟩,⟨⟨(R u1 Z414 1),Z4132,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u85 Z1482 85),Z2330,(R Z3234 u64 64)⟩,⟨Z613,Z1752,(R Z2461 u64 64),Z3608⟩,⟨Z815,(R u101 Z1937 101),(R u120 Z2685 120),Z3854⟩⟩,⟨⟨⟨Z150,(R (R Z4034 u27 27) u91 91),Z150,Z150⟩,Z1214,Z2224,(R u121 Z2976 121)⟩,⟨Z478,Z1521,Z2356,(R u128 (R u120 Z3308 120) 128)⟩,⟨(R Z668 u69 69),Z1796,Z2567,Z3665⟩,⟨Z926,(R u101 Z2000 101),(R u120 Z2792 120),Z3881⟩⟩,⟨⟨⟨Z183,(R (R Z4057 u27 27) u91 91),Z183,Z183⟩,(R u121 Z1268 121),Z2242,(R u121 Z3028 121)⟩,⟨Z503,Z1557,Z2387,Z3341⟩,⟨Z741,Z1830,Z2616,Z3721⟩,⟨Z1012,(R u120 Z2053 120),(R u128 (R u120 Z2894 120) 128),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3949,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1103 85),Z2140,(R u57 Z2928 57)⟩,⟨⟨(R Z349 u69 69),Z4114,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u28 Z1409 28),Z2270,(R Z3179 u64 64)⟩,⟨(R Z564 u91 91),(R Z1653 u92 92),Z2426,Z3506⟩,⟨Z796,(R u101 Z1891 101),Z2667,Z3810⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3973,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1156 85),Z2195,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z440 65),Z4140,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1501,Z2336,(R u128 (R u120 Z3292 120) 128)⟩,⟨(R Z617 u92 92),Z1758,Z2488,Z3620⟩,⟨Z821,(R u101 Z1941 101),Z2689,Z3861⟩⟩,⟨⟨⟨Z160,Z4040,Z160,Z160⟩,(R u120 Z1218 120),Z2228,(R u121 Z2980 121)⟩,⟨Z488,Z1533,Z2368,Z3318⟩,⟨Z694,Z1800,Z2589,Z3689⟩,⟨(R Z932 u81 81),Z2020,Z2823,Z3886⟩⟩,⟨⟨⟨Z187,(R (R Z4064 u27 27) u91 91),Z187,Z187⟩,Z1294,Z2253,(R Z3050 u91 91)⟩,⟨Z507,Z1573,Z2391,Z3415⟩,⟨Z761,Z1843,Z2639,Z3746⟩,⟨Z1027,Z2064,(R u128 (R u120 Z2902 120) 128),(R (R Z3924 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3953,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1109 85),Z2161,(R u121 Z2932 121)⟩,⟨⟨Z376,Z4121,Z376,Z376⟩,(R u28 Z1413 28),Z2276,Z3183⟩,⟨(R u28 Z579 28),Z1726,Z2435,Z3524⟩,⟨Z805,(R u37 Z1907 37),Z2677,Z3823⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3980,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1169 85),Z2215,(R u57 Z2951 57)⟩,⟨⟨Z459,Z4147,Z459,Z459⟩,Z1511,Z2342,(R u128 (R u120 Z3298 120) 128)⟩,⟨Z645,Z1765,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3649⟩,⟨Z883,(R u37 Z1969 37),Z2693,Z3868⟩⟩,⟨⟨⟨Z174,Z4047,Z174,Z174⟩,(R u120 Z1223 120),Z2232,(R u57 Z3000 57)⟩,⟨Z495,Z1539,Z2376,Z3325⟩,⟨Z713,Z1811,Z2593,Z3707⟩,⟨Z968,(R Z2034 u56 56),(R u120 Z2837 120),Z3900⟩⟩,⟨⟨⟨Z284,Z4070,Z284,Z284⟩,Z1319,Z2258,(R Z3102 u92 92)⟩,⟨Z519,Z1595,Z2399,Z3427⟩,⟨Z775,Z1858,Z2644,Z3759⟩,⟨(R Z1037 u92 92),(R u57 Z2076 57),(R u57 Z2914 57),Z3930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3938,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1060 85),(R u121 Z2102 121),(R u57 Z2920 57)⟩,⟨⟨(R Z297 u69 69),Z4103,(R Z297 u69 69),(R Z297 u69 69)⟩,(R Z1338 u92 92),Z2263,(R u57 Z3118 57)⟩,⟨Z542,(R u28 Z1618 28),Z2413,Z3458⟩,⟨Z781,Z1867,Z2650,Z3773⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3964,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1129,Z2168,(R u121 Z2937 121)⟩,⟨⟨Z405,Z4126,Z405,Z405⟩,(R u21 Z1458 21),(R u101 Z2317 101),Z3226⟩,⟨Z602,(R Z1735 u33 33),(R Z2458 u64 64),Z3569⟩,⟨Z810,(R u101 Z1933 101),Z2682,Z3835⟩⟩,⟨⟨⟨Z139,Z4026,Z139,Z139⟩,Z1194,Z2221,(R u121 Z2973 121)⟩,⟨⟨Z474,Z4166,Z474,Z474⟩,Z1518,Z2347,(R u128 (R u120 Z3305 120) 128)⟩,⟨Z656,Z1785,Z2563,Z3658⟩,⟨Z923,(R u101 Z1995 101),(R (R Z2777 u53 53) u56 56),Z3878⟩⟩,⟨⟨⟨Z179,(R (R Z4054 u27 27) u91 91),Z179,Z179⟩,(R u120 Z1228 120),Z2238,(R u57 Z3013 57)⟩,⟨Z500,Z1546,Z2383,Z3333⟩,⟨Z727,Z1818,Z2606,Z3716⟩,⟨(R (R Z984 u81 81) u91 91),Z2048,(R Z2858 u117 117),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3944,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1081 21),Z2135,(R u57 Z2924 57)⟩,⟨⟨Z333,Z4111,Z333,Z333⟩,(R u28 Z1406 28),Z2267,(R Z3155 u117 117)⟩,⟨Z551,(R u128 Z1647 128),Z2421,Z3500⟩,⟨Z790,(R u37 Z1875 37),Z2661,Z3784⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3970,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1142 21),Z2192,(R u121 Z2943 121)⟩,⟨⟨(R u1 Z420 1),Z4134,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u85 Z1487 85),Z2332,(R Z3235 u64 64)⟩,⟨(R Z614 u92 92),Z1753,(R u128 Z2477 128),Z3611⟩,⟨Z816,(R u101 Z1938 101),(R u120 Z2686 120),Z3858⟩⟩,⟨⟨⟨Z151,Z4035,Z151,Z151⟩,(R u120 Z1215 120),Z2225,(R u121 Z2977 121)⟩,⟨Z479,Z1527,Z2361,(R u128 (R u120 Z3310 120) 128)⟩,⟨Z671,Z1797,Z2583,Z3666⟩,⟨Z927,Z2009,Z2797,Z3882⟩⟩,⟨⟨⟨Z184,(R (R Z4058 u27 27) u91 91),Z184,Z184⟩,(R u121 Z1271 121),Z2250,(R u121 Z3036 121)⟩,⟨Z504,Z1562,Z2388,Z3390⟩,⟨Z748,Z1839,Z2618,Z3722⟩,⟨Z1016,(R u120 Z2054 120),(R u128 (R u120 Z2899 120) 128),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3950,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1104 85),Z2141,(R u57 Z2929 57)⟩,⟨⟨(R Z352 u69 69),Z4115,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u28 Z1410 28),Z2271,(R Z3180 u64 64)⟩,⟨Z565,Z1712,Z2427,Z3515⟩,⟨Z797,(R u101 Z1895 101),(R u120 Z2674 120),Z3816⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3974,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1166 85),Z2198,(R u57 Z2948 57)⟩,⟨⟨(R u65 Z443 65),Z4141,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1504,Z2339,(R u128 Z3294 128)⟩,⟨Z621,(R Z1760 u97 97),(R u57 Z2490 57),Z3635⟩,⟨Z822,Z1958,(R u120 Z2690 120),Z3863⟩⟩,⟨⟨⟨Z161,Z4041,Z161,Z161⟩,Z1219,Z2229,(R u121 Z2981 121)⟩,⟨Z489,Z1536,Z2372,Z3319⟩,⟨Z697,Z1801,Z2590,Z3690⟩,⟨(R Z934 u81 81),Z2022,Z2824,Z3895⟩⟩,⟨⟨⟨Z188,Z4067,Z188,Z188⟩,(R u28 Z1300 28),Z2254,Z3052⟩,⟨Z510,(R Z1574 u27 27),Z2392,Z3420⟩,⟨Z772,Z1844,Z2641,Z3752⟩,⟨Z1031,(R u57 Z2067 57),(R u128 (R u120 Z2903 120) 128),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3954,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1110 85),Z2164,(R u121 Z2933 121)⟩,⟨⟨Z400,Z4122,Z400,Z400⟩,(R u28 Z1414 28),Z2299,(R Z3184 u64 64)⟩,⟨Z587,Z1727,Z2437,Z3525⟩,⟨Z806,(R u37 Z1908 37),(R u120 Z2678 120),Z3824⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4018 u27 27) u91 91),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1170 85),Z2217,(R u57 Z2952 57)⟩,⟨⟨Z463,Z4151,Z463,Z463⟩,Z1513,Z2343,(R u128 (R u120 Z3299 120) 128)⟩,⟨Z647,Z1770,Z2541,Z3651⟩,⟨Z896,(R u37 Z1970 37),Z2753,Z3873⟩⟩,⟨⟨⟨Z175,Z4048,Z175,Z175⟩,(R u120 Z1224 120),Z2234,(R u57 Z3001 57)⟩,⟨Z496,Z1540,Z2378,Z3326⟩,⟨Z718,(R Z1812 u97 97),Z2594,Z3708⟩,⟨Z969,(R Z2035 u56 56),(R u120 Z2838 120),Z3901⟩⟩,⟨⟨⟨Z285,Z4071,Z285,Z285⟩,Z1331,Z2259,(R u57 Z3106 57)⟩,⟨Z521,(R Z1605 u91 91),Z2400,Z3428⟩,⟨Z776,Z1859,Z2645,Z3760⟩,⟨(R Z1039 u92 92),(R u57 Z2080 57),(R u57 Z2915 57),Z3931⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
