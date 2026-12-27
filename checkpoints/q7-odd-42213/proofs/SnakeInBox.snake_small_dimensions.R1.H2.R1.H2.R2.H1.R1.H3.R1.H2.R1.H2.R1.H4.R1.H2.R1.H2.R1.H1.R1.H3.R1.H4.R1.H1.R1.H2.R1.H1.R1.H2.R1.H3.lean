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
private def s2731181 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 3285391) (lf 286727) (lf 286727)) (lf 1925307) (lf 7449862223) (lf 15638241449)) (node (node (lf 918828892453707908) (lf 10940022812) (lf 918828892453707908) (lf 918828892453707908)) (lf 434217) (lf 122609976533143) (lf 2056437)) (node (node (lf 1253401) (lf 11274838056) (lf 1253401) (lf 1253401)) (lf 8523341855) (lf 9224371956933029675162) (lf 14020088513050675347548)) (node (node (lf 106113677893785) (lf 125357748158536) (lf 106113677893785) (lf 106113677893785)) (lf 118211393167559) (lf 12986944727638820388896) (lf 3309873))) (node (node (node (lf 13221568645) (lf 3416479) (lf 13221568645) (lf 13221568645)) (lf 4228259887) (lf 53331750363153) (lf 1925347)) (node (node (lf 6493974569610265067656) (lf 10940039198) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8120705049) (lf 66526426882121) (lf 8121131061)) (node (node (lf 102815008792731) (lf 109963242962996) (lf 102815008792731) (lf 102815008792731)) (lf 106115691421873) (lf 123709890978005) (lf 2089213)) (node (node (lf 55528894341157) (lf 125358687682646) (lf 55528894341157) (lf 55528894341157)) (lf 57729796874309) (lf 107598678058756990325784612) (lf 3457353))) (node (node (node (lf 13355901063) (lf 105562780467216) (lf 13355901063) (lf 13355901063)) (lf 106114751783081) (lf 6107603027) (lf 16040911055)) (node (node (lf 14295474323) (lf 12080021539) (lf 14295474323) (lf 14295474323)) (lf 68723570860085) (lf 123709622509769) (lf 2023543)) (node (node (lf 86441664369572614550765582) (lf 123158187999296) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1859779) (lf 53332690034719) (lf 2040001)) (node (node (lf 6912532487) (lf 136354743648356) (lf 6912532487) (lf 6912532487)) (lf 8560262138234951729288) (lf 108203214782563297027211302) (lf 3359063))) (node (node (node (lf 92918464454789) (lf 105563317338136) (lf 92918464454789) (lf 92918464454789)) (lf 483379) (lf 12544308438262509879364) (lf 1071986469257216176)) (node (node (lf 1677910035) (lf 15301640227) (lf 1677910035) (lf 1677910035)) (lf 139101174472885) (lf 9150593986187843240136) (lf 16577781975)) (node (node (lf 53328528777241) (lf 15301640259) (lf 53328528777241) (lf 53328528777241)) (lf 125908377182341) (lf 123710025162911) (lf 3408153)) (node (lf 1044931881915957412) (lf 5436448837) (lf 66527500738601) (lf 3342691)))) (node (node (node (node (lf 1335429) (lf 3359091) (lf 1335429) (lf 1335429)) (lf 4094042157) (lf 16040730831) (lf 16712016073)) (node (node (lf 96217938927759) (lf 10469531676) (lf 96217938927759) (lf 96217938927759)) (lf 532505) (lf 9076798002144061571222) (lf 2023651)) (node (node (lf 14563877015) (lf 117659019165736) (lf 14563877015) (lf 14563877015)) (lf 140200686117039) (lf 53332555816989) (lf 14020088509751603462204)) (node (node (lf 8265006124671624773776) (lf 138551887888456) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 118210990497927) (lf 15101305041) (lf 3408183))) (node (node (node (lf 13221798021) (lf 3359103) (lf 13221798021) (lf 13221798021)) (lf 7449600047) (lf 15101206735) (lf 68726792429613)) (node (node (lf 7674638256168252850312) (lf 13087522846) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8254873627) (lf 53332287332377) (lf 7852564565)) (node (node (lf 120409073901723) (lf 125356405981236) (lf 120409073901723) (lf 120409073901723)) (lf 12953559217) (lf 123709890928845) (lf 17114800353)) (node (node (lf 99517145063557) (lf 136353804124246) (lf 99517145063557) (lf 99517145063557)) (lf 99135754527527676485877768) (lf 9003074085041039229092) (lf 3244363))) (node (node (node (lf 13745036271623) (lf 123154966773776) (lf 13745036271623) (lf 13745036271623)) (lf 11879702673) (lf 14430150867) (lf 140203773452463)) (node (node (lf 14295474329) (lf 548899) (lf 14295474329) (lf 14295474329)) (lf 68723839311901) (lf 119311441666201) (lf 991351)) (node (node (lf 8191210140627843104918) (lf 15772155968) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 55531042054213) (lf 69825498701903) (lf 3195139)) (node (node (lf 127004935774343) (lf 136354877866086) (lf 127004935774343) (lf 127004935774343)) (lf 12175328519692063703106) (lf 9076870068535266394310) (lf 3490135))) (node (node (node (lf 110512261111941) (lf 116558433779736) (lf 110512261111941) (lf 110512261111941)) (lf 12550824083) (lf 9003002018649834406084) (lf 958547)) (node (node (lf 5838659603) (lf 876579) (lf 5838659603) (lf 5838659603)) (lf 103915996946589) (lf 1794139) (lf 1121531563521933528)) (node (node (lf 53330676293657) (lf 1925187) (lf 53330676293657) (lf 53330676293657)) (lf 8412670172895966150788) (lf 140202699579599) (lf 3522845)) (node (lf 1044931881915941000) (lf 7315497029) (lf 15638257893) (lf 3457381)))) (node (node (node (node (lf 1597575) (lf 3408249) (lf 1597575) (lf 1597575)) (lf 11879686309) (lf 16040845519) (lf 9150634525732254580904)) (node (node (lf 927837190414786694) (lf 117658213859356) (lf 927837190414786694) (lf 927837190414786694)) (lf 991257) (lf 1777753) (lf 1859795)) (node (node (lf 14563942553) (lf 11275165736) (lf 14563942553) (lf 14563942553)) (lf 864796144299262110) (lf 68725987057749) (lf 14093884496544902529086)) (node (node (lf 417827) (lf 125358553464916) (lf 417827) (lf 417827)) (lf 127008023044231) (lf 6913040483) (lf 3350935))) (node (node (node (lf 4764917767) (lf 3506559) (lf 4764917767) (lf 4764917767)) (lf 12819226791) (lf 114912724066449) (lf 15906676909)) (node (node (lf 1466515) (lf 123155906297886) (lf 1466515) (lf 1466515)) (lf 12819325107) (lf 66526963769417) (lf 16712114389)) (node (node (lf 33537319477275) (lf 136351522422836) (lf 33537319477275) (lf 33537319477275)) (lf 1597507) (lf 121510330736797) (lf 17114603713)) (node (node (lf 125906229436549) (lf 126458870415456) (lf 125906229436549) (lf 125906229436549)) (lf 128107132035271) (lf 9003074085041038983332) (lf 3178833))) (node (node (node (lf 79790579942186610048679940) (lf 138548129792016) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 106114751766673) (lf 14430134419) (lf 1958065)) (node (node (lf 12147990661) (lf 13422362659) (lf 12147990661) (lf 12147990661)) (lf 95507501207548606221221916) (lf 123709622493337) (lf 7986798679)) (node (node (lf 1318945) (lf 13422362691) (lf 1318945) (lf 1318945)) (lf 55531042021381) (lf 69825364451359) (lf 3326211)) (node (node (lf 1035923583015338118) (lf 16644923512) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1925325) (lf 9076870068535266164902) (lf 3318163))) (node (node (node (lf 110512261243017) (lf 126454038577176) (lf 110512261243017) (lf 110512261243017)) (lf 12685058213) (lf 103366625961301253300994070) (lf 1007715)) (node (node (lf 118207768879251) (lf 16643981347) (lf 118207768879251) (lf 118207768879251)) (lf 1564735) (lf 14967087323) (lf 8389615675)) (node (node (lf 88521357631633) (lf 16644595832) (lf 88521357631633) (lf 88521357631633)) (lf 56630687899719) (lf 9371954918371161194702) (lf 3227941)) (node (lf 1433773) (lf 14832738501) (lf 16712016103) (lf 3424615)))) (node (node (node (node (lf 2483101701) (lf 3187075) (lf 2483101701) (lf 2483101701)) (lf 12684992653) (lf 53331750412361) (lf 876643)) (node (node (lf 44531361882121) (lf 15771861020) (lf 44531361882121) (lf 44531361882121)) (lf 8120606761) (lf 48934106603545) (lf 2007157)) (node (node (lf 32437673631771) (lf 139649252048936) (lf 32437673631771) (lf 32437673631771)) (lf 35738356260897) (lf 68725987057693) (lf 17114816735)) (node (node (lf 1466531) (lf 136353669906516) (lf 1466531) (lf 1466531)) (lf 8486466157489704943750) (lf 59930162520133) (lf 3211591))) (node (node (node (lf 10134610055) (lf 86871082516496) (lf 10134610055) (lf 10134610055)) (lf 16040452239) (lf 14027399313) (lf 69826438291503)) (node (node (lf 10537345171) (lf 136350046027806) (lf 10537345171) (lf 10537345171)) (lf 16845856923) (lf 123709622509781) (lf 16980549813)) (node (node (lf 103914654638235) (lf 13087801408) (lf 103914654638235) (lf 103914654638235)) (lf 811075) (lf 9298167940976408625308) (lf 2072801)) (node (node (lf 1368103) (lf 138553498501216) (lf 1368103) (lf 1368103)) (lf 114912455598217) (lf 61029808365639) (lf 3424597))) (node (node (node (lf 92919001325703) (lf 10200834072) (lf 92919001325703) (lf 92919001325703)) (lf 12953460905) (lf 102762974726248130400632900) (lf 15906513073)) (node (node (lf 810733705035399300) (lf 14362001443) (lf 810733705035399300) (lf 810733705035399300)) (lf 103916399665309) (lf 136904298930377) (lf 16712130791)) (node (node (lf 53328528793625) (lf 14362001475) (lf 53328528793625) (lf 53328528793625)) (lf 125908377215173) (lf 105785658228184424664121374) (lf 3514795)) (node (node (lf 97318121824421) (lf 17047576702) (lf 97318121824421) (lf 97318121824421)) (lf 1794243) (lf 66527500755017) (lf 3490145))) (node (node (node (lf 86321394720901) (lf 138548666662936) (lf 86321394720901) (lf 86321394720901)) (lf 4228276247) (lf 119311441748167) (lf 811059)) (node (node (lf 118208171532435) (lf 17046683683) (lf 118208171532435) (lf 118208171532435)) (lf 8523358271) (lf 14967070931) (lf 17114816699)) (node (node (lf 106113677910169) (lf 17047249022) (lf 106113677910169) (lf 106113677910169)) (lf 56630687883271) (lf 106389051217826615441096736) (lf 3162411)) (node (lf 1433763) (lf 7449747535) (lf 136904835915945) (lf 3178861))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3309935) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1053944579064430754) (lf 7449731087) (lf 136904835899593)) (node (node (lf 25840603766799) (lf 92369446043676) (lf 25840603766799) (lf 25840603766799)) (lf 434201) (lf 135804653068439) (lf 2007267)) (node (node (lf 10330573015638421454856) (lf 13087604776) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 106115691405471) (lf 1810525) (lf 14020088513050675216444)) (node (node (lf 106113677861009) (lf 126457259802696) (lf 106113677861009) (lf 106113677861009)) (lf 127007486189767) (lf 123710025212121) (lf 3424565))) (node (node (node (lf 13221601413) (lf 3441021) (lf 13221601413) (lf 13221601413)) (lf 7449485359) (lf 12396576851988690042896) (lf 2056427)) (node (node (lf 7674566190327676371080) (lf 92369580261406) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8120508441) (lf 66526426882073) (lf 8389566565)) (node (node (lf 120407194837147) (lf 116560312827956) (lf 120407194837147) (lf 120407194837147)) (lf 12953575613) (lf 139103322218715) (lf 17114833121)) (node (node (lf 88253503491431971867082756) (lf 126458199326806) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 99135754527527676485877828) (lf 107598678076773038304034852) (lf 3490121))) (node (node (node (lf 13356032135) (lf 13087408144) (lf 13356032135) (lf 13356032135)) (lf 11879702697) (lf 5704933395) (lf 16040911023)) (node (node (lf 14295670931) (lf 12080930868) (lf 14295670931) (lf 14295670931)) (lf 68723570860061) (lf 136904298930391) (lf 8523817079)) (node (node (lf 88521357615255) (lf 125357211287616) (lf 88521357615255) (lf 88521357615255)) (lf 1613893) (lf 53332690001999) (lf 16711950529)) (node (node (lf 88859811084653856798556166) (lf 138553766936676) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 8560262142083443769480) (lf 128108608413863) (lf 3408215))) (node (node (node (lf 110510650499205) (lf 10201096216) (lf 110510650499205) (lf 110510650499205)) (lf 417811) (lf 12544308438262711230532) (lf 974965)) (node (node (lf 2080579607) (lf 15302156388) (lf 2080579607) (lf 2080579607)) (lf 106115557073053) (lf 8265118743802991411352) (lf 2039929)) (node (node (lf 53328528777233) (lf 15302418532) (lf 53328528777233) (lf 53328528777233)) (lf 7822338331541218279556) (lf 140202699612375) (lf 3522841)) (node (lf 8560081976655523119240) (lf 6241787981) (lf 57731139051561) (lf 3375461)))) (node (node (node (node (lf 1597573) (lf 3391859) (lf 1597573) (lf 1597573)) (lf 7315267629) (lf 14027448463) (lf 16712016041)) (node (node (lf 113810124972175) (lf 13087506460) (lf 113810124972175) (lf 113810124972175)) (lf 991297) (lf 9076770979996205891734) (lf 2023635)) (node (node (lf 119307817394327) (lf 123156577386536) (lf 119307817394327) (lf 119307817394327)) (lf 140200686117023) (lf 68725718605909) (lf 9335178535360133824700)) (node (node (lf 1335331) (lf 139651399532616) (lf 1335331) (lf 1335331)) (lf 127007083520135) (lf 15101206689) (lf 3522871))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (lf 7449468943) (lf 14027448465) (lf 13429720636300764741676)) (node (node (lf 7674638256168252833928) (lf 109961766567966) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819341499) (lf 66526426865737) (lf 7852433461)) (node (node (lf 837756402579759250) (lf 126455917625396) (lf 837756402579759250) (lf 837756402579759250)) (lf 12953559201) (lf 123709890928797) (lf 17114800321)) (node (node (lf 125906229469349) (lf 138552827412566) (lf 125906229469349) (lf 125906229469349)) (lf 99135754527527676485861384) (lf 8707908163813707907236) (lf 3260747))) (node (node (node (lf 40133852274697) (lf 126453501706256) (lf 40133852274697) (lf 40133852274697)) (lf 106114751766697) (lf 14698586323) (lf 1958125)) (node (node (lf 12147957893) (lf 1597475) (lf 12147957893) (lf 12147957893)) (lf 68723570810925) (lf 136903762043033) (lf 8523800679)) (node (node (lf 8191210140627843104910) (lf 136352327729216) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 46734143692805) (lf 53332689936415) (lf 3227907)) (node (node (lf 127005338427527) (lf 138553901154406) (lf 127005338427527) (lf 127005338427527)) (lf 1695949) (lf 9076870068535266394278) (lf 3391835))) (node (node (node (lf 92919001391241) (lf 117657945423896) (lf 92919001391241) (lf 92919001391241)) (lf 837768498751226002) (lf 1761367) (lf 1007735)) (node (node (lf 5838725143) (lf 1925155) (lf 5838725143) (lf 5838725143)) (lf 139100905971885) (lf 8255168603) (lf 2056315)) (node (node (lf 53330676293649) (lf 1597547) (lf 53330676293649) (lf 53330676293649)) (lf 1630279) (lf 122609976598687) (lf 3522847)) (node (lf 385059) (lf 7315496973) (lf 136904835916005) (lf 3506533)))) (node (node (node (node (lf 1335443) (lf 3424633) (lf 1335443) (lf 1335443)) (lf 12685025453) (lf 16040714383) (lf 1925227)) (node (node (lf 927837191354318991) (lf 123155772080156) (lf 927837191354318991) (lf 927837191354318991)) (lf 4362510361) (lf 53332287348821) (lf 1859763)) (node (node (lf 14563877001) (lf 15771959336) (lf 14563877001) (lf 14563877001)) (lf 1144019871287689390) (lf 53332555767837) (lf 14093884496544902398014)) (node (node (lf 811043) (lf 126458065109076) (lf 811043) (lf 811043)) (lf 8486466157489772093634) (lf 106993846205060452603936802) (lf 3408193))) (node (node (node (lf 10134560903) (lf 3539327) (lf 10134560903) (lf 10134560903)) (lf 11745419407) (lf 15101206733) (lf 139104127590573)) (node (node (lf 10403111059) (lf 125354929586206) (lf 10403111059) (lf 10403111059)) (lf 12819325083) (lf 53332287234073) (lf 16712114357)) (node (node (lf 10478164998020239958042) (lf 138550545711156) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 565315) (lf 9298167940976811344076) (lf 2072825)) (node (node (lf 6641602578041397330052) (lf 15033262176) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 114912455614601) (lf 1892455) (lf 3211601))) (node (node (node (lf 84122371432583) (lf 139647641436176) (lf 84122371432583) (lf 84122371432583)) (lf 12953460909) (lf 14698569875) (lf 1941737)) (node (node (lf 14295474309) (lf 13423108168) (lf 14295474309) (lf 14295474309)) (lf 106115557187765) (lf 136903762026697) (lf 974951)) (node (node (lf 18144022470673) (lf 13423370312) (lf 18144022470673) (lf 18144022470673)) (lf 117111747322053) (lf 69825364418639) (lf 3350935)) (node (node (lf 1384489) (lf 16912449643) (lf 1384489) (lf 1384489)) (lf 1695939) (lf 1908841) (lf 3375457))) (node (node (node (lf 6198790635083801870468) (lf 10201423896) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1098981675319574692) (lf 103367511432038939215151126) (lf 1007699)) (node (node (lf 87421443301511) (lf 16644333688) (lf 87421443301511) (lf 87421443301511)) (lf 4362592315) (lf 14832853203) (lf 8523833435)) (node (node (lf 106113677910173) (lf 16912449603) (lf 106113677910173) (lf 106113677910173)) (lf 47833655336967) (lf 9371954918371161129118) (lf 3326245)) (node (lf 1417379) (lf 15906480325) (lf 15638257865) (lf 3457383)))) (node (node (node (node (lf 4630585349) (lf 3219847) (lf 4630585349) (lf 4630585349)) (lf 8707709976289488437388) (lf 53331750412305) (lf 1007723)) (node (node (lf 114908697059469) (lf 136349911810076) (lf 114908697059469) (lf 114908697059469)) (lf 8120606745) (lf 53332287348809) (lf 8389599349)) (node (node (lf 50029859676187) (lf 105565196386356) (lf 50029859676187) (lf 50029859676187)) (lf 4362592289) (lf 68725718556749) (lf 17114587327)) (node (node (lf 1859747) (lf 138552693194836) (lf 1859747) (lf 1859747)) (lf 1646665) (lf 59930430971973) (lf 3227975))) (node (node (node (lf 11208351879) (lf 10939924496) (lf 11208351879) (lf 11208351879)) (lf 1450033) (lf 8265082710607389065360) (lf 13503516619794991923246)) (node (node (lf 12147957907) (lf 139648580960286) (lf 12147957907) (lf 12147957907)) (lf 9224227824150620029082) (lf 119311441764553) (lf 16443547861)) (node (node (lf 1302559) (lf 109964048269376) (lf 1302559) (lf 1302559)) (lf 1614019) (lf 1826911) (lf 2072769)) (node (node (lf 6912548903) (lf 139653010145376) (lf 6912548903) (lf 6912548903)) (lf 8560262142083443769540) (lf 108203214782563847118798918) (lf 3473749))) (node (node (node (lf 110511187370119) (lf 10939990040) (lf 110511187370119) (lf 110511187370119)) (lf 11879653521) (lf 12544200349672429731908) (lf 1908945)) (node (node (lf 954848893111255172) (lf 14362632278) (lf 954848893111255172) (lf 954848893111255172)) (lf 139100906021045) (lf 123709622395033) (lf 16712130775)) (node (node (lf 53328528793617) (lf 14362894422) (lf 53328528793617) (lf 53328528793617)) (lf 117111478853765) (lf 123710025195735) (lf 3547567)) (node (node (lf 97318121824393) (lf 138555109113976) (lf 97318121824393) (lf 97318121824393)) (lf 1925339) (lf 66527500754985) (lf 3514795))) (node (node (node (lf 95117487743109) (lf 139648178307096) (lf 95117487743109) (lf 95117487743109)) (lf 4228177943) (lf 122610110881991) (lf 679987)) (node (node (lf 118208171532423) (lf 17046986878) (lf 118208171532423) (lf 118208171532423)) (lf 69823350956063) (lf 16846151899) (lf 16846119099)) (node (node (lf 123705863954585) (lf 116561655005256) (lf 123705863954585) (lf 123705863954585)) (lf 98530627489893313900199942) (lf 12986944728738600517664) (lf 3244331)) (node (lf 1532079) (lf 5436465167) (lf 128108608430249) (lf 3309933))))) (node (node (node (node (node (lf 1106053) (lf 3342703) (lf 1106053) (lf 1106053)) (lf 1417261) (lf 14027448519) (lf 136904835899561)) (node (node (lf 43432789811215) (lf 98966515908636) (lf 43432789811215) (lf 43432789811215)) (lf 991285) (lf 9076798002144061571270) (lf 2007251)) (node (node (lf 10805780631) (lf 109962437656616) (lf 10805780631) (lf 10805780631)) (lf 140200686117051) (lf 53332555817045) (lf 14020088513050138345532)) (node (node (lf 123708011454617) (lf 15772221512) (lf 123708011454617) (lf 123708011454617)) (lf 113812943986823) (lf 15101321433) (lf 3506485))) (node (node (node (lf 1351813) (lf 3506557) (lf 1351813) (lf 1351813)) (lf 4228243495) (lf 123709085573321) (lf 1941613)) (node (node (lf 7674638247921714299016) (lf 98966650126366) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1531963) (lf 53332287332425) (lf 8389566549)) (node (node (lf 102815008776339) (lf 117659824472116) (lf 102815008776339) (lf 102815008776339)) (lf 12953575601) (lf 139103053766869) (lf 17114833089)) (node (node (lf 99517413531813) (lf 14362173526) (lf 99517413531813) (lf 99517413531813)) (lf 99135164195684672269221896) (lf 128108474179749) (lf 3162443))) (node (node (node (lf 7305658333200028598407) (lf 116557896908816) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 106114751783057) (lf 6107619411) (lf 17114718383)) (node (node (lf 10537345157) (lf 12885426211) (lf 10537345157) (lf 10537345157)) (lf 68723839311925) (lf 123709622509721) (lf 8121147495)) (node (node (lf 7010483411371519295630) (lf 126456722931776) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 46734412161093) (lf 69825498701911) (lf 1843393)) (node (node (lf 96218610196615) (lf 139653278580836) (lf 96218610196615) (lf 96218610196615)) (lf 8560262142083443753096) (lf 127008828350631) (lf 3424599))) (node (node (node (lf 92919001325701) (lf 13087473688) (lf 92919001325701) (lf 92919001325701)) (lf 12550840499) (lf 14564368581) (lf 1007733)) (node (node (lf 1677910023) (lf 15435874339) (lf 1677910023) (lf 1677910023)) (lf 139101174472877) (lf 9150593986187843240088) (lf 13872496543863466164312)) (node (node (lf 53330676293661) (lf 15435874371) (lf 53330676293661) (lf 53330676293661)) (lf 8412634141899923931268) (lf 122610245099679) (lf 3277083)) (node (lf 1044928033423917192) (lf 7315529805) (lf 66527500509225) (lf 3391845)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (lf 7315365933) (lf 14966972615) (lf 15638012073)) (node (node (lf 96217938911367) (lf 109961632350236) (lf 96217938911367) (lf 96217938911367)) (lf 335897) (lf 9076798002144061472918) (lf 2023603)) (node (node (lf 119307280507017) (lf 125355600674856) (lf 119307280507017) (lf 119307280507017)) (lf 140200551866527) (lf 51133398294557) (lf 2089087)) (node (node (lf 303139) (lf 117661971955796) (lf 303139) (lf 303139)) (lf 127008023109831) (lf 8302034753247350751392) (lf 3178813))) (node (node (node (lf 4764803079) (lf 3408255) (lf 4764803079) (lf 4764803079)) (lf 11879702695) (lf 123709085556937) (lf 16980484325)) (node (node (lf 1237139) (lf 116558836432926) (lf 1237139) (lf 1237139)) (lf 12685107355) (lf 48933972287513) (lf 16980582645)) (node (node (lf 981886983818403986) (lf 12080472116) (lf 981886983818403986) (lf 981886983818403986)) (lf 12953460897) (lf 139103322218701) (lf 2089185)) (node (node (lf 125905424130181) (lf 139652339056726) (lf 125905424130181) (lf 125905424130181)) (lf 114912455614661) (lf 9003056068993060733092) (lf 3293515))) (node (node (node (lf 40134926016521) (lf 15771762704) (lf 40134926016521) (lf 40134926016521)) (lf 97318390276241) (lf 14295916691) (lf 1958121)) (node (node (lf 14295441541) (lf 1335363) (lf 14295441541) (lf 14295441541)) (lf 68723570810909) (lf 123709622493385) (lf 8523800663)) (node (node (lf 8191210140627843072142) (lf 138551351017536) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 55530236715013) (lf 69825498701855) (lf 3252619)) (node (node (lf 783718705347707014) (lf 139653412798566) (lf 783718705347707014) (lf 783718705347707014)) (lf 1679555) (lf 8781695141208057757862) (lf 3440987))) (node (node (node (lf 110511187435657) (lf 123155503644696) (lf 110511187435657) (lf 110511187435657)) (lf 1482805) (lf 52232641372183) (lf 974947)) (node (node (lf 5838659591) (lf 1335403) (lf 5838659591) (lf 5838659591)) (lf 9298023808194401632412) (lf 8255135771) (lf 8523849851)) (node (node (lf 87045020344130017658339344) (lf 1925315) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 47834058006599) (lf 140202699579551) (lf 3211553)) (node (lf 483375) (lf 14027432133) (lf 128108608659657) (lf 3359079)))) (node (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (lf 11611185293) (lf 8781650092566125265038) (lf 893035)) (node (node (lf 927837191354310790) (lf 125354795368476) (lf 927837191354310790) (lf 927837191354310790)) (lf 8120705077) (lf 48934106603593) (lf 1728691)) (node (node (lf 972865490711134344) (lf 136350717116456) (lf 972865490711134344) (lf 972865490711134344)) (lf 1144019321196232862) (lf 68725987057741) (lf 14093884496544365527102)) (node (node (lf 1351843) (lf 14227955796) (lf 1351843) (lf 1351843)) (lf 7896134315035445444742) (lf 15504023779) (lf 3522881))) (node (node (node (lf 11208302727) (lf 83572547584016) (lf 11208302727) (lf 11208302727)) (lf 16040452263) (lf 14027432081) (lf 1957999)) (node (node (lf 12013756563) (lf 126454441230366) (lf 12013756563) (lf 12013756563)) (lf 16845889723) (lf 66526963769369) (lf 16980549861)) (node (node (lf 10478164998020239958028) (lf 139650057355316) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 581699) (lf 9298167940976811344028) (lf 16980582625)) (node (node (lf 8412490009117514285188) (lf 15772418144) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 128106595147913) (lf 61029942616135) (lf 3375445))) (node (node (node (lf 92918464454791) (lf 85772107743256) (lf 92918464454791) (lf 92918464454791)) (lf 11879686289) (lf 8043744303020015894674) (lf 1941713)) (node (node (lf 14295670941) (lf 14227767331) (lf 14295670941) (lf 14295670941)) (lf 106115557187741) (lf 119311307448473) (lf 974935)) (node (node (lf 35736342749213) (lf 14227767363) (lf 35736342749213) (lf 35736342749213)) (lf 125907840344261) (lf 69825364418591) (lf 3416479)) (node (node (lf 22542605918217) (lf 16913358972) (lf 22542605918217) (lf 22542605918217)) (lf 1794255) (lf 66527500755045) (lf 3408225))) (node (node (node (lf 15944059559941) (lf 15771828248) (lf 15944059559941) (lf 15944059559941)) (lf 516119) (lf 103367511405016791359471638) (lf 1007667)) (node (node (lf 118208171548823) (lf 16912449571) (lf 118208171548823) (lf 118208171548823)) (lf 4362592303) (lf 16846135515) (lf 8523833403)) (node (node (lf 123705863954589) (lf 16913031292) (lf 123705863954589) (lf 123705863954589)) (lf 56629748359175) (lf 1843297) (lf 3326247)) (node (lf 1532077) (lf 13758931085) (lf 15638257833) (lf 3506535)))) (node (node (node (node (lf 9463472261) (lf 3375485) (lf 9463472261) (lf 9463472261)) (lf 1433647) (lf 53331750395977) (lf 1941739)) (node (node (lf 114908697059465) (lf 138548935098396) (lf 114908697059465) (lf 114908697059465)) (lf 4362412057) (lf 66526963769431) (lf 8121131109)) (node (node (lf 10404369013426501148690) (lf 12080144436) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 4362575905) (lf 51132995575837) (lf 9408965512754617893054)) (node (node (lf 1351717) (lf 139652204838996) (lf 1351717) (lf 1351717)) (lf 44535120453701) (lf 107598678076773038304280644) (lf 3408201))) (node (node (node (lf 13355835527) (lf 92368640737296) (lf 13355835527) (lf 13355835527)) (lf 35737416622097) (lf 1728595) (lf 13503584176538449985582)) (node (node (lf 14295441555) (lf 11274616867) (lf 14295441555) (lf 14295441555)) (lf 1548349) (lf 136903762043093) (lf 16443547829)) (node (node (lf 34636831121435) (lf 116561118134336) (lf 34636831121435) (lf 34636831121435)) (lf 1630403) (lf 53332690034775) (lf 16980385985)) (node (node (lf 3154436103) (lf 126459138850916) (lf 3154436103) (lf 3154436103)) (lf 7969930299079227113608) (lf 108203214782563847118798886) (lf 3490133))) (node (node (node (lf 110512261111943) (lf 92369177608216) (lf 110512261111943) (lf 110512261111943)) (lf 12953460881) (lf 12544308438262711230546) (lf 1908913)) (node (node (lf 954862087519223940) (lf 15033172003) (lf 954862087519223940) (lf 954862087519223940)) (lf 106115557138605) (lf 136904298930329) (lf 17114783975)) (node (node (lf 53330676293663) (lf 15033172035) (lf 53330676293663) (lf 53330676293663)) (lf 125907571875973) (lf 123710025162959) (lf 3383707)) (node (node (lf 128104984289445) (lf 139654620758136) (lf 128104984289445) (lf 128104984289445)) (lf 1053962173398220994) (lf 57731273269289) (lf 3539297))) (node (node (node (lf 112710479126669) (lf 86871887822876) (lf 112710479126669) (lf 112710479126669)) (lf 11437512784544167936022) (lf 135804653084887) (lf 111830139851395718072385586)) (node (node (lf 711652314142883974) (lf 98967321215016) (lf 711652314142883974) (lf 711652314142883974)) (lf 8523341883) (lf 14967070875) (lf 9372081034554964132026)) (node (node (lf 106113677910161) (lf 117661166649416) (lf 106113677910161) (lf 106113677910161)) (lf 98531217785703672605851654) (lf 12986944728738600452128) (lf 3309867)) (node (lf 1925295) (lf 6375989319) (lf 16712016101) (lf 3342701))))) (node (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (lf 3288703013) (lf 14966989007) (lf 128108474212521)) (node (node (lf 87420906365063) (lf 105563585773596) (lf 87420906365063) (lf 87420906365063)) (lf 532521) (lf 8191327264458147414166) (lf 2056439)) (node (node (lf 10268893321) (lf 116559507521576) (lf 10268893321) (lf 10268893321)) (lf 106115691307167) (lf 68725987057755) (lf 114852565098911132447113276)) (node (node (lf 7084274890716363292816) (lf 136352864600136) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 127008023060679) (lf 123710025179297) (lf 3522869))) (node (node (node (lf 1613957) (lf 3539325) (lf 1613957) (lf 1613957)) (lf 7449468967) (lf 14027448521) (lf 68726792429645)) (node (node (lf 7674638256168252850316) (lf 105563719991326) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4228358203) (lf 66526963769429) (lf 8389566517)) (node (node (lf 120407194820755) (lf 123157382692916) (lf 120407194820755) (lf 120407194820755)) (lf 12953575585) (lf 121510733455517) (lf 2089209)) (node (node (lf 125905692598437) (lf 15772336214) (lf 125905692598437) (lf 125905692598437)) (lf 99135754527523827993837576) (lf 9003074085041039229124) (lf 3195211))) (node (node (node (lf 1122313) (lf 117657408552976) (lf 1122313) (lf 1122313)) (lf 12953460911) (lf 5839151123) (lf 140203773452495)) (node (node (lf 12147990681) (lf 12886237248) (lf 12147990681) (lf 12147990681)) (lf 68723839311917) (lf 136903762043081) (lf 8121147479)) (node (node (lf 8191075032088930599054) (lf 12885778496) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 55530505183301) (lf 53332690001951) (lf 1144052860462039232)) (node (node (lf 127005338443943) (lf 15772467302) (lf 127005338443943) (lf 127005338443943)) (lf 647245) (lf 131407143297191) (lf 3473751))) (node (node (node (lf 110511187370117) (lf 109961363914776) (lf 110511187370117) (lf 110511187370117)) (lf 12148170899) (lf 14832804037) (lf 958563)) (node (node (lf 5838675991) (lf 15436374118) (lf 5838675991) (lf 5838675991)) (lf 139101174472861) (lf 9150593986187708924056) (lf 16712130777)) (node (node (lf 53328528744465) (lf 15436636262) (lf 53328528744465) (lf 53328528744465)) (lf 8412670170696942895236) (lf 140202699612319) (lf 3440925)) (node (lf 1044931881915957384) (lf 6241755205) (lf 13282196222757367775272) (lf 3424613)))) (node (node (node (node (lf 1335431) (lf 3375481) (lf 1335431) (lf 1335431)) (lf 7315234829) (lf 13893165199) (lf 136904835670185)) (node (node (lf 113810124955783) (lf 116558702215196) (lf 113810124955783) (lf 113810124955783)) (lf 991273) (lf 9076798001593970114710) (lf 2056371)) (node (node (lf 10805780617) (lf 126455112319016) (lf 10805780617) (lf 10805780617)) (lf 140200551768223) (lf 53332555767885) (lf 14093884496544902529118)) (node (node (lf 319523) (lf 123159530176596) (lf 319523) (lf 319523)) (lf 118211393151111) (lf 1859683) (lf 3326269))) (node (node (node (lf 2617434119) (lf 3441023) (lf 2617434119) (lf 2617434119)) (lf 12819243183) (lf 14027432137) (lf 15906676941)) (node (node (lf 1269907) (lf 117658348077086) (lf 1269907) (lf 1269907)) (lf 16845873339) (lf 66526426865689) (lf 16712114405)) (node (node (lf 1286173) (lf 15772057652) (lf 1286173) (lf 1286173)) (lf 869299194305052832) (lf 139103053717709) (lf 2089153)) (node (node (lf 125906229502117) (lf 125359358771296) (lf 125906229502117) (lf 125906229502117)) (lf 110514274869385) (lf 9003074083391570215076) (lf 3342667))) (node (node (node (lf 40134926082057) (lf 136349106503696) (lf 40134926082057) (lf 40134926082057)) (lf 11879686313) (lf 14698602707) (lf 1958097)) (node (node (lf 14295670937) (lf 1597603) (lf 14295670937) (lf 14295670937)) (lf 68723570745373) (lf 136904298930389) (lf 1040503)) (node (node (lf 8191210140077751713934) (lf 139650862661696) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 55531042086981) (lf 69825364451415) (lf 3293443)) (node (node (lf 1035923583082487970) (lf 16643981419) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 1794253) (lf 9076843046387410583718) (lf 3211615))) (node (node (node (lf 110512261177481) (lf 125354526933016) (lf 110512261177481) (lf 110512261177481)) (lf 11363716799950764785700) (lf 103367511432038939215151174) (lf 974931)) (node (node (lf 87421443301523) (lf 1925283) (lf 87421443301523) (lf 87421443301523)) (lf 9298010295745849426076) (lf 104576584825608357357961242) (lf 8389615707)) (node (node (lf 88521357631641) (lf 16643981379) (lf 88521357631641) (lf 88521357631641)) (lf 56630151028807) (lf 140202699514015) (lf 3326241)) (node (lf 10994736881380318609442) (lf 14832771277) (lf 128108608659625) (lf 3408231)))) (node (node (node (node (lf 873787397950718084) (lf 3506553) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906218149) (lf 1712209) (lf 909419)) (node (node (lf 1187857) (lf 126454307012636) (lf 1187857) (lf 1187857)) (lf 3557105689) (lf 66526426882133) (lf 9224480056518695862450)) (node (node (lf 1269787) (lf 138549740404776) (lf 1269787) (lf 1269787)) (lf 1581121) (lf 53332555702301) (lf 14093884494345342271550)) (node (node (lf 1368227) (lf 15772319828) (lf 1368227) (lf 1368227)) (lf 8486430125394151096454) (lf 1876069) (lf 3547567))) (node (node (node (lf 13355786375) (lf 85771570872336) (lf 13355786375) (lf 13355786375)) (lf 12819226767) (lf 15101206729) (lf 69826438291535)) (node (node (lf 14161240211) (lf 15771877406) (lf 14161240211) (lf 14161240211)) (lf 12550824091) (lf 66526426767385) (lf 16980549845)) (node (node (lf 10805813403) (lf 12885450816) (lf 10805813403) (lf 10805813403)) (lf 680003) (lf 9298167940976811278492) (lf 16980582593)) (node (node (lf 8412526040113556504708) (lf 136354475212896) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 128107132035269) (lf 61029942616103) (lf 3391829))) (node (node (node (lf 110510650499207) (lf 86871619387416) (lf 110510650499207) (lf 110510650499207)) (lf 106114751733905) (lf 1744981) (lf 1941681)) (node (node (lf 14295670917) (lf 14228414548) (lf 14295670917) (lf 14295670917)) (lf 139101174472891) (lf 136903762026649) (lf 17114800375)) (node (node (lf 53328528793629) (lf 14228676692) (lf 53328528793629) (lf 53328528793629)) (lf 112713432342661) (lf 69825364353055) (lf 3449251)) (node (node (lf 89464347790445215167578120) (lf 17046683755) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 1925327) (lf 57731273498697) (lf 3440993))) (node (node (node (lf 24740957921293) (lf 136349643374616) (lf 24740957921293) (lf 24740957921293)) (lf 319511) (lf 103367511432038939215052822) (lf 811091)) (node (node (lf 118207768879239) (lf 16912769148) (lf 118207768879239) (lf 118207768879239)) (lf 4362592287) (lf 14832853147) (lf 17114816731)) (node (node (lf 88521357598865) (lf 17046683715) (lf 88521357598865) (lf 88521357598865)) (lf 56630687948871) (lf 12986944728738600517712) (lf 3522857)) (node (lf 1925293) (lf 6376005711) (lf 136904835915977) (lf 3228009)))) (node (node (node (node (lf 1122437) (lf 3391869) (lf 1122437) (lf 1122437)) (lf 3288719399) (lf 53331750395921) (lf 1958123)) (node (node (lf 114909770817673) (lf 139648446742556) (lf 114909770817673) (lf 114909770817673)) (lf 8120705065) (lf 53332287348761) (lf 8121131093)) (node (node (lf 87421711769747) (lf 13087703092) (lf 87421711769747) (lf 87421711769747)) (lf 11806208975238779502624) (lf 68725718556701) (lf 17114833145)) (node (node (lf 55528357437477) (lf 123159664394326) (lf 55528357437477) (lf 55528357437477)) (lf 57729796874311) (lf 107598678076773038304280612) (lf 3424585))) (node (node (node (lf 11208417415) (lf 98965710602256) (lf 11208417415) (lf 11208417415)) (lf 11215841098488869093392) (lf 5839167571) (lf 17114718439)) (node (node (lf 12147990675) (lf 11275624488) (lf 12147990675) (lf 12147990675)) (lf 68723839311931) (lf 119311441764505) (lf 16443416757)) (node (node (lf 86441664369572614550798358) (lf 117660629778496) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1728707) (lf 69825498701915) (lf 2040033)) (node (node (lf 6912598055) (lf 15772450916) (lf 6912598055) (lf 6912598055)) (lf 8560226109437932765320) (lf 108203214755541699262988326) (lf 3539285))) (node (node (node (lf 84122371432581) (lf 98966247473176) (lf 84122371432581) (lf 84122371432581)) (lf 434227) (lf 12544308436063486623812) (lf 1712305)) (node (node (lf 1237015) (lf 15033720928) (lf 1237015) (lf 1237015)) (lf 106115557138589) (lf 136903761928345) (lf 17114783959)) (node (node (lf 18143888220177) (lf 15033983072) (lf 18143888220177) (lf 18143888220177)) (lf 125908377247941) (lf 140202833862871) (lf 3211529)) (node (node (lf 792726454291169416) (lf 139654889193596) (lf 792726454291169416) (lf 792726454291169416)) (lf 1679437) (lf 66527500738633) (lf 3309923))) (node (node (node (lf 112711552966797) (lf 10469269532) (lf 112711552966797) (lf 112711552966797)) (lf 532533) (lf 135804653068487) (lf 2023669)) (node (node (lf 963857191810515078) (lf 105564391079976) (lf 963857191810515078) (lf 963857191810515078)) (lf 8523341871) (lf 16846119067) (lf 2072701)) (node (node (lf 88521223381137) (lf 123158724870216) (lf 88521223381137) (lf 88521223381137)) (lf 98531217821735768159698950) (lf 12986944728738332016672) (lf 3326251)) (node (lf 1532067) (lf 7449731143) (lf 15638241481) (lf 3211631))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x278625884a712f5 0x278e1b8849b08dd 0x27964c6849d131d 0x27942538497133d) (w 0x279e376871293cb 0x11ca4f4c6cf0602 0x19cc22c49eb887e 0xc2410149ed8e02)) (q (w 0x19cc3894305860a 0x20843f243098cde 0x11dc337847093df 0x1b7c2b4848488e3) (w 0x27c641587c088ef 0x207a4f9c54d13d1 0x27de3ea89f59042 0x27ee2bd89f98e02))) (q (q (w 0x16c24fec6270a2a 0x2422d5c5ab0d06 0x1a4c2e545b18472 0x2bc09549ff8d1a) (w 0x125422e4a01826e 0x1b7c2444a03887e 0x5a503c0f5140b 0xe5a504c0bb0196)) (q (w 0x282e24384890dc2 0x2074506c82b1051 0x15543818713141f 0x5a508c6ed0d9a) (w 0x1232509c0ef01e6 0xe04243c4870d16 0x5ec08a448d8aba 0xc0c1838202942b)))) (q (q (q (w 0x28660bc8114942f 0x24f250dc5910b75 0x28764a5893b09a6 0x287e26b84df12f5) (w 0x287c4c384d51331 0x219c2698868943f 0x25fa510ca1f10ee 0x261a511c4df09ba)) (q (w 0x288e51189b709b6 0x21dc43384d910d9 0x135449144d99446 0x20ac4074a239242) (w 0x20ac3da4a259052 0x20843c94a278f82 0x1cac38f894c9453 0x277c39b894e9457))) (q (q (w 0x206c3d34a2b9456 0x6140bc88b0945b 0x1f4a518c115145f 0x28d64148a339056) (w 0x289c22f4a378afe 0x1d74404867c9473 0x28ee36c86e89013 0x229a518ca311281)) (q (w 0x454518818502f6 0x28f61c480449463 0xf243b288010f55 0x1eae33b85a08ecb) (w 0x1f54400c8210f6d 0x290630385a6947f 0x11bc519ca330f81 0x29163ed87d89487))))) (q (q (q (q (w 0x47627682a90239 0x1ee2154c3870915 0x11843b384ed902a 0x19cc3874767826a) (w 0x29260d585ac948f 0x2502525c35308d1 0x116a526c93b09b6 0x80a527c43f0926)) (q (w 0x6540d281ab137e 0x294e1c4848694a3 0x21f252ac2f90e25 0x33c4474a578302) (w 0x31c4524a59910a 0x92c1014a5b82de 0x248426f893094bb 0x223426d889294bf))) (q (q (w 0x1b5c36d89ac94c3 0x241c06788fc94c7 0x25ec067892094cb 0x1acc356893294cf) (w 0x24c4067899894d3 0x24d4067899c94d7 0x1df43e887ac94db 0x80a537c1ef0792)) (q (w 0x5a322c61f0c8a 0x183c3744a718186 0x29d61c4801694e7 0x116e22d866908c5) (w 0x1dfa53bc0af01b9 0x7923bfc1ef0ea6 0x1f542c04a798086 0x29f636689dc94f7)))) (q (q (q (w 0x27a2503c56d140d 0x248a53fc57d146a 0x296652c80c70192 0x2a061e083ed0785) (w 0x25c64798971002d 0x26a22e0c6cb0b81 0x25f2541c4c909be 0x2a0e54189870996)) (q (w 0x2a163f488070f75 0x1602543c5a108be 0xe242454a89947e 0x2a2654484629517) (w 0x21e2546c7db0f79 0x61448d4a8f8a22 0xcf453a4a91924e 0x2a4e12c81e894eb))) (q (q (w 0x2a560ca819703c9 0x204254bc8151025 0x156c5294a999002 0x1fb641587ec9537) (w 0x7ba54ec6f30e25 0x7240f3477d8efa 0x1b92550c5fb153f 0x6940f44aa39532)) (q (w 0xc242394aa58496 0x22844548016954f 0x3d407b80f11153 0x256c50988ae9553) (w 0x4d2509caa911b6 0x9640f34aab8a32 0x208a557c60d155b 0x35c5384ab1902a)))))) (q (q (q (q (q (w 0x2ace35886e894e3 0x28ea55ac5190e05 0x24fa51dc4910b86 0x2ae613f8ab78e82) (w 0xe1c51d86b3124a 0x2aee31286609477 0x7ec27d87190df9 0x1294491471983fa)) (q (w 0x19ac3814abd9242 0x2b06393887a957f 0x2b0e43384a510d1 0x1444562c7411279) (w 0x1d0449d4ac78e06 0x31405c80169593 0x170c2488ab29597 0x12944834acd8db2))) (q (q (w 0x28a440f4acf920a 0x129413f8ac89453 0x2b4e13f8ac495a3 0x1ba43598abd15a2) (w 0x170c51d8491159a 0x2b4c4914a3b8db2 0x1ba451d84930d66 0x28ee36c85c30922)) (q (w 0x51420684fd0ae1 0xd642d64acd829a 0x2b5637d869695a3 0x2b5e381875b104d) (w 0x28ea56cc42f0789 0x170c36c84911566 0x2b6e3768ac09477 0x2b7635884d30dd1)))) (q (q (q (w 0x21e256dcadb0e05 0x28b43ff4adf8e66 0x28b631d87ff8792 0x20bc570c8150f89) (w 0x1e7e40a879e95c7 0x2b9e1d48ae58fae 0x21ba574c80d0e95 0x1bf434b4aeb8b4e)) (q (w 0xb6c175820295db 0xc57487a885d7 0x29c442f4ae98792 0x65c3a0886104fe) (w 0x15da577c043067a 0x207c3814af193f2 0x27dc3814af38eaa 0x11ba57bc58115eb))) (q (q (w 0x2bee3668af98a8a 0xb14430872b10f6 0x1d5c3e0882315b6 0x11643da87b90eba) (w 0x217c43785110692 0x1ab435986af10f2 0x2baa56dc43f0d32 0x1c041a183490c4a)) (q (w 0x1d743da881d08b2 0x1514376846f0f82 0x1444352843f0d9a 0x1edc410879c95d7) (w 0x21e45758ac095fb 0x1ccc1b5886915b6 0x2bbc51d85c50b86 0x2bae51a871295b7))))) (q (q (q (q (w 0x5340a382b30625 0x1d463a9875095ff 0xd0c1a48a4910dd 0x16a432b81e88ea7) (w 0x9fc4304a498356 0x2c0e42f8b018e82 0x10d441a816b1511 0x198410186fb07ba)) (q (w 0x21d40cb81d9034a 0x1a5c43c85110d4a 0xabc1394b0584ce 0x93c10182650d2e) (w 0x1ee423142af83d2 0x1c04583c8230eae 0x2c14585c6251613 0x11e415781a9002e))) (q (q (w 0x21ec42f86ed0dd2 0x1d043938b0110c2 0x21d40218197067a 0x21a443c85110d4a) (w 0x1d543db845a960b 0x11c1d2879d161b 0x21e4288836b160a 0x1acc5814b0590d2)) (q (w 0x2c143a98b02961f 0x1672582c869161e 0x1edc3f284590cee 0x1ee422d47e58eaa) (w 0x1d4c5854b0f8eae 0x217c33086ed0d66 0x1c9c580825b10f6 0x2c1420b8421106a)))) (q (q (q (w 0x171c2e186d9038e 0x21ac1c68a3b0b8a 0x21a443c85110d4a 0x65c0e6475395de) (w 0x2182585c043160b 0x21743a08b11850e 0x1d4e56d87330ea6 0x15344188a450aed)) (q (w 0x1f6c3e44adb93e6 0x34405f80168f93 0x1c0c18c89e69627 0x1f4c40e882f0af6) (w 0x1f043e2875d0eae 0x1a94288831988de 0x21e436685450dda 0x1c9c399886110f6))) (q (q (w 0xe1c435843f0e82 0x28ec1b5875310ce 0xc623a9caef10d2 0x1a94376843f0d9a) (w 0x144c22e43198a22 0x1c0a58ac6ab15df 0x27dc2c04b178dda 0x2c6e40e87029633)) (q (w 0x24ea521ca430af5 0x11ba58ec9430692 0x15ea58fc43f0daa 0x28cc2bd4af595ea) (w 0x2c8e37c82029643 0x1d8a3d1c7db0f45 0xd2422c47638eb6 0x2c9e20b8580964b))))))) (q (q (q (q (q (q (w 0x2c22594c4ed1045 0x16a42d686250686 0x19cc22e4b098d4a 0x208c3de8b2b8e06) (w 0x1e0c3c287570eb2 0x1d343a580028eb3 0x1d3635287588e97 0x2be23acc6af0b4d)) (q (w 0x10fc366845d144e 0x13c2f183a68f07 0x24841a489288f0b 0x1c0420b8aba8f7b) (w 0x1d5c3ea88230b02 0x1a943db87b90eaa 0xfa438047578a22 0x2aee20b86608f73))) (q (q (w 0x1dda15ac2b50d2d 0x1d6c3c547778eb6 0x7640ed82ae95f3 0x71c10141d9832e) (w 0xabe144875283b7 0x23fa596c7411235 0xa0c5964b2f8e82 0x1d6e3ad87869663)) (q (w 0x1e1e1a8834b1301 0x2cc61578b310ea5 0x16b401083f306c5 0x1acc0d58a490b52) (w 0x1bf40fd81cc9667 0x114413383cf0d2e 0x16a4014801706c6 0x10c0cb833d0eb2)))) (q (q (q (w 0x8b40524b358d5e 0x1d040e688410466 0x105c21080210046 0xd0c1f983a506c6) (w 0x10c0cb836b067a 0x1e7402781d308ae 0x1894380881f0eaa 0xe9637686a50a22)) (q (w 0x27cc45380f9029d 0x1c6437e84ff0e82 0x7340fd82330462 0x1a5c38686ff032e) (w 0x6c400b845104ce 0x1abc0cb86d90b5a 0x24ec1d288fe839b 0x1d7441481cd0e82))) (q (q (w 0x18945998701103a 0x170c021833d0c3a 0x115c3a98a3b0b8a 0x1bb428886a5070e) (w 0x2cd20e6cb31055e 0xa40d5836307a2 0x2cc40e687590b52 0x170c36c833d0e1a)) (q (w 0x1bfc1c384570b8a 0x2b942c041cd8d5e 0x1d0414e894e874b 0xcf459987271232) (w 0x1c663a0894e89ff 0xa4c414c727129d 0x2cce393893495cb 0x73427f874115ca))))) (q (q (q (q (w 0x115c3a985c50b86 0x1d0441441cd870e 0x1dee3bd81ee89ff 0x1c04572cb2908b9) (w 0x2cde14484fe966b 0x1d5c0b08b13110d 0x71c374847903b2 0x10c0cb86d9067a)) (q (w 0x28ec2e285c70b86 0x76637689490d66 0x1e740ec878511fd 0x24ec23187b70eaa) (w 0xdac3a08943163a 0x144435283871476 0x118e3d483c883b3 0x2cc22e3c2d30405))) (q (q (w 0x1d4c59b82af03b2 0xb6410141cd839a 0x19cc38141d985d2 0x1edc40f845905d3) (w 0x1ccc4ef47558eaa 0x48c28047578e4e 0x2a223c2c6f70ace 0x18b42d447a98a26)) (q (w 0xa24141891a903f 0x1e8640387a09663 0x16a205ac0b504d5 0x5844434b378c66) (w 0x20043b04b3982d2 0x2cf63a0894c9677 0x73459fc7330512 0x2bbc44e41cd8ea6)))) (q (q (q (w 0x584589889c9683 0x144c2bd4b43832e 0x2c4c2a2889d168b 0x65c5a182891456) (w 0x15ea5a1c2831266 0xa245154b4782c2 0x1f4c3ae87c115f6 0x10c1b5833d1686)) (q (w 0x26ac21f87531476 0x151418c475d839a 0x28ae3118b228633 0x1c72591cb3b08b9) (w 0xcba37bc6f70ace 0xa2455b4b3b82fa 0x11720e6c753039a 0x1f044158b438f6a))) (q (q (w 0x1b5407384751693 0x2d2e352843f06d6 0x2d36144828d11fd 0x1d742888b4b0399) (w 0x2bea0e6c7531476 0x7323aec5451642 0x10fc57d41cd8e66 0x65c0218a709697)) (q (w 0x1c9c48c4b4f867a 0x2d4e1b085ac96a3 0x1ba2538c33d14e1 0x2b5c3ca4b55897a) (w 0x2c4e0cb8b1295af 0x7345a782af1589 0x11c4519857e839b 0x24242a28918855f)))))) (q (q (q (q (q (w 0x2d5e186871c969f 0x1d4c5acc2891659 0x7363a98283039a 0x11523a9c7331265) (w 0x1d743ab40b7816e 0x2c4c44e851302ca 0x10c19e8a3b06d6 0x135c4cd843f0ea6)) (q (w 0x1ba426587331356 0x73453485c30db2 0x22723abc733167a 0x1ccc4cd4a698a26) (w 0x2ace26b8ab29627 0x2a25adc4cb0dd1 0x9fc4a64b5d80d6 0x1ccc3ab8b5f8e82))) (q (q (w 0x2d860bb81148eaf 0x1c625b1c6a71685 0x2d8c41587c11696 0xdac13f843f0a22) (w 0x2b4c3ab8a3b1572 0x1ac45694ab98d62 0xb345838ac695a7 0x1abc3538b1d110e)) (q (w 0x1d0413f85110d62 0x65c19e80431596 0x1bb413f84fe958f 0x1c62563cad3158e) (w 0x1d044534ad384fe 0x2ae41c38ac6960f 0x2ae63ab81cd1476 0x1a9c166815715e9)))) (q (q (q (w 0x1bf405b8696958f 0x2b340a382b3016a 0x9fc49f40b5867a 0x103c05a8179016f) (w 0x137c4d3839507aa 0x10c19e81970996 0x115c13686ff0aea 0x137c37446fd8dd2)) (q (w 0x10345b1c395159b 0x2d6c45786fd16cb 0x1e0a37ec043067a 0x1bf45b3c5110d4e) (w 0x17142e1836b0db2 0x1d5c55c81cd1476 0x2da613f893c8dfb 0xf5420780b502f2))) (q (q (w 0x22b426584df072a 0x65c55986e9132e 0x9b42ba8043067a 0xcf45ad8b62816b) (w 0x1b6405a840d0086 0x1bfc0e685c50b86 0x2d637e87571572 0x2aca37ec4490911)) (q (w 0x2dae0e685c30db2 0x2b12135c26b15d9 0x1f1440a882f14aa 0x2634367854508e2) (w 0x1bb41b588ad01ea 0xadc34b47c581be 0xac415a42b78572 0x115413582b70296))))) (q (q (q (q (w 0x103c5b388af01de 0x137c085839507aa 0x2dac3e286e90996 0xcf41b586d9032e) (w 0x28ec2e285c30086 0x9b43ab86ff039a 0x2d92085c0b51572 0x9ae021833d0902)) (q (w 0xf5c45b80f516c5 0x1b6405a826b0216 0x7342e18043067a 0x3ac55b40b59572) (w 0x9fc3cb878b04fa 0x1b3c4f483011066 0x15343ab81b904be 0x10742bb40b5816a))) (q (q (w 0x1b645ad80b48217 0x2b4c55c81cd0b86 0x9ae37c8b56816b 0x221a158c2330121) (w 0x1c9c05a42b5859a 0xae635986e8816b 0x2214164816515e9 0x3d45058acb0a76)) (q (w 0x1edc184845887af 0x1f543ed88211062 0xbec0ae857b0fb2 0x1ef41eb88a50a9a) (w 0x65c37486850d5e 0x1a942888043067a 0x132c15c89350dda 0x132c15c8727165a)))) (q (q (q (w 0xf5c559892287af 0xe1c265838d0572 0x73451d85c30db2 0x2cca1ebc0b50eae) (w 0x1d5c51d836b0632 0x170c0e68ab31246 0x2d41eb89250db2 0x171a05ac0b5165a)) (q (w 0x96c5ae43d785ba 0x65c50480b488ab 0x2d60e68043067a 0x26ea0e6c4dd0571) (w 0x2ca422c45c38e7e 0x1f8a2e2c3490e12 0xbec38945c79056 0x2ca438146f98aaa))) (q (q (w 0x1e2e3588b548eaf 0x1ba23dbc2330129 0x147c50147c58c12 0x1f6e28f845c8fb3) (w 0x46608c811b14dd 0x20ae26084370779 0xeaa504c815105d 0x2ac43f34a0b95fa)) (q (w 0x2ade2ae84849477 0x12120ebc77703ad 0x117a3bbc44f0ab6 0x2ae635483490f56) (w 0x122a565c0df0205 0x27aa2c3c48f0b0e 0x27541eb4aed9692 0xb8c1014afd85c2)))))))) (q (q (q (q (q (q (q (w 0x2c8c08142d585aa 0x2c8e354845e85c7 0x1c0a596c6030dd1 0x2d2628f8ae595ca) (w 0x7d413281b504e5 0x18dc31c8a6e96ab 0x2d7633b85be96af 0x172a5b1c4370789)) (q (w 0xd408a4b658b2a 0x280c513847496d7 0x10fc3688371092a 0x289e2aa89e89407) (w 0x2db62308b290e0d 0x167a3f3c8150fcd 0x18a40cf87071476 0x2a142ce419f8d46))) (q (q (w 0x282650487f08e0f 0x67a3f9c8070fe5 0x20c08c419f859e 0x1fa640387e88107) (w 0x1ba2403c01f0229 0x1b642f58a858d5e 0x1c0c558881296df 0x1a6c37688138dca)) (q (w 0x2dc65ae84749563 0x11c45b9c9f1101d 0x2dd625083710dca 0x11ca512ca250dc9) (w 0x125c21f86e516e6 0x48609082ba96e7 0x279a15dcae313d5 0x1bf2512c6c3144a)))) (q (q (q (w 0x2a6422e46fd8972 0x2742571c6e51533 0x176c4c14b77851e 0x1a7c4cd4b798bca) (w 0x171c3e04b7b8d36 0xdc41a484750b42 0xaec51345c78b22 0x1f0636a80eb0aaa)) (q (w 0x1a9406387db1135 0x2dce3638b7296fb 0x9ca5bfcb290e01 0x16a45c0c6830d26) (w 0x1d463a880029707 0x121a5c2c6dd0b95 0x1b842e74b878ab6 0xeaa5c4c5950bd2))) (q (q (w 0x21c0544b8b809a 0x2e3e36686f8971b 0x1c0a508c2fb1421 0x7ec1764b918a3e) (w 0x1d5e37687569727 0x1f6a5cac5910b79 0x1a7c21f84971546 0x157e2af8a049547)) (q (w 0x2a8a5cbc7391299 0x1a945084aa38d8e 0x252a508c2c90a3e 0x2e6e1438b99851e) (w 0xc7a5cec3711289 0x1e5c3ca4ad795ae 0x1d1439f8b9a8f2b 0x2e862c885be973f))))) (q (q (q (q (w 0xf0a5d1c6d106e2 0x2825d2c4370be6 0x21da5d3c0350076 0x20543f84ba9851a) (w 0x125c21f87da8fe3 0x1a7c5b948158d36 0xb9416b820296e7 0x289634d8a249757)) (q (w 0x2bb25d6c5950b91 0xdc42374aed887e 0x1dae3cb876a975f 0x2ec6140828f1261) (w 0x29f25d9c6ed0e21 0xe2c5d24a7d8d8e 0x1be637686f8974b 0x2ed64c483491385))) (q (q (w 0x1eda209c4130b61 0xec15845b18076 0x73e0cb81ce8563 0xe4a1ccc33d0731) (w 0xcf41cb4393867a 0xe5619e8394872f 0xd8a1b4c33b06d1 0xcec1b243638676)) (q (w 0xd9e19d836686cb 0x742246c4c10919 0x6540da41d1832e 0x6ce0ca81b2836b) (w 0x1e2a0dbc195036d 0x1854315478b8db6 0x70e0c781c28c57 0xdfa1bdc33506f5)))) (q (q (q (w 0xcd41be437f866a 0x68e0c681a286fb 0x18ea31ec6170c79 0x18642c9463b8c2e) (w 0x186602e8aa08b27 0x2cda3dbc6bb15a1 0x124c5a54aa18d6a 0x2cde35d8b5295a3)) (q (w 0x278a5a5c5d71745 0x1b3c52a49e38da2 0x1f6e35287da94ab 0x2ac237cc6cd0df1) (w 0x124c3c14ab18d86 0xc6624983188f07 0x27f25a9c1ff16a9 0x124c5b349fd8d46))) (q (q (w 0x2b1e28c8ac696ab 0x2dd259ac6a51669 0x185c5ab4b678da2 0x29263598a4896af) (w 0xa2e3c6d10b8d 0x1d24001474f8e9e 0x7be3bc81ee8007 0xf223a4c7a50791)) (q (w 0x1eb41e447798f4e 0xf263d783c88f4b 0x13ba3d3c7cb09dd 0x1f842c944ef8f9a) (w 0x164e3ef85928f5b 0x1e9a33ec80b0cf9 0x208433e47a79042 0x1da63cb87688cfb)))))) (q (q (q (q (q (w 0x1d220f7c81903dd 0x206c00147499032 0x1de640d87788007 0x1e6a3b8c80d0ee1) (w 0x20343fb4797901a 0x1d3e3e8874e8f37 0x1dca3d2c7d10f49 0x1e443ba47738f22)) (q (w 0x1e3e3c8878e8eeb 0x5a3b7c7910edd 0xf4c00b479192da 0xcfe19f801687a7) (w 0x5a19dc33b002d 0x25ac00b47af9196 0xcc619880168f97 0x5a19ec33d002d))) (q (q (w 0xf3400b43418682 0xf661ec8016879b 0x5a3e6c903002d 0x254c00b47d192c6) (w 0x1f864ab80168fbf 0x5a3fbc939002d 0x25e400b480b92ea 0x20664ad8016901b)) (q (w 0x5a40dc967002d 0x257c00b482190ca 0x232e48f801690cb 0x5a421c843002d) (w 0x541ee40179116 0x222e46783dc802b 0xf72005c00b07b9 0x23bc44540118022)))) (q (q (q (w 0x1e46477879087bb 0x1f2a3d7c18b0f5d 0x233419847cb91da 0xd060cd83408663) (w 0x164a3d6c1930f59 0x22fc3e645938326 0x1f4647187d08f9b 0x1f823efc8d30fbd)) (q (w 0x231c3fb47e191ae 0x202e47b880a8fef 0x2062406c8fb1019 0x239c40d481991b6) (w 0x208642d88209037 0x232a432c8df10c9 0x20ec421488b9186 0x5e44080169077))) (q (q (w 0x2922421c5d916cd 0x175c2e348818c0a 0x232e02d8ba48b8f 0x2c008801512e1) (w 0x8440db48cd93a2 0x7242fd861903ca 0x233e30683c28423 0x12844bd48ed886e)) (q (w 0xdc449548ef892e 0xd244c549039242 0x177c4e2491f938a 0x177c45549399316) (w 0x125c4f549539166 0x125c3e049578d8e 0xb14164888492b7 0x1a74350892892bf))))) (q (q (q (q (w 0x24842ef892892c7 0x270c2ef898892cf 0xd4403a876692d7 0x20c0a047678d52) (w 0x20e0a08085027e 0x1c42042c4a91331 0x94139496d8c6a 0x25e65a9826512eb)) (q (w 0x2926221844115d1 0x16821d2c3a50755 0x9141014ae9833a 0x3843a54b5384a2) (w 0x2d9e178832e81c3 0x15ea54ec53f1539 0x9c06d45418a82 0x486132812096eb))) (q (q (w 0x15ea5d1ca350af5 0x2ede2828ba58a7e 0x11722a0c5050a81 0x1f4c4008a0d0612) (w 0x2e92184c57b0faa 0x9440404ba58a12 0xfd40404bb987ea 0xc042a687169777)) (q (w 0x11de1c08476977b 0x2332297c52f1495 0x1fda5dfc56b0aca 0x2f060058011002a) (w 0x18e03c80630155 0x23825e1c0571719 0x2f160c681930b3e 0x294a070c0e501c1)))) (q (q (q (w 0x14442c040e581f6 0x1e363c682d0978f 0x2a2a5e4c61b0e01 0x1bc43814a8b81f6) (w 0x1c725e6c2c31797 0x3ec4b84bcf8dbe 0x88c3884bd181f2 0xccc22c42218442)) (q (w 0x1d243d84bd3866e 0xe1c24247498846 0x8d417547b18dc2 0x2f2211ac1970c3e) (w 0x8243844bc98c2a 0xd3c3f242098c52 0xafc5e547e58c4e 0x2f5e01885be97ab))) (q (q (w 0x87e111821f1729 0x117422d834f1491 0x10042dd422397a6 0x2f5e0178bd697a7) (w 0x24da5ecc5910b39 0x185c3874bdb8e76 0x1c944eb4bdd8c36 0x17225efc9d3128e)) (q (w 0x18fc2f98be1870e 0x2f5e2c88bd697c7 0x2e825f2c439077d 0x13c1d44ba18d8a) (w 0x2fa6014833a97cf 0x1c725f5c4210755 0x1b145ca4bed8c7e 0x2fc606b880a97df))))))) (q (q (q (q (q (q (w 0x2bf617088f715f9 0x2fa25f9c17d1719 0x25245e04be9832a 0x19041c684149783) (w 0x2fd62b5808b0856 0x18aa5fbc0150679 0x18ea3fdc7a50ff6 0x2b9c2c04bf9900a)) (q (w 0x1c5c335871495cf 0x1c0451d859c8e2b 0x1c5e351862707c2 0x1ec625d84490f61) (w 0x28ee213842f1199 0x279a5fdc59b0e01 0x1bb457a4ba39746 0x152429f87a497fb))) (q (q (w 0x152429f846297ff 0x300e36787109803 0x279a602c8090f69 0x14442bd4c07941a) (w 0x143c20f85809813 0x303628c857a9817 0x303e12982470405 0x30460cc819504e5)) (q (w 0x173a609c4211089 0x5a60ac48f0d22 0x2fda60bc0d501ae 0xf125fbc3810712) (w 0xda41e04c1986ae 0x30c60b4c1b9502 0x15c21c83c2982f 0x307651f845a80af)))) (q (q (q (w 0x307e1e180210775 0x15ec610ca3f08b9 0x309601983bc9847 0x1c3a613c451067d) (w 0x1c3a614c57b146a 0x1d2c6004c2b8dda 0x2fae0258bea985b 0x2f4a617c1a30b41)) (q (w 0x189c2ce4bd386de 0x261a1a3c6a3068e 0x80a618c4b50966 0x1984135824f0486) (w 0x2a3422c4c338c7e 0x1c5c2ce86730fd6 0x27b238bc3e10c4e 0x20043518627069e))) (q (q (w 0x17d461949ed93ea 0x21c03c87f69867 0x29a03cc0a90156 0x15fa00ec0a9003a) (w 0x1a8c38b454b8a96 0x30d62b184848e2f 0x116a5f1c6df17c5 0x19cc4094c3786a2)) (q (w 0xf3c29a48138cde 0x291440b45358a72 0x2a9a61cc57b0a73 0x1b5c48c830101d6) (w 0x10842bf4c3b8d82 0x129c5a24c3d82ce 0x51c11b8090968b 0x10fc57142378292))))) (q (q (q (q (w 0xa1447e4ae3892e 0x2ec02d87cc987f 0x2452620c0cb022a 0x1b92621c28b0e7e) (w 0x209455f4c458bb2 0x20044088a8d0dca 0x311e1458914957f 0x2db6338867716d9)) (q (w 0x23fa624c4ab0dc9 0x4b2621cc430e8a 0xdc1cb4c4b855a 0x1224245855d189b) (w 0x3146210883c989f 0xa1448a827f165d 0x27de4fb857c98a7 0x28ce2bd8a3308e5))) (q (q (w 0x167262ac6091209 0x1cec48b4c578c4a 0x1bb4579882c98b3 0x316e28c82cd13ce) (w 0x2bd262ec5390dc9 0x17f43744c5f8ce6 0x318e2f886e898c3 0x1444632c733122d)) (q (w 0x1c4a633c4a50af6 0x27c4506847304ea 0x1bb45a18c698daa 0x124c21f86ab0a22) (w 0x31b602d833e98d7 0x29ea637c6031509 0x24141a48421161a 0xae253dc5110c12)))) (q (q (q (w 0xae2638c6db0c12 0x31c47e4c738bfa 0x10341cb4c7598a6 0x1b6c228848b0912) (w 0x31e6079811498ef 0x28ca63dc05302ee 0x151c3688c7d81d6 0x2dbc487843f0926)) (q (w 0x242436d8c7298ff 0x1f3463d88a318fe 0x241c28980cb0176 0x15345a84c7382ca) (w 0x2b3c1a48c1d18ce 0xae43048907120a 0x24340b285130db6 0x31d4441883d18e6))) (q (q (w 0x310c4858c5311fa 0x315415c4c67920e 0x283422c8c3b0692 0x1f543e9880113e2) (w 0x10fc24985470af6 0x5942898c671212 0x20f4639890d0d52 0x314c47e8c751106)) (q (w 0x30ee4838c431216 0x315606580bb0f99 0x30ec4518c6798f6 0x30ee62988fd107a) (w 0x319648386a518c9 0x2b3c4868a7b122d 0x241c30485fd0e66 0x2b3e3938b4e94f7)))))) (q (q (q (q (q (w 0x2d3c48b82c917f9 0x1c9c39986db1232 0x2422639c1650dd2 0x1ba463986db0926) (w 0x594483851314f6 0x220c621890b0d66 0x30ec62988fd18ea 0x20f253dcc4718ca)) (q (w 0x55c0b188a318ce 0x255e07589569877 0x319653d872f11fd 0x319e48285d9121d) (w 0xaf41708b17122d 0x1764370890e98e7 0x310401b89050916 0xc0445181791432))) (q (q (w 0x1b9421e843f1212 0x1f5c4008a9708ba 0x129c5a283090faa 0x30ec62a86c30d3e) (w 0xdc50c4c418a26 0x15345a784871146 0x246462a8c410a76 0x2d3c21f8a329883)) (q (w 0x27fc4874c559212 0x9f44ba81b90b6e 0x18d433a85d30d72 0x2ef438986e5122e) (w 0x283454b8c7313e6 0x1f4c3eb8af913ea 0xc045a287dd0faa 0x3d43e688a30a9a)))) (q (q (q (w 0x37c62a80f701e2 0x319448c86c31882 0x241c28984a70d3e 0x220c61d8a7b11fe) (w 0x242c62988fd18ea 0x2cbc48a49ff9886 0x23f40678a7b13fe 0x1cbc48c49ff98a6)) (q (w 0x30ee3a0891494f7 0x2bd4620c6731465 0x27fc26f8c4698a7 0x2c6658c870898ab) (w 0x31f2632c72f169d 0x2ee40514c758a8e 0x228c1df80870152 0x58c0ab8417107a))) (q (q (w 0x11bc2bd857706d6 0x315447f8c651106 0x1ed440089f10faa 0x144c571845d0ba6) (w 0x31c05d88830f9a 0x242c08881130196 0x10fc34f84911886 0x242436384d5120e)) (q (w 0x27fc26f89150992 0x27fc26f8915187e 0x1b9429c85769773 0x278a61fc6c70a8e) (w 0xaf45584b5d96ba 0xd141a58c2c98ab 0xac22e845b0886 0x32c44187cd0a26))))) (q (q (q (q (w 0x240445e80c70176 0x1b9440888011222 0x1722616c69f120a 0x303c32882b708f2) (w 0xade370832f0292 0x11e631881af0b51 0x1af42ca82b7142e 0x177c2ec890d121e)) (q (w 0xade45f89130ba6 0x30b2632c34908b5 0x5e429d8905056e 0x24542a688a301ea) (w 0x124425f89070996 0x243c3708b64856f 0x17641198239121a 0x2ac40a685d30bbe))) (q (q (w 0xf5c48b8a170a22 0xadc15e82e105ba 0x5e407a828511fa 0x132c4518907122a) (w 0x2d3c367854d097e 0x244c29d872f1232 0x1244621890b117e 0x8e65dc890513fe)) (q (w 0x285c044847b0299 0x190c451883d0b92 0x55c0b186e10b2a 0x176457a890d121e) (w 0x241c48a869f0bbe 0x22fc48984bf0996 0x1bb42e985190922 0x1f4c3348c68856f)))) (q (q (q (w 0x10840b1857715ea 0x29a23dc6ed0a32 0xf2c20380070102 0x51427e8571025a) (w 0x91450b8089029a 0x28cc3348af4814f 0x29c45180eb02ae 0xadc484847b107a)) (q (w 0x244c48c86cf0dda 0x24144ff8491117e 0x220c28c82391772 0x31ca122cc431216) (w 0x10fc3528c69103a 0x132c26b8909120e 0x146411c89ff0922 0x310c48582df1106))) (q (q (w 0xade17089170dda 0x15dc04484170151 0x91c52288a3107a 0x2bd4412815702c6) (w 0xadc48a869b18e6 0x246412286ed021a 0x8e44ff84910e5e 0x244c1eb82dd057a)) (q (w 0x245c28c82d3117e 0x242c16f888305c2 0x2ac448a410d9886 0xaf44ff8491056e) (w 0x220c17089170a32 0x29ec621890b05be 0x58c2bc410d821a 0x228c053883d0842))))))))) (q (q (q (q (q (q (q (q (w 0x200406f80eb0faa 0x220c2898b1515da 0xb945d582d705ce 0x1cac48c8c6b122e) (w 0x241c36a843f0d56 0x245426584d71212 0x244c08688fd050a 0x1244621890b117e)) (q (w 0x8e45dc890513fe 0x24542658908814f 0x29a086c6c90daa 0xf1c31d40a78656) (w 0x1dfc3fe88050c56 0xbf417f85df0bb2 0x279c38786e5041a 0x27d45068a970e06))) (q (q (w 0x2bc43ea87d30fae 0x91634d86ed0aee 0xa94451815705a1 0x1ff41018a170f1e) (w 0x198431581af0c86 0x1654312820d0b52 0x1c04381857b0d7a 0x27d4522890d121e)) (q (w 0x20c42e985df0bb2 0xbc44f38a25105a 0x107441e825d065e 0x1a6c12284170842) (w 0x244445e8913122a 0x9b418b890b117e 0x91e48c89170dda 0x91c0c18c510489)))) (q (q (q (w 0x1cec48b8741122a 0x244445e872f1232 0x24142488c431216 0x27fc08682391772) (w 0x144453240a7814e 0x242c0538c5904da 0xa1461d40a79886 0x23fa053c0a711fa)) (q (w 0x172a086c0a7188e 0x31a211cc5c9016a 0x432122c7d30cca 0x1aa459242478e66) (w 0xade2ca85a8854b 0x24141b8831916a1 0x242c26589091772 0x245c05388ff1886))) (q (q (w 0x27fc26b8907048e 0x2b3a168c90f021a 0x242c08689ff0996 0x16543ac42d79886) (w 0xd0c48686250bd6 0x27d43aa82a50e12 0x282172c6a51002 0x2865828089045a)) (q (w 0x245c16480c71105 0xb9e05388ff048e 0x2464195c6cd13cd 0x20b42bd831b0e4e) (w 0xb9c172c2e50faa 0x241c288843f0922 0x27fc265890909ae 0x23fc1238917021a))))) (q (q (q (q (w 0x242c5dc8905014e 0xb9e16b82d11886 0xb9c47e82c505c9 0x10fc28882d105ae) (w 0x132c26b8909120e 0x23fc1238917021a 0x12445dc8905014e 0x29e621890b13fe)) (q (w 0x122a086c4a91811 0xc5c5a642478892 0x11c2168c0a710ba 0xa4448a42d786e2) (w 0xb9e575857a85cb 0x29e05382e510b9 0x1b642f585950471 0x29c1688b2e85cb))) (q (q (w 0xb462248468814f 0x1ba218dc6cd15d9 0x2a1a1e3c603098e 0x2d4c197447b8692) (w 0xd6423444fd82fa 0x28243884571899a 0x12b62568c648af3 0x28ca31dc4a518c9)) (q (w 0x141c29e878f888a 0x201607384748ffb 0x11a241ec5950d2d 0x228e3588883804e) (w 0x20cc3b58301027d 0x160209fc9f30a9a 0x1ccc4b9490582c2 0x1d041448936920f)))) (q (q (q (w 0x243e3938976921b 0x15ea488c51308b5 0x124c2a2851302ca 0x2826142891c93ff) (w 0x29962a381571465 0x10dc2c64a7b81d6 0x2bae1458936959f 0x1722578c6dd17d9)) (q (w 0x1b743238b058706 0xb144048b1a8c8f 0x2c6e19c833704be 0x10962ae84250b19) (w 0x30ca592c6e117c1 0xb2458b4b2f8dba 0x2d46370848a969f 0xaa25a9c2170365))) (q (q (w 0x103424542a98dc2 0x12f42444b658912 0x12a44884bab8db6 0x2ee612d81e69223) (w 0x29521abc35715b1 0x1cfc4b74ad98dda 0x1214020848897c3 0x3ec1c7848697db)) (q (w 0x302609c8c4a871f 0x1b6c22484bd17d9 0x30ce34286e8985b 0x123a61dc0370915) (w 0xfc2454c4381f6 0x25cc56c8936988f 0x1f2441887330e82 0xcdc19a854515f6)))))) (q (q (q (q (q (w 0x2bee4ac890f921e 0xcdc19a849f1009 0x151456c4c4b8daa 0x316626f8a7298a3) (w 0x24043a08287126d 0x31ce02c81e698cb 0x112425d86b70a5d 0x31f650b832e8a5f)) (q (w 0xda463fc4270789 0x25942ea89609903 0x79c0f481c90356 0x240448e805904b2) (w 0x1b9414782850ba6 0x19f2480c8110d92 0x1584072496184be 0x10b41aa83bc92cb))) (q (q (w 0x32163a28aea9907 0x7a40f2824303a1 0x123454d8010990f 0x16c07b83891906) (w 0x320e2ca85ac9537 0xf0a644c6ed1635 0xe1c2e84c8b80e2 0x32145f04c8d8dc2)) (q (w 0x32162fc86e897c3 0x31c2647c4510551 0x144458d4c71898e 0x24dc4b986cf0dda) (w 0x1c9c3a0873312ee 0x2c6e3558be112ba 0x24dc4bb86cf1911 0x2472644c7410e4e)))) (q (q (q (w 0x255258dcc711636 0x2c6e3048b1b0f16 0x2b8462580cf10c5 0xc6456c8955105e) (w 0x247439389770a8a 0x2f844ae833504fe 0x241e4838b1b12b2 0x241e4838741126d)) (q (w 0x222249bc60b18c9 0x144428c89550192 0xae448e86a71912 0x24dc5f0895d0db6) (w 0x243a49bc73312e6 0x257449b89590936 0x241e483895117c2 0x241c24884cb15f5))) (q (q (w 0x2aa483cbe112ba 0x218a03ec43500fa 0x25ba483c907121a 0xeea486c9070522) (w 0xe0421385ff06b2 0x16c20383bc921f 0x15ea49bc0f7090e 0xe5c24249518a8e)) (q (w 0x25bc1458bda92b3 0x7240f24977920e 0x1164400890095f7 0x32c4aa8331094e) (w 0xccc19b80cf0176 0x2f844ae89730d36 0x2434431890712de 0x257406388890a32))))) (q (q (q (q (w 0x2434431897317c2 0x2824483896f15d6 0x306a431c90712de 0x25dc43148898c1a) (w 0xb461ac82d090c7 0x169a480c44f0911 0x1a1434885ad16a6 0x243602d8114920f)) (q (w 0x16aa4aac69f1891 0x1c41e2495d8c62 0xf3e1e7857292e7 0x452325c64b0b51) (w 0x282626d897780e2 0x16b2575c6310b51 0xc34090446588ca 0x2ec06587e08243))) (q (q (w 0x12241c88c269637 0x9ca5edc6e1090e 0x29725f0c1ab04ca 0x1b742e44a5d8482) (w 0xdc40ea83a69893 0xbfc53741d59696 0x1bb44fd4c4b85fa 0x30a2632c6a50a22)) (q (w 0x1d52638c5110dda 0xacc0964c898a22 0xb4635d82d08567 0x30d636f844f1869) (w 0x2ad2159c2b3028d 0x2fe255ac6ed059a 0xb2c3814c918efe 0x10840ad857e8597)))) (q (q (q (w 0x292e2948a4a9927 0x171a64ac72711f1 0xb2457a45c7887e 0x15342bd4c978a32) (w 0x326e1b885be9933 0x63464ec3490b41 0x32c3d74c9f8326 0x2e22650c0bb0f5f)) (q (w 0x291c2394ca3870e 0x329614788bc948f 0x329e12c86191941 0x2352654c29110b1) (w 0x21642538cab819e 0x2e0a656c6e50522 0xe8a5c1c1ab0c0e 0x1ccc47843e987d2))) (q (q (w 0x32be39d88c50516 0xd8a64ac6cf1929 0x182c37443f387e6 0x216445e84cb1963) (w 0x1b6c3598289050e 0x32d63a088c49967 0xa2442c4cb39966 0x1a9421f867c996f)) (q (w 0x1c3a65cc1930322 0x32aa65dc6ed0a8a 0x29544168cb99972 0x1c9c47c86ed0a8a) (w 0x237465988d9192a 0x32dc65788f50e7e 0xa2c47848f9996a 0x20444aa4c9591f2))))))) (q (q (q (q (q (q (w 0x32ce1a485df161a 0x23c265bc3911941 0xd8a65ec8f9051e 0x32fe2d485ad0c5e) (w 0x17bc2ca81ab0196 0x235464f88e10d7a 0x23d447c88f10d36 0x20444f7839b195e)) (q (w 0x327e65e88bd019e 0x1ebe07b80f10f5d 0x1b2464f89551955 0x328264fc8f911e2) (w 0x23845c48cab8392 0x32f445e8c9f0bbe 0x2e2665b88f911e2 0x234426487af0551))) (q (q (w 0x10440084b899712 0x3dc02d84871502 0x1b8447585c91942 0x13245c4844f0d22) (w 0x1f6a208c5f3070e 0x12ac4aa88111002 0x23c436480c710fe 0x327e65788f511f2)) (q (w 0x9640d58cab03c1 0x327c2e985e5117a 0x23442558cb311c2 0x235443f851f0822) (w 0x2e2421e8449018e 0x23c43648caf11ea 0x104664a88c511f2 0x18c41eb8be10405)))) (q (q (q (w 0x6ac0f085a9038e 0x22f412c86bd0b2a 0x174c2ef85e511c2 0x23e447888eb0316) (w 0x16025c4cc95118a 0x10446544c9f8842 0x2162208c8f911e2 0x125c25188d5019e)) (q (w 0x2312655c8f911e2 0x21fa653cc95194e 0x33c06388d5102a 0x23e44788caf11ea) (w 0x2e2437288111002 0x23d434d86c90942 0x216420888d9195e 0x104647c88f10522))) (q (q (w 0x216240ac17918f9 0x10444688291194e 0x23e4478828f117a 0x1af41698be08823) (w 0x234602c8ca090ff 0x297430081e91952 0x23ac0c581ab10fe 0x325446288f911e2)) (q (w 0x62e47c88f1194a 0x23ae47c829111e1 0x23d434d86c91959 0x62c47085d5195e) (w 0x23e4478841111ca 0x175465586e49713 0x1044472818b11c2 0x23e4478869b0d92))))) (q (q (q (q (w 0x45263eccaf11ea 0x2e2446e81850f5e 0x23ac42c8c95118a 0x23842ea86e50922) (w 0x1b2420888e50316 0x23d447c88f10d36 0x234463e88d9195e 0x23e4478828f117a)) (q (w 0x19f23d7c8eb10b2 0x1e643bc86ef0882 0x33c46a834906f6 0x2324000819108d6) (w 0x189c475885911d2 0x20444f785a1178a 0x32bc47a869b031a 0x1fb42df85bd07fe))) (q (q (w 0x1b240c987af101e 0x23940c588e10baa 0x63c47c88f10822 0x1bbc3ff863c8003) (w 0x23a446481eb0dda 0x20444f78bc50c4e 0xffc65788f50d36 0x203c3f685bf0b7a)) (q (w 0x175436481930f5e 0x1044472818b11c2 0x32e40c788f911e2 0x1ebc408800111b2) (w 0x23c436488eb10b2 0x665788f511f2 0x62e12c85f503cd 0x23c400082851181)))) (q (q (q (w 0x1b642f88ab2831b 0x6460d685aa831f 0x23020c9c259065d 0x665a800104fe) (w 0x2aea0f5c0f1191d 0x40c6437b8c6a 0x63619c85928003 0x2eaa19cc3390f59)) (q (w 0x13044b244118892 0x19f60678b1a8b27 0x7aa168c4bb05a1 0x136c46541eb8992) (w 0x1ebe2ea8ba08f5b 0x8e23ffc5d517dd 0x1aec2b842398db2 0x109626084248ae3))) (q (q (w 0x2f8242cc4bb121d 0x1b3c5de48bd8d7a 0x82635182089183 0x2faa462c51b13d9) (w 0x3463b48c98966 0x23462598c3c9197 0x2a6a402c6d51009 0x1af45c148d58992)) (q (w 0x23763538ab491b3 0x8422e3c4950b8d 0x1a943aa4211800a 0x1f9635287e48eab) (w 0x2afa470c6c715c5 0x19a440948e58d36 0x23a63338b6c9027 0x1ea2475c54518d5)))))) (q (q (q (q (q (w 0x5c403c48f182c2 0x1c5e28d871680f3 0x32ca47ac6cd148d 0x1a242e848f98956) (w 0x1b3465d45cd8b9a 0x171e35485c68ba3 0x1f92108c05d0421 0x1a7c47047e58a36)) (q (w 0x23c625488f091c3 0x306a487c6a718b5 0x25c24b2c3c1004e 0x319a4f6c91500ba) (w 0xce44044a4796f2 0xdc407482790ea2 0x11bc239832b06e6 0x1b3c43189f1141a))) (q (q (w 0xd241a58b430002 0xce621f84950d4a 0xa9c17f820d1921 0x1c04381836d06e2) (w 0x11bc195870f17ba 0x2a344f88a0d104a 0x1b3c19c84590f6a 0x421f84950d4a)) (q (w 0xd2450584588673 0x1682505c43f092a 0x1fb43d087e903aa 0x10fc15287b50f76) (w 0x7563548591092a 0x1f6a501c0e71405 0x19ec3818a9b9652 0x272255ac6a50cea)))) (q (q (q (w 0x16ea55dc6c70da2 0x2afe2c885bb86e2 0x19b42558a9912a9 0xf02336c6770cce) (w 0x14e42c04a998be6 0xa4443d45398dca 0x3400280dc95c7 0x1de43e785589637)) (q (w 0x1b441b884748ab3 0x1b7c227848e8f9f 0x53c0b7812c96db 0x1ee422c4b79829a) (w 0x1ee64fa88010a36 0x14e25c1c80108b9 0x9640ef4b898842 0x15342a389ac9743))) (q (q (w 0x22bc2a288ba9757 0x192438e4bab9756 0x1b2436a89a88c93 0x15541808aa6977b) (w 0x1cbc4dd4aa781d6 0x15541808a24978b 0x20e40b1887c97bb 0x55c0ad88369073)) (q (w 0xa3c05348399072 0x2c00a883a97c3 0x1c0a5f5c84d0022 0x10c2434bef858e) (w 0xdc2434c3d807e 0xe1c3bb4c5b8066 0x25dc0534c678dc2 0x462635c4db173e))))) (q (q (q (q (w 0x45ab41198002 0xe000800296af 0x1d42524c0011491 0x43a547518002) (w 0x1d3e000874e8e97 0x20a3bec0010ef9 0x43bf40838002 0x1dee000877a8eff)) (q (w 0x88a0f7c00103dd 0x453742238002 0x38600080e094df 0x26a2000c0011895) (w 0x12fc4d44c4b8e66 0x135c4354c7790ee 0x21a263bcc77097a 0x29a63ec98d0996))) (q (q (w 0x3144b84c8f8c16 0x17fc3db4c918172 0x1b8c63b8c7c992b 0x3286066833c98fb) (w 0x3296307807103d1 0x329e4c4842110a1 0x308a654c06b0229 0x11ea282c53d0a0a)) (q (w 0x1b644e6447b8b22 0x444324cab8dae 0x32b64da80150016 0xf22657cb831059) (w 0xdb41d14cb38ea2 0x5946064cb58832 0x7c1338820981b 0x1a8c2e24cb784e6)))) (q (q (q (w 0x76e0cb81da8b8b 0x316c51e4cb98b9a 0x27aa61ec0f7187a 0xe442e74cbb8932) (w 0x292265ec6e10392 0xd2c29c845d0832 0x14f42314cc1868a 0x12ac4c64cc38a86)) (q (w 0x32ca477c8ef12fa 0x9c1b14cc5868a 0x33262f485ca998f 0xdf25bbcb771225) (w 0x310a1bec4630f2e 0x294448947978722 0x8040fe85db0baa 0x1bb42a283389887))) (q (q (w 0x332e05681148673 0x2d5a666c285125d 0x333e38889e70aa2 0x1e42668c74116ed) (w 0x334e665811501ee 0xf1e36d86af078d 0x1b6c616844912b1 0x335605e879092b3)) (q (w 0x2742668c25919a1 0x1bb43804cd78522 0x2fe63bf8bf899b3 0x261266dc72f13b1) (w 0x32c3c84cdd964a 0xf45bc4cdf8176 0x29a01ec00d0082 0x1cfc4da4b79973e)))))))) (q (q (q (q (q (q (q (w 0x2bf43768b9099c3 0xfc5b54afd857a 0x2e46145894896d7 0x8e46704ce399a2) (w 0xcf2672c6210c3e 0x2742673c027015e 0x25246728ce98516 0x17c46744ce599a2)) (q (w 0x3396668894919ca 0x7f44df8a510b51 0x33ae310861d0402 0x1acc676c27f125d) (w 0x33560668cd499df 0x26fe4df86bd19d5 0x29ba675c26704e5 0x1c9c4e84cf18452))) (q (q (w 0x1ccc4ea4cf399c6 0x269c4c283710632 0x2acc26584df132e 0x33444a48ce5138e) (w 0x33de144887499eb 0x2744668894919ea 0x1b9c67989d919c6 0x33da67acce313a2)) (q (w 0x252467a89b509ba 0x33d667189d119a2 0x334467bc2891291 0x25240678cec99f3) (w 0x33bc4a44cfb99a2 0x9fc4a44cef99a2 0x31c1764cfd99a2 0x2ad46024cff84e6)))) (q (q (q (w 0x226416487db0a3e 0x25244ea86ed018e 0x33944e386cb19a2 0x16443548733087e) (w 0x269c67e892f137e 0x265c67786e90db6 0x33d467c887519f6 0x338c4e88ce5138e)) (q (w 0x338255accf313b2 0x269c67d89970926 0x124435986e90db6 0x301667189d1156a) (w 0x301443a849f19c1 0x1acc37486db134e 0x2ad42488ce313a2 0x2ad467e892e956b))) (q (q (w 0x30161438948956b 0x2ad655a8cd11226 0x2dc25aec37116b9 0x30121bcc37901da) (w 0x182c4e84b7199a2 0x2ad45b8891319c6 0x2dc607a8486956b 0x334633f868d04e5)) (q (w 0x311a671c0430731 0x1fb45ae4c478086 0x124c2bd4b5d93e2 0x17740ea4ce58a22) (w 0x2d6e36d8b5a83ab 0x33be3e98a0d15b1 0x33c4cb85110aee 0x198420b89d51292))))) (q (q (q (q (w 0x187c55a87410e66 0x2d6c4d385450c3a 0x33ce39389d90d66 0x124c67ac0cf132d) (w 0x1acc5ad89a719e6 0x33843a0894919da 0x21d43a08cf699c3 0x14c6694ce199c2)) (q (w 0x60c05d80cb0f22 0x278c33b85ba8f23 0x17444178ae10fe2 0x2262669c6cb0a8a) (w 0x15142bb4ced8a32 0x11a4064853699e7 0x3384305891299ef 0x33843a08c0499c3))) (q (q (w 0x2ca659482a4980b 0x301466b4ce18e02 0x26fc489487590ea 0x335e28888f8937f) (w 0xaf416f8ced1561 0x1c3a676cc0513a2 0x163267cc5490c6e 0x12e629585610972)) (q (w 0xeaa295c1ef0ff1 0x111c3a5404f809e 0x2d1e28c8b468ff3 0x1ee2287c50f0b01) (w 0x6e464d47b9887e 0x45402c8cde9937 0x2e444e84cfb90ea 0x26d43a28b91980a)))) (q (q (q (w 0x33f603888ec936b 0x3406602828513a1 0x27442f285df137d 0x24ba4dfc5d3180a) (w 0x33b45b34d019a02 0x30144e88ab5144a 0x1cec4ea4ced936a 0x33d2676c17919da)) (q (w 0x33b44a44cf596e6 0x21d4142828b125e 0x151460289d1093a 0x24ba676c9b513b2) (w 0x22dc14280eb19ea 0x27444ec854519da 0x24be4da8875180a 0x24be497872f1721))) (q (q (w 0x16f21bcc1c106f1 0x2dda112c2250452 0x58c5a24b77980a 0x31c4cb889919db) (w 0x13243c8884d019e 0x21d44da8c0513a2 0x144c31d8a508f23 0x31c089889903be)) (q (w 0x21d455a820103fa 0x2d1444c4a51936a 0x30144e881510302 0x213267ac9b510ea) (w 0x2045a28ba702c6 0x31c66f8a511132 0x1e444c28cfb0196 0x274455a83d103ee)))))) (q (q (q (q (q (w 0x33d449789a7180a 0x21d44da80cf132e 0x1e4407b8cde8f23 0x204440b8801148a) (w 0x265c34f84a70dca 0x27443648b77019e 0x269c4da8875180a 0x27446668b91125e)) (q (w 0x30146744791980a 0x2d1630081b6909b 0x25da66accd510e9 0xd243d54ce98992) (w 0x187c3118bce8f57 0x1e4429d892f134e 0x22dc0bc832e8c47 0x188c4ec854d15fa))) (q (q (w 0x1e444da8ab503fa 0x21d460289d10d3e 0x27641888622979f 0x8040fe88b70a9a) (w 0x21d2188c791136a 0x30144e88ccd018e 0x2e9c0a388388c47 0x26145288cc10076)) (q (w 0x25a43098ce919f6 0x14ec49789a7156a 0x144c22d8b770f22 0x1b9440888011132) (w 0x2744253869f0d92 0x337c01589b5180a 0x7dc1e880cb0102 0x80443a80bb025a)))) (q (q (q (w 0xc520fbc62307b6 0x7dc0bc8111140a 0x8040fe845d087a 0x14ec49789a710ea) (w 0x2f3c40085130f22 0x1b24372881113ea 0x30144e884a70d3e 0x2e443118899136a)) (q (w 0x286418941f79a02 0x22dc66a8059007a 0x121c50289d90a9a 0x7dc4cb8449097e) (w 0xf6c10081fd16ee 0x24bc4d389b510ea 0x336a01ec7910a76 0x26d43c888b70a9a))) (q (q (w 0x21d401e80f50622 0x15da01ec92f134e 0x14440fbc5451842 0x1cec39789d513b2) (w 0x187430f8661082e 0x1a7c01e85d3156a 0x30144e889b5094e 0x21344a489a7087e)) (q (w 0x179466e89c68403 0x2744310861f0bb6 0xc4601e85d3180a 0x271c6218b1b03a1) (w 0x1c459281e703d2 0x2ad431081fd0c3e 0xf42e98c0513a2 0x7f643a83111226))))) (q (q (q (q (w 0x7f44c289bf1999 0x115c01e82010c46 0x333201ecc0513a2 0xf44cb8875019e) (w 0x30aa01ecc0513a2 0x7f62a9846f07fe 0x2a420780870731 0xa8c0534201877e)) (q (w 0x1bb43dc83c88623 0xeea189c54f0aa6 0x32ca18ac5f3086e 0x22721e8c34b06da) (w 0x1cec49943db8e76 0x11230ec91b0c27 0xa9c389461f810e 0x165462446218dea))) (q (q (w 0x632311c5e90c7e 0x6361b683710f4a 0x1e4631685ff0b55 0xf461a2837307a1) (w 0x1ee639c873b1281 0x250241cc73d1375 0x253a426c7250e46 0x11d241cc84d1072)) (q (w 0x18fc664484d81d2 0x169a43ac6dd0b2a 0x21d449548998bd2 0x226245bc929126a) (w 0xf418248998b2a 0x80e01e8202860b 0x762489c03d142d 0xf41eb41d9807a)))) (q (q (q (w 0xb5601e82d487af 0x2a175c03d05d5 0xf4008400b807a 0x5601e80148023) (w 0x303a497c03d165d 0xf45fb4949807a 0x235601e88d492d3 0x297227ec03d09f9)) (q (w 0xf440a4985807a 0x265e01e8cb8902b 0x202201ec03d03b5 0x2f244e941db84c2) (w 0x23ec43a88e6934f 0x76a4dac19711c6 0x61444941db8de2 0x144447046f18302))) (q (q (w 0x271e005888a937f 0x1e324e8c2f50ef9 0x2ec3fb41ef83de 0x54008881a8f1b) (w 0xa1442f49d58016 0x200415249d98522 0x2946142891a942f 0x2d8a52ec2851265)) (q (w 0x271a55ac0710c1a 0x2baa4e3c0150022 0x69c4ae4aeb834e 0xa44430495d8c02) (w 0x13ac5e98558965f 0x1940f444eb8ce2 0x5e452b455986c6 0x20540d381e894af))))))) (q (q (q (q (q (q (w 0x2e46187820296ef 0x3cc04782b30299 0x994322871c8567 0x17bc64146458d1e) (w 0x2e9e26d8cfc8e3b 0x2ad21b9c37308e9 0x16442d04ab589b6 0x1b7418786489793)) (q (w 0xdce0768372861f 0x1c84324c29110f1 0x25325e7c8e10a22 0xa2c5974bd38516) (w 0x1c84063889c97ef 0x2f3c47085130a22 0x30161458860979f 0x1cbc607c28b1281))) (q (q (w 0x6ac38e4bcf979e 0xd0c58e8c438d7a 0x2f3e3968bce9893 0x1cc4641c28b1235) (w 0x2f3c4708511124e 0x24cc3928c829967 0x246a5e7cbcf1966 0xa6c4364cb38542)) (q (w 0x2e406288649973 0x90c12782029983 0x295c0b788a69993 0x29344bb893a999b) (w 0x2f3e1428bce99ab 0x14444dd8745129d 0x336e1458bcf11c2 0x24d266ecbcf15c5)))) (q (q (q (w 0x144c44f8285018e 0x337666e8bcf11c2 0x336c4ef828b1071 0xf0241cccdd179e) (w 0x31c52e4bcf8c1a 0x336e063888694bb 0x33762b3856f1781 0x1160e2808d0089)) (q (w 0x224a5cecc491739 0x33d628f8cdf818e 0x208267dc21f063d 0x33f642a80bf01a2) (w 0x28523d3c6ef0f4d 0xd0c4ae4d0189b6 0x34165d3893a9a07 0xa44430873b10f1))) (q (q (w 0x1d144364d07937e 0x341e5978d070522 0x222a684c29110bd 0x16e41be4d0b815a) (w 0x3a413c83d11012 0x1c3c199803107fe 0x27c4506845f08de 0x203c28d850b1002)) (q (w 0x1b944708b731022 0x1a7c21f86ed144a 0x9e641c84970d8e 0x98c23a818d1011) (w 0xd2c1a4875101d2 0x3cc22f8a3114c2 0xc4c4f8802b00b2 0x146c00b887d1002))))) (q (q (q (q (w 0x2ec0658811101e 0x2a8c37288e1018e 0x1b1c34f843f0dda 0x15542a28863092e) (w 0x7a20c6c8390a9e 0x6ac43f8607130a 0x15143dc89b88627 0x2f843a2818d1072)) (q (w 0x3a43e7418d9a0e 0xd2c6248751128a 0x20044f883c908be 0x2384408880f0a3a) (w 0x1b1c34f843f0dca 0x20e42a9854f092e 0xac0798cd50736 0x2ec06588870fee))) (q (q (w 0x2504453817b018e 0x341c4318be1031a 0x63641c85550a8a 0x151449387451235) (w 0x255a0c6c18d1072 0x144c4078a5713e2 0x1b1c34f88e10dca 0x3ac5b9451b892e)) (q (w 0x341c28d8a2f0a3b 0x31c1ed451b831a 0xf6e47089bf0a26 0xf6e1ed89b90f72) (w 0x136c4c480e907a1 0x202c2868059022a 0x11bc06f8863113a 0x203c40089f108be)))) (q (q (q (w 0x1b945b988e11022 0x125c363869f087e 0x77a1e8c3db0e7a 0xf421edc1c500b2) (w 0x31c05d80cb04f2 0x6346838be10a36 0x23842898cda87a3 0x1474453450d9282)) (q (w 0x634683850d02f6 0xe6c5ce451b87a2 0x27c466a845f08de 0x204440780df1002) (w 0x1a7c21f86e516e6 0x14342ba84970d8e 0x341c5f083d10a36 0x2d140f343d1831a))) (q (q (w 0x9e430e450d83be 0x70a0c6c3d1031a 0xd2c66241c3844e 0xbac11781de844f) (w 0x7242f781e484f3 0x146e0388d0087a3 0x2e5a0c6c28b0319 0x2ad449d451d8e8a)) (q (w 0xf8e1f183a28aa7 0x251a0c6c2850319 0x151417c89b30e8a 0x203c506870f0e22) (w 0x185c30d86c70dca 0x16e60c684970d3e 0x1c0428887311365 0x251c5ef861b0c2a)))))) (q (q (q (q (q (w 0x1b9440889f50516 0x275c24b86c70d3e 0x32c20c6c18d0b72 0x8340f745b989c6) (w 0x144c610461b8452 0x9e23a8c43f13fe 0xb245a4427984e2 0x19442e647b98dda)) (q (w 0x238626f89769073 0x255e338858f1611 0x2c5a4bbc28910ed 0x26ce164851f1652) (w 0x26fe0c680c712ed 0x10fc4df87b91135 0x3cc4b84a57831a 0x1d144a54a6181de))) (q (q (w 0x2bb255aca571547 0x26da5a2c5450a22 0x2ef406f8b45156a 0x172a55ac18d08d6) (w 0x1d144db4b498c86 0x21dc0738b4516e7 0x252c2358bbd018e 0x2d9a5cbc18d14ae)) (q (w 0x1141958afd04b2 0x2a341b58a0d104a 0x2df43c189710f6a 0x5e403880bb0196) (w 0xce4073898710ee 0x1d144db8545168a 0x252c5cb889b0a3e 0x1f0445c8ab514ae)))) (q (q (q (w 0x11ac5de818d087e 0x2ad639689dc94af 0x28ac0904b97831a 0x295c5cb41218406) (w 0x2e76397894a972f 0x27aa5efc16b193d 0x28ca610c0eb0a8e 0x482624c54702ba)) (q (w 0x5cc197824b0482 0x3122090c2df0616 0x151c576424b81d6 0x252c09088b901d6) (w 0x2e5c4db8511137e 0x27742358bbd11e6 0x2982090c18d14ae 0x26fe43b830b8196))) (q (q (w 0x24bc17a8cfb1391 0x14ec29e841714de 0x32d46068581179a 0x1e743ea87ef104a) (w 0x189431486270f26 0xa942e28b0d151a 0x634479843f0692 0x171616481650a3e)) (q (w 0xb2454dca9b0e11 0x30ba624c51f087e 0x1d2438187670ce2 0x2a342c087e9104a) (w 0x2c3422c87d50f76 0x1d9e16481650a3e 0x29bc17a823d063d 0x1f743e9879503b6))))) (q (q (q (q (w 0x105c21c8581109e 0x16fc0df8a6e985f 0x1f1c4fa87f3179a 0x27241b584750f86) (w 0x1664617892f077e 0x18343b887670686 0x189431486271986 0x1ff429d85431892)) (q (w 0x23cc0e9843f1466 0x1c416481650a3e 0x2e5c4db85c5130e 0x2ef452b89dd1136) (w 0x4844bb886308d6 0xd443b34599831a 0x189c66187710e96 0x150c29e843f0c52))) (q (q (w 0xb2428f843f1536 0x1f544008b7c86a3 0x74c21f835119ca 0x2e5c4db85c502ca) (w 0x2ef452b89dd1136 0x4844bb886308d6 0x6342cc80ed01d2 0xd4463a88b886a3)) (q (w 0x11ac5de843f02ca 0x26dc090889b0a3e 0x22e2090c18d172e 0x4845ce435194f6) (w 0x4860c68a5713ba 0x16664c389bf0a35 0x276c0c68739136d 0x1ce44ed45c5831a)))) (q (q (q (w 0x166608085988ecf 0x2ec06582b312e1 0x1f1e39089dc8567 0x23323f9c05912e1) (w 0x1d443e345678ace 0x25dc0c680c71136 0x17160c689db0b8a 0xaee2aa82bb171d)) (q (w 0x276c2aac73b1295 0x63409085c5125f 0x171601a89708243 0x27241b88ba7130d) (w 0x7941e884750086 0x25c43da805913e2 0x10fc30080cb16fa 0x2ef44e080bb0356))) (q (q (w 0x6344db897708d6 0x89c1f283a2937f 0x1bbc2dd840109d6 0xdc438187090ce2) (w 0x27241b8846f0592 0x1fb43d0882507a2 0x147c3dc805913e2 0x25c43da87bb151a)) (q (w 0x31c0658b7d1136 0x22e443b85990176 0x3ac07380e901da 0x218c21f89b7137e) (w 0x27040d5846b177a 0x8ec18f40ed831a 0x180453781e905ea 0x2f3438483eb041e)))))))))) (q (w 0x1e543b488251556 0x25c43df8a8d00b2 0x28cc2a180cb16fa 0x226c16481650ffa) (w 0x14440d580bb018e 0x107c977087e 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,314468809833471633322033012780),(1,1769950938648330244),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(14,7674638256168252850309),(30,1040433780048076967),(34,59848285192545700758487175),(39,812120101089506725772176728089),(43,8560262138234951311495),(49,62871559003799854209179781),(60,4219216619733235869011128433573952),(62,7563957791726800871560),(65,3189150858733424164177580376726053472253952017),(66,9150539889658148102169),(80,415998331756530938785947517062),(83,1376296),(90,1121523314164293729),(91,117660629778485),(112,1787965337627713540),(114,8191327264457543114887),(118,22655293826121113832561953249044779075784231526465),(133,106389051217826615441072201),(134,106390084249006641368006681),(140,2150128559605231334346751075393563),(142,1270082716897075218),(144,337590185196990046623910166544866404376628),(159,38388006895649661806395414),(197,1040437628137422984),(198,66527433515093),(199,136904701550745),(200,8707908163811694420101),(201,869299194304995488),(207,2535603289261842429467073706270749),(209,10773132750418941878276),(217,810742502202318980),(218,1026915284316102788),(219,1026919682631049348),(225,10847185470977632165894),(230,9187586561774139646105),(231,126455515512999),(232,126455515504774),(234,255046176864326375480163336233),(235,130870057112246264401264648),(236,851279847053607069),(237,124826203092717423957786683),(245,1040449724912705683),(247,262462633392378466706752110620),(251,2576153251072722074993999223603280),(254,7748727257969816292311925057536079),(256,315820256148460409418912161102249963167880),(257,102266259734690),(260,14020088501504192159789),(263,12455173744378326029378135412118243713873771301314034450046998),(264,8523422693281852891271),(271,108203214755541699464142895),(272,14093884496544902029359),(273,56494542842846765292224138672584310788),(274,108203214755541699262930991),(275,2150158272886700121074969509773318),(282,1139542110049312935),(283,549707643026093256057979797638),(284,9187550532977523703905),(290,106692389580958586249076818),(291,9076770979996407218326),(293,292183169117072673797705310239),(309,9408947493956987871391),(316,626455393059973521956687593608),(338,102762421323925919114084425),(340,8523368657784919367830),(343,240188780625143531241661005846),(344,113260906021007),(345,41210571104068828448885010119166992504),(346,7084252354570109820981),(347,9003074085041173471396),(348,1121531562716496053),(349,2576168112699906474076811022295062),(357,114852565098911131373051949),(360,1031445275377049801),(362,869298643609600157),(363,103366958029716727928528918),(369,2352987321590326626475598363672584),(370,1121527164602982497),(371,2576168112700238546999185020272672),(372,14020088509750529646652),(373,1139514621721690274),(386,1148524020670759074),(388,2576153251072795879985242326941728),(389,9150400299513934962808),(391,9408965504507206557855),(392,11275280409),(393,69218419633349396719222920),(394,8523409190730717511876),(396,38388006895679902000398401),(397,314471832295657679477908611094),(405,14093884498192559169598),(408,80273342496835),(412,38388006895682650913808457),(413,887298196832829572),(414,896305396087570564),(415,950348591616016516),(416,124804368744580),(419,107599010100150317097787465),(424,41209272787191045343197629920559382557),(427,8560262140434175819909),(433,954875284611965060),(434,1026932878649892996),(435,1026937276696404100),(436,1026937276964839556),(441,103367511405016791359496199),(444,886468435639809360009666158599),(445,1062977067220328529),(446,2150187984958800258232302042628102),(447,12027736550504854511622),(455,8191327264457945768071),(457,1035945575865450695),(458,963883583378350214),(459,1035941177416278150),(460,1035945575865442438),(466,2109610786955935926285395390889992),(483,136904567349449),(484,15053020595190753755202),(486,923326993851793540),(487,9371954918370355814558),(488,8523427179288220205191),(489,932334193106534532),(491,869298644079460514),(492,986377388634980484),(493,6494042136800291659911),(494,119860593524899),(497,812120101274010197505650245700),(500,812121612837113087063264665670),(505,1067469673342738564),(520,1121518367436087446),(521,131401304367238),(530,8302025743298712903840),(554,7674606730971398152334),(557,1531274456747122756),(561,14610298737421724516418),(562,73753035317191154935177380),(568,12617996333166656798742),(571,9408812373322977894601),(572,9003056068993060610221),(573,2353017036685331622018152701435940),(579,999917878962077846),(582,1013428127551529110),(598,12544240884268099248153),(604,68010010412655666762342557),(620,977347096280104984),(630,3449173),(631,126941712488478997090025498),(638,58337681405932862709162129),(639,16711139392),(642,287231408923037664550891175968),(646,54408155911284314405404804),(647,106389051190801168849281056),(653,8301940149613803806870),(654,15100510272),(661,1643872141999194156),(663,1139528917520589001),(666,1135030266232471708),(668,2454463750953809599533818548191264),(672,106389051204313617334009887),(677,106389051190798420002734111),(681,68009309341783832677384256),(682,139104864895040),(684,4706043976286440924873786215661721),(687,9408852906269715611798),(691,77078171589909150117912696),(696,8449622216635707965641),(700,13245334269154263154750),(707,74357239909522245437104278),(713,1013428127148531847),(716,614086268241384489682369183816),(725,1062977070777794724),(728,113260906135695),(732,5050929131561334444382399388524696),(736,108203546823956623799140390),(737,139654687866976),(738,9150337241971252297848),(739,31133566489239492302766102),(742,1071984270166769830),(744,14093884498193632993367),(777,106114952691764),(780,1040442026653720711),(781,2251617368972795316747496375877660),(782,98964368523316),(783,59847953106111429574983815),(784,14093884494344268259387),(785,140203236565190),(789,1639370194458083372),(797,12544240887017348177993),(798,1648386740299874350),(802,631423777164660392066855305378),(803,9408884439714182586569),(804,138548666663033),(805,9003087595839921340580),(822,4464580494630958309449),(830,99516071067732),(888,869283249036984348),(891,9408947493956786569375),(892,14093884498192089227295),(894,9076811516241478590614),(899,103065206253218178899132484),(906,1720444884026638398),(907,309516445619338753120351690829),(908,139654687866944),(910,9003051565391419875492),(932,262470492148165809933201719312),(933,1787965337157812228),(934,11400650838089365364796),(935,1823994134176776196),(936,314471832406320128971766243357),(937,136901278269492),(938,126035128795223068785541180),(939,12581251484149852373052),(940,9187541525778134745284),(941,3547445),(942,314466089824209518745889587232),(945,3547417),(946,10441334576763365851202),(947,136354542354552),(948,3547421),(949,3547423),(951,3350817),(952,3252517),(953,3350821),(954,3350823),(955,9076811514592278274246),(956,14499618272979467206722),(957,1783483730447679532),(958,1819512527466643500),(959,1842030525603495980),(961,38387674854289324141879366),(962,9408830389920510238877),(963,1026930671908069381),(965,136904768676053),(966,7084364959958655074368),(967,2393564522011669845528404686012438),(968,1139536613296603300),(970,3547457),(971,74357461301979076927676551),(973,3252585),(975,3449161),(977,3514697),(978,14942340130748496445506),(979,126035128804232467466305562),(980,287231408812343685460319797277),(981,881448370657337257603008897060),(982,1040455222470844551),(983,13208413748962578186278),(984,1040453574143418569),(987,8560320698775009566884),(988,314474553190390535588659339293),(990,8412616116498780954676),(992,4686035993059998212127),(994,1121531563521802441),(995,139104864944248),(996,3514711),(997,80273342496875),(998,756685010740740136),(999,103366958002694580072947734),(1000,1026900988382969956),(1004,102763306875727298473566237),(1005,12544348968460132958237),(1007,900800198816596040),(1008,954843394345042004),(1010,126035128849273411341033549),(1011,3449189),(1012,3481957),(1014,3383655),(1016,3449191),(1017,74959636504734939191738488),(1019,864771401797632064),(1020,14647106653327127003140),(1021,269902968788186869195566759980),(1022,309520676712101926535528972310),(1023,13208413752811003355174),(1024,3416405),(1026,12617969311018801217561),(1027,972865490711134341),(1028,124826092412252981700476978),(1029,1134987379439861884),(1030,1143994578694602878),(1033,37783396443447944108728380),(1034,58337607564905675761115289),(1036,963850593599782998),(1037,1035908187637710950),(1039,9335151507164830122148),(1040,684627416702812184),(1044,136902083592256),(1045,8302003217603390636168),(1052,1044962120431968422),(1053,657604719426961424),(1054,75566940623003906559590578),(1057,36574286151890077655572502),(1062,103367511405016791359471635),(1068,1031442526463713481),(1073,67),(1074,1008886589873487968),(1082,140203236565158),(1087,1031430430090764457),(1088,9187509997278986576008),(1089,9003002018649834406021),(1092,564565947730717414970379796612),(1093,810728206269186100),(1100,1099008066954502340),(1105,9187469459386929922181),(1108,711649014467035166),(1115,6641575533349660557364),(1118,1031427681311695017),(1120,1720444884026662943),(1122,15385147562958430838861),(1124,99135754568056224505602065),(1125,75264118746180302954217619),(1126,1117012568181407864),(1127,7969930299079226892424),(1128,12986944728737324933137),(1130,8449622213886123122823),(1132,8707894637619112747177),(1134,14020097521897922011165),(1136,9187383865151929393302),(1138,103065538353158300222816316),(1140,37782916805584029322084412),(1141,4686035998007800537141),(1142,8302007721203017785480),(1143,963886881912594521),(1144,35062427820024499074736153),(1146,945889557857576023181557948438),(1148,4464643546125253124169),(1152,9076798003793396162710),(1153,8486403092793753395252),(1154,106389051208817216625811481),(1155,70126147096801536703266948),(1158,7969898751338826875015),(1159,314474553264218049226603929629),(1160,12544222866020157857817),(1161,869299742987010207),(1167,9371972920119111884869),(1175,136347764326464),(1179,534855084371945943980223701127),(1180,9371972920119112179817),(1188,106115355779234),(1192,106389051208817217095598111),(1193,8412616104406569263134),(1194,13872496543862660702281),(1195,4949482416686290267888764913909845),(1196,616563660990074482535658275016),(1197,4686036011201940070431),(1198,125907236135081),(1199,810733703222796349),(1200,126035018231867610875183157),(1201,125356406153333),(1202,70126110225840184923570312),(1203,8412616116501197168692),(1204,65894390187793823386845316),(1205,9298185943824139755625),(1206,14094388902452215595070),(1208,1116972980930379896),(1209,70125667467947571225632921),(1210,1098981675319574661),(1211,136349643374657),(1212,9003038032051945513128),(1218,869296994543542434),(1227,71939646596761015184359593),(1235,1711506404651393116),(1241,21104030021518613679314231677703168029),(1242,89618654216292),(1251,981897982156111924),(1256,14905446628856175214636),(1258,1035947774888738918),(1260,12080840825),(1264,954873080286290009),(1265,103366958043230825345597513),(1266,1008923978503233625),(1267,14093884498194169839678),(1268,1720444885033271327),(1269,103367511432038939215175702),(1270,74960817064825511073480744),(1271,3416421),(1272,3383639),(1273,1720444885033295903),(1274,3416445),(1275,14056855885013754445856),(1276,13023964333070359560284),(1277,2535603292888878138225496202870816),(1278,309521885785522518650746675232),(1279,106390158035979087915786269),(1280,102265387204763),(1281,35062649212482430412857369),(1282,9408839395470833500310),(1283,9408812373322977501337),(1284,8301940149613870915734),(1285,2353017036080536666313911580565512),(1286,3383679),(1287,3137917),(1288,38388006850642804872568861),(1289,689133764974657566),(1290,8302007698110253547656),(1291,126034243351507530727178313),(1292,7969862721992052097160),(1293,108203214782563847118823494),(1294,8006751685094735937600),(1295,977365239832674376),(1296,977347095474798616),(1297,8006697660041149349940),(1298,38388007003775639510253630),(1299,1720444885033213983),(1300,3121473),(1301,1148555905367113890),(1302,274854729019115366590001463342),(1303,869283249036984350),(1304,65287639638491247896166430),(1305,2393564522011669832017055712542742),(1306,3137889),(1307,14130642861308324216864),(1308,12654988900505743933508),(1309,1117012568382709880),(1310,64987179143083960426365063),(1311,2892117),(1312,73753182891143743537709225),(1313,2393564522011669832017055712854048),(1314,3514721),(1315,1035937876733272169),(1316,262468981064678267941168398340),(1317,73752777004220180550230217),(1318,8006751703237483102272),(1319,12544222869869724082244),(1320,105565196853312),(1321,8191327264457543041159),(1322,1720444884831944769),(1324,84118277095452),(1325,725165861937512478),(1326,1134993428028817529),(1327,8006697660043565269044),(1328,9150301217023463555192),(1329,136905774579798),(1330,2393564521407059343750799619760150),(1331,900804043751358516),(1332,9297861642867715055701),(1333,1116976828281159732),(1334,1143998426448035892),(1335,262470492037476332793191841836),(1336,959376134184910982),(1337,9187586568370605596841),(1338,7933005284632488460420),(1339,954862087519297668),(1340,8560185559446818193543),(1341,292183169117072673797705031709),(1342,139654620700759),(1343,314474552489441286233616810015),(1344,8560262140434176327816),(1345,977365239832690760),(1346,1121531562716602584),(1347,2353017036080758031746395856732196),(1348,287231408959931151598462992416),(1349,74356907868128918866485383),(1350,3514709),(1351,9297843613625530097688),(1352,6641553030194527731764),(1353,1044941227764777096),(1354,127554691555464),(1355,3449209),(1356,8523368650087532626056),(1358,14093884494344469831742),(1359,8560329678483520290951),(1360,9335097462319832473764),(1361,136354542321728),(1362,8560158544446727987336),(1363,115465033918165533286129695),(1364,968358042658701342),(1365,85838345315539250143535116),(1366,1044941227764793480),(1367,905329639316308104),(1368,38388007003775639376035900),(1369,1121531562716471449),(1370,136354542370936),(1371,74357239914028594649227462),(1372,881516070503235678486194102308),(1373,136354877857879),(1374,7822320306140880773172),(1375,886400735498763035597402202185),(1376,136899399237656),(1377,7822320290747717984280),(1378,136903425425472),(1379,309521885637935051961304080413),(1380,136902620020800),(1381,10330856773201741160456),(1382,9187586568371679338649),(1383,8302034753247350694048),(1384,12618144956902162473030),(1385,139654687866933),(1386,74357940935341590908985522),(1387,2535603292888287698282355087507488),(1388,1720444885033271361),(1389,38388006895682650980876319),(1390,1121531562716471497),(1391,136899399221272),(1392,3449175),(1393,139648178307193),(1394,309521886338902319565160202300),(1395,2109610786955935926285395525107720),(1396,107600485893721058859302980),(1397,9003056068993060544681),(1398,292188911588520834529724375062),(1399,102762974748766128537485341),(1400,1148555359436914878),(1401,15385147574505182036028),(1402,2535603292888472296343975930331168),(1403,2535603292888472287334577115463712),(1404,3547447),(1405,8560329674634894049415),(1406,7707793551371222399728139849343005),(1407,628940642424295230179183345806),(1408,136899398639640),(1409,136901278498840),(1410,74357719601440902302261449),(1411,136899801382942),(1412,40546159957512829663711936759556931669),(1413,109413085282471),(1414,1878051628054650948),(1415,1896066026564132932),(1416,105563317149720),(1417,136903425753172),(1418,102762273731957281459183645),(1419,14020097521899197399100),(1420,2535588435190149223542019976560672),(1421,116560313417863),(1422,8412616123095850721344),(1423,12617996333166656921670),(1424,12654903335411828588576),(1425,12544240882069076066372),(1426,8781695141208057897161),(1427,12987449133546133454880),(1428,115153910974975868154822729),(1429,940937193163764738970788470844),(1430,9187586568371478134985),(1431,105563317805120),(1432,12886376473),(1433,136901278285876),(1434,37783433354950490037330002),(1435,8560320698775009263749),(1436,864776896871931929),(1437,7121298999746992791697),(1438,138555176222784),(1439,16711122969),(1440,6896643234174050055772321373397074),(1441,15200639584876886663250),(1442,2576175540341175249064235169914902),(1443,106390084249006641569308697),(1444,9076843046387410395302),(1445,13208332683068834390054),(1446,12886278169),(1447,114852638899398225093468189),(1448,8523368657784919343254),(1449,1067452079008948356),(1450,38388006895679902000398389),(1451,314470321470415540720478142508),(1452,136901277679641),(1453,1121530463204860057),(1454,8376927351593283010995480424947750),(1455,138555176222773),(1456,7969709596305985249416),(1457,8560302678878136598664),(1458,9076770979996205965462),(1459,869298093987987519),(1460,116561118134325),(1461,972869339471618183),(1462,9408839397120100843670),(1463,136904701681880),(1464,8191327264457341788313),(1465,136352394838112),(1466,954871433368109202),(1467,38552257027463477718431273704848826504),(1468,1843368),(1469,138552693170293),(1470,6896633338210592097022870706364498),(1471,12581242475301330321500),(1472,124807187701924),(1473,15385107025613982179410),(1474,9408911461862038323366),(1475,8302021240249378193558),(1476,20106967047813608239381041546313072657),(1477,812120101089506725772176728081),(1478,62870636594538024132477063),(1480,9408699767386824523935),(1481,9298023808193663434908),(1482,108203214782563847118823462),(1484,136352327270441),(1485,16644571177),(1486,140204376522816),(1487,1843241),(1488,869287647956467848),(1489,2576175540340474259280834415018016),(1490,106390158035981287140098077),(1491,1013420430365892761),(1492,136349643374633),(1493,1144031963700273247),(1494,9076870068535266418886),(1495,846786653983331405525146026057),(1496,16644472873),(1497,14093884498194169970750),(1498,9298185943824139460677),(1499,106390158035981287140532256),(1500,1044928033423761544),(1501,887303695062114436),(1502,16644751479),(1503,9150589481488032718968),(1504,981897982156210240),(1505,62871559003799854343397511),(1506,123158255353952),(1507,106390084249003342833516576),(1508,107598678058758090038738980),(1509,14020088509750529458235),(1510,14020088509750529450013),(1511,7969898772232433639560),(1512,9150553421901131186296),(1513,138551351017593),(1514,14020088509750529499195),(1515,108203214755541699463929863),(1516,107598678076773038438522948),(1517,69823657410009289765077124),(1518,38388007003775639107592223),(1519,106389051208817216156344337),(1520,1376377),(1521,1148544913740849353),(1522,8560194582591139094664),(1523,812120101089506725772310945817),(1524,108312969494662),(1525,981897982155816976),(1526,9076798002144061571207),(1527,114852565098911131373150253),(1528,9298118379385845235836),(1529,62871263855894124295159943),(1530,1040449725315408017),(1531,12886147193),(1532,33551602663459632861003820),(1533,940872213290279995358088757317),(1534,2576175539736011349473519827648544),(1535,122408425186410819356295234),(1536,119688342092277903713206338),(1537,1720444884832075838),(1538,105563317805080),(1539,15237582630764162039870),(1540,981888633421389970),(1541,106389051190801168647585809),(1542,106390084249006641569603613),(1543,123158188204128),(1544,134153036538019),(1545,7822068058931142991945),(1546,609136625549340423124380074134),(1547,117110136160284),(1548,70125667467949770584162437),(1549,574473094970082794893887996036),(1550,1589821251902939204),(1551,8560262142083443769477),(1552,103367511445549738097287199),(1553,287231409033736143941413781536),(1554,65289669010057028514799751),(1555,968389929234120836),(1556,2576168112700718175857000131002400),(1557,14093884498194169970782),(1558,1121518367436087431),(1560,1117002665260949529),(1561,1121531562716496083),(1562,1148538315999994054),(1563,12544240884268300673029),(1564,13909281932424078098464),(1565,74356907868128915443753095),(1566,67103352950436192794558599),(1567,2454458795566616722231602266636319),(1568,2495028564418346339810553052266518),(1569,1040457421158785193),(1570,113643491687329514750935113),(1571,9076770979996205637767),(1573,139102583193686),(1574,1035941177416278153),(1575,4990042282926429514369593045598345),(1576,14093884498192760496193),(1577,170160791926406762045179126039182974386198),(1578,57126431012802431585845336),(1579,107603142224867673034735684),(1580,9187586568369598701721),(1581,999917878961578119),(1582,13023946316472826789976),(1583,2535588431865492539137347690135584),(1584,1121531563521908952),(1585,1121531563521925336),(1586,314474552895283167754157989920),(1587,8523409192380991725769),(1588,124826276897696022006521938),(1589,1013420427815624854),(1590,63778253305456582278062212),(1591,1121531562515169481),(1592,2576175540340953888138649257287712),(1593,8560081976655523029127),(1595,977398225181523992),(1596,7969714103204348756103),(1597,972864940955279495),(1598,1121515609998917656),(1599,8560262141533687939208),(1600,4706083593994918282795631124742276),(1601,105565196853300),(1602,9187586568371612352681),(1603,8560325171035266678918),(1604,1032479775975951629076266516540),(1605,70125667467947571359850649),(1606,8781695141207319584934),(1607,16712015912),(1608,1116979029519417464),(1609,106389051217824415410806801),(1610,1031448573777617060),(1611,2535603292888472296341775363342365),(1612,106390158035981836895911967),(1613,886415545135201219983943852105),(1614,881448370657337264749968695332),(1616,7859209280796826419334),(1617,1040457422434017446),(1618,9187383869000824160409),(1619,9298059812248247607377),(1620,7969754636150751019153),(1621,136905774579814),(1622,1008926177124515936),(1623,14130728428601732669522),(1624,1121531563521802409),(1625,864790092622233625),(1626,812120101421584155593287475268),(1627,604171565363247490315808981016),(1628,1008889887535661109),(1629,103367511432038389324652566),(1630,8560329705974398263431),(1631,604184865318429938479321612420),(1632,1008892638462525536),(1633,119687567288493311217205314),(1635,116561924391109),(1636,102266461036706),(1637,972865490711109768),(1638,5940558740992907526172),(1639,4259615217133407037068699517697311712884391967),(1640,135802303979684),(1641,314474552969101674194794111049),(1643,37783396506503287298236489),(1644,14020097521899197530204),(1646,9408843892471847182400),(1647,1008905832601747484),(1648,20771662175345689855908208085115224137),(1649,1035945575865442471),(1650,106390084249006641502658592),(1651,896324638614970502),(1652,7933005268139679883414),(1653,1098981675319459987),(1654,106389936675054051691569169),(1655,1589840495839526977),(1656,2251609936497372893390938420232236),(1657,106390158035981836896362576),(1658,67706524308893385548865621),(1659,41875631329831173031025547998542725273),(1660,115457101795695841048797263),(1662,815235104430587928),(1663,5111771392894694557955879068795033),(1665,125905692598341),(1666,68009383128760127515590720),(1668,98966248038452),(1669,810730955048255540)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2731181,get4 s2731181 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2731181 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d9217ac3430ea9 0x1c241f5811d0a86 0x2aac0998c0d0e06 0x2a343b487d5104a) (w 0x2df428287bf1002 0x31c44d82c902ca 0x3ac07380e910ee 0x10fc0768511041e)) (q (w 0x27042358bbd10c6 0x2772076c18d0242 0x26dc5a2811d8e5e 0x27b4189420f8e8a) (w 0x2fc06888f303a6 0x16bc1338b7487d7 0x189415e8b8104e6 0x1af422b8b350e06))) (q (q (w 0x11ac5de820e8803 0x83e0c680ed1296 0x25c402c860103d1 0x39c43b80bb0196) (w 0x252c43f8985041e 0x27040d588f301da 0x252a076c18d0242 0x6343b3420f8512)) (q (w 0x18b430085a889d7 0x16ee39189dc8a0b 0x236445e86330405 0xdc4022898705d6) (w 0xf4423a89c906d6 0x29843da805913e2 0x10fc065845d12e2 0x22e405d81ab11e6)))) (q (q (q (w 0x31c44d851314ca 0x1c8e2358bbd087e 0x213a3b2c18d12ed 0x71446881df00aa) (w 0x344101898712e2 0x1c2c44d863307d6 0x27c428185130fa6 0x261443b89eb15da)) (q (w 0x99c347887f11e6 0x6ac35e82e104e6 0x151439289dc87d7 0x1c8c3b2894b07d6) (w 0x11ac5de84eb136e 0xfae0c689db1382 0x9e41c9840d0299 0xbac0e2808d008a))) (q (q (w 0xe4e117814c84f3 0x80c0e2808d03be 0x103638586330b0a 0x14b42c182b31199) (w 0x9cc347840d0a46 0xf4450a8279117a 0x5ec065897100b2 0x2ec35e88f30a36)) (q (w 0x80a13cc1ab018e 0x163c45e82b39542 0x6e40e285bf05d6 0x2724236860103ca) (w 0x1fb43ea83d10af6 0x25c43da880100b2 0x10fc0b280cb08ba 0x26dc28980bb11e6))))) (q (q (q (q (w 0x226c23580df04f2 0x10360c681ab018e 0x1c2c2d783f106c5 0x1a3c55086330c0e) (w 0x2e0413988150196 0x252c170887f130a 0x39c45c8877081a 0x3b44ed83eb01d6)) (q (w 0x4844e086bd0356 0x2ef40c688f308ae 0x183453c40ed88d6 0x2ad2090c071174e) (w 0x166445c83eb9422 0x26dc24a80c71136 0xfc624c88770926 0x2824665812101fd))) (q (q (w 0x11ac1f8894b030a 0x261c2cc80710922 0x21dc24989b7092a 0xfac44d40ff8932) (w 0x2dac55743eb818e 0x252c0c28ccb12e2 0x124407f81a907d6 0x261c2cc88b900e2)) (q (w 0x21dc24989b7092a 0x17ec57d40ff8932 0x26dc07f876687d7 0x3b6076818d0926) (w 0x2704235830b04f1 0x22e407582ba81ff 0x16ec39e894b01fe 0xaca07fc46b177a)))) (q (q (q (w 0x8b417588bd1702 0x181c13cc1e503d2 0x89a159c1ab00e2 0x27c4527847501d2) (w 0x150c3ea87d31002 0x108452185810a7a 0x2724427815106e2 0x1641e88c7b022a)) (q (w 0x10fc4b88a610056 0xacc4c380bb0196 0x31c44d851311e6 0x138428983510356) (w 0x226c15980ff136e 0x218c21f8457018e 0x27042358bbd11e6 0x21dc170820e81ff))) (q (q (w 0xaec5c085048577 0x1a6407f818d0356 0x270435289db0cca 0x261a07fc18d0d52) (w 0x126424a88770566 0x1aa44ed89c101fe 0x63447980ed0d4a 0x3fe594870281db)) (q (w 0x2b6215dc73f01d9 0x144419c430b941e 0xd4639389ba8673 0x25021f8c7271315) (w 0x224c4d9840d8e82 0x2b22236c43f0672 0x11b4446897f0ea2 0x164406446d81da)))))) (q (q (q (q (q (w 0x182c3938cc903d2 0xaf4608827304ca 0x214a275c6b301fe 0x44c0f4872704b6) (w 0xdc43058cab0572 0x6450583a70842 0xf2431487730346 0x1bbc2ce83470b42)) (q (w 0x2ec06584eb0ce2 0x1fa4076886303a6 0x32d421f82a50f76 0xd242888b0d0f3a) (w 0x1d04164894e89d7 0x19c407f8727113e 0x1fa4275819d0b42 0xd4428882a50f76))) (q (q (w 0xfc4076843f0692 0xaec07680c708da 0x19402c880a88db 0x148e39389de89d7) (w 0x1f5429189ff1679 0x227428982a51002 0x11b44c489b9018e 0x11b6076843f0576)) (q (w 0x26bc19c87271389 0x22cc0798a308a47 0x271402c87c10f72 0x14b621f88950fa2) (w 0x32fa2c1c3f30b51 0x14b430281cd0d12 0x115c2ba84dd0e52 0x148c4c045858d66)))) (q (q (q (w 0x7a41948b808b33 0x1ee402c8b091282 0x1bb444988650a3e 0x1141eb893a8b77) (w 0x66c5c087b900b2 0x1f7c45580df06d6 0x2d143c18b09111a 0x1f042dd85110672)) (q (w 0x11636a843f0dda 0x22041b8858f0b7d 0x7943f689b10372 0x1f6c02c87b507a2) (w 0x10fc4bf889310ca 0x326c4e645bb8c0a 0x203402c83d103ca 0x1fb44ab87271316))) (q (q (w 0x16ec288845d0f6a 0x16142cc8605008a 0x1acc21f80bb0196 0x3b423680c70daa) (w 0x1ca405d852c808b 0x6a42cc857509ba 0x3b406380450356 0x1a24440404588da)) (q (w 0x2202296c605039a 0x1ed43f685bf0b1e 0x14b44dc851308ba 0x202c1e889cb06e2) (w 0x6e4063889d0196 0x6ac05d84eb03ca 0x26244e186d50c0a 0x3b421f846d008a))))) (q (q (q (q (w 0x3a43a58cc2808b 0x1f3c58f83450696 0x1fd440087c908b6 0x272c1b885bf0fde) (w 0x32c405802b07a2 0x26e4063889d0a26 0x13ac0f2852d0372 0x270c30281ab0176)) (q (w 0x199c35286a91312 0x218c21f80450cc6 0xf2c640404581da 0x259402181d081d3) (w 0x183c65281e5045a 0x316436c84df00e2 0x1f0445a434b8d66 0xd0c54385911956))) (q (q (w 0x10fc0bd858b078a 0xf4635286d909be 0x26c465585110eb9 0xf141a18a870b22) (w 0x137c21f83d10cbe 0xf4635281510db2 0x22544a187b91389 0x1b5c21f86a507a2)) (q (w 0xd0c1e243d1865a 0x16444dc8a870b16 0x277c4e586a90ea2 0xf4444e894d1386) (w 0x1040f38115065a 0xdac07483990086 0xd2c0ce81a91836 0x1b5c36c8881018e)))) (q (q (q (w 0x316403884df0d12 0x11ac22b80450c1e 0x11607686b3087e 0xf46354843f08f5) (w 0x112236c6d514f5 0xa92022c0ed0e66 0x1cfc4bf447b947e 0x161639980ec8a5b)) (q (w 0x9e60d58a9504f1 0x14b624a84930a59 0x147c16482f915ad 0x26ec44989410dda) (w 0x544354873f1372 0x22ca2c5c071022a 0x22544a1851b1422 0x162c4e189c5135e))) (q (q (w 0x79c08a823b065a 0x3a41cc80430082 0x31c1a581a91836 0x1a2436b86d91102) (w 0x14b43078c5900e2 0x1244359846b08ae 0x3b402287330926 0x25fc0738b44808b)) (q (w 0x115c15d85b8865b 0x11407686b308d6 0x14b61b888048697 0x117c16f82891639) (w 0x1f0c28f8801112a 0x1a9407387cf1406 0x26044e1886f137a 0x14b44d8458b887e))))))) (q (q (q (q (q (q (w 0x280c43d452d90da 0x1b5c19c85111956 0x272c1b88ad08b33 0x27c4296859913be) (w 0x10fc1a4845f0f6a 0x14b635486d90dae 0x219c4c4832d1315 0x162c35482bb0a5a)) (q (w 0x1b0436b86d919a2 0xcb602280ed0696 0x25121a5c3d110e1 0x70c13e43d18512) (w 0xf2400087750e22 0xdb42a786290c4e 0xdcc4028cbb0b46 0x2be44f88a0d0fd2))) (q (q (w 0x1efc3da87bb0cf2 0x32ac376845f150e 0x10fc1a580e70b8e 0x1b64360819d10c6) (w 0x171a0e1c3490d52 0x70c43c89cb01ce 0x24ea0e1c6d9033a 0xa244a1434b8512)) (q (w 0x74c0e18cb086e7 0x138c19680ed0d66 0x11422b846b0576 0x39c5a283f08387) (w 0x219c4c4897f0daa 0xaec07686a90386 0x148c4e141c3808a 0x3b415d81c31302)))) (q (q (q (w 0xcb636c8c848387 0xfca0e1c5850385 0xfc62d685a9004e 0x1cfc27143f38d12) (w 0x18140d583f30dd2 0x1acc23584570386 0x21820e1c04501da 0x32bc56c445f8e82)) (q (w 0x3b421f854508be 0x21e4288886f0d52 0x148e15d804510da 0x2b021f5c05d07d5) (w 0x1ccc02280ed0a46 0xe2c41c452381da 0x1032296c1c90c32 0x1a945a245858512))) (q (q (w 0x161459e858b8d9a 0xaec07680e70512 0xa2429142bb8a46 0x1c9c07682bb0e32) (w 0xaee076873301da 0xbe42a28caf0655 0x2b0428886a5087e 0x148e39f887910da)) (q (w 0x148a2ccc06f10a1 0x2fc20045238512 0x2a3441086ed104a 0x117402e806910f6) (w 0x1a9428883130e56 0x216c43c886d10c2 0xb8a200c73f0356 0x2fc449851f02be))))) (q (q (q (q (w 0x1a403788651092 0x39c189804700ba 0x26e446f89410d4a 0x17440545a3887e) (w 0x227418980d1017e 0x144428988f7129a 0xc4c0b385988b73 0x151447b894d1466)) (q (w 0x39c36a843f0b16 0xb8c0b388528b33 0x1a94189804700de 0x1c9c4ef88fb129e) (w 0x168c2dc80e70b32 0x10fc39f85230802 0xaec07681c3008a 0x27fc122875085c7))) (q (q (w 0x33f4430886d0a8a 0x10fc43d8cb705c2 0xa244a042458356 0x2194133827305c2) (w 0x2fc3fb42678356 0x10062898737110e 0x20ea291c2e119d5 0x5840b38837017e)) (q (w 0x253c291880c8b33 0x39c2cc8a330a8a 0x99c14484010daa 0x1a40378735048a) (w 0xb8c13c871f00ba 0x70c30782bb0356 0x11407686b3087e 0x124c39f886c8387)))) (q (q (q (w 0x3b402281c30932 0x3b6077888a808b 0x24c40e1c73f124d 0xce45994245831a) (w 0x24840c68931048a 0x1cfc4984245808a 0x24ca133c045031a 0x2212122c045048a)) (q (w 0x222c3dc82bb818a 0x5ec28d8ccb01e6 0x24d448d87c1114a 0x1a9421f87290e86) (w 0x257c57a42e380e2 0x28640a88a5b1236 0x1f0406f88a5022a 0x1a942a2858b0dda))) (q (q (w 0x1c1c22c44018a22 0x146e59989308933 0xb8c4938401031a 0x6344988a5f00e2) (w 0x9141cd80451266 0xb8e144885e848b 0x1cac48d8045048a 0x99c493858b126a)) (q (w 0x24cc122885f01ce 0x1ccc022818d1262 0x916022818d1262 0x222a133c7371661) (w 0x70a200c0c51996 0x11449882450926 0x1641a04045831a 0x180413c850500ca)))))) (q (q (q (q (q (w 0x16aa0e1c1ab0176 0x1412122c62f06aa 0x15bc2b342798b2a 0x159e5c083f08a47) (w 0x12622b7c28910f5 0xf45a444998692 0x10141cc458b8406 0x16aa2ccc3c1078a)) (q (w 0x168e30381ad06ba 0x16e633f86890b59 0x2bd22ddc1ad06ba 0xc2c58b45c78cd6) (w 0x2e52319c5450617 0x8b40e845798af2 0x19ae55189b68ccf 0x2d9a33cc6051509))) (q (q (w 0x544197468f857a 0x14ac3154707857a 0x18ae39f89408a57 0x29ba38fc27f1295) (w 0x65c0f041a18342 0x641d34723832a 0xbce17989d08033 0x1fda2ddc6070b75)) (q (w 0x15da077c0ef01e6 0x10845c5447b88f6 0x45402d878c8e53 0x29a39ac0cb01de) (w 0xccc1134737852e 0xcce3558960844f 0x245239ec6410b99 0x1c455247438502)))) (q (q (q (w 0xa6614c80a68ebb 0x79a3b2c6b5103d 0x2a523b3ca95130a 0x9e23b9c8d300e2) (w 0x1dcc42d42798356 0xd740d6871c8eeb 0x1c401e87668e3b 0x1dce3b988be8ecf)) (q (w 0x1c8a3c6c5d90319 0x6ac2b347a184b2 0x1cec528894a8acf 0xe0c39e47b98e66) (w 0x231c15988608e7b 0x1cec5cc42b391fe 0x14b43fb47c98e66 0x23fc43080cb0176))) (q (q (w 0x17544a285d30522 0x1ccc4a5818d1286 0x1cec49d87c90f72 0x14b414882b28a5b) (w 0x1ee4399894b1276 0x2512296c73b0f92 0x177c2ec894304f2 0x1ccc4a5818d0a5a)) (q (w 0x1f2447f87b90d72 0x18d461442798e76 0x1ee63208b048a5b 0x2e423e4c427138d) (w 0x17a415b430d861a 0x1fd620d857e856f 0x2eea402c6d1175d 0x1304633481f8046))))) (q (q (q (q (w 0x20e62b18b6c906f 0x912424c12f1999 0x17cc39e42458bfe 0x22f62648c3c8e7b) (w 0x336246cc6c31855 0x5d425c48ff8d36 0x12e635a850482eb 0x2922282c5f30f71)) (q (w 0x1a9c1654337866e 0x1ee63688abe8597 0x30524abc4bd12b1 0x1b2c67c49598dc2) (w 0x1d9e2fd876692c3 0x2a9a4d9c6a51911 0x1b445ae49bf8d9a 0xde636a837893a3))) (q (q (w 0x1d4219ac33506f9 0x1a34322437d8926 0xfce33f83f28c8b 0x92a2b3c6bd0acd) (w 0x1aa4111424b8daa 0x20e0a980828447 0x70a0a9c5d70f71 0xd240ea41c38d6a)) (q (w 0x19160cc864483ab 0x21b23a8c3491645 0x9fc49847b9973e 0x9e24ffc73304f2) (w 0x226a4bbc73312ee 0x2704354837d018e 0x27fc14389150386 0x27744db897704f2)))) (q (q (q (w 0x70e39087390e66 0x21524bbc1230291 0x25fa4ffc16502d2 0x2bfa501c493092a) (w 0x176c43843938726 0xfb41b14a0b90ba 0xa2c13c43ed875a 0xe2c19e41c38386)) (q (w 0x283e094850084f3 0x29264e285d51399 0x293e49485d51255 0x21c22dac5b508dd) (w 0x260a52bc86f0baa 0x26f252dc5df0baa 0x296e52d89810bb2 0x66c47d863f1709))) (q (q (w 0x2c1a04a5f832e 0x3b2532c011002a 0x178c49440ed81e6 0x9459b4a7991fa) (w 0x2a1e1ff8cf0950b 0x1ede2ca85ed0f6d 0x252a54ac22f0405 0x6b459b4a9b8526)) (q (w 0x1bcc2774aa18b2a 0x222a277c54f088a 0x99c49846f38182 0x21da133c2910506) (w 0x1ccc133885f050a 0x4400a833a84cf 0xd7e1b0835f07ba 0x11ca1b0c29b1535)))))))) (q (q (q (q (q (q (q (w 0x28a2a7c54f088a 0x1943f940a3810e 0x2a6e14289b68fe7 0x24ea35ac6b5056d) (w 0x112c2344aa784fe 0x21da292c6b70a4a 0x1dd445f46b78506 0x2afe0388aae9557)) (q (w 0x261a56bc1a504e5 0x2452025c84f0096 0x217a48ac877051a 0xa040534afb9662) (w 0x2c16144894e95ff 0x21b2591c4a112fd 0x109c1e14b298522 0x2cde14d8cb29663))) (q (q (w 0x322a5a2c28b118d 0x2b406c4b5d8bf6 0x2db6144886c96cf 0x1602591c49d1645) (w 0x254228bc41d0a2e 0xab40a24b7582ba 0x9261248202970b 0x2e2e42a81631069)) (q (w 0x19825c7cc111185 0xc419a4b918c6a 0x234a018c46f08e6 0x246a19ac197157e) (w 0x181c1e2446f819e 0x11ce1ac84d500e2 0xa14145873b08dd 0xc223884c88df)))) (q (q (q (w 0xea400d80510ebe 0x218c1b883790746 0x6e14188608007 0xa44237873b10c1) (w 0xd641df40518516 0x9e41e043798c0e 0x135403880bd06b2 0x177c4a142799542)) (q (w 0x1edc0ca82788753 0x25142ea894284f3 0x250c2ef893a888f 0x1d7e2ef889488df) (w 0x21364a285d91275 0x2e5e4e685d91315 0x2e6649585d91241 0x2e9e43885d910cd))) (q (q (w 0xeea3c2c44b0f09 0x21ea5d7c3c5006e 0x35c4104bbb94da 0x109c217800a977b) (w 0x2cee12b8b3a9823 0x261a60ac7330aa9 0x219a617c9b70936 0x1c4a61ec49b093e)) (q (w 0x304237ac6f505fa 0x18345bc4c49986a 0x19063208bac98cf 0x2bd25d6cc1f0675) (w 0x1cfc4dc4c75859a 0x122c2b583969903 0x6fc2bc4c858912 0x17222bcc6cf05fe))))) (q (q (q (q (w 0x4aa585c5cb1616 0x50c05982ad0272 0x4ae0ff812a8167 0x26a209cc28b127d) (w 0xa2c49e4c898e7e 0x4ae009812a9917 0x326e49181c31249 0x2f6264fc3810909)) (q (w 0x1b0c4d64bd98692 0x15742608c9e9957 0xcec4b48314993f 0x4400a800b13aa) (w 0x10cc4e349d58982 0x32be12081de8867 0x248a659c2911041 0x1c22350c69f0d42))) (q (q (w 0x15ca382c7050cca 0x13e6243848b09f2 0x29622b9c5270f09 0x1c264968925008a) (w 0x2482042c4b50109 0x21d2036c83f00da 0x12123c2c6230086 0x24fa43ac33d067e)) (q (w 0xb2452c4cb5831a 0x23f453c804e9977 0x13e49187bd1242 0xe1c0cb819b0b9d) (w 0x271a2e7c8db0dc2 0x2eb265fc5690ac6 0x7ac26483bb188e 0x326a5d6c3870dc2)))) (q (q (q (w 0x2d4c3ac4c9b80a2 0x2d4e2fe86af0b5a 0x33fa661c60b0e45 0x6540cc81f30d66) (w 0x9fc445419983fe 0x4c3fb86ff0332 0x23da0ccc00f0012 0x216c47981990e66)) (q (w 0x1ad631686b48333 0xf8a662c28b0fed 0x17cc2e743e387ce 0x9ee13d884287cf) (w 0xe8a0cccb450331 0x129c57745cf86de 0x176c3b948438d3e 0x29ba3b9c5d30bb2))) (q (q (w 0x110c22e43fd87fa 0x8dc207814695df 0x9646614237890e 0x6641428aff11e6) (w 0x66c0ca8c94881f 0x325614289708337 0x174c2ec85db1555 0xcd445f4aab831a)) (q (w 0xe5e2028396917f 0x284c4f9874511bd 0x66406788d71556 0x22fa661c00910b6) (w 0x2a5c4aa88bf851e 0x66406788d7105e 0x6146354ccd90b6 0x1f32635c85b0332)))))) (q (q (q (q (q (w 0x22840bc8ce9051e 0x330c63588df13e6 0x235c5558819199a 0x3c0048199019e) (w 0x1b1442d87730026 0x1af45c747cd9186 0x335c55888e3057a 0x228625588c30a22)) (q (w 0x2bf421e8cd1189d 0x45406380170fb6 0x228446f84c5030a 0x2554408880113ea) (w 0x330c3e687df0956 0x1b142d981f9199a 0x2aac40c87730d3e 0x230c0ca80cf11ae))) (q (q (w 0x3c004885b0332 0x1cc40cc41f98026 0x117415e8812887b 0x204435e8801171e) (w 0x144466b895511c6 0x1a7c255843d11be 0x230c42d80cf11ae 0x204c22e443d91ee)) (q (w 0x216c45f81988f9b 0x23dc0fc880d087a 0x2420786c50ee6 0x7e642d800f0026) (w 0x230c17086b9171d 0x7e43a088f2887b 0x7e60cc840f087a 0x15da207c00f182d)))) (q (q (q (w 0x305c461443d983a 0x2e3c06a82ec8ee7 0x7ce46181ff03e6 0x3c16282c90ee5) (w 0xbb634f87cc83ff 0x1dce294852107b9 0x29ca1cec39d0b39 0x1afc234459d898e)) (q (w 0x228626984688f9b 0x33da45fc6a519c1 0x2fb246bc6b109ae 0x156c5f648e38aba) (w 0x70c35289da94e7 0x19c433284989557 0x206224cc7010ce6 0x23e257ec0bb0196))) (q (q (w 0x19440c4b8f8a3e 0x9fc49a4c1780b2 0x19d433d8ae4983b 0x19d6352874d04de) (w 0x70c3a6c51113bd 0x27bc3d5845895cb 0x2c123d5c6a91002 0x2a7a582c87b0e82)) (q (w 0x29b45824a9f80aa 0x14542c04a6d93ba 0xe343204c4f883a 0x31ae2fe878a8c83) (w 0xf12661c5651201 0x2b4c4ee4ccd9822 0x150c20c82ae99ab 0x29b666a8a6c855f))))) (q (q (q (q (w 0xe36370838d156d 0xa4453682851775 0xfdc2114a6d94da 0x2e221fbc5810af6) (w 0x207a211c69b0a32 0x58c2114ab7842a 0x2e262ad89008847 0x7825ddc4cb0571)) (q (w 0xe1c18a4cd584b2 0x7946238c86862b 0x2eec60e894e99b3 0x26b453186090e82) (w 0x129c249898b13ba 0x29b4254887b094a 0x94058833c94c7 0x336e5ff877c983b))) (q (q (w 0x33861e583d50a6d 0x594674c72f1235 0x2ff62a28bfc99d7 0x30a25e3c4a9178d) (w 0xe040054c419882 0xfbc4e3496992d2 0x6da678c4f1080e 0x146452c4cf783e2)) (q (w 0x257c1854cf988ae 0x24ac0ea89208617 0x11447e85f10c12 0x3dc078888a83ab) (w 0x33ee14388fc92bf 0xcb267fc42b138d 0x3e443a4d018996 0x36243acbdb01f6)))) (q (q (q (w 0x10a42194d07800a 0x1f9c1ce8a1a8867 0x164440e88230fda 0x34363a08930873b) (w 0x2292687c03503a1 0x2964066815701da 0x124c18d4d119246 0x344e28885450d4a)) (q (w 0x1a9468ac43f1845 0xbfc0f74d178a22 0x1a0c37441ef85fa 0x2ec268cc6d90472) (w 0x12c42114d1b8dc6 0x122427d86969a3b 0x1aec22480ad0162 0x1902058c5950dc2))) (q (q (w 0x18bc44c44fb8dc2 0x13ec4e3835f0c83 0x32f4550888b0162 0x2e642f2859511fa) (w 0x2c635d85d31242 0x1ec41c38cf10775 0x17468584868d2f 0xeec1e08cf100d2)) (q (w 0x347e05e8d089a17 0x6b42d1865903d1 0xecc4e38d1f07b2 0xe2442c88c3085e) (w 0x168e1ac82d11a16 0x23f42d184731a11 0xb4434b892b0bb6 0x2c62e980b106b2))))))) (q (q (q (q (q (q (w 0x34242d1c0cd12bd 0x2c44b38a4f0552 0x12fc68440b18892 0x257c24540b18162) (w 0x1b8444580d90722 0x216665f8a048d2f 0x248a502cc551265 0x13142688925031a)) (q (w 0x121c1d9839689a3 0x1e006800717b6 0x51c093811f0a6d 0x1be4599412781da) (w 0x140c5ba87d3141a 0x24c43a98d0d1236 0xece49389210936 0x27c02981271115))) (q (q (w 0xfbc678809d00be 0x8e434888d6813f 0x2b9c1a189030be2 0x24c43a986ff074a) (w 0x5ac49389210936 0x10ec1ea84090a66 0xfbc2818417107e 0x1bfc4938d0d1236)) (q (w 0x2292093c9310ea6 0x11c093809f0766 0x49e49887530dfe 0x230c265895f000d) (w 0x1e029805f1116 0x283431f86f91269 0x29e43e9892b05ca 0x126c0938b750bba)))) (q (q (q (w 0x343448d8007124a 0x248467885031262 0x346c03588fd124e 0x1ac04f88fd114a) (w 0x5ac48d40079266 0x112425f8484813f 0x22942648b70824f 0x8e60b3815b10be)) (q (w 0x320a1d2c589124d 0x10fc0fb43b38e76 0x31405c888a83ef 0x13dc0a3843b010e) (w 0x7dc49280f519e2 0x2b6c452816f0d36 0x129c2818933082e 0xfbc29983d5124e))) (q (q (w 0xecc29a8d091246 0x39421c82368df3 0x3d40b786f90992 0x7dc56d8925114a) (w 0x1a6c6788503082e 0x13dc49384a71266 0x14d41f785331a12 0x320a0fbc9230766)) (q (w 0x1e141ca42378e5e 0xe565cc89670c46 0x7dc11bc2371269 0x148421941f78b12) (w 0x52a37cc1f70867 0x229408f81730606 0xa2c56d888b1236 0x17344cb89350392))))) (q (q (q (q (w 0x1024202840b0c46 0x140c20b89c70a6e 0xecc49983ef19e2 0x249437c8927093a) (w 0x165435d8aeb0162 0x24842f288fd1542 0x174c4b38b9903ee 0x246c59d88a4823f)) (q (w 0xa2c15e82f10602 0x27d450687030e26 0x15142bb87d50fa6 0xe5421d89350dda) (w 0x179447e811f07aa 0xfbc28184171242 0xecc49986c70d36 0x249437c8927093a))) (q (q (w 0x342208fc1f70162 0x2f4650414b84f2 0x230c5118071179e 0x119c13cc39b08ae) (w 0x24d2181c29110be 0x84418143958e5e 0x174c0fb811f0296 0x8465d888fc8297)) (q (w 0x2f3a0a5c6e30296 0x1c413c8abf0086 0x115c148885f1446 0x176c47e83590736) (w 0x52c4958a4f1906 0x33a208fc11f03ee 0x2b6c29c893502ba 0x1a6c07a88a50d92)))) (q (q (q (w 0x23f42f481908297 0x21d431283430f7a 0x229447f83a317ce 0x205c0ac89f50f46) (w 0x1b0c37285391022 0x217c59b872f126a 0x2404242836b0296 0x2484370869b1186)) (q (w 0x2e406283d88323 0x229407a848f0722 0x205c52285770a9a 0x1a6c46186c30dca) (w 0x13cc0c884e70dc2 0x24cc08f89271246 0x1b8c20b850319e2 0xecc29a83ef0a66))) (q (q (w 0x257405041f78b12 0xd0c1a487bd116e 0xdac1c8809b0746 0xc3c41c81470406) (w 0x1e8c45280f504d6 0x1b9429c881702ba 0x1b842d9869b1186 0x5fc003892109ee)) (q (w 0x248c279819109ce 0x140c499811f124e 0xf5421d86e3082e 0x1cbc48d863f0a6a) (w 0x14cc27a81f7126a 0x33c41d983ef0b12 0x1b0c1ca40078d92 0x132429c885f166e)))))) (q (q (q (q (q (w 0xe1c41f84850472 0x14cc27980070872 0xfbc6788503082e 0x1624493811f0d36) (w 0x1e37083b31266 0x217c25f814b1201 0x140c293888502c2 0x59c42f409b8dc2)) (q (w 0x10145fa8127107e 0x1534452809b138e 0x14e440b8a450aee 0x140c20b86c30dca) (w 0x47c34d83ef19e2 0xecc4998589124e 0x1e11b80070dc2 0x26e2938ceb1109))) (q (q (w 0x10ac397809f107d 0x151449a809b138e 0x14e440b8a450aee 0x63436389230dca) (w 0x140c20b8007124a 0x249c08f869b07de 0x1e1d989330b12 0x249449087b11245)) (q (w 0x1c24e84b1094e 0x1e6788589124e 0x29fa04dc3ef0f91 0x3341ec409f8a9a) (w 0x26c4618389017a 0x26c2d184868137 0x217c49289211246 0x12d424e84b1094e)))) (q (q (q (w 0x249a04dc49119e2 0x26c1d240a18866 0xafc55f891a8137 0x6e40dd8b5711fa) (w 0x24a43d78a1b0c4e 0x23fc312820d0b4e 0x204440789f50fda 0x19fc3448ab10dca)) (q (w 0x247442c8901126a 0x13a426486c50d36 0x249c0ad8538824f 0x105c21c8437107e) (w 0x52e07a88a50d36 0xeb41d884f3024e 0x140c461836b12d2 0xecc49983ef19e2))) (q (q (w 0x1c49586c5023e 0x52c24341278136 0x33c428184c9024e 0x1b1408f83b31266) (w 0x49e04d80071256 0x20fc49381670a71 0x49c42f8439086e 0x24cc34d8503082e)) (q (w 0x24ac362811f0766 0x51a093c09b000e 0x1061cb8041010e 0x15243bc834508b5) (w 0x1043b68839126a 0x2474452816d01ea 0x1c6788503125a 0x25c0a889210136))))) (q (q (q (q (w 0x13dc274812710be 0x149c491812f062e 0x52c2a683948297 0x52e1f7842b138e) (w 0x229407a8041090d 0x221429a8157097e 0x49c00383b319e2 0x320a0c8c1510aea)) (q (w 0x271c27b81910296 0x204440083ef0856 0x1b9440b8a450aee 0x1c49586c50a72) (w 0xecc499869b023e 0x217c04d8503082e 0x12fc243414b8522 0x1014452853301ea))) (q (q (w 0x20fc21d815b07aa 0x14e4148885f0296 0x33c428184170aea 0xecc499869b07de) (w 0x1c49586c5023e 0x89a093c1270136 0x49c1d2414b86de 0x64617c81ee824f)) (q (w 0x20fc442857319fd 0x30fc0b58165114a 0xfbc28184170a72 0x1c49586c50d36) (w 0x24940c689230136 0xecc499811f024e 0x248c219892719d2 0x47c0938925031a)))) (q (q (q (w 0x291467980a083df 0x7bc49a86e5102e 0x49c492818d1246 0x1c49586c50136) (w 0xecc499869b023e 0x1dfa003c503082e 0xbe4601409b847a 0x2f545f78bf88143)) (q (w 0x198c36584030456 0x28340a089e70e2a 0x1f543e9876b13ea 0x153417d857d0fba) (w 0xa2448d411f8dda 0x3d448041279a1a 0x12120f7c6db0996 0x7de36d84bd0892))) (q (q (w 0x1d4c36b8c511269 0x248c29388848457 0x15dc2be849302ca 0x15146288831148a) (w 0x105c4e38b330a06 0x24c43a983a507de 0x8e60038d0d1236 0x126c6288a3519e5)) (q (w 0x109c3938921126a 0x1d4c1d28503082e 0x1c686891b1262 0x7dc29942398472) (w 0x8f61f783d5080a 0x229413cc1ef05c5 0x1d4c49680df023e 0x2d40f3804e8607))))))))) (q (q (q (q (q (q (q (q (w 0x51c020809d05ca 0x1e7c327865f02e2 0x13dc21d85350fae 0x1224265885f091e) (w 0x1e2c55e85810606 0x246c39389350cb6 0x13cc20b85031a1a 0xe942ba823d138e)) (q (w 0xfbc67887530dfe 0x249400389310db6 0xbec18440418472 0x140c02088a50a9a) (w 0x1e2c49186a5157a 0x249432d8727126a 0x1d4c686891b0472 0x1061d280071262))) (q (q (w 0x57442f81ef1149 0x9e448d404f82d2 0x249411e89c71a1a 0x1bfc1d285750472) (w 0x33c400389310ea6 0x47c599409d87de 0x240406f809d114a 0x271c0278041098e)) (q (w 0x8e449286db047a 0x246c37f83a50aea 0x1c4988d0d0ea6 0x24b42818cf107de) (w 0x23941764007882e 0x1f8c60389328083 0x7a40ce85a10e76 0x24d4494892b0b22)))) (q (q (q (w 0x23f408a818904b2 0x229418084391762 0x258c4e3855b0aca 0xd4c1dc83b70162) (w 0x24d449880c90686 0x1b0436f86db08d2 0x122c29d84070cfe 0xb442d182a9090e)) (q (w 0x27625d8449000e 0x246a05ac071119e 0x207c14580ab0306 0x105c281820508d2) (w 0x145c2bf857b16ae 0x20fc0ab825b00d6 0x1bd454e8c93110a 0x283452280c91182))) (q (q (w 0x12c4372880f102e 0x11f423f80b51242 0x2c4224891d0cfe 0x217c180892b0d86) (w 0x25ca05ac9630522 0x1594452411f8c1a 0x1d4c1d9893083df 0x15ac4e342398dfe)) (q (w 0x3e4445423d8aca 0xaa65f483c084f3 0x222a033c06718d9 0xf2c1e742ed817a) (w 0xc3e68489308607 0x229424380e504f1 0x13ea13cc53b0a9a 0xffc1d1436f8bd2))))) (q (q (q (q (w 0xe5e2a484190e1e 0xe8c1d5802d06fd 0x152420c8576805b 0x1c0430d88d88747) (w 0x203c15389f5141a 0x1b945128ab11022 0x13421d2c6c30dda 0x2a445048b6b1732)) (q (w 0x7246868317124e 0x86404043ab807e 0x1e8c20b80028103 0x95c05489f10fda) (w 0x1b9441f880f102e 0x2e64499869b1a3a 0x135451189251936 0x4bc06e8457097e))) (q (q (w 0x404002800d03a6 0x1b240e4892b0076 0x124402c83ab1a1a 0x256c452400396d6) (w 0x9643978b77126a 0x249438485d3149e 0x230c11c84c91266 0x52a10cca591a1a)) (q (w 0x116c2df84430882 0x200434f866d08ba 0x255440787ed1022 0x52c28886128297) (w 0x296410c89211732 0x60416a8b6b0922 0xac461892d110a 0x24ac0e281b900b2)))) (q (q (q (w 0xeac68686c90392 0x86621186128297 0x124468689211732 0x144c21f8a7a875b) (w 0xe6c2648a23124a 0x34343648491075a 0x28344df8394875b 0x151c2bd87d313e2)) (q (w 0x1b9429d8c38872b 0xe5449280b1117a 0x8e4499869b0d92 0x2d449a43959a1a) (w 0x311c29d83790dbe 0x249422488bd013a 0x24cc28c8395093a 0x10c01d8d0d0472))) (q (q (w 0x5e445283ad01ba 0xc0a88183107e 0x1402c81c90756 0x2760a5812f001a) (w 0x24845cc84b10431 0xc0c1883f013a 0x343436481c90296 0x2e6468e40038756)) (q (w 0x904286409d9242 0xc02c800503e2 0xb540c08192816b 0x2d644288c3016a) (w 0x2d4192860103cd 0x296205ac00300b2 0x9640ef819d193a 0x1644372881113de)))))) (q (q (q (q (q (w 0x12c405a892912c6 0xc02c89211732 0x2abc4958d0d0d8a 0x1640c5800300b2) (w 0x257c38440b58006 0x62a0a5c4d1022a 0x2ab20c9c0590006 0x249c0a582198ba6)) (q (w 0x34344428181016a 0x2d60018059000a 0x52e00180590431 0x326c36384231265) (w 0x2aa120c4b1124a 0x18040db82150cb6 0x20fc12b81e703be 0xc02c80050482))) (q (q (w 0x6de686814b016a 0x3b468889511149 0x29140db8a23022a 0x1a6c28c86e5102e) (w 0x326c022849d1266 0x164002892d124a 0x24ac362814b016a 0x3720c9cd0d0326)) (q (w 0x3407b8115097e 0x2abc49041b7800a 0xde602c8003042b 0x12845ee87311269) (w 0x45407688a506f2 0x64c499892709a2 0x52c0db89251936 0x4bc02c80051a1a)))) (q (q (q (w 0x90410a414b816a 0x24ca0c9cd0d08d6 0x1a5c1c4809d0e4a 0x37422486c90916) (w 0x3468680f70dbe 0x2a4405a812f000a 0x52c0c1883f062e 0x6de10c8192813b)) (q (w 0xc02c809d124a 0x20fc18b8a91016a 0x317204ec14b0306 0x69c2588c9312c6) (w 0x2abc28681df1242 0x249406e80b104b2 0x24d4361854d036e 0x140068d0d013a))) (q (q (w 0x2d4097800300b2 0x60c41f83171522 0x2760a58179114a 0x24ac5cc86c50a71) (w 0x24842108d0d0316 0x132449186a10a26 0x34340c98925097e 0x20fc04e82190922)) (q (w 0x52c0a88a910306 0xc5c02c8003016a 0x217c1488d0c8007 0x2c61c88b50813b) (w 0x18dc4f187f908c5 0xa4409340b58a8a 0x1645bc40dd90be 0x52e06682ec824f))))) (q (q (q (q (w 0x64e0c1825d0155 0x246c06680031115 0x2ec414580bd11fa 0x85628d81b78dc6) (w 0xc2a10cc45714b1 0x1ba42fe89290d46 0x86409787530d62 0x14ec4938cf9042a)) (q (w 0x1b6c208873f1236 0x6dc4988d0d0ea6 0x28a0dbc4bf0b46 0xfd407d81711876) (w 0x3041b2888b0606 0x105c28188a308d2 0x15fc2bd883f110a 0x1d4c22488d1181a))) (q (q (w 0x246c0b486db0d62 0x12cc29d86e31a1a 0x6dc42f89271242 0x1cfc3a9870d19de) (w 0x14ec3718d0d1236 0x85606986f28147 0x1b6c35887c50145 0x255c30483c48147)) (q (w 0x9c00f800719c2 0x104410a8b671106 0x6dc22480a3185a 0x1cfc3a986ff0d62) (w 0x1044056833c800f 0x1a051c1f7185a 0x318c36d86b118c2 0x24c2003c6b10db6)))) (q (q (q (w 0x6dc42f80070522 0x7de0db830e800f 0x140210ac00d1a0d 0x140210cc46919ce) (w 0x12f40fb42418d02 0x6dc04e4007800e 0x2740db8afa813b 0x7de35888a0813b)) (q (w 0x112425e88a30145 0xd9620c854a861f 0x1bb428c86a718e9 0x8c1fa836286f3) (w 0x223406388668047 0xe1c15443639242 0x2862154c4c903d6 0x84c54a439581ea))) (q (q (w 0xed462642138556 0x32aa155cb650916 0x59464b43ab94fa 0x11145eb80b4875b) (w 0x16844028471069a 0x27bc57087f1068e 0x1514365882d105e 0x334c1b885910d46)) (q (w 0xd3400c43b18bae 0xd1c0178445016a 0x2d2c402815308e2 0x15141b883b10bae) (w 0x1e7c570882d13de 0x662c8882f0fe2 0x2ee2017c51108b9 0x114c56a40b580d6))))))) (q (q (q (q (q (q (w 0x23dc0ca86b482a7 0xec635e8478869b 0x21aa1d9c0230b5d 0x169a1dac8690386) (w 0x26a21afc6bb06be 0x1e9a1dbc9990386 0x2ef21dcc4410a16 0xcec54c43cf8186)) (q (w 0x6ac1f843d5867a 0x100e2fa85950d7a 0x20f2202c29103f1 0xf941f444098d76) (w 0x20444fa83e311fe 0x1b0c37288170f46 0x8a461543e38d36 0x14a446643e98656))) (q (q (w 0x28a458b440b8a42 0x108e34f8aaa8823 0x2a821d5c6e30755 0x2c8c61744338bde) (w 0x114e36d8bba8877 0xf3a231c1951839 0xb7456b43cf819e 0x11f62668a4a88f3)) (q (w 0x29ca250c6cf0de9 0x130418a44cd889e 0x2d630580b4862b 0x3272268c6a917b1) (w 0x185c5fc44f38d52 0x13ee1ee89d489ef 0x345a285c1971759 0xdb415745178926)))) (q (q (q (w 0xdb61a487aa855f 0x12621cec5d70739 0x17644e544998d52 0x1c741ea451b9312) (w 0x48609081d08a67 0x152e45a85d51165 0x15ce28f87570fb5 0xa2c2bfc74510c1)) (q (w 0x29422d0c2910b13 0x100c4a245a38516 0x14ca2d7c93b0bb2 0x794116812107d6) (w 0x16bc03884db03d2 0x174c05d86bd0356 0x3ac5184121918e 0x1ed44f8847501be))) (q (q (w 0x31c443851f08b2 0x29341a1836b075e 0x177c2a98d051276 0x25342d181211286) (w 0x63422b86c70aea 0x10fc37184230386 0x16841458b79092e 0x69c2ac895c81bf)) (q (w 0x37e3a280de81d7 0x6ac43f803d19a9 0x1902090c5950762 0x8b458543af86aa) (w 0x30aa116c6610b96 0x10a420a43eb8b6a 0x310c0d58582882b 0x13ea214c5950d7a))))) (q (q (q (q (w 0xc541b7883706aa 0x7c45c944758b66 0x1b6c359859c89b7 0x107620e850e8a67) (w 0x143e28884931a29 0x24fa103c2070b3d 0x154e4a5893d01be 0x2d5c11483f909ed)) (q (w 0x8a651288d90aee 0x16b21fcc4ab12fd 0x21922acc5ed06ba 0x19822c1c0f101ee) (w 0xfb4116459d92da 0x1b842e481b10356 0x17a444c82b70b2a 0xa9c27b41b18d7a))) (q (q (w 0xfb60b78976845b 0x168e21f8a390f9d 0x1d422d7c5751901 0x2ae22dac43f092a) (w 0x15c22f6c80113de 0x276a2b8c44b0a42 0x276a2d7c5af01be 0xa2c4ed461b8522)) (q (w 0x19065f089da8c47 0x7a44c48ab7077d 0x1ac20b839f0326 0x58c3ea885119e6) (w 0xdac4218c231002 0x108c249843f15a2 0x277c2a2818d0ba6 0x1d1c320825913b6)))) (q (q (q (w 0x2274289861b10f2 0x210a0c9c5af1372 0x22740c987c31002 0x16bc4dc89db087e) (w 0x21e452e89da8327 0x276a0c9c1930c36 0x64c211c72f17a6 0x2b3230dc7410327)) (q (w 0x2d022fbc6d90bee 0x19941734641818e 0x22741be81650cb7 0x16bc4dc8493018e) (w 0x64a1bec0c714d2 0x1b341be468196be 0xa2443c82f90a8a 0x1a043a9872713be))) (q (q (w 0x25342d789b90326 0x3c440541938c36 0x100c28d437d81ee 0x10f228dc0cf12d6) (w 0x129c28984170686 0x18344dc83c30782 0x14cc4ed807111da 0x121c29d80c7113a)) (q (w 0x132405d880b0712 0x64c4d580cb06fa 0x255221ec0cf1336 0x182c22945af8d86) (w 0x33c4cd81931356 0x2ed462189ca8c37 0x14e454486c50686 0x1a064c484ab0d3e)))))) (q (q (q (q (q (w 0x1a04653818317a5 0x54430d89db0a36 0x33c4cd8513087a 0x188a340c0c7113a) (w 0x26e40c2894d0c36 0x132c211461b8d02 0x32c1be861b022a 0x64c4d580bb09d6)) (q (w 0x89a211c0cf1336 0xe8c311c4410886 0x2004522864108b6 0x277c2d78811102e) (w 0x144c34f851b0846 0x131426589b913b6 0xac30d81150922 0x22741be84eb1016))) (q (q (w 0x262406380cb0176 0x64c4d589d3087a 0x11721bec0cf1336 0x2f82211c45b0c46) (w 0x1324486443d86fa 0x11442af44eb81ee 0x276a28dc4c501e2 0x245c21e8287167a)) (q (w 0x4c41d2437d86fa 0x141c277857b1562 0x127440b8a45152e 0x15141f443a58a8a) (w 0x248c0db8924887b 0x12d4253849d10be 0x1324275840089df 0x55c42f888500da)))) (q (q (q (w 0x1b60a8892102b2 0x276288809d1245 0x922200cb5910bd 0x1a460c424984aa) (w 0x157e4af82e284ab 0x186e3718d0d1236 0xb9c25480b910bd 0x14ec452830b02ba)) (q (w 0x144430d89011986 0x1c17c89230d4a 0x25a439389350dda 0x1d4c39f89271186) (w 0x1b6c3718d0d1236 0x24ac36983891116 0x5bc4704623870e 0x217c0b4810c8c83))) (q (q (w 0x20c452286410d03 0x14ec18187130616 0x248c24486a50a22 0x1bb400382f90c36) (w 0x1d4c39f8927126a 0x1b6c3718d0d1236 0x1b4c1c4888b08a2 0x1c9c31183871256)) (q (w 0x291462c86808c47 0x248c24588310d0a 0x1c13c861b14aa 0x188c39389350dda) (w 0x246c3a9873f124e 0x9e636d86e31a1a 0x121404f823d1149 0x304441f844f02d6))))) (q (q (q (q (w 0x307c54084170872 0x1b6c3718d0d1236 0x1d4c00389230a22 0x217a242c73f124e) (w 0xc2c17384a9018a 0xbe436786ed0a76 0x1a943718d0d1236 0x1d4c00389230a22)) (q (w 0x47a311c73f124e 0x2294014809f082e 0x248c28880f519b2 0x1cfc4938753000e) (w 0x12143118489070e 0x1b6c13c860f00d2 0x47e0df85c08053 0x343448d802905c5))) (q (q (w 0x304412a40298dc6 0x5740f741bf8016 0x6fc2278029009e 0x343448d84850702) (w 0x183c39f89270dc6 0xa6599827900d2 0x13e0ae854d05cd 0x30ca0dfc0f505c5)) (q (w 0x6fc24441ef8db6 0x1b8c686891b03de 0x182c173853b0db6 0x248c288804f114a) (w 0xbe40148007157a 0x249c3a986ed0d9e 0x1b8c686891b0e7e 0x59415d885e837f)))) (q (q (q (w 0x1cfc49381bf02d2 0x2ccc3718d0d1236 0x12cc0db885e837f 0x1d4a0dbc921157a) (w 0x27639f8927013a 0x32c2027c2fb009d 0x186c24441ef8db6 0x7bc34281bf0db6)) (q (w 0x217c654883e84ab 0xb9c0a8816902d6 0x24d437686cf05f2 0x246c3a984810e4e) (w 0x6dc04e86e31a1a 0x14ec39f89270052 0x157c245402984aa 0x6fc0f786850052))) (q (q (w 0x1b6c3718d0d1236 0x1b8c686891b19f6 0x2d5c2208c228053 0x2bd463882bf058e) (w 0x27636586a50dda 0x246a0dbc62716ad 0x6fe3718d0d050e 0x246c18c836b12c9)) (q (w 0x248c3a986e31a1a 0x1cfc4938029124a 0x7be2cb8b330c1e 0x151407686410615) (w 0x16ec1258935114a 0x24a43578c590dae 0x1b8c686891b03de 0x14443528b5910be)))))))) (q (q (q (q (q (q (w 0x1cfc49384930ea6 0xa44928923087e 0x124c21f8b8281db 0x2b64491882d0a22) (w 0x1b8c686891b0d62 0x249439f89270a8a 0x7be3a986a30052 0x23f403880c901d9)) (q (w 0x2d6442f8921037e 0x6462840ed910a 0x2474496818f1256 0x1b8c686891b0ea6) (w 0xa449280ed0936 0x217c491873f124e 0x75200ccb3316b2 0x283411586e90ba6))) (q (q (w 0x144421f82a50f6a 0x246c3a9892d0032 0x3b424d86e31a1a 0x1cfc4938029124a) (w 0x7bc59940199252 0x2cca00cc9290032 0x343448d87530632 0x240c39f89270dc6)) (q (w 0xa4492801916de 0x217c52c80ed0736 0x1a8c5fe401996b2 0x17f43938929126a) (w 0x59401489250dd2 0x1b8c686891b0592 0x249c3a980190a32 0x151460640ed8e7e)))) (q (q (q (w 0x1b5c4188935148a 0x343448d87530456 0x249439f89270dc6 0x2cca0dfc0190052) (w 0x3b6076869917fa 0x343448d82c902ca 0x1d4c00c85190dc6 0xa4492849b037e)) (q (w 0x24820eac73f124e 0x3b20f7c1d50f8a 0x5940148925037e 0x1b8c686891b0592) (w 0x249c3a980190a32 0x11cc47e40ed8e7e 0x1a8c20b8929050e 0x29142a2830b0afa))) (q (q (w 0x8ac36b8831126a 0x124c49186b103de 0x24940ea892101da 0x4bc5ac885f0052) (w 0x1b8c686891b02ca 0x249c3a980190a32 0xce449040198e7e 0x248c39f89270ea6)) (q (w 0x64265892509ae 0x1f5420e40299666 0xa6014840081db 0x1002076c8c501d9) (w 0x6600c802909be 0x3112014c5191209 0x6fe34f86c50956 0x18ec22d8d031251))))) (q (q (q (q (w 0x75600c893109de 0x14542bb83e50e01 0x97421c8bc283df 0x20fc2a68c928457) (w 0x13bc0bc8183114a 0x84212ac0191262 0x18640a542118032 0xa2c48d825913b2)) (q (w 0x52e10880191262 0x7441ad835919ed 0xc55f81e90b32 0xe6c511860d04b2) (w 0x52c4ec807108ae 0x1c145891b0422 0x2d0a0a5c0191262 0x10fc288869b09de))) (q (q (w 0x8e4499814b1246 0x31a400c8931124e 0x24c4277843f0a8a 0x52c49186ed0032) (w 0x9e611c8933124e 0x1b2098c1310771 0xc042a682e702b6 0x132448d8395114a)) (q (w 0x1b244ec828b00e2 0x64498821109de 0x248c28886ed0736 0x8e449989270296) (w 0xbba036c279124a 0x271c07582ad07da 0x2ffc29d83df0292 0x24b427b877d1856)))) (q (q (q (w 0x1b449386c9123a 0x1cec4998259065e 0x246c10889d902f2 0x3ae00c89310516) (w 0x10d431a862f0cc1 0x24429d823d11b2 0x7ec15681450292 0xe8c07582050b16)) (q (w 0x20744128a0d148a 0xaf449986ed0e06 0xdbc2ca832f0e76 0x2e642ec82590dc2) (w 0x13bc46185d312ce 0x1a840368921124e 0xbc41088003000e 0x5e407a82ff05fa))) (q (q (w 0xa2c48d8301114a 0x3ae00c893113b2 0x964197873b1409 0x64498892709de) (w 0x5e4075814b8422 0x27641788301114a 0x64498828b1236 0x8e6145861c81d7)) (q (w 0x244a11ec0191262 0x8f44f988a503aa 0x283452282550296 0x204440788171002) (w 0x13bc36488c30dca 0x1b449089270422 0x276400386a11246 0x64498828b1236)))))) (q (q (q (q (w 0x8c191821a8297 0x96431881a712ba 0x20fc0a8845483ab 0x25420b82e70842) (w 0x22940fd854d15b6 0x230c0ea89130b16 0x6449884ef0d92 0xc0368921124e)) (q (w 0x25637685950422 0xb9c1d087071365 0x27cc2a68adb105a 0x9453b41d58dda) (w 0x71c03582d503d2 0x5340a485cb0562 0x279c388853b0c6a 0xaf4381881d141a))) (q (q (w 0x229407a8179065e 0x230c376809503aa 0x248449384ef0d92 0x276400386a11246) (w 0x246c12c85d301d6 0xdbc37082110516 0x52c4b38b990b2a 0x184c00c893100da)) (q (w 0x64498828b1236 0x248c2888238812b 0x24c40038927012a 0x9ec4e840078032) (w 0x33cc28c8708812b 0x205c522821101ba 0x24cc34d86c90dca 0x13bc00389251936)))) (q (q (w 0x106400c8931124e 0x7bc2e88095145a 0xbfc4fa8a0d148a 0x20444078817074a) (w 0x247449686e5144a 0x151449084ef0d92 0x24cc14586ed0d36 0x249400c89311936)) (q (w 0x256493806d000e 0x246c4ec800305d9 0x8445cc84330516 0xce4491809512ce) (w 0x24c464d89331242 0x1b400389250032 0x644988237124e 0x7)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,314468809833471633322033012780),(1,15033860148),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(12,16711581748),(13,105563317338165),(14,7674638256168252850309),(17,116561655931021),(20,106390084249003342497554457),(22,54504960150234700260387877024921362500),(23,102763306875732796233130066),(24,3813588059840263222847001787407899843604611144),(30,1040433780048076967),(32,37783396443447944108744764),(34,6235476935654773530676),(37,9150485859658302169097),(39,314473646569853337156956200991),(40,16980287609),(43,8560262138234951311495),(49,62871559003799854209179781),(51,7785431311701242953865),(60,4219216619733235869011128433573952),(62,7563957791726800871560),(64,918838238302544004),(65,389300641935232441916208542080267184160785),(66,1117009262330716185),(77,123616576058105324443631633),(78,1416267478405933110942131799796958503352410144),(79,38388006895682650443612191),(80,1720444884832075841),(81,9187478466036428456068),(83,1376296),(88,8523368657784918950023),(89,103914654621847),(90,1121489227089125521),(91,117660629778485),(111,123703179010133),(112,1787965337627713540),(114,8191327264457543114887),(116,574473094970082798192624205956),(118,309515538777355051912716165152),(119,7084265880767993774144),(127,20771662175343573903664473109309235260),(133,106389051217826615441072201),(134,106390084249006641368006681),(140,2150128559605231334346751075393563),(142,136352394887288),(143,108203546823956623799140399),(144,8560329707622189408425),(147,123705326903431),(149,89620802142363),(152,1032479775164267866584403681309),(156,117660630065238),(159,38388006895649661806395414),(169,74357940935341589365407891),(186,8302003224201131188381),(197,1040437628137422984),(198,66527433515093),(199,136904701550745),(200,38387305766268417840873500),(201,138546787311701),(204,12886237208),(205,125908377215139),(207,2535603289261842429467073706270749),(208,17614319690372888063741565640496234533),(209,10773132750418941878276),(216,71939794170730649237487797),(217,810742502202318980),(218,1026915284316102788),(219,21104030009141631691574042389962506284),(223,1693419987257696329),(225,16979255381),(230,9187586561774139646105),(231,126455515512999),(232,126455515504774),(235,130870057112246264401264648),(236,851279847053607069),(237,124826203092717423957786683),(245,1040449724912705683),(247,7708187196958725059795520710180941),(249,9298258008569567010868),(251,9187469457737461080260),(252,10939588632),(254,7748727257969816292311925057536079),(255,959356339216719933),(256,315820256148460409418912161102249963167880),(257,102266259734690),(259,881448370804924729788666880045),(260,14020088501504192159789),(263,136352327729177),(265,105016045478050),(266,98966516727943),(268,340322912878049595222113151707324710404230),(271,108203214755541699464142895),(272,14093884496544902029359),(273,6896281739058667987302794957733892),(274,108203214755541699262930991),(275,262470492295739760873408970758),(276,2341916595716227707821982196874970546871308372211944341548),(277,7416460400330923974791),(278,33551454981412405991817260),(282,1139542110049312935),(288,9039904516195934159002),(290,125907840344228),(291,9076770979996407218326),(292,102266460979345),(293,29319845722928921511993375),(307,16980017304),(309,9408947493956987871391),(332,11275280437),(338,102762421323925919114084425),(340,574474001627504458328219648134),(341,609136927743874817037295599753),(343,29319698144468333557448726),(345,626466878298031264889001279512),(346,7084252354570109820981),(347,1099008066954502308),(348,1121531562716496053),(357,14020088513049064284205),(360,1031445275377049801),(363,103366958029716727928528918),(370,1121527164602982497),(371,2576168112700238546999185020272672),(372,14020088509750529646652),(373,1139514621721690274),(377,1819512527936544812),(378,126037785274990669888921660),(385,1144037465621373086),(386,1148524020670759074),(388,2576153251072795879985242326941728),(390,1148522919883980959),(391,9187478468785342161058),(392,11275280409),(393,69218419633349396719222920),(394,1040455223410761924),(396,38388006895679902000398401),(397,314471832295657679477908611094),(405,14093884498192559169598),(406,1121530463137759401),(408,80273342496835),(409,126035018231857714398117941),(410,869287647755051080),(411,32039670540121858879045636),(412,4686035998007800537161),(413,887298196832829572),(414,896305396087570564),(415,950348591616016516),(416,124804368744580),(419,107599010100150317097787465),(421,109964048269337),(422,127008962273404),(424,136904231075936),(427,8560262140434175819909),(431,71335183677961896652873934),(432,136352327180313),(433,900759511382589464),(434,106389051190797869844267039),(435,1026937276696404100),(436,1026937276964839556),(438,1032473428561973812063675949092),(439,127008962699471),(441,125357211287577),(444,314474552489441284032781615133),(445,1062977067220328529),(446,138550613057660),(447,12027736550504854511622),(454,8523409190731657134287),(455,8191327264457945768071),(457,628940642424308740978065457294),(458,7969961819875954598024),(459,520005957579189266423322271170029530193988),(460,1035945575865442438),(462,7727890247903465320234632484626505),(465,106390158035981836896297033),(466,4203863354137060191854404140725752395200987188),(468,8412580055267511181376),(469,139652339015799),(470,309521886338924840862033125405),(471,1099005318041018569),(472,1044961022799421613),(473,604186074244249553108496318605),(474,1139528367697231896),(475,1139547059529613432),(476,15385147559110341468186),(483,136904567349449),(484,15053020595190753755202),(486,923326993851793540),(487,117110136160280),(488,126456722931737),(489,932334193106534532),(490,571993587560425658023180025988),(491,869298644079460514),(492,986377388634980484),(493,6494042136800291659911),(494,119860593524899),(497,314474553374930035568724746310),(499,127007083225174),(500,115457101809206639326847023),(501,520008283728189317666372485627078737846354),(504,73753035317191154599526564),(505,9113736533434378551460),(507,7140240105511633487697038190837776),(508,8265042131474249883733),(510,2150170653798176453410861072367660),(513,8523427202930136490153),(514,10939736167),(516,75566940564456010818404530),(517,9150598491986426708088),(518,136904230830144),(519,117110136397852),(520,11843381721201470308412),(521,131401304367238),(522,8781663611061588770958),(526,106389051190801168647921696),(529,6896306499370610969426579409149958),(530,8302025743298712903840),(532,574474002144062851231320973444),(541,1117015866312695895),(542,115457101809206639528173615),(547,8486529200182671515712),(553,1121523864993964185),(557,1531274456747122756),(559,136899398729752),(561,109413420802182),(562,73753035317191154935177380),(566,29319845722928921511714845),(567,8412616123098266935360),(568,12617996333166656798742),(570,1040457423105220809),(571,9408812373322977894601),(572,9002880402216092803241),(573,2048763558749591434808852929445961),(574,9003024534998502449353),(579,999917878962077846),(582,1013428127551529110),(588,7707625167042290613445145379119177),(592,210015244501051),(598,12544240884268099248153),(604,1139536614974103716),(614,9076811514592278274183),(616,107598382910852910686052425),(620,977347096280104984),(621,1135012671898640540),(629,968384431541919879),(630,3449173),(633,107598235323386772274618404),(636,5152341173534668555024111376777366),(637,68010121102126211715899494),(638,58337681405932862709162129),(639,16711139392),(642,1108012517094449353),(645,574474001627545014367587459225),(646,54408155911284314405404804),(647,37783211944483109066154016),(651,4612122919274128515104),(653,1148541614467260563),(654,15100510272),(657,9408956492908697215096),(658,1139531116745236676),(661,32947139744644019507281964),(662,4847810368919319084661649793810464),(663,1139528917520589001),(665,1121514518205604009),(666,1135030266232471708),(668,2454463750953809599533818548191264),(672,106389051204313617334009887),(677,8486529181490973843486),(679,103367843581520306378563606),(681,9150598488138068787264),(682,139104864895040),(684,73752998423703006441930885),(691,70126147101307335890870441),(695,139648178307137),(696,1031448024424554697),(697,314474553190390535588659298333),(700,38387896273771601955954735),(703,123705259196440),(705,8265109703064537825376),(706,136904230830105),(707,74357239909522245437104278),(708,123705259663384),(713,1013428127148531847),(716,574473699433001609407595872390),(718,7748464846418852977324119278141502),(720,15100739705),(721,287233222201082117352451506198),(725,1062977070777794724),(727,13872523567109692366921),(728,113260906135695),(730,1531279404482338889),(732,1112516666678870180),(737,139654687866976),(738,9150337241971252297848),(739,2535595865248236584062326535585824),(742,1071984270166769830),(743,812120101642945080629511397444),(744,14093884498193632993367),(758,126034354072504369630748708),(763,1121530463137636505),(783,59847953106111429574983815),(784,14093884494344268259387),(789,136902083346496),(793,314474553190431071833931915324),(797,12544240887017348177993),(798,1648386740299874350),(802,9408839381174900383916),(803,9408884439714182586569),(804,138548666663033),(805,9003087595839921340580),(813,2576158208877692809053328533602336),(819,126455716831366),(821,136347495694400),(822,4464580494630958309449),(826,37782326460230224746815524),(828,1121531562515169449),(830,99516071067732),(839,869291495843684413),(858,139103724937380),(859,136349643374645),(888,869283249036984348),(891,9408947493956786569375),(894,9076811516241478590614),(898,1711436585126035516),(907,309516445619338753120351690829),(908,139654687866944),(911,136352327729205),(913,127555161366691),(916,812120101421584147895967621137),(922,534850852578084877681074315328),(923,11274723353),(926,127007486189734),(929,136350717116469),(932,262470492148165809933201719312),(933,1787965337157812228),(934,9372080965826292457557),(935,1823994134176776196),(938,126035128795223068785541180),(940,9187541525778134745284),(941,3547445),(942,70125113998060368868745369),(943,8412417925680925843484),(945,3547417),(946,1139538264443338916),(947,69822882543159460287029401),(948,3547421),(949,3547423),(951,3350817),(952,3252517),(953,1013431426489106595),(954,1044928033221836824),(955,9076811514592278274246),(956,14499618272979467206722),(957,1783483730447679532),(958,1819512527466643500),(959,1842030525603495980),(961,38387674854289324141879366),(963,1026930671908069381),(965,136904768676053),(966,544992185599828041),(967,2393564522011669845528404686012438),(968,1139536613296603300),(970,3547457),(971,74357461301979076927676551),(973,3252585),(975,3449161),(976,127556302217379),(978,14942340130748496445506),(980,287231408812343685460319797277),(982,1040455222470844551),(987,1040457422299799716),(988,83569326497816),(992,4686035993059998212127),(994,1121531563521802441),(995,139104864944248),(997,80273342496875),(998,8117540287063797563573),(1000,1026900988382969956),(1004,102763306875727298473566237),(1005,12544348968460132958237),(1007,900800198816596040),(1008,954843394345042004),(1010,126035128849273411341033549),(1011,3449189),(1012,3481957),(1014,3383655),(1016,3449191),(1017,9150346253019401756792),(1018,106389051217824415813468177),(1019,864771401797632064),(1021,269902968788186869195566759980),(1022,309520676712101926535528972310),(1023,13208413752811003355174),(1024,3416405),(1027,972865490711134341),(1028,124826092412252981700476978),(1029,1134987379439861884),(1030,1143994578694602878),(1033,37783396443447944108728380),(1034,58337607564905675761115289),(1036,963850593599782998),(1037,1035908187637710950),(1040,684627416702812184),(1044,136902083592256),(1045,8302003217603390636168),(1051,1040455223679312073),(1053,657604719426961424),(1060,725165861937610782),(1062,8486403099393105141824),(1073,67),(1074,1008886589873487968),(1087,1031430430090764457),(1088,9187509997278986576008),(1089,9003002018649834406021),(1092,564565947730717414970379796612),(1108,711649014467035166),(1119,2535603290470768222057908778188873),(1122,15385147562958430838861),(1124,99135754568056224505602065),(1125,75264118746180302954217619),(1126,1117012568181407864),(1130,8449622213886123122823),(1131,5111783781967674704429161278636185),(1134,14020097521897922011165),(1137,74357239914028594649227399),(1140,37782916805584029322084412),(1141,4686035998007800537141),(1142,8302007721203017785480),(1143,963886881912594521),(1144,35062427820024499074736153),(1146,945889557857576023181557948438),(1148,4464643546125253124169),(1151,14020097521899533074524),(1152,9076798003793396162710),(1155,70126147096801536703266948),(1159,314474553264218049226603929629),(1160,12544222866020157857817),(1161,869299742987010207),(1162,136350717378680),(1167,9371972920119111884869),(1175,136347764326464),(1179,534855084371945943980223701127),(1180,9371972920119112179817),(1188,106115355779234),(1193,8412616104406569263134),(1196,70126220933327874010955926),(1197,4686036011201940070431),(1198,125907236135081),(1200,14093884496543895789647),(1202,70126110225840184923570312),(1204,8043748802220925706402),(1208,1116972980930379896),(1210,1098981675319574661),(1212,9003038032051945513128),(1218,869296994543542434),(1235,1711506404651393116),(1241,126035128817741066922393660),(1242,89618654216292),(1264,954873080286290009),(1266,1008923978503233625),(1267,14093884498194169839678),(1268,1720444885033271327),(1269,103367511432038939215175702),(1270,74960817064825511073480744),(1271,3416421),(1272,3383639),(1273,1720444885033295903),(1274,3416445),(1275,14056855885013754445856),(1276,13023964333070359560284),(1277,2535603292888878138225496202870816),(1278,309521885785522518650746675232),(1279,702645111263600673),(1280,102265387204763),(1281,1008916273667170389),(1283,9408812373322977501337),(1285,8486258962214796730392),(1286,3383679),(1287,75566055071195379099197599),(1288,38388006850642804872568861),(1289,689133764974657566),(1290,8302007698110253547656),(1291,126034243351507530727178313),(1292,7969862721992052097160),(1293,108203214782563847118823494),(1294,8006751685094735937600),(1295,977365239832674376),(1296,977347095474798616),(1298,38388007003775639510253630),(1299,1720444885033213983),(1301,1148555905367113890),(1302,274854729019115366590001463342),(1303,869283249036984350),(1305,2393564522011669832017055712542742),(1306,3137889),(1307,14130642861308324216864),(1309,1117012568382709880),(1310,64987179143083960426365063),(1311,2892117),(1312,73753182891143743537709225),(1313,2393564522011669832017055712854048),(1314,3514721),(1315,1035937876733272169),(1316,9371981942711529709673),(1321,8191327264457543041159),(1322,1720444884831944769),(1323,8486529178192438960152),(1324,84118277095452),(1325,1035953272043544681),(1327,127558852305022),(1328,9150301217023463555192),(1329,139646433239129),(1330,124809201172684),(1331,900804043751358516),(1333,1116976828281159732),(1334,17046683732),(1335,262470492037476332793191841836),(1336,959376134184910982),(1338,7933005284632488460420),(1342,139654620700759),(1344,8560262140434176327816),(1345,977365239832690760),(1346,1044961022799683717),(1347,2251609936497299083896645445173292),(1348,287231408959931151598462992416),(1349,74356907868128918866485383),(1350,3514709),(1351,9297843613625530097688),(1353,1044941227764777096),(1355,3449209),(1357,136354475016245),(1358,14093884494344469831742),(1359,8560329678483520364679),(1361,136354542321728),(1362,8560158544446727987336),(1363,109964048269365),(1364,968358042658701342),(1367,905329639316308104),(1368,38388007003775639376035900),(1369,1121531562716471449),(1370,136354542370936),(1371,108312969576589),(1373,136354877857879),(1375,905329639316308121),(1376,136899399237656),(1377,7822320290747717984280),(1378,136903425425472),(1379,309521885637935051961304080413),(1380,136902620020800),(1381,10330856773201741160456),(1383,8302034753247350694048),(1385,139654687866933),(1388,1720444885033271361),(1389,38388006895682650980876319),(1390,1121531562716471497),(1391,136899399221272),(1393,139648178307193),(1394,9371513496330056687701),(1396,107600485893721058859302980),(1398,292188911588520834529724375062),(1399,12544308438262711230483),(1400,1148555359436914878),(1401,15385147574505182036028),(1402,2535603292888472296343975930331168),(1403,2535603292888472287334577115463712),(1404,3547447),(1406,963869836328353878),(1407,1376309),(1408,136899398639640),(1409,136901278498840),(1410,139654688079998),(1411,136899801382942),(1412,40546159957512829663711936759556931669),(1414,1878051628054650948),(1415,1896066026564132932),(1416,105563317149720),(1417,136903425753172),(1418,102762273731957281459183645),(1419,14020097521899197399100),(1420,2535588435190149223542019976560672),(1421,116560313417863),(1422,8412616123095850721344),(1423,12617996333166656921670),(1424,12654903335411828588576),(1426,8781695141208057897161),(1427,12987449133546133454880),(1428,123155503849568),(1429,940937193163764738970788470844),(1430,9187586568371478134985),(1431,105563317805120),(1432,8560262141533687955592),(1434,37783433354950490037330002),(1436,864776896871931929),(1439,16711122969),(1442,12886237305),(1443,106390084249006641569308697),(1444,9076843046387410395302),(1445,13208332683068834390054),(1446,12886278169),(1447,114852638899398225093468189),(1449,75264081897717705106325636),(1450,38388006895679902000398389),(1451,314470321470415540720478142508),(1453,1121530463204860057),(1454,69823436013043914066174105),(1456,7969709596305985249416),(1457,8560302678878136598664),(1459,810733705035440260),(1460,116561118134325),(1461,972869339471618183),(1462,123155503644737),(1463,136904701681880),(1464,8191327264457341788313),(1465,136352394838112),(1468,1843368),(1469,138552693170293),(1470,6896633338210592097022870706364498),(1471,12581242475301330321500),(1472,124807187701924),(1474,57430950143215849929097358),(1475,8302021240249378193558),(1476,9076811514592278274198),(1477,5756068777312087449624),(1478,62870636594538024132477063),(1479,37783396506503286492831773),(1480,1062977069368344687),(1482,108203214782563847118823462),(1483,9371981927318366920809),(1485,16644571177),(1486,140204376522816),(1487,1843241),(1488,869287647956467848),(1489,2576175540340474259280834415018016),(1490,106390158035981287140098077),(1491,8486403077402872586264),(1492,136349643374633),(1493,1144031963700273247),(1495,8560262142083443753095),(1497,14093884498194169970750),(1499,106390158035981287140532256),(1503,9150589481488032718968),(1504,981897982156210240),(1506,123158255353952),(1507,106390084249001693230137369),(1508,107598678058758090038738980),(1509,14020088509750529458235),(1510,14020088509750529450013),(1512,9150553421901131186296),(1517,69823657410009289765077124),(1519,106389051208817216156344337),(1520,1376377),(1521,1148544913740849353),(1522,8560194582591139094664),(1524,108312969494662),(1525,981897982155816976),(1526,9076798002144061571207),(1528,9298118379385845235836),(1529,62871263855894124295159943),(1531,12886147193),(1533,940872213290279995358088757317),(1534,2576175539736011340464121482543136),(1535,122408425186410819356295234),(1536,119688342092277903713206338),(1538,105563317805080),(1540,981888633421389970),(1541,106389051190801168647585809),(1543,123158188204128),(1545,7822068058931142991945),(1546,16979525696),(1547,7895967656007152246870),(1549,574473094970082794893887996036),(1552,103367511445549738097287199),(1553,287231409033736143941413781536),(1554,65289669010057028514799751),(1555,968389929234120836),(1556,2576168112700718175857000131002400),(1557,14093884498194169970782),(1560,1117002665260949529),(1562,1148538315999994054),(1563,12544240884268300673029),(1566,900803494868099159),(1568,21103888029794898941769543500360318998),(1569,1040457421158785193),(1572,77076990962261284754079877),(1573,139102583193686),(1575,106390084249003342296588320),(1577,170160791926406762045179126039182974386198),(1579,107603142224867673034735684),(1580,9187586568369598701721),(1581,999917878961578119),(1583,2535588431865492539137347690135584),(1585,1121531563521925336),(1586,314474552895283167754157989920),(1587,15638208713),(1588,124826276897696022006521938),(1589,136904567349461),(1591,1121531562515169481),(1592,2576175540340953888138649257287712),(1593,8560081976655523029127),(1595,977398225181523992),(1596,7969714103204348756103),(1597,972864940955279495),(1598,1121515609998917656),(1599,8560262141533687939208),(1600,138555176222816),(1601,105565196853300),(1602,4990042280206309504225031536951430),(1603,8560325171035266678918),(1604,123709420404822),(1605,116561118437460),(1606,8781695141207319584934),(1607,16712015912),(1608,1116979029519417464),(1610,1116972980930379829),(1612,106390158035981836895911967),(1615,9076811512392852299977),(1617,1040457422434017446),(1618,9187383869000824160409),(1622,1008926177124515936),(1623,7121231435306550722696),(1625,684627416702812281),(1626,7896071221203576725568),(1627,604171565363247490315808981016),(1628,1008889887535661109),(1629,5645266682692395049012),(1630,8560329705974398263431),(1632,1008892638462525536),(1633,9076784491345179041942),(1634,864771401797632121),(1635,116561924391109),(1636,102266461036706),(1637,972865490711109768),(1638,70125741290952663082532997),(1639,4259615217133407037068699517697311712884391967),(1640,135802303979684),(1642,1044941227764793508),(1643,37783396506503287298236489),(1645,2576128492272046993798201285656620),(1646,9408843892471847182400),(1647,1008905832601747484),(1648,1135030266232430748),(1649,1035945575865442471),(1650,106390084249006641502658592),(1654,106389936675054051691569169),(1658,67706524308893385548865621),(1660,7859002094869243732020),(1662,815235104430587928),(1664,9187577554024457904281),(1671,126455515504777),(1673,4686035998007800537110),(1676,9187550532977523621985),(1678,309521584181288440345229762577)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2731181 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d1400c8c831261 0xe1c5ae40038006 0x661ee8968800f 0x2ac43b385d51345) (w 0xb9a036c2bd05a6 0xeac04ac1570602 0x22bc28889ad0dda 0x31c44840dd9756)) (q (w 0x2a94036881501ba 0x335c4be80710c1a 0x26b44f2825911b6 0x1d044d4872f0756) (w 0xdf4067898d0a22 0x1b63a2899f0e76 0x6ac3008c1703d1 0x96403689a10176))) (q (q (w 0x376148886a80db 0x2422075c3d70005 0x21fc001414b851e 0x7ee170800283ab) (w 0x846028837d0c91 0x4211bc0c317e1 0xec211cc4cd11c6 0x119211ec5950bd2)) (q (w 0x266a12ac6bf1702 0xe8c21142798a26 0x15140fe803084f7 0x2c543398af68063) (w 0x1f5440086a5059a 0x64a0fec5110b02 0x31e2158c1c311d6 0x64c4cd42bb80b6)))) (q (q (q (w 0x8c40e842bf9356 0xb562a28516858f 0x1514519867305cd 0x1b7c2b1890085c3) (w 0xbb61c283ba85c7 0x268a177c0710625 0x223a185c6c70d8a 0xee2191c89101be)) (q (w 0x15ec0f78229027a 0x1bb42a68a250c42 0x205c522880f141a 0x20444fa88ff041a) (w 0x129c361869f0dca 0x84415f413d8a22 0x8461be8878841b 0x283452281ef0451))) (q (q (w 0x203c40b83a513ea 0x1b9416782c31022 0x1a6c361849d1562 0x2ac2114c5190dda) (w 0x223a1c2ca250d1e 0x1d721d2c5110a32 0x129c43443ab8c1a 0x7c1e943b1896a)) (q (w 0x54e0a980148773 0x11c21ebc1c3133d 0x129423d43e59642 0xde60b1837887db) (w 0x2642200caf30f85 0xfb2219c6a50d46 0x2d321f6c43f0a8a 0x8b438141d383a6))))) (q (q (q (q (w 0x209419585d107d2 0x18a43da8a8d141a 0x10fc20c88bf054a 0x1a8c2a286cd07da) (w 0x8b625285110dda 0x20321f6c4df1609 0x2a7c0f481a90176 0x2f7c429825b00d6)) (q (w 0x271415288010faa 0x138c3a08403129e 0x10fc22b857515ca 0x26b41f6898b0922) (w 0xa1f6c5c30bf2 0xfb61f6843595a6 0x17e41f682b90869 0x1b6463143ed8db2))) (q (q (w 0xa1c48c44358d66 0xba1f6c71907da 0x64c352843f0926 0x1acc19644558386) (w 0xfb42f8845288cb 0xfb65828ad30006 0x10a462180211101 0x15ba010c5eb0b2a)) (q (w 0x1b6448c85f91566 0xa1c1f6899d129e 0x2bb21f6c741129e 0x1c9c1f64429893e) (w 0xeb406a885488e7 0x8442a286ed0d46 0x2184393873307da 0x17e43c5886b0e82)))) (q (q (q (w 0xcb4267886d0922 0x192a23dc8690d62 0xb962ca82e50356 0x21b42fc847b10de) (w 0x21a4358832d099e 0xeb452c447b9606 0x1c9c1f686ed0a8a 0x119463e84910866)) (q (w 0xc43481cd131e 0x100c2fc86d904fe 0xc2328a210736 0x11ea0e6c6e304fe) (w 0x17e436c81cd1566 0x1b645598ade839b 0x73458981cd0bf2 0x117a23dcac5039b))) (q (q (w 0x1b640e6847b1566 0x1a9407f41cd8bf2 0x3fc1648cde81ff 0x136420189af19ea) (w 0x1acc2328c590922 0xfb4376827f0006 0x267c4a0843f0e4e 0x1b64371873f10da)) (q (w 0x11ee3a081cd08ae 0xed44cf84dd0659 0x11ec64086ad0386 0xa23dc1cd08ae) (w 0x120623280b7816e 0x2d541b58b5d154d 0x1c9c32783ed0672 0xc35682bf0902)))))) (q (q (q (q (q (w 0x17e42328d19065a 0x11ec3a081cd08ae 0x12063198472865b 0x73428886a5058a) (w 0x14443528480890b 0x11ca240c47b039a 0xd8c0e684cd8672 0x137c24284810592)) (q (w 0x24ea240c47b065a 0x137c3a08481099a 0x120623d81cd065a 0x2bf2242c27f0005) (w 0x2a2205ac0b50392 0x13760b584cd8842 0x26841a480b5108e 0x24fc54180b70806))) (q (q (w 0x1b8c35285110902 0x11ec3a081cd08ae 0x2d619684df0922 0x115c05a8733057d) (w 0xc7428740b5839a 0x144435285450c66 0x1d044308473016f 0x2d41da887910d6)) (q (w 0x2d623d81cd08ae 0x96c2c0862506f5 0x20d418e88bf0142 0xfb45ef8b170dda) (w 0x1c9c50687d5104a 0xa943da8801151a 0x8443786a910ce 0x73428884570a66)))) (q (q (q (w 0x114c23284c310da 0x2562196c0b50bf2 0x20841c880fb0392 0xb9c05f80d10a76) (w 0x215c164831d10aa 0x13b431d431d809e 0xc7458b837b9046 0x1aa439383ed05f2)) (q (w 0x219c22b802110de 0x130c43685110a66 0x2d42fc845308ca 0x73419686730cde) (w 0x2d42fc845315be 0x1194242431d890a 0x117c18ec31d0922 0x1c44586882c865b))) (q (q (w 0xed2201c2f1076b 0x129437686cf0a22 0x104c0a243b58692 0x201c03587f7015e) (w 0x3d431a8403022a 0x122429d8c7102a2 0xed418088a701ea 0x144431a84a50692)) (q (w 0x24ea1dac6ed0d9e 0x25341f683b5000e 0x1d04393864f1286 0x1a145b781cd0db2) (w 0x34043418cbd0d5a 0x2d419684cb1a32 0x18aa003c31d0bf2 0x1e3a08007063a))))) (q (q (q (q (w 0x250205ac3d7131d 0xc763a081cd850e 0x1c5bc80071216 0xed60038afe865b) (w 0xdb6394836d0f39 0x24fc1f683391275 0x114c39385f70422 0xed400186b30e66)) (q (w 0x17c4196818f127a 0x1b3c2a68094831f 0x63e3a0818e812b 0x117a196c6d51841) (w 0x1bb4027418f831e 0xed614380a6809f 0x2c32003c18f000e 0x5943d4418f8a22))) (q (q (w 0x100e28f8b3487af 0x104e49f82c91121 0x25ea21ac4350005 0x24fa232c4a90966) (w 0x2ba223dc93d0386 0x72465e81e50b1e 0x121614480068903 0x24f2261c73f1282)) (q (w 0x1d0426144ef8512 0x13de14680a68987 0x40423580d509c5 0xe6c2618575000e) (w 0x1a271c003086a 0x1c42287c741169a 0x1c0c31a86290322 0x283441285cd0e02)))) (q (q (q (w 0x1ed454681c90722 0x34405f845b0fee 0x251c367812f0006 0x250c21985110dda) (w 0x12f4010893d163a 0x10d4248893f129a 0x1ccc27187410736 0x17e439383ed0006)) (q (w 0xb92010c4c30a1e 0x17e400184c30d66 0x1c1448020825f 0x14f4284878e8043) (w 0x1894000859c8323 0x1c0c380825b059e 0x1f544128841174a 0x105c2108419141a))) (q (q (w 0x2a243da8801151a 0x218c58e80ed095a 0x250c35189470736 0xb9628c86ed0d9e) (w 0xb844fe82cf0001 0xabc2a28bfd0322 0x24f425e893f01ce 0x1b3c376851905ca)) (q (w 0x250c1f6894d0d46 0x17e409787270e66 0xa245a68947110e 0x218c3a080211672) (w 0x130c21a8491000e 0x4be1448a1c8043 0x1d0421a80070dc6 0x131c4c442af8042))))))) (q (q (q (q (q (q (w 0x151421442e5857e 0xb9428886a508e6 0x130c15784570e66 0x131c49f80e70daa) (w 0x1d0424284351276 0x2622010c0070042 0x82157c2e509a6 0x54a003c0070506)) (q (w 0x9fc4a0402184d2 0x1404057833a82a7 0xd2a134c4691106 0x28341f542e58e82) (w 0x306a1a5c6cb13e2 0x79c0d480e919c6 0x1c43078007194a 0x124c288845881d3))) (q (q (w 0x1f640c943eb887e 0xd6c2cc43ed8386 0x76124801c86b7 0x9262278565141d) (w 0x327a16fc2df0005 0x3102214c6db0892 0x151424f80e702c2 0x113e4ba8002886b)) (q (w 0x129c288813d1561 0x11ce2f98c8c827b 0xa242c381126d 0x31c00140d581aa) (w 0x13e365804e818f 0x2bd2261cc5f1485 0x2c62271c6ef0a0e 0x2792283c627083e)))) (q (q (q (w 0x17bc2b345098e8a 0x1efc4138b2a8a1f 0x1da409a45158d4a 0xa09ac51f0a2a) (w 0x9cc00141a5834a 0x346068800284e7 0xa169c2d30005 0x33c00142dd85ba)) (q (w 0x36613680d8819f 0xa05fc0bf0005 0x30c00140bb8176 0x32e06580028187) (w 0xa06bc0d70005 0x1ae400145178d66 0x158e35e80028abf 0xa0d4c1a90005))) (q (q (w 0xb64001426584ca 0xb6e16d800285b3 0xa0d5c1ab0005 0x9b40d941af835e) (w 0x9c613880028367 0xa2b3caa50005 0x764001456f9102 0xae615c800283b3)) (q (w 0xa175c2eb0005 0x2e04001457d96fa 0x163e4bc80028b17 0xa11ac2350005) (w 0x9b448345998cfa 0x16ee53880028b3b 0xa2e0c26d1635 0x334400145c3996e))))) (q (q (q (q (w 0x174632280028b97 0xa189c3130005 0x9b428645e999fa 0x17ae39a80028a1b) (w 0x99a159c2b30005 0x11e4001426784da 0x17be1368b5288f3 0x2d9a207c40f0005)) (q (w 0x114c00145f184da 0x17de3e6800288a7 0xa090c1210005 0xf3c00145338a66) (w 0x8561368214879f 0xa0d8c1b10005 0x844001426d86fa 0xdf657e80028423))) (q (q (w 0xa036c06d0005 0x954001420d841a 0x8de11b800284ab 0xa1d5c3ab0005) (w 0x8f400142ef85de 0x3a60748002847b 0x264a001c50f0005 0x1562287c999000e)) (q (w 0x1b443545598b2a 0x1022fcc291050a 0xa1403640418a3e 0x17e62fc89088c27) (w 0x23722b6c56d16e1 0x11da30cc51913ee 0xeb223bc4490976 0x270230dc6690ce6)))) (q (q (q (w 0xa144e4461d8516 0x20dc2ad88e7061e 0x130411c87770b76 0xc3e41b88e70892) (w 0x280405980d90b1d 0x10dc476858d026e 0x316c1c4848701ee 0x140413480af0b26)) (q (w 0xc3c33f86871106 0x130441b855b11ce 0x21c2059c2d10892 0xe344e481050522) (w 0x1304214848d084a 0xa142fb41058892 0x9a622484c106a6 0x2ce08280b309f5))) (q (q (w 0xd4c0fb82691391 0xd4c18a84490166 0x309412340b38166 0x7e419e41058712) (w 0xb4608080cd017a 0x33405e81f90799 0x9a435b430f8202 0x41418785f703ee)) (q (w 0xd4c224847d0cfe 0x41605984c1085a 0x50c44182410015 0x130464f86fd0be2) (w 0x520a1c1050892 0x123424380130432 0x1a1c44185f101b2 0x41422484c10cfe)))))) (q (q (q (q (q (w 0x50e0a18ace83ef 0x1cfc10cc29112e1 0x2adc1394241879e 0xe432e80a50102) (w 0x316c346848700ae 0x10dc26082390712 0x2e2400c848a8103 0x130464f823901fa)) (q (w 0xf742ad85008033 0x3f419d848d0256 0x4207ec0190d0e 0xe24260848d170e) (w 0x1d1404081868257 0x220c08284370b1a 0x120c260844908d2 0x11a406c80fd0256))) (q (q (w 0x130400c867f1106 0x2402040c1050892 0x123400a855b03ee 0x130400680c3015a) (w 0xa441e740fd820a 0x1b6c0fb888312e2 0x164c22484c10cfe 0x61e07e80810ac2)) (q (w 0x50c2c980d70481 0x3f40408561030e 0x41c41540818982 0x8e4168833b048e) (w 0x33408284490982 0x2cc08081f9017a 0xcec07b812a81fb 0x7e407e867f08d2)))) (q (q (q (w 0x130408080cd017a 0x2ce08280b30892 0x193428084150021 0x10dc2c683c3026e) (w 0x4ac24180330072 0x41422484c10712 0xce34380b30102 0xcc01cc2831041)) (q (w 0x20406080d501a6 0x10dc0ba40338166 0x20406080330032 0x6608284490166) (w 0x2a8a019c6ed199d 0x3c443b80818512 0x148400a8429091a 0x1682059c0190a52))) (q (q (w 0x5424680b301e2 0x2ce00c85290a42 0x119c1de8c5b0771 0x2cc00c88e701fb) (w 0xe042ae838d086e 0x3f2082c4490982 0x101408240fd8702 0x2cc21b855d01fa)) (q (w 0x3f447984c10032 0x10dc05980190982 0xeea07ec55d0e7e 0x2c19e833b18ce) (w 0x10dc07e80110ee6 0x6429085290166 0x82c10340198982 0x3f60e181928167))))) (q (q (q (q (w 0x1c082c2911295 0x25a45988bc0820f 0xc8c44d412b918e 0x1b60368908826f) (w 0x32620a1c0c71135 0x32c4b8417582ae 0x2ec3f9811501ee 0x18bc2ff85a6830f)) (q (w 0x2e41e6419386aa 0x85c0d941f7818a 0x1a242dc8759004a 0x181c0d585aa8367) (w 0x82e0ab809e840f 0x15ba10bc5ff1999 0x26a413f80bb182e 0x42401d8b848473))) (q (q (w 0x7941098cc90222 0x305c0f48273190e 0x9fc46d80bb0356 0x31f4288804f115e) (w 0x1a2434986e90922 0x268c08086af0472 0x182c644899f000e 0x2a3422d41099352)) (q (w 0x7a40ce84f30fd6 0x2f7c423806b04b6 0x175c1a4818f0faa 0x9fc15c84911506) (w 0x267c559898d0a22 0x268c2c8860b1912 0xcda109c9a9000e 0x2bdc09a841f00ea)))) (q (q (q (w 0x104c01585490ae6 0xdf417388471122 0x4540a8817702de 0x321a11cc6ed134a) (w 0x8e450980f30352 0x1c4d186d3133e 0x1b9c351860b05f2 0x322408489a10426)) (q (w 0x8e609d89a9127e 0x25f4423834909b9 0x267c11c807100d6 0x322408489a10d46) (w 0x104418f4239927e 0x211c063816b0826 0x5ae49f823b04b6 0x12940278239115d))) (q (q (w 0x268c22b80e912fa 0x84c0b586e7000e 0xbe408489a10d46 0x32244cf89a9127e) (w 0x3a4067898c81d3 0x33e4288898c81d3 0x9fc644899f01d2 0x1c9c4d440e9927e)) (q (w 0x26aa074c0e9135a 0x26aa074c0e91896 0x67433a41098e66 0x26a43a080e882d7) (w 0x84e3a089a881d3 0x3a410983b5127d 0x1b2109c28b01d3 0x84c49f806d851e)))))))) (q (q (q (q (q (q (q (w 0x52c074421381d2 0x37449f80e90c26 0x52e1f7853681bb 0xf141dd805b0679) (w 0xf0403885ee8473 0x66c19e89710682 0x3341ac80cf017a 0x1432120c5ff09aa)) (q (w 0x1ba2123c95d0cbe 0x8e406782470366 0x66c05e86bb019a 0x135402d83c10086) (w 0x1c7a0d9c3590bfe 0x10c0d98743157e 0x33c120805b0782 0x6ce1ac84d50bfe))) (q (q (w 0x6cc11cc285019d 0x2994316835e8367 0x195452042418a6e 0x1ada123c3590d76) (w 0x1a2414281b318de 0x10e400f8073048e 0x6cc1ac83c10776 0x19542d540738bfe)) (q (w 0xd6400f8025078a 0x28c35b40258bfe 0x960d9819b004a 0x9423f8b2d0d6d) (w 0xa1403981b30d76 0xf2c1d78398804b 0x33843a283608147 0x9403982478732)))) (q (q (q (w 0x9a614281b310ee 0x118c53686dd0811 0x13d424f816117fa 0x102c12089b70896) (w 0x1a9c16682690706 0x140c2ff845713b6 0x21dc35d80730146 0xa144d4889b0366)) (q (w 0x28e0d98267004a 0x28c3db8791048d 0x1cc0d9835910ee 0x3382051c025050a) (w 0x1c1cc873f0e66 0x85403980250146 0x2a1406c40258366 0x942348691089a))) (q (q (w 0x17fc0d983590d76 0x17463f8010804b 0x112c2ce833f0326 0x11a406980c10d22) (w 0x17fc1ac86bb0336 0x109c1764073804a 0xa6c4b840a38022 0x36632a85a681a7)) (q (w 0x30419e83410776 0x149c05186bb0336 0x17fc01280730a62 0x7c10b40c186b2) (w 0x9403985270182 0x1ce06a802586b2 0xeec2fb84370481 0xcf41e683d3067e))))) (q (q (q (q (w 0x9406185ff0336 0x2eba060c07306b2 0x304051c0a3085e 0x17fc01280d706b2) (w 0x64e0d989148183 0x856188828f10b9 0x14e20c9c1b30326 0x282c5c5849d0d36)) (q (w 0xc2c435886d10f2 0x81c32c81e6842f 0x1ba401b80430326 0x35c1ec8baf0d12) (w 0x9406080c30336 0xde35d83590bfe 0x29c5d482a3042d 0x1ba401b83c100ba))) (q (q (w 0x1aec344859517da 0x14942b880730366 0x112c2fb84f10a06 0xf645d78439082e) (w 0x30c0cd80d70182 0x3641ac85ff004a 0x35c06083d9175e 0x1aec0cd80250186)) (q (w 0x852012c5ff06b2 0x1741e740378366 0xa141488bf70626 0xde01b81b30336) (w 0x2ea427b89ed0625 0xe6c51081b30336 0xdc01284d308ae 0x28840978005001a)))) (q (q (q (w 0x9401b84570736 0x30c06b897080e7 0x94269803700e6 0xe6c1418a2080e7) (w 0x1cc012803708ae 0x27c42a288f4804b 0x15141144037941a 0x123c0158c2680e7)) (q (w 0x16cc235836b06fe 0x284407e40c18dc2 0x4be352857281b3 0x3f20c9c02b0845) (w 0x180c22940b7816e 0x8560ce8bc8840f 0x1bac3388c570e15 0x261c16b89a8842f))) (q (q (w 0x91e14888688483 0x21aa133c5f91351 0x2a0c52942698512 0xb4607b846b130e) (w 0xb5e00387411289 0x25c2176c33901f9 0xc2e053806100aa 0xc3e43785df10cd)) (q (w 0x134218ac2bd0b15 0x9e444e43238bae 0x70c4d64279874a 0x58c0fe41c3933a) (w 0x9a6074826883fb 0x1b407443398dc6 0xd5614789b680db 0x29a1afcbe1136d)))))) (q (q (q (q (q (w 0x1794558436183d2 0x4843e8437d8956 0x17942ef881b014e 0x2f12090c5d30bb2) (w 0xdfe449851f1562 0x32c3a280bb10c9 0x25fc47c89ae8707 0x13e4348850506de)) (q (w 0x1c3437080b10722 0x16941b440b18d86 0x1420384850786 0xe3602d80f7090e) (w 0x16c5f083131111 0x20bc54b81bf12fe 0x3c243853b13d2 0x2c44d88a2f000a))) (q (q (w 0x26dc0bc86f10a3e 0xe6607b898f0e82 0xb0c1678a0d0065 0x2ac41f1880f0602) (w 0x25fc25581bf0bb2 0x26c41cc836b0712 0x3dc431851f0162 0x1b0c3788a2f02f2)) (q (w 0xce4c78741136e 0xcc058c73b04d9 0x33c0368383178a 0x29c00189ae8067) (w 0x17642f285df1362 0x26bc0d58be0837f 0xce08880328733 0x224c28f837d1789)))) (q (q (q (w 0xaf40fd82df04da 0xed6053897f136e 0x26ba1dcc05917c1 0x157c2b1826d171e) (w 0x9cc0ee84808777 0x26144d782650692 0xee41dd835f0006 0xcbc372881113de)) (q (w 0x12ac34f800f037e 0x224c4db86c912fe 0x263c3a084eb018e 0xed402c8cae8007) (w 0xc07582710396 0x13ac4c78741001e 0xb7c1bf826c8007 0x72e25582bd03f6))) (q (q (w 0xa3c0eec259014d 0x26c42ec81cb065e 0x26dc275897f0006 0x852001c98f0e82) (w 0x9944d782730692 0x279c05841cb83aa 0x123c29d871b1376 0x172c5d086950086)) (q (w 0x72c10181a508f2 0x204440789ef141a 0x31c44986e50776 0x1a7c07b800f00b2) (w 0xbc4275897f0956 0x2f843a089b70d92 0xd520e5c741136e 0x7240c541d58e82))))) (q (q (q (q (w 0x75405380590317 0x6fc00181cb1362 0x1d044db84eb12fe 0x6ac05341cb931e) (w 0x6742f6839883ab 0xf6c5f042158956 0x8bc3728811042a 0x12ac34f86c90396)) (q (w 0x13ac4bf81bf0006 0xcc4c78741136e 0x6fe03680cf0706 0xdf42e98c73014d) (w 0x8c428f89bb1562 0xc841368893060a 0x7ec16f82dd01d6 0x12ac00181bf057a))) (q (q (w 0x26dc01984eb12fe 0x33c036898f0e82 0x452001c383001e 0x61426280f7024e) (w 0xe03683830006 0xce45689f31339 0xf52093c1f911cd 0xbc4c9418587ce)) (q (w 0x2a5c372866f0d8a 0x1a6c3ea87d71002 0x60c6098538837f 0x5d20e5c69b02a2) (w 0x271444a88b30a26 0x5d44464215894e 0x6fc2bd422f9156 0x6a453a8c1a837f)))) (q (q (q (w 0x183419a8a930626 0xe6c05d84c900e2 0x2674152898a860b 0xc4e5588813138a) (w 0x16f45e682cf16ad 0x27144de8441068a 0x117422d866d112a 0x20444fa880111f2)) (q (w 0x1a6c372880f0fda 0x18e466d83848643 0x2f3416787ff0c4e 0x26444c981cb11fe) (w 0x218c190899d111e 0x27d44d3880f0fda 0x1bfc1d286e51022 0x1e1c19b41cb8d36))) (q (q (w 0x1bb43f289610056 0x260c3ef845d08b6 0x72c533898b1302 0x28344d383130176) (w 0x2044407880113ea 0x18040dc86c90dca 0x96454981df0bea 0x32c34d86ff13c2)) (q (w 0xe94397806d060a 0x72e0018be1019e 0x852117c22f1315 0x2054117803311f2) (w 0x28345228313057a 0x204440788171002 0xe9434d89e10dca 0x6540d281ab0d92))))))) (q (q (q (q (q (q (w 0x33c18282590396 0xc5f0872f00da 0x2543af888c8067 0x1bb4169881512a6) (w 0x6ac52d8939007a 0x1c8c2b381e903ce 0x1cbc1d280330ba6 0x1b418289e104b2)) (q (w 0x31c0018be1019e 0x48468e40338162 0x2ec00b87df1076 0x33c18286c9018e) (w 0x19402c806d0006 0x9b45f0803300d6 0x144c44640338e76 0xecc10d403d92f6))) (q (q (w 0x129404a41958b16 0x2f340db41cb8a26 0x27245ca8a9d0646 0x1fb450687e9104a) (w 0x2a340c585d30372 0x159c0ef87b50f76 0x2ec089863b12e2 0xbc410281a50196)) (q (w 0x23cc431832f102a 0x72c45c86a50a26 0x62e06789990dda 0x62c15e837b0e05) (w 0x266437686a50a26 0x1fcc0f4418b819e 0x6de05d81ab0c02 0x1b3c0bc818b030d)))) (q (q (q (w 0x266437681cb1172 0x30541364187819e 0x6dc4e08187062e 0x27744c380c71136) (w 0x1b412c83050e82 0x61e00180cf0066 0xcc0c5c3171829 0x6e605d8970836f)) (q (w 0x18c40ca41df89d6 0x72c45c8913035e 0x77c4c380c71136 0x26644798327064a) (w 0x32c2b186ed019e 0x6ec0eb87dc832b 0x27242c0819d0bba 0x134210816304e6))) (q (q (w 0x129442782650362 0x9744a486510cae 0x77c19789870476 0x266406588f30ac6) (w 0x29d41e1404d819e 0x27c4c384170bfe 0x43c08888b90396 0x1444479815102f2)) (q (w 0x134063889b0dda 0x144406580c71136 0x65405d80cf1332 0xc03681b704da) (w 0x27044ee8187014e 0x1a944cc404d8066 0x27d44c38703004a 0x27cc04f882d0842))))) (q (q (q (q (w 0x5e40c188b9109e 0x4b2012c6ed02a2 0x2340a681450aca 0x2aa448981b9001a) (w 0x33c4cc81cb1172 0xb4c16e81df130e 0x146401286ed01d6 0x7ec13682df1136)) (q (w 0x32c4ee88f3057a 0xc03689c1009a 0x20b44f9400d8066 0x962528349031e) (w 0x261c5418a750915 0x1364b880f711e6 0x1aa425283490999 0x1a1434a8272811b))) (q (q (w 0x144c0b1808d009a 0x31c2e5889b0176 0x1b406789990006 0x1b840e7404d8066) (w 0xe3404984f9147a 0xb4453a83950606 0x3dc04689871506 0x226c4b8851302c6)) (q (w 0xc2ba80c70176 0x1b4067899911e6 0x32c0da81f1109e 0x61c00685970066) (w 0x3c407b89708127 0x213c049804c821f 0x24e00680330196 0xdb2096c5130285)))) (q (q (q (w 0x50e2f184a50692 0x50c4c3805b0371 0x29c026819d0126 0x32c0678999025a) (w 0x213c0018187001a 0xd24394404d8066 0x77c4c385e3094a 0x1e7c4f988b902f2)) (q (w 0x1c0c40e8823141a 0xaf40fd826d0dda 0x1aa4053884f009a 0x32c0678999025a) (w 0x61c006806d13ba 0x1282026c0030066 0xd1c0a68a6f0a76 0x244c0448397033e))) (q (q (w 0x19bc33b84410fce 0x208c45c879d105a 0x1c0c01289b301fe 0x9b444d821d0dda) (w 0x7ec16f82dd01d6 0x23cc4e78863057a 0x12942f181830d52 0x97440a405b8692)) (q (w 0x2ec04389708127 0x105c1d380470152 0x23cc4e4802d0182 0x77c4c384a5021e) (w 0x33c4cc80030306 0x2c9a016c03300da 0x18445e6866102da 0x1e6401685b316ae)))))) (q (q (q (q (q (w 0x189c1e487790ede 0x14ec31a84990c4a 0x9b437689e70e22 0x273c18b810110c6) (w 0xe8c3ce80970d52 0x81458788230faa 0x13f41788a9d04a2 0x1b3c479809303ea)) (q (w 0x16c586882d0276 0x4b405385e3021e 0x261c25283490b2e 0xc026818303be) (w 0x3406580cf1332 0xcc036818713ba 0x94058402d8e76 0x77c4c3802d1172))) (q (q (w 0x33c4cc804d0306 0x1b44ee800d0196 0x1cbc3a080330006 0x361f580fc8007) (w 0x1f443f085e10319 0x263c2a388ac804b 0xce33c80a6805b 0x22e444d85190129)) (q (w 0x4843ef404d8dda 0x7e452f88e680b7 0x6344e7804480db 0x24e0b182d4808b) (w 0x8ac397884f13ba 0xcb404bc8b902f2 0x124c22a87b513e2 0x32c4db889b12e2)))) (q (q (q (w 0x1d143a080bb018e 0x632060c00301fa 0x29c00180c10bb6 0x4b41478a6a825b) (w 0x6fa096c0a70e82 0x9b413c85d502ae 0x264428488ad005a 0x29ac52c898f0e76)) (q (w 0x33c063800308d6 0x1d0417787450b66 0x18345498271102a 0x96408081f900e2) (w 0x2922016c12d0756 0x114397854b12b6 0x205401680fd0182 0x9643068a9304e2))) (q (q (w 0x16cc00187410756 0x7e409682ef00e2 0x8a4058402d8202 0x1764397899d0a8a) (w 0x2964431831714d6 0x263c0168a67132a 0x1d040018745019e 0x1a941d28782808b)) (q (w 0x2e5c0c640b181fa 0x6344c340c193ba 0x2c42a283710696 0x11543da843f01fa) (w 0x1640d58a92825b 0x6342e98a5b148e 0x32c00189870fbe 0x11401685b30176))))) (q (q (q (q (w 0x1cbc06041438e82 0x16cc06780c7025a 0xc01680451406 0x26da016c7410e8a) (w 0x1d040a1802d0f1a 0xb60018745008a 0x79c0d581c91379 0x16401682591526)) (q (w 0x177c2f28121014e 0x1162e980bb0196 0x1cbc42580931399 0x11b445a81790456) (w 0x26c444b8983074a 0x3f401680cf018e 0xc06f8497087e 0x2f840e48abe8127))) (q (q (w 0x24e02280930183 0x45202cc059014d 0x22ac0bc80f30772 0xd8c4bf803d08da) (w 0x11ac080809309c2 0x125c21f80cf018e 0xf600180df008a 0x1c40f482711029)) (q (w 0x29c3d082590756 0xe9423688a9051e 0xf4432801700b6 0x31c06580df092e) (w 0x3f421f80bb019e 0x25a00bc5d30006 0x32c4b8843f08da 0x5c44d851f0176)))) (q (q (q (w 0xc24980fd018e 0xf43d689b6807b 0x272405d80cb12e2 0x15da01ec02d002e) (w 0x12540588545073e 0x1f543a289b7023a 0xf44c383ed1002 0x31c00b889b0a3e)) (q (w 0xc07e86a5019e 0x2f34167852a802f 0x8b459a870303de 0x27743768545087a) (w 0x10fc016872f14fa 0x283424a851f139e 0x209440087d50f6a 0x1a944c383ed151a))) (q (q (w 0x5c0c6889b01fa 0x6345b98003018e 0x213a01ec003002e 0x1340a881630456) (w 0x1eb44db849305aa 0x2724063889b01fa 0x2ec0658971005a 0x63439789dd007a)) (q (w 0x22b200bc003002e 0x31ec506899d144e 0x1b94422880f0e5e 0x1d14270898f1a3a) (w 0x11439d826d0d36 0x29642358a6711de 0xb4001850f0d8e 0x30400b80cf0b32))))))))) (q (q (q (q (q (q (q (q (w 0x5c2cc850f1326 0xe3a0802d019e 0x132c00380f11195 0xb60c589da802f) (w 0x29a01ec1e5014d 0x243c0164045955e 0x7ac0c2402d8602 0x2ca202dc4c908d6)) (q (w 0x21b2049c2850006 0x11ca04bc003051a 0x94c10d40b18c86 0x261c252827a8183) (w 0x115401589a909d6 0x200452281811922 0x243c41688311136 0x273c18086cf13e6))) (q (q (w 0xc355854d0e82 0x58457b41218a22 0x57443e412d8a32 0xb24097414382ca) (w 0x267c136843f025f 0x301205ac98f016a 0x1e843fb41458542 0x5b618882a102bb)) (q (w 0x1cfc4b887451689 0xa2446341798676 0x29c15181268307 0xa7429980a6830b) (w 0xa4c04e85451032 0x1c9c405880d0a22 0x231c25481690e66 0x1c3a081271036)))) (q (q (q (w 0x5e4432833b0662 0xda41ef83670fc2 0x29c306816c813b 0xcec1f381270546) (w 0x61e04e897106ce 0x174c053816d0ee9 0x1f8419d818d004a 0x2744b883670736)) (q (w 0x17d43d04025830e 0x325204ec1270332 0x216c0cc80cf0e82 0xa44012c0250676) (w 0x943a08182830f 0x61e19d818711e6 0x2720c5c72711f5 0x17940cac0a702da))) (q (q (w 0x61c19d819b0fbe 0x1e840c141998ba6 0x49c40d85dd014e 0x1f7c0cc88f3000e) (w 0x61c2e9833b0336 0x49c2548b088307 0x1bb419d80070d5e 0x5e443287e10a22)) (q (w 0x2fa40c387651016 0x7bc01841998682 0x27c450687d5104a 0x13a43da8801151a) (w 0xf74006843f0a8a 0x234c39e824507ce 0x65c2ed85e511ce 0x1b0c25386a50dda))))) (q (q (q (q (w 0x1f840cc8971032a 0xcec1a187cb0306 0x1d94405817910ca 0xd045f481870ba6) (w 0x340b6806c801b 0x23ca018c33b0ba6 0x3447d80310e4e 0xa4c0ae400d8676)) (q (w 0x49c0c385fd0e6e 0x7ca018c33b000e 0xd045f487650e82 0x61c19d85fd0d5e) (w 0x6640c540318062 0x61c19d85fd0062 0x1b0c36289b48063 0x1b940c7881080db))) (q (q (w 0x1a7c253859700da 0xd3425c818482bb 0x2fa41a0816d91ee 0xc44b8833b030e) (w 0x61658688108307 0xd0c3f0815d0305 0x25c4006817910ca 0x57619d81870062)) (q (w 0x103a069c03101a5 0x7fc38241838a32 0x33542d488c70c4a 0xc4435d81970c02) (w 0x2fa41a080d30306 0x21940c3833b02ba 0x27d4018897102f2 0x27414c80ce81a7)))) (q (q (q (w 0x1b9440880d310b6 0x12c42cb806d001a 0xcec0ae819b0fbe 0x25c40bc8865030e) (w 0x2fa41a0816d0062 0xc44b881870676 0x3434d816c801b 0xcec0c3803112e2)) (q (w 0x202a006c34117d2 0x9fc3fb40318e76 0xa243fb40318062 0x27630680a680db) (w 0x2b0a069c7331015 0x1bec124415d88ca 0x5e62b5838e82db 0x3f20c1c31901f9))) (q (q (w 0x1f0407e418785aa 0x65667280fc8317 0x10720cbc6cd07d1 0x1a940174199894a) (w 0x76004801c805f 0x17aa0bac51902e9 0xb1465d419b8006 0x6ae31c8578833f)) (q (w 0x3b20d7c4950b45 0x185c51640ed894a 0x6d630a87fa8363 0xb820dbc57d14d5) (w 0x1b3421a41b98d9a 0x6fe33282168377 0xd2407e86a5035d 0x72e12680a6835f)))))) (q (q (q (q (q (w 0x29a0e7c24f014d 0x95c05341a5834a 0x77e30280a683af 0x29a0f2c60f014d) (w 0x181c05341e98c02 0x7be2fa80a683d7 0x29a0f8c5fb014d 0x90c05341f384b6)) (q (w 0x1ae03580a683f3 0x29a037c06f014d 0x194053407180e2 0x18603080a680cb) (w 0x29a02ac055014d 0x6a4053405d80ba 0x7160e280a68353 0x29a0e3c1c7014d))) (q (q (w 0x69c05341c98392 0x6b60d680a6834f 0x29a034c069014d 0x79c05341e183c2) (w 0x29e0f180a683cf 0xc40f1c0031989 0x862018c0d312e2 0xc6018882101a6)) (q (w 0x34e2b181d50b59 0xf020ffc6af16b5 0x2f92102c4c900e2 0x78a10ac09d00de) (w 0x6cc49e41e3850a 0xf020d9c9431276 0x34a10bc071013a 0x200431d40d383d2)))) (q (q (q (w 0x5ac1b042198a22 0x2f7c5f581f300d6 0xb1458b8825148a 0x5ae25285110d4a) (w 0x5ac22982ed1031 0x85c3ef8727101a 0xf4c19e87410fee 0xf3446b87e1191e)) (q (w 0xf6437f800d067e 0x21940808007024e 0xc40f189710e7e 0x60c393880c82d7) (w 0x137c40c87df06e2 0x235c3f0816b0996 0x1bfc006873f10ca 0x1d043fb881b0062))) (q (q (w 0x49c1ec83cd067e 0x4040f18971000e 0x1d0414387f6801b 0x360f18971001a) (w 0x18fc52f833d0b91 0xe2018c80d0682 0x323c3c54039801a 0x7bc0184127852e)) (q (w 0x1d0403640318dba 0x1b64b8800d1042 0x5ae036800d1965 0x2aa018c0311019) (w 0x1ee03d81cb00c2 0x19820c1caef0e9d 0x1ccc4a641cb83d2 0xd8210bc74103c7))))) (q (q (q (q (w 0x7e4101421b839e 0x13541ad41cf839e 0x2741e14005800a 0x144434421d80e2) (w 0x1640b5422990f2 0x41e08389448457 0x8b606b80c310c9 0x352117c09d1501)) (q (w 0x90e257898f0536 0x90c124c0c910d9 0x2a041c481f6849b 0x7de04e807111be) (w 0x93e1218cc110d9 0xb8c10e84271959 0x7dc12780f70712 0x2794121886d0922))) (q (q (w 0x263a0fbc28f049a 0x7dc4bf84ab0492 0x1c9c4db41f78486 0x7fa0fbc1f70487) (w 0x15a424341ff83be 0xb8c46f8969195a 0x93636b8ab28493 0x2504393829f136d)) (q (w 0x26da127c2810006 0x46409942518516 0xd5c53a411982aa 0x25fc22880670492) (w 0x12ac50380f50ada 0x237c39389b713ca 0x26da033c4570922 0x19c647809d07f2)))) (q (q (q (w 0x323c1264067849e 0x263c126c24f04a2 0x1732033c8b100ce 0x292129c38b0392) (w 0x79c1e285b107ea 0x10c41e5809d03e6 0x92408a80a58312 0x7cc1b0424980e2)) (q (w 0x924065858284af 0x1c9c4db84ab12fe 0x4ec18b81f70922 0x93c126898f00ce) (w 0x2794121406784fe 0xa033c24d00ce 0x4ee3a089b7050a 0xef2033c0671282))) (q (q (w 0x14bc1a985f70296 0x11dc2248c35195a 0x52c1c485ba8297 0x21b4141814b91be) (w 0x19c65c424992fe 0x12dc4bf805d045a 0x19c436872b136e 0x1cac4db84b70492)) (q (w 0x19c43681f70922 0xa8c4db42499282 0x21b412489410e82 0x12dc121424980ce) (w 0x936033886d12fe 0x8b2127c7271535 0x1244127814b00ba 0x92414e824d03ee))))))) (q (q (q (q (q (q (w 0x90a0a5c06710da 0x21b40a5899f0946 0x12bc121414b80ce 0x19c436814b131e) (w 0x103414889b680cf 0x52c09d886c8297 0x52e145813b9282 0x7de1b086570b51)) (q (w 0x33c116c27f0275 0x92606385348487 0x14ec1a185010145 0x4cc52a8461022e) (w 0x5443b48a0d09da 0xaec413881d1046 0x36428f88b10e06 0x32c03688930592))) (q (q (w 0x10fc12480bb018e 0x1a1c121898f0d4a 0x114c4cf82b90d16 0x26e4376822d191e) (w 0x26dc09d82870e66 0x19c4dd84910296 0x280c067898e80db 0x323c229899f00da)) (q (w 0x52c4db813b050e 0xa2409d406d845a 0x29d2036c06d10da 0x9fc06740a388a2) (w 0x224a08bc7411282 0x2d603680c7016a 0x250437486d71376 0x11ac64785170e82)))) (q (q (q (w 0x1d044a0827f022e 0xd84333803c822f 0x1d0405a89408267 0x1d044a0846b04fe) (w 0x2d61a8811709ae 0xc4a04117863a 0x4ee4db828b050a 0x79456e4117822e)) (q (w 0x79608b8b6c8297 0xff2116c06104ad 0x1c4450d8c2b044a 0x1bb4365859116ae) (w 0x90e08b8b28844b 0x94a124c2910421 0xd82126c09d0c7e 0x71401a8203034a))) (q (q (w 0x836142820c849f 0x94e0f781c71691 0x2c008801502d5 0x7a40ea85aa8017) (w 0x2d8c5f481328023 0x27410e80710712 0x5628d84370982 0xe2127c24f03c1)) (q (w 0x19a01cc05900ca 0x32d449e425993c2 0x97608b899e84b7 0x221c1f883150081) (w 0x7a40ea8563018e 0x9641428cd71286 0x24f44a285d90d8a 0xa2c390894d1276))))) (q (q (q (q (w 0x1cb4607828b165e 0x22e045800a8083 0x4c004800f02d5 0x3e39780408013) (w 0x2182009c4a700cd 0x6a40b54015802a 0x10607b80f10266 0x28a033c1a50435)) (q (w 0x13242b68a070196 0x132402081148147 0x29409540f180e2 0x10405182e3018e) (w 0x218403884c901e2 0xa2c148809d118e 0x96a020c285001e 0x29602080a38516))) (q (q (w 0xa44007828b0029 0xba00ac0a3014a 0x144440089f505d2 0x10639680408147) (w 0x2cba052c1f906c1 0xab413940f1818e 0xec0e7814f0ba2 0xf41b0803f061a)) (q (w 0x1c40998cdd00ce 0xa442368861114e 0x3c4443843f0012 0x14440ea8563048a) (w 0x24fc4a0894d088e 0x3c009828b08f6 0x10400a85d3050a 0x3c1458552801f)))) (q (q (q (w 0x3e64586e30082 0x5601e80430265 0x1060eb806f06c1 0x2532007c72f001d) (w 0x10e49d89430432 0x16a078c25d10d9 0x7c4038820506ba 0x3de65181c9070e)) (q (w 0x13242858c4900b5 0x11cc12681ef00e2 0x2f8c34883870c7e 0x7542b183f080b7) (w 0x9ca095c1ef0b2a 0x1c8412441f184ca 0x4ac66b8942840b 0x16c59742199276))) (q (q (w 0xa14102828b0432 0x79a102c00f0d92 0x8660f781f9038e 0x4e2102c205181d) (w 0xc209cc20501fa 0x94c32382030042 0x7542b183af0ab2 0x1b743868595047a)) (q (w 0xea2010c24d03de 0x229a018c93b0256 0x86e29d854704d6 0x9211ec80108a9) (w 0x105c1df80cb0176 0x1f5458f857706d6 0x80c10d823d0f86 0x40403880670432)))))) (q (q (q (q (q (w 0x14440f7863f0dba 0xc45978021049a 0x4e4145893f04b6 0x4c142800f0012) (w 0x9740a2400f840a 0x1cbc102800f1282 0x15407d861e801f 0x3a009c3910392)) (q (w 0xc123400f8e5a 0x3c142828b127a 0x98c2218808801f 0x6641b287a4804b) (w 0xa3c00740318a82 0x4e6001886e801f 0x250a0a2c2c11795 0x33c60241398272))) (q (q (w 0x21820ccc00f052a 0x6660cc800f0472 0x29e0ea81e9014d 0xd820ccc2910331) (w 0x6b603481eb035a 0x81625884b510cd 0x320ccc72f0331 0x33c5fb400d819a)) (q (w 0xb1415a421b850a 0x221c0ab88a68473 0x22c05441438286 0x2a045c17100fa) (w 0x7cc03e808b0856 0x30401185aa8117 0x452011c631034e 0x22a054c16f01ea)))) (q (q (q (w 0x18b40e5408b82e2 0x13ac665816a82df 0x5aa0d3c071018a 0x49c43041cb80aa) (w 0x49e13f8ac50e82 0x8f64a085111299 0x9fc39981270e82 0x91e11e893c824f)) (q (w 0x2672124ca8f10d1 0x49c35b424d8e9a 0x106451b8960824f 0x966370879684a7) (w 0x49e093873f0d6d 0x226a12ec27f125d 0x14644cc82638192 0x26dc12e82658a22))) (q (q (w 0x9fc551425d824e 0x14640f1425d84ba 0x1d0413f8941110e 0x1ccc123426b84ba) (w 0x9743a0826b0192 0x97439f827f024e 0xf842a481b4824f 0x1c040868581176e)) (q (w 0x20044fa87dd08b6 0x43637687610ec6 0x244a0dac0090405 0x2451542038012) (w 0x76600481d884bb 0xbaa075c00901d5 0x2419f426b8012 0x9c60048bda84db))))) (q (q (q (q (w 0xc3213dc0091029 0x2453a42938012 0x73e00481ce852b 0x82127c009049d) (w 0x2f401c40098012 0x40463b80f51432 0x22e4140802188d6 0x237440e8a0d13e6)) (q (w 0x1adc4cc855513b6 0xa5e4db894b1136 0xe8403581fd109d 0xdd40f485bf06c2) (w 0x108c33b89c10382 0xe8c22d8b150c76 0x1f543f7819d09da 0x237405186751046))) (q (q (w 0x77460a89db059a 0x252c35b89cf024e 0x129444d86ab0da6 0x261c14b8281136e) (w 0x2e744ee41c19392 0x2efc0a741c18382 0x2440da81250406 0x1ac01c86310c5e)) (q (w 0xdbc2d5802b038e 0xd0c11381e106c2 0x67422184411382 0xbc31d845b0746) (w 0x844cc84a50cea 0x29144f988b901ea 0x208c4128a0d09da 0x276c16688dd103a)))) (q (q (q (w 0x1cbc0f789dd182a 0x1adc4e7812703ba 0xa044db894b1136 0x252c3a289870382) (w 0x10642e7402184fe 0x1b2c016889a8057 0x22e44ee854d1392 0x842648071072a)) (q (w 0xa044a5872f0d6e 0xaa2016c27f136e 0x1c41b081e70392 0x252c14085f303ba) (w 0x9fc35b8021005a 0x3242010c71f0e8a 0xe2016c9cf0326 0x43a017c1150172))) (q (q (w 0x8a017c02f018a 0x189c13d89c103d2 0x1c041658b57057a 0x2ecc54e8703028a) (w 0x1ed45468a0d104a 0x1b2c35381dd12de 0x28d41d140238dda 0x8c016409192c2)) (q (w 0x24425f89990d4e 0x1cec4ed86ed0922 0x27244c386b70042 0x13b40164023824e) (w 0xcbc15e87031046 0x7740c0802305e2 0x24425f89990d4e 0x1cec4ed86ed0922)))))))) (q (q (q (q (q (q (w 0x27244c386b70042 0x48445c4023824e 0x276c25f89990046 0xba011c6b70e76) (w 0xb635b80210302 0x252c01680230239 0x8e4db827f0502 0xa04016c02d1295)) (q (w 0x8e35b80230992 0x132421383810439 0x8e13f8022805f 0x1adc262827f0059) (w 0x8e0118b9f0046 0x44c64881c903cd 0x844a5802d03ba 0x9fc01186b703de))) (q (q (w 0x943da40218502 0x8e43181830e96 0x6e01087410035 0x960f08d0f06c1) (w 0x321200dc27f0035 0x229c07a80a90b82 0x1a14021882d13e6 0x2acc374894d127a)) (q (w 0x7fc64787330072 0x1c00b84cb0db6 0x1d044a782810e82 0x1cfc0a9402d84fe) (w 0x1c9c01680398e82 0x229c5458132805b 0x283413789f3033a 0x2374413881d0eb6)))) (q (q (q (w 0x10e12f88870472 0x11045378b57023d 0x1fc41b581450596 0x20bc10e89f50666) (w 0x105c20d841f105a 0x5fc04f89f31082 0x10c0d381511092 0x1bb44a3807110c6)) (q (w 0x250c2c889450d96 0x85c4a2894f127a 0x52c0ff8741000e 0x182437486990d0a) (w 0x9fc36d84cb005a 0x6c39380390502 0x40a00dc1270042 0x86427804b02be))) (q (q (w 0x2982016c06102d5 0x6c201cca19019a 0x153c0cb83ff0216 0xdc522824108e2) (w 0x207441289f1141a 0x261c4b7851911ba 0x151453e85750876 0x98c00d89a913ba)) (q (w 0x266201bc6b70e5e 0x1cbc4ee803705da 0xde4c3801b1352 0xe64cc8a1f0071) (w 0x124c288840113d5 0x151437680390087 0xe639789dd14fa 0x151c44d8301121d))))) (q (q (q (q (w 0x6c4d48a7d13ba 0x32402189988097 0x277453e86ed0096 0x1c401c88b90a8e) (w 0x1adc35380370736 0x314a01bc01b1352 0x1cbc01b40398b8e 0xde140892f1296)) (q (w 0xcaa021c2650d6d 0x1c0c40e8a0d04ea 0x1cbc4ee85450dda 0x10c353801b1352) (w 0xde4a58037125e 0x10e029805f04d9 0x226c06482b11331 0x26a435b8037059a))) (q (q (w 0x1cbc4ee892f0036 0x3201bc27f1296 0x186c521400d817a 0x32025c1650a32) (w 0xdc335400d98f6 0x8cc0a7403784fe 0x3626b800c80a7 0x210202fc741128d)) (q (w 0x3a4435400d801a 0x1a402e816a8123 0x27e2a4825280d3 0x1b2030c0610395) (w 0x14f427140a9893e 0x221c1bc800c8173 0x1d0410b88610192 0xa0c0488545006e)))) (q (q (q (w 0x117c01b400d8036 0x32444340bd8506 0x1bb45838ac7018b 0x21842a28217001a) (w 0x6c14180910e32 0x2da413f80370e82 0xdc39380370e82 0xa0c39f80f0801b)) (q (w 0x3600680370036 0x33601b82831601 0x24408b82b10019 0x13fc14180cd0036) (w 0xdc39f827f006e 0x9bc22281a0801b 0x1d6c404841f0836 0xbf417f86191082))) (q (q (w 0x5440bb8827103a 0x8e408a88dd121e 0x218c06480ef110e 0x1a9c2a286d100be) (w 0x1244399894d0dda 0xb5c3a081b30b22 0x1c5648071000a 0x124c562825f191e)) (q (w 0x2f439f80b50936 0xa0c006801b0122 0x243c0624005806e 0x2b140028b070602) (w 0x1ccc2498545129a 0x1b44006873f016a 0x1d0400d809105ae 0xdc1418719017a)))))) (q (q (q (q (q (w 0x9fc01b87270502 0x360cc894e800b 0x1200dc1991375 0x3c0e14005850a) (w 0x17e007899c806f 0x8a205ac267127d 0xbb449d40bd81fa 0x2e6a062c28b127a)) (q (w 0x1406740c98e66 0xd8401a8236819b 0x7540f481dd03c2 0x1922077c94d000a) (w 0x154053410b819a 0x29e00281f9038a 0x42c066873b1809 0x1b6c019410b8522))) (q (q (w 0x16e40a54113897a 0x140ef81d506b2 0x21dc1448554822f 0x42e08589db019a) (w 0x33443c828901dd 0x1ccc0668879051a 0x84c43540ef8216 0x35442a410b800a)) (q (w 0x476002887300e6 0x7841b08035079d 0x140ea81e903ba 0x33443b828f17ee) (w 0x48600280d4823f 0x782061c0050185 0x77406b83610b8a 0x140ea80c303d2)))) (q (q (q (w 0xa44144828d1296 0xd40b5411f823e 0x7741b081e101ae 0x140ea80c303d2) (w 0x23c09488cc824b 0x2182047c14d0292 0x142fe874108a6 0x136c32b8024824f)) (q (w 0x172c34485a901aa 0x158c0ea81df0066 0x47c00380ef0dfe 0x49449f40d5800a) (w 0x93a0a2c11f0226 0x1ba42e5832905a6 0x7e41274149800a 0x140ec82d90297))) (q (q (w 0x5ac0a480d482a7 0x35c2b181d50186 0x356002811f03be 0x49406a84cf1281) (w 0xa240854149823e 0x242089c11f0226 0x1b8c089829d18d6 0x54c42a415f823e)) (q (w 0x2b041b885450096 0x1b54077887110ce 0x57c08b8c3d000e 0x35c061816b019a) (w 0x77c06a81d504aa 0xa1c1448005023e 0x5fe28c820a82bf 0x47c37181270121))))) (q (q (w 0x57c0a2828d02be 0x1d040678860824f 0x33e0af811f000a 0x39c2a2851907c9) (w 0x253c59c888706e2 0x1c9c0a98ac9128a 0x57c00380ef024a 0x45c09380cf093e)) (w 0x30c0b580d504aa 0x47c0ef80d703aa 0x33e067828d000a 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,314468809833471633322033012780),(1,12953264180),(2,53),(3,2040039),(4,9408879935013364596776),(5,14631420108),(6,105561572974656),(7,17114497145),(8,1062975419294580776),(9,8523364123394603802664),(10,8560325187527941095464),(11,1121514518138265747),(12,123709488275657),(13,123153759019104),(14,7674683292164526555269),(16,5679688767733557450826603154317334),(17,551323399825957297818099601973514837475332),(18,8560325174884228694056),(20,106390084249003342497554457),(21,812120101642985617424204243012),(22,657605269384118312),(23,968387732828266536),(24,67299306957264459480380537973057519647),(25,1121531562515169320),(27,1139528367697019001),(28,20771540433842114880613154476613959702),(30,1044926384022028328),(32,8560194579840212541480),(33,950343643813781641),(34,905329639114735656),(37,2535593383625649662643498148962333),(38,614066017811379571079953260632),(39,314474552710815725917550682143),(40,16980287609),(41,67102393539581683508134038),(42,79723788034088),(43,8560262138234951311495),(44,84121834545192),(45,9408879927316784029736),(46,110510113611816),(47,116556689252436),(48,80274080735272),(49,62871559003799854209179781),(50,84121834528808),(51,1044930230432989224),(52,110510717607976),(53,84122371432488),(54,15033172057),(55,110510650499112),(56,110511187370024),(57,172884214037704915515739414656665107464221),(60,4219216619733235869011128433573952),(61,7674624745369370665000),(62,7563957791726800871560),(64,136354542321689),(65,389300641935232441916208542080267184160785),(66,1117009262330716185),(69,8043496574799511093288),(70,30528956027997586175819793),(71,41210571069401369635521929132110831736),(72,117655797940248),(73,123158255312992),(74,38387896215218208723165213),(75,1008912425845948457),(77,123616576058105324443631633),(78,15638011944),(79,314473646016451012746042482720),(80,1720444884832075841),(81,126035128903314407846223932),(82,1044931331824353320),(83,1031420531667165224),(84,123151275712537),(88,1040449724912885926),(89,107598678058756990325628973),(90,1117010361103941672),(91,572010484829167681),(92,309520072249192119220941848608),(93,10268860468),(94,684615321202122776),(95,10537295924),(96,8707732500884695056524),(97,1745043),(98,64080448001965785644539991),(99,10537345076),(100,16980115497),(101,10268745780),(102,1745049),(103,15369674849),(104,10537181236),(105,1031448572635545640),(106,125908578639912),(107,14295277620),(108,4685864854623413854237),(110,117655865049152),(111,123703179010133),(112,1787965337627713540),(114,8191327264457543114887),(116,117658012811350),(117,106115557081140),(118,37782658542155949306093600),(120,123159664394264),(123,8523427204579470811176),(126,8322211925),(127,2535603288354815978322932972199996),(130,136352327270425),(131,105559961894937),(132,136903559970902),(133,14362001432),(134,25669038773104548490410963945863709725675737055257),(135,9150553418602596302968),(137,1031441418428096552),(140,3166850113202627131669033479984881500049104925),(142,289945834524735025519807229782898699141144),(143,16644874453),(144,1745053),(149,8523427202930135433256),(150,2535603292888472269315779217039385),(151,38388006855146405641068573),(152,1032479775164267866584403681309),(153,8560325168284608544808),(154,37782178872753090413699084),(155,9150598488138068492316),(156,1026875694917255192),(157,136354475483232),(158,314474553374930040517063884831),(159,38388006895649661806395414),(161,864778000343506977),(164,1031441419099177000),(165,70124560514664015889596456),(174,954873082366664793),(181,9798992004),(182,990912328974688415),(183,9335124483916388761640),(186,106390158162085375241347101),(188,972895730904850567),(191,4686035998007330332701),(194,1697907642959831108),(195,572010484829167648),(197,572005537026842655),(198,66527433515093),(199,15385147560759407583300),(200,292183169080179185646930468886),(202,12986944728738264948768),(205,65289410570970968495751220),(207,689119468102099005),(209,10773132750418941878276),(210,95118829191208),(212,90718635196456),(213,4686022491058282995759),(214,1031434827398684712),(215,3800484190580992712726),(216,33551455035463848864268334),(219,841874185760141396425384280116),(220,314466089824209518744547098646),(221,38387453493360439626801177),(223,7221164290312465483973489165377604),(225,1144053407936053374),(227,127005338427432),(228,127004801294376),(230,123158187999273),(231,12483698728),(232,126455515504774),(233,12885237785),(234,125905154768936),(235,106114751537192),(237,124826203092717423957786683),(238,12953460776),(240,1044931881714614312),(241,136902083575872),(242,123151745474625),(243,1044931881714384936),(244,15638241320),(245,128108474212392),(247,15638257704),(248,1098981675722113076),(249,11879456808),(251,73753035317191151377776680),(252,11879702568),(253,139101174472756),(255,1121522215726293032),(256,315820256148460409418912161102249963167880),(257,106115691282591),(258,900803496478777433),(259,9187509991233014669364),(260,14020088501504192159789),(262,138552827412601),(263,136352327729177),(264,138546787024920),(265,117658012532788),(266,905332389907144744),(268,127005338173480),(269,14295761017),(271,108203214755541699464142895),(272,14093884496544902029359),(273,6896281739058667987302794957733892),(274,34897343597550057887119129673395410492580658888748),(277,689131016531509288),(278,1044925283235307560),(279,7969916788280344510504),(282,1139542110049198132),(286,9298167925025503092800),(289,123153423269975),(290,125907840344228),(291,9298167936027263213632),(292,9298113859840010592280),(293,29319845722928921511993375),(294,9372081013107238641757),(295,70124560519167615516966952),(296,136354475016257),(299,1044925283235332136),(300,8523395679382683246727),(301,7896161332229927927872),(302,140204578291884),(308,117655797940289),(309,139100905914420),(312,8523395679932774531204),(313,1098981675118133300),(316,1135023664799686749),(329,140200551743647),(330,968384434159108228),(338,102762421323925919114084425),(341,609136927743874817037295599753),(343,1135044009858662472),(345,626466878298031200566765748248),(347,1099008066954502308),(349,7969898751339229552775),(351,138552828133500),(355,126456656355462),(361,106115557187636),(364,103916399468596),(365,139100906020916),(367,106115556941876),(370,136902620020761),(371,2576168112700238546999185020272672),(374,572010484829167689),(377,1819512527936544812),(378,126037785274990669888921660),(388,2576153251072795879985242326941728),(389,9150242665829321605160),(391,8412616101108034379800),(397,314471832295657679477908611094),(412,136903559659585),(419,107599010100150317097787465),(432,1044931881580167208),(436,1026937276964839556),(441,125357211287577),(450,32071195498580538706124423652719689816),(457,628940642424308740978065457294),(462,7727890247903465320234632484626505),(470,309521886338924840862033125405),(472,954846692007223385),(475,1139547059529613432),(483,136904567349449),(484,15053020595190753755202),(487,117106981371928),(488,126456722931737),(491,287231408812343685460320067613),(498,240188780772721991279255486486),(504,73753035317191154599526564),(505,9113736533434378551460),(507,7140240105511633487697038190837776),(513,37783433354948290812723229),(537,125358553669749),(551,1098981675117879348),(553,1121523864993734708),(554,186923486994517),(557,1531274456747122756),(562,954873078675611673),(567,8412616123098266935360),(570,1040457423105220809),(573,1139528367697559616),(598,12544240884268099248153),(609,170160791926406762045179126039183645704224),(620,977347096280104984),(621,1135012671898640540),(630,3449173),(631,116561118134297),(643,20771540443746541889260902150129844241),(647,116556286443604),(650,15938549880221915062332),(651,16712114228),(654,15100510272),(657,9408956492908697215096),(662,4847810368919319084661649793810464),(666,1135030266232471708),(668,2454463750953809599533818548191264),(681,9150598488138068787264),(687,16980549684),(689,16443547700),(703,123705259196440),(706,136904230830105),(707,74357239909522245437104278),(708,123705259663384),(709,124807187562548),(720,15100739705),(727,13872523567109692366921),(730,1531279404482338889),(737,604171564736004140367616573464),(741,135802303840308),(742,1071984270166769830),(744,9408839381174766108724),(756,684620814129266712),(782,136354743484481),(793,314474553190431071833931915324),(798,1648386740299874350),(813,2576158208877692809053328533602336),(858,139103724937380),(891,9408947493956786569375),(907,309516445619338753120351690829),(908,139654687866944),(916,812120101421584147895967621137),(932,262470492148165809933201719312),(938,126035128795223068785541180),(945,3547417),(946,1139538264443338916),(948,3547421),(949,3547423),(952,3252517),(956,14499618272979467206722),(957,1783483730447679532),(958,1819512527466643500),(959,1842030525603495980),(965,136904768676053),(970,3547457),(973,3252585),(978,14942340130748496445506),(988,83569326497816),(994,1121531563521802441),(995,139104864944248),(1005,12544348968460132958237),(1011,3449189),(1014,3383655),(1018,106389051217824415813468177),(1022,309520676712101926535528972310),(1024,3416405),(1027,972865490711134341),(1044,136902083592256),(1062,8486403099393105141824),(1073,67),(1122,15385147562958430838861),(1124,99135754568056224505602065),(1130,8449622213886123122823),(1140,37782916805584029322084412),(1144,35062427820024499074736153),(1160,12544222866020157857817),(1167,9371972920119111884869),(1202,70126110225840184923570312),(1241,126035128817741066922393660),(1264,954873080286290009),(1266,1008923978503233625),(1270,74960817064825511073480744),(1271,3416421),(1273,1720444885033295903),(1274,3416445),(1276,13023964333070359560284),(1277,2535603292888878138225496202870816),(1278,309521885785522518650746675232),(1279,702645111263600673),(1286,3383679),(1290,8302007698110253547656),(1291,126034243351507530727178313),(1296,977347095474798616),(1305,2393564522011669832017055712542742),(1309,1117012568382709880),(1311,2892117),(1314,3514721),(1323,8486529178192438960152),(1324,84118277095452),(1328,9150301217023463555192),(1329,139646433239129),(1333,1116976828281159732),(1335,262470492037476332793191841836),(1344,8560262140434176327816),(1347,2251609936497299083896645445173292),(1350,3514709),(1361,136354542321728),(1368,38388007003775639376035900),(1370,136354542370936),(1371,108312969576589),(1373,136354877857879),(1376,136899399237656),(1378,136903425425472),(1380,136902620020800),(1381,10330856773201741160456),(1388,1720444885033271361),(1389,38388006895682650980876319),(1393,139648178307193),(1398,292188911588520834529724375062),(1400,1148555359436914878),(1402,2535603292888472296343975930331168),(1403,2535603292888472287334577115463712),(1404,3547447),(1411,136899801382942),(1412,40546159957512829663711936759556931669),(1414,1878051628054650948),(1416,105563317149720),(1419,14020097521899197399100),(1422,8412616123095850721344),(1426,8781695141208057897161),(1428,123155503849568),(1436,864776896871931929),(1439,16711122969),(1443,106390084249006641569308697),(1445,13208332683068834390054),(1447,114852638899398225093468189),(1451,314470321470415540720478142508),(1456,7969709596305985249416),(1461,972869339471618183),(1462,123155503644737),(1469,138552693170293),(1471,12581242475301330321500),(1477,5756068777312087449624),(1478,62870636594538024132477063),(1479,37783396506503286492831773),(1480,1062977069368344687),(1485,16644571177),(1486,140204376522816),(1487,1843241),(1489,2576175540340474259280834415018016),(1490,106390158035981287140098077),(1491,8486403077402872586264),(1492,136349643374633),(1497,14093884498194169970750),(1499,106390158035981287140532256),(1503,9150589481488032718968),(1507,106390084249001693230137369),(1510,14020088509750529450013),(1512,9150553421901131186296),(1519,106389051208817216156344337),(1529,62871263855894124295159943),(1531,12886147193),(1533,940872213290279995358088757317),(1534,2576175539736011340464121482543136),(1535,122408425186410819356295234),(1536,119688342092277903713206338),(1538,105563317805080),(1540,981888633421389970),(1541,106389051190801168647585809),(1553,287231409033736143941413781536),(1556,2576168112700718175857000131002400),(1560,1117002665260949529),(1563,12544240884268300673029),(1575,106390084249003342296588320),(1586,314474552895283167754157989920),(1588,124826276897696022006521938),(1591,1121531562515169481),(1592,2576175540340953888138649257287712),(1597,972864940955279495),(1598,1121515609998917656),(1602,4990042280206309504225031536951430),(1607,16712015912),(1633,9076784491345179041942),(1635,116561924391109),(1643,37783396506503287298236489),(1654,106389936675054051691569169),(1660,7859002094869243732020),(1673,4686035998007800537110),(1678,309521584181288440345229762577)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2731181 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x35408984cf03c9 0x35614380cf023e 0x5245cf80971281 0x25e00280cf01aa) (w 0x17a420b869f07ad 0x5bc43b88690762 0x7840b582350176 0xb6c01381f9049e)) (q (w 0x442c5834304d6 0x75404b862d0eca 0x622008c00503d2 0x15c0e78b6b02da) (w 0xd8401e81330016 0x3dc0388245002a 0x31c0f481d5005e 0x4ca013c4c9000a))) (q (q (w 0x1d1a017c16b00ca 0x21da02bc575062e 0x4402b40cf8516 0x2f7c05187d480af) (w 0x1641b081f3109e 0x261c09584a5005e 0x14d444d80270592 0x1a9428880c70176)) (q (w 0x15c007899910ee 0x25c0f480110422 0x42c0ea83170aea 0xa541e14011800a) (w 0xc5c5cd801080af 0x31c29a80268023 0x9e00280970006 0x356002873b0565)))) (q (q (q (w 0x2bd442b853b029d 0x8cc05780ad012a 0x3ac42a8b8b0462 0x1a42e182bd05be) (w 0x1041b081e100ba 0xec4124886103ba 0x8445bd80270dda 0x15d404b856301aa)) (q (w 0x9e00281e903aa 0x347402c82571081 0x24ec4268887005e 0x1b2400180c70176) (w 0x25c0f481d50256 0xd42e140ad800a 0x2ac41b081e1057a 0x9244308ba703ba))) (q (q (w 0x27842b18211015a 0x25c0f481d50256 0x52c01740ad800a 0x162c05d826b05b6) (w 0x2b439d876510c2 0x75404b80270256 0x21ea013c00503d2 0x36002800d0006)) (q (w 0x3c00680270215 0x36008828f012e 0x9e43b80031295 0x360028011001a) (w 0x162c02c80a504d5 0x7a435a8765005e 0x4600281d50176 0x53c13981291811))))) (q (q (q (q (w 0x73c01d85d1011e 0xf429180f30526 0x914017806706c2 0x2ec0f4800900e2) (w 0x2600281d50ac6 0x213c0db8a3f17bd 0x1384095802f18f6 0x7a405d8009130e)) (q (w 0x22e443b857503aa 0x1444249843f0496 0x266405b89dd01fa 0xa2c006846b012e) (w 0x2618b8b9b000a 0x7cc3e98ced1081 0x1c4443836118d2 0x10fc24e81d5018e))) (q (q (w 0x1514235825b0ba6 0x3c4a780c50dda 0x25c001893d01fa 0x2ff2047c28f000a) (w 0x170c15e82df1716 0x774020836100ba 0x1444430856303aa 0xa3c002809710d2)) (q (w 0x174c05e869f093a 0x21ec1768867031a 0x23c04b8869001e 0x240138009001a) (w 0x361488009800a 0x1405f801f02d5 0x9e2c58b08803f 0xd8400f805d07e1)))) (q (q (q (w 0x158c16f81dd0b16 0x140f481d5012e 0x158c013401f841e 0x2ea400f4027800a) (w 0x7e00680090202 0x7445e880af00a5 0x165402e8069058e 0xd840f081ad177e)) (q (w 0x7540ee82451612 0x17fc04b89990ac6 0x14e002873b13b6 0x1d8408682cf0145) (w 0x23e35281610a26 0x1343768ba900a5 0x144c042873b13b6 0x61c4d482891296))) (q (q (w 0x40400f889b02c2 0x3404b89990012 0xd45658c8480a7 0xfcc3488595008e) (w 0x774584836103c2 0x25c2b181d503d2 0x1bb40478ba9000a 0x139c39d89db009a)) (q (w 0x165c0c389a900a6 0x58428980850aea 0x25c4cc82891296 0x2400f889b0202) (w 0x2e7200fc00d10c6 0x7c4ee80090512 0x1ccc1084009801a 0x7e004800d800a)))))) (q (q (q (q (q (w 0x158c0ea807103ed 0x1a241438035800a 0x2b144348a2118de 0x180c1cd86e3012e) (w 0xd43448032808f 0x21ea01ac60309be 0x24401a8861016e 0x2437183c70e4e)) (q (w 0x66c0a88194806b 0x62c6348b070fa6 0xa1c4a786ed0a8a 0x10fc24984df0e82) (w 0x81c3938213000a 0x1d0400f8047006a 0xd458880050012 0xd600480470e82))) (q (q (w 0x1514063804b111d 0x25ec4ce849b06e2 0x1b8c04b850f158a 0x1c9c2fe84530426) (w 0x2dc5644047800a 0x4441c9405385da 0x14ec1b0803d0076 0xcc025805901e6)) (q (w 0x2ec1f9889f005e 0xc04b81d5018e 0x84c4c583710daa 0x1c9c4e685fd08a6) (w 0xa1c0028009000e 0x14c38c824b1176 0x10fc24985110e4e 0x7c01a86d5008e)))) (q (q (q (w 0x242fe84530426 0x2fc0b54033800a 0x8b401284db014e 0x29145ef883503e6) (w 0x9c15e8b17104a 0x218437686a503aa 0x1c2fe88690e82 0x1bfc04b82490012)) (q (w 0x1d044308287000a 0xd40ae88670012 0x2b0400f80970066 0x31a00fc0090066) (w 0x25c2774033800a 0x1416c81f0806b 0x93c068816a8077 0x158c05f803b039e))) (q (q (w 0x78a01dc00503aa 0x2cfc00f40478512 0x39c576408f8012 0xf1c4a7893f0a8a) (w 0x144435284a90e4e 0xa2400389450da6 0x2400f8741006a 0x7cc4204035811e)) (q (w 0x136c57b80250842 0x9c15e803b1672 0x754393894f0dda 0x1bfc1238465000e) (w 0x17f43a0893d0d4a 0x1404b85750012 0x23c1448ac9051a 0x26004801f006a))))) (q (q (q (q (w 0x210408a80430555 0x221c0a1816301ea 0x31c00281510006 0x1b6c22984cb002e) (w 0x42200fc005000e 0xa2c4cc402581fa 0xc49e873f004f 0x2404b8869131e)) (q (w 0x1ce44364035800a 0x342008c0090022 0x14169403b800a 0x29600280ba811f) (w 0x35a053c0050195 0x140d140ad800a 0x2ee0028516815f 0x158a05ec0050abd))) (q (q (w 0x140fd40c5800a 0x32e0028a58818f 0x3aa068c00514d5 0x1405f40d5800a) (w 0x35e002844e817f 0x114a075c0050b95 0x1467c40ef800a 0x3de00283ce81e7)) (q (w 0x1ca084c0050421 0x1416f4073800a 0x44600281d4821b 0x6a2001c0050005) (w 0x140d24113800a 0x19e0028066822f 0x34a08fc005049d 0x1409c40d3800a)))) (q (q (q (w 0x16002812a824b 0x2940f588d5005d 0x4408441278222 0x42400180c88023) (w 0x4400487b90022 0x25040ff82508023 0x161a064c00301e2 0x2dac1f983f10d22)) (q (w 0x5404b84c5024e 0xbc02c803d007e 0x5608880c5014a 0x4bc45c84911429) (w 0x2ad421f80df01b2 0x42c09b855301be 0xfc064873f002a 0x2940178059007a))) (q (q (w 0x2404b80030066 0x560f481110b66 0x24436873f019d 0x15fc01a8011002a) (w 0xd4008801510da 0x240e640118012 0x445cf80030022 0x4600480110f72)) (q (w 0x5605380a502d5 0x1c09d402f8576 0x4400489b110da 0xfe39c8108807b) (w 0x11d45cf80970009 0x441458945000b 0x37c085803d0006 0x272202cc035007a))))))) (q (q (q (q (q (q (w 0x331a064c73f000a 0x13b422c8491005e 0x2c5c45c882302f6 0x18bc28f80d90592) (w 0x34c15b81370686 0x25c06281110066 0x27742ca843f0d4a 0x2445cf873f0e5a)) (q (w 0x272401a803f0192 0x16401e873f0022 0xc02c873f1296 0x14435403f807a) (w 0x21c4003887701be 0xf40088035007e 0x12008c291000b 0x2400889b70b0a))) (q (q (w 0xd601d816a8013 0x2a8a002c2890009 0x2439f80050022 0x2639f8986800b) (w 0x4615f8025076d 0x26da012c05f1331 0x129c036401b8036 0xfe6028876807b)) (q (w 0x16618486630cb5 0x4615f80370021 0xde49e800310d1 0x226c02fc6a3169d) (w 0x1b6002828b1382 0x24f204bc0cd007d 0x412062c097004e 0x31606280c98512)))) (q (q (q (w 0x2b425d80e502d5 0x51c091808a819f 0x5c407d808700aa 0x21e066887680ab) (w 0x26a2045c0cd10c1 0xa544b240d38516 0x27403880a5014e 0x1fd2072c0050992)) (q (w 0x19cc50b40f18a92 0x1294173857b0faa 0x42e072898681f7 0xa2c088c03310ed) (w 0x21dc22b810a8247 0x42e062828b1736 0x49e0b285130119 0xf5c0b584171719))) (q (q (w 0x1ac0bb80a5014e 0x234427412983e6 0x59428986a90252 0x144e08349094a) (w 0x42c07d854d1172 0x48c44d851302ca 0xbe436788771736 0xa2c4db80c51382)) (q (w 0x2182085c289000a 0x392091c10b0066 0x6142d7412b88ae 0x4ac237893b163a) (w 0x221c2898861007a 0x48c5cd80051282 0x414062810b1296 0x34c49f40c58216))))) (q (q (q (q (w 0x80c19740c5818a 0x422069c10d02e6 0x1a402b410b8e76 0x5fc20b809d0186) (w 0x8bc0054057815a 0xa5406781790aca 0x2b406180f700d2 0xc10284910247)) (q (w 0x4ac02b88568257 0x48442a8491040a 0x48a02bc10b0006 0x14fc11241238976) (w 0x1c041c288710c4e 0x3dc0be81d70026 0x20d44fa87ed141a 0x204440782cf0586))) (q (q (w 0x219c3728ab11a3a 0x25442b8123061e 0x42c376851900ae 0x21cc34e812110aa) (w 0xc5c4318869024a 0x4e00286c30006 0x4a02bc0ad02d5 0x15a009c0c50522)) (q (w 0x4c59440578186 0x4e14780c50006 0x1bc10a807d06d1 0x7741c3883500c6) (w 0x295c0a8815b082e 0x92409e8ba315b6 0xc42a873b0212 0x153443184570d86)))) (q (q (q (w 0x162031c0050602 0x1534031851302ae 0x140c0df40598602 0x2f40638713161a) (w 0x203c08489ef141a 0x16bc09e83491022 0xc0402c830f10ce 0x218c36180030a9a)) (q (w 0x1660028317024a 0x77404e806701a5 0x4c2031c0bf00d2 0x2eca034cbb70a7e) (w 0x14e400084171722 0x85441a8b8b01e2 0x1a41128871070e 0xd0c0ee809d0c4a))) (q (q (w 0x1fb45068a450e02 0xb0c4fa88c5031e 0x20444078817059e 0x1a7c36186e51562) (w 0x21cc18b812510c6 0x1400188550dda 0x1740e4804480d3 0x1760e380b0808b)) (q (w 0x27ec3ea859b1619 0x2fec22d407d8af6 0x36a04ac80113ea 0x1a4406b848f01f2) (w 0x4d2058c6830d26 0x403bc2cf00ee 0xcbc0be88351816 0xc439886305e2)))))) (q (q (q (q (q (w 0x2c459286351766 0x1f429d853f0a92 0x174c42a84570d86 0xc52b83870dc2) (w 0x1bb404a882d0faa 0x1434f8317024a 0x1bc033820280fb 0x1f40a88b8b065e)) (q (w 0x295c0ee805d01aa 0x92403180690ba6 0xf422b80030212 0x16442b873b000a) (w 0x3140018013007a 0x219c66b810a807b 0xc18b8125007a 0x1406280130d86))) (q (q (w 0x2fc01a40138522 0xf60898360806b 0xa3c06280130125 0x4e062831701ba) (w 0x18a431380830e91 0x27d40a0870107f6 0x20cc416811b0ed6 0xc044f9817f027e)) (q (w 0x1a8c376854d01c6 0x2efa02cc51902c2 0x27b406782951502 0x22e402ec0c3015a) (w 0x274090889b00b2 0x276c4e089cf12de 0x21461884b30922 0x144db800310ee)))) (q (q (q (w 0xa3400989a9018a 0x314001801310ee 0x1444090899880b3 0x5642a683011746) (w 0x1a6367800310ee 0x194c005807f0181 0x47c5e881791986 0x45c01d816b01d6)) (q (w 0x34c05f84e703ea 0x1a445c80630242 0x276c4db8003021a 0x27402e400b83ba) (w 0xb0c3bf403b8976 0x27e4627405d859e 0x82031c6a30c4e 0x1d8c197817d04ea))) (q (q (w 0x2d1c5d187dd05e2 0xc43b81610d9e 0xc2c5f940218a32 0x1a620b8421109e) (w 0x14fc12c82251391 0x273c4b780210a76 0x58428c898700c6 0x2704376800310ee)) (q (w 0x14b42e64021800a 0xe4412c81c90a76 0x842e985d71392 0xb3c16187ed141a) (w 0x1a4014812d0fa6 0x1a8c37680c300ae 0x21dc0b086cf1382 0x261c22485190006))))) (q (q (q (q (w 0x2f440a64021800a 0x213c0be8089003a 0xc1c20b84210a76 0x354047812d15ea) (w 0xec4c38021057a 0x7744e086a30dda 0xc43b8161009a 0x26dc005889b0a32)) (q (w 0x40a00ec00513b6 0x8c070884f0092 0x1df43bd8c370872 0xbfc3b188010cc2) (w 0x18a431a867705fa 0x2e8c3ee87d50c4a 0x2d1c6328c711846 0x1a8c37689cf12de))) (q (q (w 0x14640b086cf1382 0x19dc2014021800a 0x2c92011c6270e2e 0x272437083870162) (w 0x29bc5d986390c6a 0x1b3c4e7896f0002 0x2bc2cf4029813a 0x164403a87e70c4a)) (q (w 0x6c409a88230cc2 0x7b41618bcd0c6a 0x1dc00080291766 0x8c60087490ee2) (w 0x1bb44e7896f082e 0x13436789c10d46 0x14ec1cd851902c2 0x27401085490a7e)))) (q (q (q (w 0x21dc0ee889b1332 0xa2011c0050006 0x4b41a782cf0586 0x1a8c376802311e2) (w 0x14fc29d804d1382 0x266404e80210a92 0xc43b81dd1136 0x6f413e4023800a)) (q (w 0x38433d8a6f0002 0x88c5e68c01059e 0x23140518c370fb6 0x20b457c880113ea) (w 0x146436786a31066 0x244201dc5490a7e 0x1a8c1a7862716fe 0x1d407040498a32))) (q (q (w 0xb0c2db813504fa 0x40148bb304c2 0x1e243ea83f700ee 0x1a8c01180950bce) (w 0x14640b0804d0d9e 0x1e6c01d853b0736 0x1243bc87b31802 0x152429f89c10dda)) (q (w 0x226c4cc809d0042 0x273c001887703ba 0x40a011c00512de 0x26403a876101c2) (w 0x4b409a80a30e92 0x15246008023057a 0xe6c04e80210a7e 0x77435189cf12de)))))))) (q (q (q (q (q (q (q (w 0x226c4cc804902c2 0x270400188770dda 0x2f441384021800a 0x80c5ab807b1392) (w 0xaf4000832f1766 0x1c04381853b0c52 0x20945a38ba5179a 0x10640be8a0d0faa)) (q (w 0x1ed44008a8d082e 0x23425688f1109e 0x844c384e70692 0x146400e89990092) (w 0x2c44d804d02c2 0x21dc4e7896f03ba 0x270435186ed0006 0x1436789b713b6))) (q (q (w 0x21dc4d48059051a 0x2e06280030026 0x2e005873b0189 0x1540b581130459) (w 0x2b6441a853b0027 0x2fc3ea882d17be 0x13c1a48857031e 0x21c4084824910ce)) (q (w 0x1c63e886110de 0x131c24880ef0f16 0x2ec64786db0dd2 0x141b9401d800a) (w 0x3ec14482468043 0xc0427782e50047 0x84367800b02b2 0xa414488a68053)))) (q (q (q (w 0xbe42888ba28053 0x26444e181690077 0x12600286cf1286 0x1244564803b055d) (w 0x1b3c011403b8d9e 0x63c3ea40238092 0xbe411e894d0af6 0x13bc01d83490046)) (q (w 0x8e24880490016 0x15dc20b806100f1 0x21040f9818f0faa 0x253449e8247163a) (w 0x2fc011816902ce 0x131c248878b0052 0x2ec64786db0dd2 0xa6002800b003a))) (q (q (w 0x1b6c37484c705c9 0x1e201dc0bb191e 0x2fc0f98055005a 0x105c14488a71082) (w 0x1e743ea88c9178e 0xec1a48b3f031e 0x7427784910042 0x1e2c05d86db0dd2)) (q (w 0x175c1e8402d991e 0x8429d803b005a 0x1c00e80290a9a 0x2fc00940218016) (w 0x5a40b388a71082 0xa429d854d0042 0x4e0058c8f003a 0x4c49f83390015))))) (q (q (q (q (w 0x7659f81088027 0xc7c3f380b3047d 0x2c5c3c987811046 0x26cc0d5812717fe) (w 0xd242eb80ed0592 0x21c443388550b22 0x1c63e887310de 0xbe45d186ed10c6)) (q (w 0x14367849113fe 0x8600284330512 0xf24412805d0e05 0x27c29f8a8d0356) (w 0x8c25685d701da 0x218456488871672 0x250c4a38945127a 0x7437684330042))) (q (q (w 0x9e4077800710c6 0x131c24880130f16 0x2ec64786db0dd2 0x3fa009c0050016) (w 0x9a449f401d8592 0x4e00586e30026 0x267c64780ef16d9 0x4e00989410016)) (q (w 0x4a010c0f516c1 0x2a009c00b0e66 0x24ea009c0130e82 0x74c5884023850e) (w 0x1d0400980cd0053 0x2ec3e2402d8016 0x8c00584c70db6 0xa1c00940238026)))) (q (q (q (w 0xec14688608077 0x1222024c0130066 0x14ec07a80210086 0x5d42bd8841114e) (w 0x63c3ce87d50e52 0x24f44438349094a 0x9e41438943003e 0x5c2e987330212)) (q (w 0x1b6c08084cb01de 0x12401480050736 0xb400580130046 0x250200bc00b0e82) (w 0x4a00fc0170076 0x7c001886d051a 0xa344354017802e 0x4c00586e301d2))) (q (q (w 0xa2c23d400b802e 0x4e005846b1332 0x3f40098051010d 0x1d1a009c00b0212) (w 0x32438680130dfe 0x2e8c13a8a328027 0x12742a286cd002f 0x11c0068012803f)) (q (w 0x3cc42a400d8026 0x17c42a40218a32 0x27d4066800510de 0x2c2a28ad9105a) (w 0x3404581210042 0xb3c31b80008043 0x14645fe81bb0372 0x2ce444387fd13fa)))))) (q (q (q (q (q (w 0x218c37685450d9a 0x250c351894701ce 0x251409080050512 0x2c01080a90512) (w 0x60068013000e 0x67c31985190195 0x10cc249893d10d2 0x2dc4344021800a)) (q (w 0xcc05b888e8047 0x1bb42a283ad0046 0x5a011c0050866 0x229c26f802f02a2) (w 0x91c21f818b00a6 0x840118861127a 0x1bfc00585450d9a 0x24f4123831a802f))) (q (q (w 0x151405480e70512 0x1421986ff0016 0x340098001002e 0x1cec10689da8003) (w 0x36000800b08d6 0x1cc52b804501ed 0x21cc18b812110aa 0x472009c0050006)) (q (w 0xc5c43b8013061e 0x4e00288630006 0xf9415382cf150d 0xe44fe8ba31852) (w 0x1b340b085190322 0x5e35186ed0a8a 0x270400b81211135 0x2a40738291139e)))) (q (q (q (w 0x3400588630026 0x21da009c0050002 0x4c0008003051e 0xf12009c013051a) (w 0x10e402080ab156e 0x54401a8b8b00de 0xc3c0ee8045003e 0x6342e985e114ae)) (q (w 0x4944348249087e 0x1bfc001831710ee 0x344c4cc4017800a 0x3400b80e70522) (w 0x2c235801309ca 0x43a080010006 0x124c4f289988003 0x7944a0400d88d6))) (q (q (w 0x2a009c00b0002 0x1d0400089b70486 0x6407240018026 0x49439f861c8017) (w 0x4e14880050002 0x4009873f1381 0x201c1154013800a 0x5ec07a80a5022a)) (q (w 0x1cfc4a54017898a 0x301408840198006 0x1d14144801f8066 0x1d1400f81050002) (w 0x1ce400040218002 0xd1c05981188047 0xa616486a30b22 0x6c431388e9068d))))) (q (q (q (q (w 0x8842ab85510052 0x1f9c18f8ad90142 0x208c3ca8769141a 0xd240368827103a) (w 0xb2400480d10a3e 0x226c005815505f6 0xa2c43b89cf1172 0x840008b9f0d9e)) (q (w 0x42437688630026 0x147400040238046 0x2e3c066893c8053 0xc00588871276) (w 0xa42c4802d973e 0x6443b40298002 0x6436180288033 0x4c01080010046))) (q (q (w 0x8e04080008043 0x2fda010c0210522 0x43a28b9f002e 0xa410788768053) (w 0x2e7c01080170e8a 0xa2c05a40218002 0x2e7c01080299352 0x86000873f0002)) (q (w 0x42200fc745003d 0x439c828b005a 0x400f85890d86 0xa843a28106803f) (w 0x400985d5003e 0x43c138401f8042 0xb4032803c805b 0xc7c56c823b0a76)))) (q (q (q (w 0x209c40e8795141a 0x175c28f89c900da 0x55417d800901a2 0x42416488b90016) (w 0x6444d84c5002e 0x4c08888770e72 0x8c2e98001173e 0x439f8021003e)) (q (w 0x2c39f80288017 0xba005c001173e 0x5e43b898709b2 0x25a00cc51f0039) (w 0x3f4013401d862e 0x22e40bd8016803f 0x4dc145899901b2 0x15d41cd801d0066))) (q (q (w 0xa2401f800108d6 0xa2404b4017862e 0x6409b4021862e 0x2421f84950066) (w 0x7c14586ed1332 0xa2401f80170042 0x4005846b0026 0x26000873f062e)) (q (w 0x4e00080cd0b41 0x5e4a5800310ed 0x5c06f80370026 0xa4455140138002) (w 0x2c00480130002 0x1872000c0010e7e 0x43e34009800a 0x2e14481090516))))))) (q (q (q (q (q (w 0x26a443b80cd01c9 0xe7410440138516 0x87c11f863d0c52 0xc418f87811006) (w 0x160409488b905ee 0xcc44d82c902ca 0x1fbc0158bdf109e 0x63c3c9879d0faa)) (q (w 0x942888349094a 0x4c4c385d7019a 0x2400586a310c6 0xa2c3698877139e) (w 0x1cb400d40138002 0x414589dd0026 0xddc02540138512 0x455a40198a86))) (q (q (w 0x94249801f8036 0x41458013003a 0x76c04d831e8043 0x14543da82f30f2a) (w 0xf243d2845500ee 0x2e4288843f0a0e 0x8e35181650592 0x7cc21c83430401)) (q (w 0x27403881770252 0x44444d8877004f 0x226c00c8023109e 0x144412588b90222) (w 0x2c351859110c6 0x16cc55d846b0012 0x10fc010828b139e 0x4009801d004a)))) (q (q (q (w 0x2e000828b003e 0x2d2c3f788010b69 0x7401281af04ee 0x4c004800b130e) (w 0x2614480010516 0x1cb400d84a501a1 0x21dc4ee805b130e 0x72400a400b8002)) (q (w 0x213c03581f303ce 0xd243aa87d517be 0x146400580870a1e 0x276c088889b0592) (w 0x16c00d89870e42 0x27244e081ef0e5a 0x21dc4d489dd0012 0xa2414580050002))) (q (q (w 0x1f5417a83be8017 0x28ec261819506d6 0x1bdc0b282c90a76 0x974149889b15e2) (w 0x1c410c80670066 0x1aa443b86d50dba 0x144412588b91382 0x15d4006846b0022)) (q (w 0x2c00e850f087e 0x244e4863f03de 0x14000828b13ba 0x29c53081148027) (w 0x2f7c427806b02ee 0x138415288010faa 0x22e443b89c1130e 0x11ac00885110496))))) (q (q (q (w 0x143c21f8575001a 0xa2c0058009003a 0xa2400980050002 0x26000828b003e) (w 0x214c013891f0251 0xcc44f80190046 0x27342c886d313ae 0x27143548011000e)) (q (w 0x267421f824b1176 0x3340e1824d14c6 0x1cfc4dd8c8f01de 0x24400280010012) (w 0x218c3718c8f01de 0x1c9c000887b0012 0x2b8a002c2890012 0x2774002894f0006))) (q (q (w 0x86c01240078002 0x2e74003872f0002 0x2e72004c007000a 0x1c0048457001e) (w 0x144148007800a 0x1d0400340058002 0x1e1468005800a 0x21ea004c2870009)) (w 0x244a78003051a 0x12000c0050002 0x1c9c00b4003851e 0x1c00480010006))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h27 h28 h74 h91 h120 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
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
  have good : Claims4 f s2731181 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3823,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1073 85),(R u37 Z1972 37),(R u120 Z2686 120)⟩,⟨⟨(R Z298 u69 69),Z3942,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u28 (R u27 Z1396 27) 28),Z2214,(R u121 Z2931 121)⟩,⟨⟨Z565,Z4020,Z565,Z565⟩,(R u27 Z1572 27),Z2325,(R Z3179 u64 64)⟩,⟨⟨Z815,Z4106,Z815,Z815⟩,Z1796,(R Z2461 u64 64),Z3550⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3875,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1131 21),Z2029,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z400,Z3962,Z400,Z400⟩,(R u28 Z1413 28),Z2231,(R u57 Z2950 57)⟩,⟨⟨Z647,Z4038,Z647,Z647⟩,Z1634,Z2356,(R u128 (R u120 Z3292 120) 128)⟩,⟨⟨Z901,Z4125,Z901,Z901⟩,Z1830,Z2565,Z3656⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3903,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1213,(R u57 Z2070 57),(R u120 Z2838 120)⟩,⟨⟨(R u74 Z492 74),Z3983,(R u74 Z492 74),(R u74 Z492 74)⟩,Z1507,Z2254,Z2999⟩,⟨⟨Z749,Z4070,Z749,Z749⟩,(R u101 (R u65 Z1704 65) 101),Z2386,(R u128 (R u120 Z3308 120) 128)⟩,⟨⟨(R u27 Z956 27),Z4145,(R u27 Z956 27),(R u27 Z956 27)⟩,Z1868,Z2620,Z3716⟩⟩,⟨⟨⟨Z179,Z3925,Z179,Z179⟩,(R u57 (R u27 Z1248 27) 57),(R Z2142 u10 10),(R u120 Z2908 120)⟩,⟨⟨(R u27 Z515 27),Z4001,(R u27 Z515 27),(R u27 Z515 27)⟩,Z1539,Z2270,(R u121 Z3039 121)⟩,⟨⟨Z790,Z4087,Z790,Z790⟩,Z1758,Z2415,Z3433⟩,⟨(R Z1037 u92 92),(R u37 Z1906 37),Z2662,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3833,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1078 21),(R u101 Z1987 101),(R u120 Z2690 120)⟩,⟨⟨Z334,Z3947,Z334,Z334⟩,(R u28 (R u27 Z1400 27) 28),Z2219,(R u121 Z2936 121)⟩,⟨⟨(R u74 Z595 74),Z4024,(R u74 Z595 74),(R u74 Z595 74)⟩,Z1588,Z2333,(R Z3184 u64 64)⟩,⟨⟨Z827,Z4112,Z827,Z827⟩,Z1800,(R u128 Z2475 128),Z3574⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3880,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1144 21),(R u120 Z2045 120),Z2771⟩,⟨⟨Z404,Z3968,Z404,Z404⟩,(R u21 Z1467 21),Z2236,(R u57 Z2954 57)⟩,⟨⟨Z660,Z4042,Z660,Z660⟩,(R u128 Z1647 128),Z2366,(R u128 Z3296 128)⟩,⟨⟨Z923,Z4130,Z923,Z923⟩,Z1843,Z2589,Z3665⟩⟩,⟨⟨⟨Z146,Z3909,Z146,Z146⟩,(R u120 Z1218 120),(R u121 Z2093 121),Z2850⟩,⟨⟨(R u74 Z498 74),Z3989,(R u74 Z498 74),(R u74 Z498 74)⟩,Z1516,Z2258,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z773,Z4074,Z773,Z773⟩,Z1726,Z2390,Z3319⟩,⟨⟨Z972,Z4151,Z972,Z972⟩,(R u37 (R Z1888 u5 5) 37),Z2641,Z3722⟩⟩,⟨⟨⟨Z183,Z3929,Z183,Z183⟩,(R u121 Z1280 121),Z2164,(R u57 Z2917 57)⟩,⟨⟨(R u27 Z528 27),Z4005,(R u27 Z528 27),(R u27 Z528 27)⟩,Z1543,Z2276,(R Z3102 u92 92)⟩,⟨⟨Z796,Z4092,Z796,Z796⟩,Z1763,Z2425,Z3458⟩,⟨(R Z1041 u92 92),(R u37 Z1911 37),(R u120 Z2674 120),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3859,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1103 85),(R u101 Z1998 101),Z2697⟩,⟨⟨(R Z349 u69 69),Z3951,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u28 (R u27 Z1404 27) 28),Z2223,(R u121 Z2942 121)⟩,⟨⟨(R u74 Z604 74),Z4028,(R u74 Z604 74),(R u74 Z604 74)⟩,(R Z1600 u91 91),Z2341,(R Z3233 u64 64)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4116,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1811,(R u57 Z2490 57),Z3613⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3885,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1166 85),Z2050,(R u120 Z2792 120)⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z3972,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,(R u85 Z1484 85),Z2240,(R u121 Z2975 121)⟩,⟨⟨Z674,Z4047,Z674,Z674⟩,Z1659,Z2373,(R u128 Z3300 128)⟩,⟨⟨Z929,Z4134,Z929,Z929⟩,Z1850,Z2593,Z3689⟩⟩,⟨⟨⟨Z162,Z3916,Z162,Z162⟩,Z1222,(R u121 Z2106 121),(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨(R u74 Z502 74),Z3993,(R u74 Z502 74),(R u74 Z502 74)⟩,Z1521,Z2262,(R u57 Z3013 57)⟩,⟨⟨Z777,Z4079,Z777,Z777⟩,Z1732,Z2398,Z3327⟩,⟨⟨(R Z988 u91 91),Z4157,(R Z988 u91 91),(R Z988 u91 91)⟩,(R u101 Z1892 101),Z2645,Z3756⟩⟩,⟨⟨⟨Z187,Z3933,Z187,Z187⟩,(R u74 Z1331 74),Z2192,(R u57 Z2923 57)⟩,⟨⟨Z542,Z4011,Z542,Z542⟩,Z1553,(R u101 Z2304 101),(R u57 Z3112 57)⟩,⟨⟨Z805,Z4098,Z805,Z805⟩,Z1773,Z2429,Z3491⟩,⟨(R u85 Z1060 85),(R u101 Z1936 101),(R u120 Z2678 120),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3866,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1110 85),Z2016,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z366,Z3956,Z366,Z366⟩,(R u28 Z1409 28),Z2227,Z2946⟩,⟨⟨Z621,Z4033,Z621,Z621⟩,Z1609,Z2345,(R u128 Z3240 128)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4121,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1817,Z2547,Z3644⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3897,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1171 85),(R u120 Z2056 120),Z2824⟩,⟨⟨(R u74 Z486 74),Z3978,(R u74 Z486 74),(R u74 Z486 74)⟩,(R u85 Z1493 85),Z2250,(R u121 Z2979 121)⟩,⟨⟨Z700,Z4066,Z700,Z700⟩,(R u37 (R u1 Z1678 1) 37),Z2381,(R u128 (R u120 Z3304 120) 128)⟩,⟨⟨Z936,Z4139,Z936,Z936⟩,Z1857,Z2606,Z3710⟩⟩,⟨⟨⟨Z175,Z3920,Z175,Z175⟩,(R u120 Z1226 120),Z2138,(R u120 Z2901 120)⟩,⟨⟨(R u74 Z506 74),Z3997,(R u74 Z506 74),(R u74 Z506 74)⟩,Z1532,Z2266,(R u121 Z3027 121)⟩,⟨⟨Z784,Z4083,Z784,Z784⟩,Z1752,Z2406,Z3337⟩,⟨⟨Z1016,Z4161,Z1016,Z1016⟩,(R u101 Z1898 101),Z2655,Z3762⟩⟩,⟨⟨⟨Z284,Z3938,Z284,Z284⟩,(R u27 Z1353 27),Z2198,(R u57 Z2927 57)⟩,⟨⟨Z551,Z4015,Z551,Z551⟩,(R u27 Z1560 27),(R u101 Z2313 101),(R u121 Z3144 121)⟩,⟨⟨Z809,Z4102,Z809,Z809⟩,Z1785,Z2457,Z3517⟩,⟨(R u85 Z1065 85),(R u37 Z1961 37),Z2682,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3824,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1974 37),Z2687⟩,⟨⟨Z308,Z3943,Z308,Z308⟩,(R u28 (R u27 Z1397 27) 28),Z2215,(R u121 Z2932 121)⟩,⟨⟨(R Z587 u10 10),Z4021,(R Z587 u10 10),(R Z587 u10 10)⟩,Z1582,Z2329,(R Z3181 u64 64)⟩,⟨⟨Z820,Z4107,Z820,Z820⟩,Z1797,Z2462,Z3566⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3876,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1133 21),(R Z2034 u56 56),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z401,Z3963,Z401,Z401⟩,(R u28 Z1414 28),Z2233,(R u57 Z2951 57)⟩,⟨⟨Z648,Z4039,Z648,Z648⟩,(R u128 Z1636 128),Z2358,(R u128 Z3293 128)⟩,⟨⟨Z904,Z4126,Z904,Z904⟩,Z1839,Z2567,Z3658⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3905,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u120 Z1215 120),(R u57 Z2074 57),(R u120 Z2839 120)⟩,⟨⟨(R u74 Z495 74),Z3984,(R u74 Z495 74),(R u74 Z495 74)⟩,Z1510,Z2255,(R u57 Z3000 57)⟩,⟨⟨Z751,Z4071,Z751,Z751⟩,Z1712,Z2387,(R u128 Z3309 128)⟩,⟨⟨Z959,Z4146,Z959,Z959⟩,Z1869,Z2630,Z3718⟩⟩,⟨⟨⟨Z180,Z3926,Z180,Z180⟩,(R u57 (R u27 Z1251 27) 57),(R Z2143 u10 10),(R u57 Z2914 57)⟩,⟨⟨(R u27 Z518 27),Z4002,(R u27 Z518 27),(R u27 Z518 27)⟩,Z1540,Z2271,Z3052⟩,⟨⟨Z792,Z4088,Z792,Z792⟩,Z1760,Z2420,Z3439⟩,⟨Z1038,(R u37 Z1907 37),Z2663,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3835,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1080 21),(R u101 Z1988 101),(R u120 Z2691 120)⟩,⟨⟨Z335,Z3948,Z335,Z335⟩,(R u28 (R u27 Z1401 27) 28),Z2220,(R u121 Z2937 121)⟩,⟨⟨Z598,Z4025,Z598,Z598⟩,Z1589,Z2335,Z3209⟩,⟨⟨Z830,Z4113,Z830,Z830⟩,Z1801,(R u128 Z2481 128),Z3579⟩⟩,⟨⟨⟨Z88,Z3881,Z88,Z88⟩,(R u21 Z1145 21),(R u120 Z2047 120),(R Z2776 u56 56)⟩,⟨⟨Z405,Z3969,Z405,Z405⟩,(R u85 Z1475 85),Z2237,(R u57 Z2956 57)⟩,⟨⟨(R Z665 u69 69),Z4043,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u128 Z1648 128),Z2368,(R u128 Z3297 128)⟩,⟨⟨Z924,Z4131,Z924,Z924⟩,Z1844,Z2590,Z3666⟩⟩,⟨⟨⟨Z159,Z3911,Z159,Z159⟩,Z1219,(R u121 Z2096 121),(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨(R u74 Z499 74),Z3990,(R u74 Z499 74),(R u74 Z499 74)⟩,Z1518,Z2259,(R u57 Z3010 57)⟩,⟨⟨Z774,Z4076,Z774,Z774⟩,Z1727,Z2391,Z3321⟩,⟨⟨Z981,Z4152,Z981,Z981⟩,(R u101 Z1889 101),Z2642,Z3735⟩⟩,⟨⟨⟨Z184,Z3930,Z184,Z184⟩,(R Z1282 u91 91),Z2170,(R u57 Z2919 57)⟩,⟨⟨(R u27 Z531 27),Z4006,(R u27 Z531 27),(R u27 Z531 27)⟩,Z1544,(R u37 Z2290 37),Z3105⟩,⟨⟨Z797,Z4093,Z797,Z797⟩,Z1765,Z2426,Z3467⟩,⟨(R u21 Z1049 21),(R u37 Z1915 37),Z2675,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3860,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1104 85),(R u101 Z2000 101),Z2700⟩,⟨⟨(R Z350 u69 69),Z3952,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u28 Z1406 28),Z2224,(R u121 Z2943 121)⟩,⟨⟨(R u74 Z606 74),Z4029,(R u74 Z606 74),(R u74 Z606 74)⟩,(R Z1601 u91 91),Z2342,(R Z3234 u64 64)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4117,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1812,Z2511,Z3615⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3886,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1167 85),(R u120 Z2051 120),Z2797⟩,⟨⟨(R u65 Z443 65),Z3973,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1487 85),Z2241,(R u121 Z2976 121)⟩,⟨⟨(R Z694 u10 10),Z4048,(R Z694 u10 10),(R Z694 u10 10)⟩,(R u37 (R u1 Z1666 1) 37),Z2376,(R u128 (R u120 Z3301 120) 128)⟩,⟨⟨Z930,Z4135,Z930,Z930⟩,Z1851,Z2594,Z3690⟩⟩,⟨⟨⟨Z172,Z3917,Z172,Z172⟩,(R u120 Z1223 120),(R u121 Z2109 121),(R u128 (R u120 Z2896 120) 128)⟩,⟨⟨(R u74 Z503 74),Z3994,(R u74 Z503 74),(R u74 Z503 74)⟩,Z1527,Z2263,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z779,Z4080,Z779,Z779⟩,Z1749,Z2399,Z3328⟩,⟨⟨Z989,Z4158,Z989,Z989⟩,(R u101 Z1894 101),Z2647,Z3758⟩⟩,⟨⟨⟨Z188,Z3934,Z188,Z188⟩,(R Z1336 u92 92),Z2193,(R u57 Z2924 57)⟩,⟨⟨Z543,Z4012,Z543,Z543⟩,(R u27 Z1554 27),(R u101 Z2307 101),(R u57 Z3117 57)⟩,⟨⟨Z806,Z4099,Z806,Z806⟩,Z1774,Z2432,Z3496⟩,⟨(R u85 Z1061 85),(R u101 Z1937 101),(R u120 Z2679 120),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3868,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1128,Z2020,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z383,Z3958,Z383,Z383⟩,(R u28 Z1410 28),Z2228,(R u57 Z2947 57)⟩,⟨⟨Z622,Z4035,Z622,Z622⟩,(R u28 Z1612 28),Z2346,(R u128 Z3247 128)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4122,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1818,Z2553,Z3645⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3899,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1182,Z2059,(R Z2829 u56 56)⟩,⟨⟨(R u74 Z488 74),Z3980,(R u74 Z488 74),(R u74 Z488 74)⟩,Z1496,Z2251,(R u121 Z2980 121)⟩,⟨⟨Z724,Z4067,Z724,Z724⟩,(R u101 (R u65 Z1692 65) 101),Z2382,(R u128 (R u120 Z3305 120) 128)⟩,⟨⟨(R u27 Z945 27),Z4140,(R u27 Z945 27),(R u27 Z945 27)⟩,Z1865,Z2615,Z3712⟩⟩,⟨⟨⟨Z176,Z3921,Z176,Z176⟩,(R u120 Z1227 120),(R Z2139 u10 10),(R u128 (R u120 Z2902 120) 128)⟩,⟨⟨(R u74 Z507 74),Z3998,(R u74 Z507 74),(R u74 Z507 74)⟩,Z1533,Z2267,(R u121 Z3028 121)⟩,⟨⟨Z786,Z4084,Z786,Z786⟩,Z1753,Z2409,Z3339⟩,⟨⟨Z1021,Z4165,Z1021,Z1021⟩,(R u101 Z1901 101),Z2656,Z3763⟩⟩,⟨⟨⟨Z285,Z3939,Z285,Z285⟩,(R u27 Z1358 27),Z2201,(R u57 Z2928 57)⟩,⟨⟨Z556,Z4016,Z556,Z556⟩,Z1563,(R u101 Z2316 101),(R u121 Z3150 121)⟩,⟨⟨Z810,Z4103,Z810,Z810⟩,Z1787,(R Z2458 u64 64),Z3521⟩,⟨(R u85 Z1066 85),(R u37 Z1962 37),Z2683,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3825,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1076,(R u101 Z1985 101),Z2688⟩,⟨⟨Z309,Z3944,Z309,Z309⟩,(R u28 (R u27 Z1398 27) 28),Z2217,(R u121 Z2933 121)⟩,⟨⟨(R u74 Z592 74),Z4022,(R u74 Z592 74),(R u74 Z592 74)⟩,Z1583,Z2330,(R Z3182 u64 64)⟩,⟨⟨Z822,Z4109,Z822,Z822⟩,Z1798,(R u128 Z2467 128),Z3569⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3878,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R u21 Z1140 21),Z2042,Z2753⟩,⟨⟨Z402,Z3964,Z402,Z402⟩,Z1447,Z2234,(R u57 Z2952 57)⟩,⟨⟨Z656,Z4040,Z656,Z656⟩,(R u128 Z1641 128),Z2361,(R u128 Z3294 128)⟩,⟨⟨Z920,Z4127,Z920,Z920⟩,Z1840,Z2583,Z3661⟩⟩,⟨⟨⟨Z139,Z3907,Z139,Z139⟩,Z1216,(R u57 Z2076 57),(R u120 Z2841 120)⟩,⟨⟨(R u74 Z496 74),Z3987,(R u74 Z496 74),(R u74 Z496 74)⟩,Z1513,Z2256,(R u57 Z3001 57)⟩,⟨⟨Z771,Z4072,Z771,Z771⟩,Z1723,Z2388,(R u128 (R u120 Z3310 120) 128)⟩,⟨⟨Z968,Z4147,Z968,Z968⟩,Z1870,Z2636,Z3719⟩⟩,⟨⟨⟨Z181,Z3927,Z181,Z181⟩,(R u121 Z1268 121),(R u74 Z2158 74),(R u57 Z2915 57)⟩,⟨⟨(R u27 Z520 27),Z4003,(R u27 Z520 27),(R u27 Z520 27)⟩,Z1541,Z2272,(R Z3073 u64 64)⟩,⟨⟨Z793,Z4089,Z793,Z793⟩,Z1761,Z2421,Z3446⟩,⟨(R Z1039 u92 92),(R u37 Z1908 37),Z2667,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1085 21),(R u101 Z1995 101),(R u120 Z2692 120)⟩,⟨⟨Z343,Z3949,Z343,Z343⟩,(R u28 (R u27 Z1402 27) 28),Z2221,(R u121 Z2938 121)⟩,⟨⟨Z600,Z4026,Z600,Z600⟩,Z1595,Z2336,Z3211⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4114,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1808,Z2483,Z3598⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3882,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1156 85),Z2048,(R u120 Z2790 120)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3970,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,(R u85 Z1481 85),Z2238,(R u121 Z2973 121)⟩,⟨⟨(R Z669 u69 69),Z4044,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u128 Z1652 128),Z2369,(R u128 (R u120 Z3298 120) 128)⟩,⟨⟨Z925,Z4132,Z925,Z925⟩,Z1845,Z2591,Z3668⟩⟩,⟨⟨⟨Z160,Z3913,Z160,Z160⟩,Z1220,(R u121 Z2100 121),(R u128 (R u120 Z2890 120) 128)⟩,⟨⟨(R u74 Z500 74),Z3991,(R u74 Z500 74),(R u74 Z500 74)⟩,Z1519,Z2260,(R u57 Z3011 57)⟩,⟨⟨Z775,Z4077,Z775,Z775⟩,Z1728,Z2392,Z3322⟩,⟨⟨(R Z983 u91 91),Z4153,(R Z983 u91 91),(R Z983 u91 91)⟩,(R u101 Z1890 101),Z2643,Z3737⟩⟩,⟨⟨⟨Z185,Z3931,Z185,Z185⟩,Z1288,Z2188,(R u57 Z2920 57)⟩,⟨⟨(R u27 Z532 27),Z4007,(R u27 Z532 27),(R u27 Z532 27)⟩,Z1550,(R u37 Z2296 37),(R u57 Z3106 57)⟩,⟨⟨Z798,Z4094,Z798,Z798⟩,Z1770,Z2427,Z3470⟩,⟨(R u21 Z1050 21),(R u101 Z1932 101),Z2676,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3861,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1108 85),Z2009,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z352 u69 69),Z3953,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u28 Z1407 28),Z2225,(R u121 Z2944 121)⟩,⟨⟨(R Z616 u92 92),Z4031,(R Z616 u92 92),(R Z616 u92 92)⟩,(R Z1605 u91 91),Z2343,(R Z3235 u64 64)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4118,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1813,(R u121 Z2516 121),Z3619⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3895,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1168 85),(R u120 Z2053 120),Z2806⟩,⟨⟨(R u65 Z449 65),Z3974,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1488 85),Z2242,(R u121 Z2977 121)⟩,⟨⟨(R Z697 u10 10),Z4049,(R Z697 u10 10),(R Z697 u10 10)⟩,(R u37 (R u1 Z1672 1) 37),Z2378,(R u128 Z3302 128)⟩,⟨⟨Z932,Z4136,Z932,Z932⟩,Z1854,Z2600,Z3707⟩⟩,⟨⟨⟨Z173,Z3918,Z173,Z173⟩,(R u120 Z1224 120),Z2112,(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨(R u74 Z504 74),Z3995,(R u74 Z504 74),(R u74 Z504 74)⟩,Z1529,Z2264,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z780,Z4081,Z780,Z780⟩,Z1750,Z2401,Z3331⟩,⟨⟨Z992,Z4159,Z992,Z992⟩,(R u101 Z1895 101),Z2649,Z3759⟩⟩,⟨⟨⟨Z258,Z3935,Z258,Z258⟩,(R u28 (R u27 Z1347 27) 28),Z2194,(R u57 Z2925 57)⟩,⟨⟨Z545,Z4013,Z545,Z545⟩,(R u27 Z1558 27),(R u101 Z2310 101),(R u57 Z3118 57)⟩,⟨⟨Z807,Z4100,Z807,Z807⟩,Z1775,Z2435,Z3506⟩,⟨(R u85 Z1062 85),(R u101 Z1938 101),(R u120 Z2680 120),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3873,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1129,Z2022,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z386,Z3959,Z386,Z386⟩,(R u28 Z1411 28),Z2229,(R u57 Z2948 57)⟩,⟨⟨(R Z644 u5 5),Z4036,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u28 Z1618 28),Z2347,Z3263⟩,⟨⟨Z883,Z4123,Z883,Z883⟩,Z1819,Z2562,Z3653⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3900,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1190,Z2064,(R Z2830 u56 56)⟩,⟨⟨(R u74 Z489 74),Z3981,(R u74 Z489 74),(R u74 Z489 74)⟩,Z1500,Z2252,(R u121 Z2981 121)⟩,⟨⟨Z727,Z4068,Z727,Z727⟩,(R u101 (R u65 Z1698 65) 101),Z2383,(R u128 Z3306 128)⟩,⟨⟨(R u27 Z953 27),Z4141,(R u27 Z953 27),(R u27 Z953 27)⟩,Z1866,Z2616,Z3713⟩⟩,⟨⟨⟨Z177,Z3922,Z177,Z177⟩,(R u120 Z1228 120),(R Z2140 u10 10),(R u128 (R u120 Z2903 120) 128)⟩,⟨⟨(R u74 Z510 74),Z3999,(R u74 Z510 74),(R u74 Z510 74)⟩,Z1537,Z2268,(R u121 Z3036 121)⟩,⟨⟨Z787,Z4085,Z787,Z787⟩,Z1754,Z2413,Z3341⟩,⟨⟨Z1028,Z4166,Z1028,Z1028⟩,(R u101 (R Z1904 u69 69) 101),Z2657,Z3764⟩⟩,⟨⟨⟨Z288,Z3940,Z288,Z288⟩,(R u27 Z1367 27),Z2202,(R u57 Z2929 57)⟩,⟨⟨(R Z559 u91 91),Z4017,(R Z559 u91 91),(R Z559 u91 91)⟩,(R u27 Z1566 27),(R u101 Z2317 101),Z3155⟩,⟨⟨Z811,Z4104,Z811,Z811⟩,Z1788,(R Z2459 u64 64),Z3524⟩,⟨(R u85 Z1068 85),(R u37 Z1969 37),(R u120 Z2684 120),Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1077 21),(R u101 Z1986 101),Z2689⟩,⟨⟨Z331,Z3946,Z331,Z331⟩,(R u28 (R u27 Z1399 27) 28),Z2218,(R u121 Z2935 121)⟩,⟨⟨(R u74 Z593 74),Z4023,(R u74 Z593 74),(R u74 Z593 74)⟩,Z1587,Z2332,Z3183⟩,⟨⟨Z824,Z4111,Z824,Z824⟩,Z1799,Z2468,Z3570⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3879,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u21 Z1142 21),(R u120 Z2043 120),Z2770⟩,⟨⟨Z403,Z3966,Z403,Z403⟩,(R u21 Z1449 21),Z2235,(R u57 Z2953 57)⟩,⟨⟨Z657,Z4041,Z657,Z657⟩,(R u128 Z1642 128),Z2362,(R u128 (R u120 Z3295 120) 128)⟩,⟨⟨Z922,Z4128,Z922,Z922⟩,Z1842,Z2588,Z3663⟩⟩,⟨⟨⟨Z141,Z3908,Z141,Z141⟩,(R u120 Z1217 120),(R u57 Z2080 57),Z2849⟩,⟨⟨(R u74 Z497 74),Z3988,(R u74 Z497 74),(R u74 Z497 74)⟩,Z1515,Z2257,(R u57 Z3002 57)⟩,⟨⟨Z772,Z4073,Z772,Z772⟩,Z1724,Z2389,(R u128 Z3313 128)⟩,⟨⟨Z969,Z4149,Z969,Z969⟩,(R u37 Z1873 37),Z2639,Z3721⟩⟩,⟨⟨⟨Z182,Z3928,Z182,Z182⟩,(R u121 Z1271 121),(R u74 Z2161 74),(R u57 Z2916 57)⟩,⟨⟨(R u27 Z522 27),Z4004,(R u27 Z522 27),(R u27 Z522 27)⟩,Z1542,Z2275,(R u128 Z3084 128)⟩,⟨⟨Z795,Z4090,Z795,Z795⟩,Z1762,Z2424,Z3454⟩,⟨(R Z1040 u92 92),(R u37 Z1910 37),(R Z2672 u56 56),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3858,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1086 21),(R u101 Z1997 101),Z2693⟩,⟨⟨Z344,Z3950,Z344,Z344⟩,(R u28 (R u27 Z1403 27) 28),Z2222,(R u121 Z2941 121)⟩,⟨⟨(R u74 Z602 74),Z4027,(R u74 Z602 74),(R u74 Z602 74)⟩,Z1599,Z2340,(R Z3232 u64 64)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4115,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1809,Z2488,Z3604⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3883,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1157 85),(R u120 Z2049 120),(R u120 Z2791 120)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3971,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,(R u85 Z1482 85),Z2239,(R u121 Z2974 121)⟩,⟨⟨Z671,Z4045,Z671,Z671⟩,(R Z1653 u92 92),Z2372,(R u128 (R u120 Z3299 120) 128)⟩,⟨⟨Z927,Z4133,Z927,Z927⟩,Z1848,Z2592,Z3670⟩⟩,⟨⟨⟨Z161,Z3915,Z161,Z161⟩,(R u120 Z1221 120),(R u121 Z2102 121),(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨(R u74 Z501 74),Z3992,(R u74 Z501 74),(R u74 Z501 74)⟩,Z1520,Z2261,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z776,Z4078,Z776,Z776⟩,Z1729,Z2394,Z3325⟩,⟨⟨(R Z984 u91 91),Z4156,(R Z984 u91 91),(R Z984 u91 91)⟩,(R u101 Z1891 101),Z2644,Z3752⟩⟩,⟨⟨⟨Z186,Z3932,Z186,Z186⟩,(R Z1313 u10 10),Z2191,(R u57 Z2921 57)⟩,⟨⟨Z539,Z4008,Z539,Z539⟩,Z1551,Z2299,(R u57 Z3111 57)⟩,⟨⟨Z804,Z4097,Z804,Z804⟩,Z1771,Z2428,Z3475⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1933 101),Z2677,Z3786⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3863,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1109 85),Z2011,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z353,Z3954,Z353,Z353⟩,(R u28 Z1408 28),Z2226,(R u121 Z2945 121)⟩,⟨⟨Z618,Z4032,Z618,Z618⟩,Z1606,Z2344,(R Z3236 u64 64)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4119,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1814,Z2541,Z3620⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3896,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1169 85),(R u120 Z2054 120),Z2823⟩,⟨⟨(R u65 Z450 65),Z3976,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1490 85),Z2243,(R u121 Z2978 121)⟩,⟨⟨(R u74 Z698 74),Z4065,(R u74 Z698 74),(R u74 Z698 74)⟩,(R u37 (R u1 Z1677 1) 37),Z2379,(R u128 Z3303 128)⟩,⟨⟨Z934,Z4138,Z934,Z934⟩,Z1856,Z2601,Z3708⟩⟩,⟨⟨⟨Z174,Z3919,Z174,Z174⟩,Z1225,Z2117,(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨(R u74 Z505 74),Z3996,(R u74 Z505 74),(R u74 Z505 74)⟩,Z1530,Z2265,(R u121 Z3026 121)⟩,⟨⟨Z781,Z4082,Z781,Z781⟩,Z1751,Z2402,Z3333⟩,⟨⟨Z1012,Z4160,Z1012,Z1012⟩,(R u101 Z1896 101),Z2650,Z3760⟩⟩,⟨⟨⟨Z261,Z3937,Z261,Z261⟩,(R u28 (R u27 Z1349 27) 28),Z2195,(R u57 Z2926 57)⟩,⟨⟨Z547,Z4014,Z547,Z547⟩,(R u27 Z1559 27),(R u101 Z2311 101),(R u121 Z3143 121)⟩,⟨⟨Z808,Z4101,Z808,Z808⟩,Z1782,(R Z2456 u64 64),Z3515⟩,⟨(R u85 Z1064 85),(R u37 Z1960 37),Z2681,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3874,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u21 Z1130 21),Z2026,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z397,Z3960,Z397,Z397⟩,(R u28 Z1412 28),Z2230,(R u57 Z2949 57)⟩,⟨⟨Z645,Z4037,Z645,Z645⟩,(R Z1630 u64 64),Z2348,(R u128 Z3291 128)⟩,⟨⟨Z896,Z4124,Z896,Z896⟩,Z1824,Z2563,Z3654⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3901,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1205 u56 56),(R u57 Z2067 57),(R u120 Z2837 120)⟩,⟨⟨(R u74 Z491 74),Z3982,(R u74 Z491 74),(R u74 Z491 74)⟩,Z1504,Z2253,(R u121 Z2982 121)⟩,⟨⟨Z747,Z4069,Z747,Z747⟩,(R u101 (R u65 Z1703 65) 101),Z2385,(R u128 (R u120 Z3307 120) 128)⟩,⟨⟨(R u27 Z954 27),Z4143,(R u27 Z954 27),(R u27 Z954 27)⟩,Z1867,Z2618,Z3715⟩⟩,⟨⟨⟨Z178,Z3923,Z178,Z178⟩,(R u57 (R u27 Z1239 27) 57),(R Z2141 u10 10),(R u128 (R u120 Z2905 120) 128)⟩,⟨⟨Z512,Z4000,Z512,Z512⟩,Z1538,Z2269,(R u121 Z3037 121)⟩,⟨⟨Z788,Z4086,Z788,Z788⟩,Z1755,Z2414,Z3352⟩,⟨⟨(R Z1036 u92 92),Z4167,(R Z1036 u92 92),(R Z1036 u92 92)⟩,Z1905,Z2661,Z3773⟩⟩,⟨⟨⟨Z293,Z3941,Z293,Z293⟩,(R u28 (R u27 Z1395 27) 28),Z2213,(R u121 Z2930 121)⟩,⟨⟨(R Z564 u91 91),Z4019,(R Z564 u91 91),(R Z564 u91 91)⟩,(R u27 Z1571 27),(R u101 Z2322 101),Z3158⟩,⟨⟨Z814,Z4105,Z814,Z814⟩,Z1791,(R Z2460 u64 64),Z3525⟩,⟨(R u85 Z1069 85),(R u37 Z1970 37),(R u120 Z2685 120),Z3820⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
