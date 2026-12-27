import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2755307 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 35737416572945) (lf 129757943210180) (lf 14227767363)) (node (lf 82209907429036952849072136) (lf 7084401006900703232156) (lf 114852675792889672658288700) (lf 82209907429036952849072136)) (node (lf 51131384602653) (lf 1794255) (lf 3318163) (lf 51131384602653)) (node (lf 125905692598437) (lf 8120967255) (lf 10469687324) (lf 125905692598437))) (node (node (lf 13221798021) (lf 1482805) (lf 128108407095464) (lf 13422649416)) (node (lf 117110136283283) (lf 106115691421857) (lf 70927023841345) (lf 117110136283283)) (node (lf 87421577519247) (lf 15906611405) (lf 3449251) (lf 87421577519247)) (node (lf 95668787273862) (lf 1810525) (lf 12080021539) (lf 95668787273862))) (node (node (lf 110511187370119) (lf 8120606745) (lf 131407344681134) (lf 876630)) (node (lf 87421443301523) (lf 55530505150469) (lf 3440913) (lf 87421443301523)) (node (lf 53330676293661) (lf 53331750363153) (lf 86871082516496) (lf 53330676293661)) (node (lf 1044931881915957384) (lf 121510330736797) (lf 109962437656616) (lf 1044931881915957384))) (node (node (lf 86321394720901) (lf 106115557187765) (lf 8121131109) (lf 1925246)) (node (lf 84122707067016) (lf 109964519030918) (lf 3408193) (lf 84122707067016)) (node (lf 123705863905425) (lf 6107619411) (lf 10201251864) (lf 123705863905425)) (node (lf 12684992653) (lf 122610177917086) (lf 12080578612) (lf 12684992653)))) (node (node (node (lf 1204359) (lf 12953460911) (lf 13208364209916567371846) (lf 15033172035)) (node (lf 7674638247921714299016) (lf 69823350956063) (lf 140754468700348) (lf 7674638247921714299016)) (node (lf 85837127663781805736230924) (lf 1053962173398220994) (lf 3375461) (lf 85837127663781805736230924)) (node (lf 99517413499013) (lf 8120885273) (lf 10603487262) (lf 99517413499013))) (node (node (lf 11208302727) (lf 12617949348) (lf 1941613) (lf 13422805064)) (node (lf 99516071190661) (lf 141300197728417) (lf 70926889590881) (lf 99516071190661)) (node (lf 8191210140627843072142) (lf 6375989319) (lf 3416479) (lf 8191210140627843072142)) (node (lf 2751782921) (lf 68725718491165) (lf 14227767331) (lf 2751782921))) (node (node (lf 110511187370117) (lf 8120508441) (lf 1153052362330144944) (lf 1032278)) (node (lf 10268893319) (lf 125908377215173) (lf 3522845) (lf 10268893319)) (node (lf 88521357631641) (lf 114912858284177) (lf 123154966773776) (lf 88521357631641)) (node (lf 1532077) (lf 1826911) (lf 15771959336) (lf 1532077))) (node (node (lf 17043571204103) (lf 139100906021045) (lf 8389566517) (lf 17043571204103)) (node (lf 17044376608787) (lf 1044949476249747652) (lf 3522881) (lf 17044376608787)) (node (lf 8264866511433774596240) (lf 14765695172) (lf 10201423896) (lf 8264866511433774596240)) (node (lf 7449600047) (lf 123710025212065) (lf 13087801408) (lf 7449600047)))) (node (node (node (lf 1089541) (lf 106114751766673) (lf 66527500755045) (lf 1597560)) (node (lf 10403094675) (lf 12953575599) (lf 14093889002893577404510) (lf 10403094675)) (node (lf 1302559) (lf 7315497029) (lf 3539301) (lf 1302559)) (node (lf 1026915284316102788) (lf 8120967241) (lf 13087522846) (lf 1026915284316102788))) (node (node (lf 13356032135) (lf 1564823) (lf 15906676941) (lf 14227914836)) (node (lf 117110136348821) (lf 1153027620231053472) (lf 17248821441) (lf 117110136348821)) (node (lf 35736342749213) (lf 14027448463) (lf 3359103) (lf 35736342749213)) (node (lf 97318121824421) (lf 139103053766869) (lf 1925155) (lf 97318121824421))) (node (node (lf 110512261177481) (lf 12819325083) (lf 1153051262549885104) (lf 138553498501216)) (node (lf 1253401) (lf 125908377182341) (lf 3244331) (lf 1253401)) (node (lf 106113677910169) (lf 14027432137) (lf 10200834072) (lf 106113677910169)) (node (lf 128655344124076) (lf 69825498701903) (lf 105565196386356) (lf 128655344124076))) (node (node (lf 96216999387271) (lf 139101174472885) (lf 991337) (lf 96216999387271)) (node (lf 102815008792731) (lf 1044949476249747592) (lf 3162443) (lf 102815008792731)) (node (lf 811043) (lf 120960574849172) (lf 10201579544) (lf 811043)) (node (lf 11745419407) (lf 1153045214564941984) (lf 123158187999296) (lf 11745419407)))) (node (node (node (lf 13221568645) (lf 11879653521) (lf 15638241481) (lf 1597566)) (node (lf 99516071190675) (lf 864796144299262110) (lf 14093884496544365527102) (lf 99516071190675)) (node (lf 86441664369572614550798350) (lf 14832771277) (lf 3506535) (lf 86441664369572614550798350)) (node (lf 11745435815) (lf 104576584825608357357961242) (lf 123155906297886) (lf 11745435815))) (node (node (lf 22541666230281) (lf 4362510361) (lf 1957999) (lf 14228111444)) (node (lf 7822230220957683957892) (lf 1630403) (lf 3375365) (lf 7822230220957683957892)) (node (lf 53330676293663) (lf 14966972559) (lf 3506559) (lf 53330676293663)) (node (lf 128104447385737) (lf 123709890928797) (lf 98967321215016) (lf 128104447385737))) (node (node (lf 7379454313395251101828) (lf 68723839311925) (lf 1007667) (lf 138553766936676)) (node (lf 88520954912905) (lf 56630687899719) (lf 3506485) (lf 88520954912905)) (node (lf 106113677893785) (lf 14027399313) (lf 10201096216) (lf 106113677893785)) (node (lf 12685025453) (lf 123710025195679) (lf 116560312827956) (lf 12685025453))) (node (node (lf 927837190414786694) (lf 103915996946589) (lf 2072701) (lf 927837190414786694)) (node (lf 981886983952629915) (lf 1679555) (lf 3359063) (lf 981886983952629915)) (node (lf 55528088969221) (lf 5839167561) (lf 98966515908636) (lf 55528088969221)) (node (lf 8781505959783715618958) (lf 1876069) (lf 138551351017536) (lf 8781505959783715618958))))) (node (node (node (node (lf 1106053) (lf 106114751783081) (lf 129757943210148) (lf 14228676692)) (node (lf 82209907429036952849055752) (lf 9298023808194401632412) (lf 139104127525053) (lf 82209907429036952849055752)) (node (lf 85835946946058649289785356) (lf 1925327) (lf 3408225) (lf 85835946946058649289785356)) (node (lf 99517145063557) (lf 6510272537) (lf 123155772080156) (lf 99517145063557))) (node (node (lf 1105927) (lf 93091568025196665124454420) (lf 909419) (lf 15772221512)) (node (lf 86321931657349) (lf 106115691323553) (lf 70927023808609) (lf 86321931657349)) (node (lf 7010483411371519295630) (lf 1695823) (lf 3187075) (lf 7010483411371519295630)) (node (lf 1384489) (lf 68725718605853) (lf 12885426211) (lf 1384489))) (node (node (lf 110512261111943) (lf 4362412057) (lf 17248919729) (lf 1925206)) (node (lf 10268893331) (lf 55531042021381) (lf 3457297) (lf 10268893331)) (node (lf 35736342700049) (lf 12396576851988690042896) (lf 109960827043856) (lf 35736342700049)) (node (lf 1044931881915941000) (lf 139103053717661) (lf 116559507521576) (lf 1044931881915941000))) (node (node (lf 95118293082253) (lf 106115557187741) (lf 8121131093) (lf 16912449656)) (node (lf 87971199107208) (lf 113263053914246) (lf 3440961) (lf 87971199107208)) (node (lf 123708011454617) (lf 1744981) (lf 123155503644696) (lf 123708011454617)) (node (lf 15906349229) (lf 1843297) (lf 138550545711156) (lf 15906349229)))) (node (node (node (lf 1597575) (lf 11879702673) (lf 13208364209916567371814) (lf 15033983072)) (node (lf 7674638256168252850316) (lf 69823216705567) (lf 139104060407996) (lf 7674638256168252850316)) (node (lf 103914654638229) (lf 5436448837) (lf 3391845) (lf 103914654638229)) (node (lf 125906229502117) (lf 8120967253) (lf 92369580261406) (lf 125906229502117))) (node (node (lf 13355786375) (lf 12617949332) (lf 68726792429645) (lf 14227783764)) (node (lf 117108257235077) (lf 869299194305052832) (lf 17249050849) (lf 117108257235077)) (node (lf 1318945) (lf 14027448519) (lf 3441021) (lf 1318945)) (node (lf 3288670245) (lf 123709890978005) (lf 704547) (lf 3288670245))) (node (node (lf 110512261111941) (lf 94905178124558541550665754) (lf 1071986469257216176) (lf 125359358771296)) (node (lf 10671546515) (lf 117111478853765) (lf 3440927) (lf 10671546515)) (node (lf 88521357631633) (lf 15101206735) (lf 9664659472) (lf 88521357631633)) (node (lf 1925293) (lf 69825498701915) (lf 11275272232) (lf 1925293))) (node (node (lf 25840603766799) (lf 139100906021021) (lf 7852564565) (lf 25840603766799)) (node (lf 32437673631771) (lf 936859236700815496) (lf 3547567) (lf 32437673631771)) (node (lf 8265006124671624773776) (lf 14765695124) (lf 15771828248) (lf 8265006124671624773776)) (node (lf 11879702695) (lf 123709890896033) (lf 109964048269376) (lf 11879702695)))) (node (node (node (lf 78582687194285503361908741) (lf 12953460909) (lf 57731273498665) (lf 16912449603)) (node (lf 84672462880915) (lf 12953575583) (lf 14093889002893577404478) (lf 84672462880915)) (node (lf 17044242358287) (lf 7315628109) (lf 3359079) (lf 17044242358287)) (node (lf 1026919682631049348) (lf 8120967193) (lf 109961766567966) (lf 1026919682631049348))) (node (node (lf 7305658333200028598407) (lf 1368215) (lf 16980484301) (lf 15772319828)) (node (lf 117110136283269) (lf 1153027620096835744) (lf 3227907) (lf 117110136283269)) (node (lf 53328528793629) (lf 14966972615) (lf 3383707) (lf 53328528793629)) (node (lf 92919941079177) (lf 121510733455517) (lf 983075) (lf 92919941079177))) (node (node (lf 110512261243017) (lf 104466222637210) (lf 1007733) (lf 15033417824)) (node (lf 204809) (lf 8412634141899923931268) (lf 3309867) (lf 204809)) (node (lf 123705863954585) (lf 15101206733) (lf 92369177608216) (lf 123705863954585)) (node (lf 1417261) (lf 69825498701855) (lf 12080144436) (lf 1417261))) (node (node (lf 96217938927759) (lf 106115557073053) (lf 8523849851) (lf 96217938927759)) (node (lf 120407194837147) (lf 1044949476249731208) (lf 3244363) (lf 120407194837147)) (node (lf 1351717) (lf 5839052823) (lf 86871887822876) (lf 1351717)) (node (lf 16040452263) (lf 1153045214564843680) (lf 125357211287616) (lf 16040452263)))) (node (node (node (lf 13221601413) (lf 12953460881) (lf 15638241449) (lf 116561655005256)) (node (lf 117108257235091) (lf 1581121) (lf 2105473) (lf 117108257235091)) (node (lf 86441664369572614550765582) (lf 15906513101) (lf 3482023) (lf 86441664369572614550765582)) (node (lf 96218610196615) (lf 14967087323) (lf 125354929586206) (lf 96218610196615))) (node (node (lf 84122371432583) (lf 8120705077) (lf 69826438291535) (lf 15033172054)) (node (lf 1237015) (lf 1613893) (lf 3416479) (lf 1237015)) (node (lf 35736342732825) (lf 8781650092566125265038) (lf 3539327) (lf 35736342732825)) (node (lf 792726454291169416) (lf 139103322218701) (lf 105564391079976) (lf 792726454291169416))) (node (node (lf 15944059559941) (lf 68723839311901) (lf 811059) (lf 983142)) (node (lf 720660063086346376) (lf 56630687948871) (lf 3391803) (lf 720660063086346376)) (node (lf 123705863938201) (lf 15101206673) (lf 13087473688) (lf 123705863938201)) (node (lf 15906250925) (lf 123710025097375) (lf 12080300084) (lf 15906250925))) (node (node (lf 927837191354310790) (lf 139100905971885) (lf 70926889492573) (lf 927837191354310790)) (node (lf 981886983818403986) (lf 1794253) (lf 3424599) (lf 981886983818403986)) (node (lf 55528894341157) (lf 8120885333) (lf 13087506460) (lf 55528894341157)) (node (lf 1450033) (lf 107598678076773038304280644) (lf 12885934144) (lf 1450033))))) (node (node (node (node (lf 1204357) (lf 11879702697) (lf 1062977070777794724) (lf 704579)) (node (lf 114910844690577) (lf 9298010295745849426076) (lf 140754468831452) (lf 114910844690577)) (node (lf 85837127537679366701088780) (lf 1794243) (lf 3490145) (lf 85837127537679366701088780)) (node (lf 125906229469349) (lf 8120885321) (lf 125354795368476) (lf 125906229469349))) (node (node (lf 9597689991) (lf 103915996881045) (lf 1941739) (lf 13422755912)) (node (lf 99516339658901) (lf 106115557105825) (lf 70927023808577) (lf 99516339658901)) (node (lf 8191075032088930599054) (lf 5436465223) (lf 3375485) (lf 8191075032088930599054)) (node (lf 2751782949) (lf 68725987057693) (lf 1597475) (lf 2751782949))) (node (node (lf 84122371432581) (lf 8120705065) (lf 17248886961) (lf 983126)) (node (lf 87421443301511) (lf 117111747322053) (lf 3375389) (lf 87421443301511)) (node (lf 53330676293657) (lf 123709085573321) (lf 116557896908816) (lf 53330676293657)) (node (lf 10994736881380318609442) (lf 9298167940976811278492) (lf 11274993704) (lf 10994736881380318609442))) (node (node (lf 112710479126669) (lf 139101174472891) (lf 8389566565) (lf 1032312)) (node (lf 87971199090824) (lf 1646665) (lf 3473729) (lf 87971199090824)) (node (lf 123708011454609) (lf 6241820741) (lf 125354526933016) (lf 123708011454609)) (node (lf 1433647) (lf 106390194929471084095471648) (lf 12080627764) (lf 1433647)))) (node (node (node (lf 1597587) (lf 106114751766697) (lf 13208337187768711561254) (lf 1925315)) (node (lf 7674638256168252833928) (lf 69823216607263) (lf 1153060608667254972) (lf 7674638256168252833928)) (node (lf 121508719763613) (lf 6241787981) (lf 3424613) (lf 121508719763613)) (node (lf 125906229436549) (lf 8120868937) (lf 98966650126366) (lf 125906229436549))) (node (node (lf 10134610055) (lf 12148048020) (lf 68726792429613) (lf 123159530176596)) (node (lf 117110136316053) (lf 1153027620231151792) (lf 17249050817) (lf 117110136316053)) (node (lf 18144022470681) (lf 14966989007) (lf 3506557) (lf 18144022470681)) (node (lf 7046832169) (lf 139103322218715) (lf 15033172003) (lf 7046832169))) (node (node (lf 92919001391241) (lf 12819341499) (lf 1153052362329948336) (lf 15772418144)) (node (lf 10671546503) (lf 125907571875973) (lf 3522847) (lf 10671546503)) (node (lf 123705863954589) (lf 123709085573265) (lf 85772107743256) (lf 123705863954589)) (node (lf 1532079) (lf 69825498701911) (lf 138549740404776) (lf 1532079))) (node (node (lf 43432789811215) (lf 106115557138605) (lf 991349) (lf 43432789811215)) (node (lf 50029859676187) (lf 8560226109437932765320) (lf 3424585) (lf 50029859676187)) (node (lf 303139) (lf 14295793812) (lf 10201530392) (lf 303139)) (node (lf 12819243183) (lf 141302345474209) (lf 116561118134336) (lf 12819243183)))) (node (node (node (lf 10000343173) (lf 11879686289) (lf 66527500754985) (lf 16913031292)) (node (lf 1220629) (lf 12819325087) (lf 14093889002893577273406) (lf 1220629)) (node (lf 34636696870927) (lf 6241755149) (lf 3408231) (lf 34636696870927)) (node (lf 1368103) (lf 8120770585) (lf 116558836432926) (lf 1368103))) (node (node (lf 1122313) (lf 12752044182) (lf 16980484269) (lf 14228062292)) (node (lf 6641530511650192507012) (lf 1597507) (lf 3252619) (lf 6641530511650192507012)) (node (lf 35736342749209) (lf 16040714439) (lf 3408255) (lf 35736342749209)) (node (lf 128104447402149) (lf 123709890928845) (lf 16912449571) (lf 128104447402149))) (node (node (lf 6198790635083801870468) (lf 1548349) (lf 1007715) (lf 15772450916)) (node (lf 88520954929301) (lf 8412670172895966150788) (lf 3309875) (lf 88520954929301)) (node (lf 123705863954577) (lf 123709085556881) (lf 98966247473176) (lf 123705863954577)) (node (lf 3020201997) (lf 69825364418591) (lf 13087703092) (lf 3020201997))) (node (node (lf 113810124972175) (lf 139101174472877) (lf 8523833435) (lf 113810124972175)) (node (lf 102815008776339) (lf 12175328519692063703106) (lf 3293515) (lf 102815008776339)) (node (lf 55528357437477) (lf 12617996332616565440534) (lf 10469269532) (lf 55528357437477)) (node (lf 12819226767) (lf 1153045214430625952) (lf 15772155968) (lf 12819226767)))) (node (node (node (lf 11074183301) (lf 3959857203) (lf 128108474212521) (lf 13422477384)) (node (lf 99516339626131) (lf 96718788228421268288176160) (lf 70927023841401) (lf 99516339626131)) (node (lf 105014166282395) (lf 14832738501) (lf 3473779) (lf 105014166282395)) (node (lf 11342766215) (lf 14832853147) (lf 10604183582) (lf 11342766215))) (node (node (lf 110510650499207) (lf 3557105689) (lf 69826438291503) (lf 15301640278)) (node (lf 47830836387863) (lf 55530505183301) (lf 3522821) (lf 47830836387863)) (node (lf 35736342732817) (lf 1712209) (lf 83572547584016) (lf 35736342732817)) (node (lf 1044931881915957412) (lf 139103322218653) (lf 11274838056) (lf 1044931881915957412))) (node (node (lf 24740957921293) (lf 68723570810925) (lf 13651140117477859147826) (lf 983147)) (node (lf 720660063086346376) (lf 113812943986823) (lf 3440955) (lf 720660063086346376)) (node (lf 123708011454621) (lf 8265082710607389065360) (lf 109961363914776) (lf 123708011454621)) (node (lf 12684992677) (lf 123160269373598) (lf 123157382692916) (lf 12684992677))) (node (node (lf 1187857) (lf 139100905971869) (lf 114852675792889672658419804) (lf 1187857)) (node (lf 1286173) (lf 1925325) (lf 3490135) (lf 1286173)) (node (lf 99517413531813) (lf 5839167513) (lf 109961632350236) (lf 99517413531813)) (node (lf 35737416622097) (lf 107598678076773038304280612) (lf 13422362691) (lf 35737416622097))))) (node (node (node (node (lf 1597573) (lf 106114751783057) (lf 127558718357668) (lf 1597526)) (node (lf 7674566190327676371080) (lf 1564735) (lf 140754468831420) (lf 7674566190327676371080)) (node (lf 85837127663781805736280084) (lf 1925339) (lf 3514795) (lf 85837127663781805736280084)) (node (lf 125905424130181) (lf 5839069209) (lf 10469965852) (lf 125905424130181))) (node (node (lf 10134560903) (lf 103366241058964) (lf 1958123) (lf 138551887888456)) (node (lf 117108525703317) (lf 141300197728433) (lf 70927023611969) (lf 117108525703317)) (node (lf 8191210140627843104918) (lf 7449747535) (lf 3391869) (lf 8191210140627843104918)) (node (lf 3288670247) (lf 68725718556701) (lf 13422362659) (lf 3288670247))) (node (node (lf 92919001325701) (lf 8120705049) (lf 1153052362330144976) (lf 16912449622)) (node (lf 10671562903) (lf 112713432342661) (lf 3440925) (lf 10671562903)) (node (lf 53330676293649) (lf 14027448521) (lf 9664380944) (lf 53330676293649)) (node (lf 1433773) (lf 9298154428528259072156) (lf 123156577386536) (lf 1433773))) (node (node (lf 918828892453707908) (lf 103916399665309) (lf 8389566549) (lf 918828892453707908)) (node (lf 1269787) (lf 99135754491495030974873608) (lf 3506497) (lf 1269787)) (node (lf 7084274890716363292816) (lf 121510330671253) (lf 10201382936) (lf 7084274890716363292816)) (node (lf 4228243495) (lf 141302345490653) (lf 12885450816) (lf 4228243495)))) (node (node (node (lf 106662426886276) (lf 11879686313) (lf 1908841) (lf 983107)) (node (lf 10134659219) (lf 12953575611) (lf 70927023825007) (lf 10134659219)) (node (lf 6936696433977169445004) (lf 5436448781) (lf 3457381) (lf 6936696433977169445004)) (node (lf 810742502202318980) (lf 8120868889) (lf 10603749406) (lf 810742502202318980))) (node (node (lf 13355901063) (lf 1564839) (lf 16980484325) (lf 125358553464916)) (node (lf 99516339626117) (lf 1153027620231151776) (lf 141304224555201) (lf 99516339626117)) (node (lf 18144022470673) (lf 16040730831) (lf 3539325) (lf 18144022470673)) (node (lf 89464347790445215167578120) (lf 123709890977949) (lf 15301640227) (lf 89464347790445215167578120))) (node (node (lf 110511187435657) (lf 12685107355) (lf 1153052362061512880) (lf 15033368672)) (node (lf 711652314142883974) (lf 125908377247941) (lf 3375401) (lf 711652314142883974)) (node (lf 88521357598865) (lf 123709085556937) (lf 86871619387416) (lf 88521357598865)) (node (lf 1925307) (lf 53332690001951) (lf 11275321384) (lf 1925307))) (node (node (lf 87420906365063) (lf 106115557138589) (lf 8658034793) (lf 87420906365063)) (node (lf 87421711769747) (lf 1044945627757707400) (lf 3490121) (lf 87421711769747)) (node (lf 417827) (lf 120960574849172) (lf 138548666662936) (lf 417827)) (node (lf 12819226791) (lf 1153045214564942032) (lf 12885606464) (lf 12819226791)))) (node (node (node (lf 11074084997) (lf 12953460905) (lf 57731273269289) (lf 1032259)) (node (lf 86321931657363) (lf 12819226783) (lf 14093889002892771967038) (lf 86321931657363)) (node (lf 86441664369572614550798358) (lf 14027432133) (lf 3424615) (lf 86441664369572614550798358)) (node (lf 56628003282983) (lf 1794139) (lf 10603905054) (lf 56628003282983))) (node (node (lf 22541129293829) (lf 4362510377) (lf 9298226494919463764140) (lf 138552693194836)) (node (lf 7822122132367603810436) (lf 1614019) (lf 3293443) (lf 7822122132367603810436)) (node (lf 35736342749201) (lf 16040845519) (lf 3441023) (lf 35736342749201)) (node (lf 97318121808009) (lf 139103322218709) (lf 1032227) (lf 97318121808009))) (node (node (lf 7379382255801213173892) (lf 35738221977629) (lf 1007699) (lf 15301804132)) (node (lf 88520954929289) (lf 1630279) (lf 3391797) (lf 88520954929289)) (node (lf 123708011454623) (lf 15101206729) (lf 105563317338136) (lf 123708011454623)) (node (lf 11879686309) (lf 69825364353055) (lf 109963242962996) (lf 11879686309))) (node (node (lf 113810124955783) (lf 139101174472861) (lf 8523833403) (lf 113810124955783)) (node (lf 981871590655615122) (lf 1695949) (lf 3178833) (lf 981871590655615122)) (node (lf 29139809902597) (lf 6510272597) (lf 92369446043676) (lf 29139809902597)) (node (lf 16040583343) (lf 6913040483) (lf 12885884992) (lf 16040583343)))) (node (node (node (lf 13221666949) (lf 11289668610479358230546) (lf 15638012073) (lf 123158724870216)) (node (lf 117108525670547) (lf 106115691421873) (lf 70927023841377) (lf 117108525670547)) (node (lf 122608365609119) (lf 13758931085) (lf 3252619) (lf 122608365609119)) (node (lf 11745419399) (lf 122060556427418) (lf 11274616867) (lf 11745419399))) (node (node (lf 92919001325703) (lf 8120606761) (lf 16040714415) (lf 835670)) (node (lf 47830836371475) (lf 55531042086981) (lf 3408145) (lf 47830836371475)) (node (lf 53328528777233) (lf 53331750395977) (lf 85771570872336) (lf 53328528777233)) (node (lf 1044928033423917192) (lf 139103053717709) (lf 13087604776) (lf 1044928033423917192))) (node (node (lf 42333143965709) (lf 68723570810909) (lf 8389599349) (lf 1925240)) (node (lf 87971199107220) (lf 113263121064130) (lf 3375425) (lf 87971199107220)) (node (lf 106113677861009) (lf 5839167571) (lf 116558433779736) (lf 106113677861009)) (node (lf 15906218149) (lf 123160269275294) (lf 15772057652) (lf 15906218149))) (node (node (lf 82208726765350394861289480) (lf 139100905906333) (lf 114852675792889672658419772) (lf 82208726765350394861289480)) (node (lf 51131384569883) (lf 1695939) (lf 3490139) (lf 51131384569883)) (node (lf 95119098552453) (lf 6510272585) (lf 116558702215196) (lf 95119098552453)) (node (lf 35737416605713) (lf 107598678058756990325784612) (lf 13423370312) (lf 35737416605713))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x199e2f783810be1 0x19a631583810c59 0x19a41c5837b0c75 0xec022800e8cd3) (w 0x62413c82268cd7 0x11cc24a4189815e 0x115e22b84948cdb 0x19be0208049001d)) (q (w 0x13e2338c5290a15 0x14a429346738a66 0xb4a281c5030ceb 0xda41b5842f003e) (w 0x2a40074677890a 0x14cc29846798132 0x120424a85250cf7 0xdb233ec47307aa))) (q (q (w 0x38a33fc0b30596 0x544071468182a6 0x1a161fb84088d07 0x1412343c0ad06d5) (w 0xb141b445058a0e 0x83610681d08d13 0xfd2345c2170565 0x2b42eb468d86ae)) (q (w 0x2b431a468f8c36 0x2b431c46918bc2 0x140427a46938bca 0x71417a84f589a6) (w 0x1a5e050822a8d2b 0xab234cc0a1001d 0x9c4244469b842e 0xe8412a84888d3b)))) (q (q (q (w 0x6fa082c1050206 0x67411a469f8062 0x1a8e0ce80328d43 0xdaa13ec27d0911) (w 0xc5c17846a58786 0x75c0e8431785de 0x135e29484d68d4f 0x8d2354c611001d)) (q (w 0x58c2e846ab8332 0x58c2f746ad8bba 0xd1418446af8c76 0xed41d583088d63) (w 0x1ad629985128d67 0x11d424a46b78a12 0x1ae619a844088eb 0xccc1cd831d0611))) (q (q (w 0xac235dc3f307ea 0x83c22846bd842e 0x29407246bf886a 0x164400746c182b2) (w 0x324061800e8b23 0x107c10b81c08d87 0x1b1e30c86c28d8b 0x1a62295c5210a55)) (q (w 0xe9424046998166 0x7bc0f582aa8d93 0x1b2e05180e48557 0xbca366c2c9080d) (w 0x13ea367c2c506a2 0xa340e246d18a42 0x147c25946d38516 0x1b5e00084d10dab))))) (q (q (q (q (w 0x1b66134827b03a1 0xbd400086d509e5 0x12ec29384808dab 0x9ac13f81d08977) (w 0x27604e822a84d7 0x111a13fc28f055d 0x111c21b844f03b6 0x12d4259800083b7)) (q (w 0x7bc0f582ac896b 0x1b761ae84468db7 0x1124227831b086d 0x3c607881268637) (w 0x74236bc6d70389 0x99c0e846df84c2 0x74115426784f2 0x1b860ee822a84f3))) (q (q (w 0x22a22cc4590929 0x3bc0494215842a 0x1e2371c09f01df 0x14c072407983e2) (w 0x1b7e13686de8dcb 0x1252373c1dd0505 0x642374c3d50512 0x8a415980af03ae)) (q (w 0x1bae0ae826f0456 0x1bb620484550931 0xdb2377c2090561 0x1bc634c822d0042) (w 0x9e411446f3801e 0x1bd61be863484f3 0x8d406580cd0de6 0xaba37bc6110526)))) (q (q (q (w 0x2dc0ae86f98962 0x12c41ab844c8df7 0x3b434a46fd8872 0x65c18886ff81d6) (w 0x6bc1ff83fd022e 0x13ac2678509099a 0x1264298853b0a66 0xedc331847308ca)) (q (w 0x1104191833707de 0x16cc307865f0cba 0x196c20983f70cca 0x12c41ab8657089a) (w 0xe1c06986250dfa 0x77c0eb818b07aa 0xa440e8866503a6 0x2f432f8287051e))) (q (q (w 0x161c096822902e6 0x8f42f0822b0162 0x12c415640d38492 0xed41d586b0835f) (w 0xc46164836905d6 0xc44267c3870c49 0x1ac60d781d70322 0x2cc0698235004e)) (q (w 0x68c114822b0d32 0x1bdc2ce86110cbe 0x1c06124823d0bc2 0xb24013869906d9) (w 0xd5c17547038622 0xbd427a86d28e0b 0x1fa27ac05f00ba 0x131c27a8103022a)))))) (q (q (q (q (q (w 0x14342948521097e 0xb6c0d283ff0a16 0x14c4204840b0932 0x104c1fb83d50a26) (w 0x134407484b480ff 0x126423d86d3020e 0x145c29085370922 0x6940ba81790816)) (q (w 0x131428483ff07f6 0xe41cb807f0a66 0x22421f854b0612 0x12c4104844d0dfa) (w 0xaec162843700ce 0x8c013802d0e0a 0x197404a86990166 0x16cc30786110cbe))) (q (q (w 0x161c096823d0bc2 0xd5c23283f708e6 0x198c1ea86570826 0x64201cc2490cb6) (w 0xe4116836d0596 0x19941c386250e06 0x1b7c1368291046a 0x1c0412a827104de)) (q (w 0x1bdc2ce837d0c6a 0x17dc308865f0346 0x1914124823d0bc2 0x148429b40398492) (w 0x71c0e4829880ff 0x1400180ce8207 0x456295850c819f 0x924322412d88fe)))) (q (q (q (w 0xa4c069859c8533 0x8f42f081ef0dbe 0x92437a82490cbe 0x6440eb81ae81a7) (w 0xf9e1f3836a85b7 0xdaa23dc6110de1 0x12d60e680f90756 0x55c15883e70251)) (q (w 0x11ec3548093096a 0x7ac0f8822b04de 0x18440d181a10d32 0x1b7c358822883e3) (w 0x7c40018029033e 0xf9e308865f0346 0x67c36f86fb0455 0x1bd223dc0090006))) (q (q (w 0x1784069823307ce 0xe4124823d0bee 0x9cc0e840398532 0x84c0e840d384c6) (w 0x7240c8822884c7 0x9ce12486648393 0xa661cd833307c1 0x8a4047801d0d51)) (q (w 0x6941fe43e78456 0x10f434a44b5881a 0x3ac08344bf8876 0x13d625886da89a3) (w 0x1a64295c2c906d9 0x1b4e1ab82f28d63 0x148423985370931 0x102424385170cc6))))) (q (q (q (q (w 0x1bf41fb84130962 0x62c0ef81d70cae 0xf540e886df0452 0x1674143828f0522) (w 0x1b6e32f86f7046a 0xae41be86990c69 0xdb401081908de3 0x1bd4358c22d0d62)) (q (w 0xc40d081c70de2 0xae416b81a30db6 0x1b6e32284cf0cb6 0x1bc413686b10c69) (w 0xbc1f3837d05c2 0x9240d186450db6 0x178401c82730572 0x9242fb8249047a))) (q (q (w 0x39400b822c8073 0xa4406942e18152 0x9fa1f3c2b10566 0x84c10481d101a6) (w 0x82436f427f87ce 0xeec1a783f48db7 0x126403f85168de3 0x1bee1a583f280ff)) (q (w 0xfcc22683370881 0x1b2e02486ca8e03 0x19f2383c06b0dfd 0x1b5a384c25f074e) (w 0x3ac074806900d6 0x1b5e09781170236 0x1c2e071801501bd 0x8b4115824d0dcd)))) (q (q (q (w 0x37c04c866a8dcf 0xac2386c16101c6 0xa44131470f83d6 0x98e15782b3051e) (w 0x1c461f3820901a5 0x153c06680cb0de5 0x69420546f387aa 0x1484284851707fe)) (q (w 0x124429885370a66 0xfdc10481f90872 0xe142ae82c90aca 0x334016854f07aa) (w 0xdac1b486990576 0x117c11f85550ab6 0x10542b0849d08e6 0x1c4e14882350ace))) (q (q (w 0x113c2268419086d 0x15ac21c84b10412 0x1c5437984908e2b 0x157429483450a6a) (w 0x120418483850a4e 0x1c4c1d083b50756 0x8fc2aa856b0ab6 0x15bc24e847308be)) (q (w 0x149e14882350ac2 0x6441c282c90ab9 0x8b4379c36d0042 0x157c293819f0d32) (w 0x156c0d1856106f6 0x9b412a823f0aaa 0x1554138856b0dbe 0x149e2b8856d047e))))))) (q (q (q (q (q (q (w 0x1c0c389c37b0abd 0x15ac2ad83850aba 0x64438bc02f0e2b 0x23c1148561001e) (w 0x13d411a82790456 0x156c0d181c70522 0x2da27ac23f0aaa 0x12bc24483b7077a)) (q (w 0x7421dec0030012 0xabc0c58719851e 0x12c40ae82290dd6 0x13d42b581a3016e) (w 0x155411580030012 0x1c5c11a46eb847e 0x15ac0c581d1051e 0xdcc37f81168e2f))) (q (q (w 0x10e42058409032e 0xfac184844d0646 0xaec1b483b50756 0x145c1fe83ff0856) (w 0x13ac2908509099a 0x14c429d85370a66 0xa1c2a783d5092a 0xacc156812b02ae)) (q (w 0x74c0eb81df0962 0x1c5c2b2819107ee 0x127437580b10a9a 0xef42b7845f08e6) (w 0x8a4115856102e6 0x15a42ac855b0346 0x8fc2aa85510ad6 0x65e20a800309ea)))) (q (q (q (w 0xdc02d82c10025 0x1b403586d70dfe 0x59408b811b0a7a 0x15442b485590256) (w 0x1ae25882b2806f 0x1c4a0cbc1970acd 0x156c11585610d32 0x8fc2aa8571032e)) (q (w 0xb0615d83fe832f 0x15b4293822f032d 0x5400b8226882b 0x15a61c2855c8a7b) (w 0x11ec2b082db0622 0x740d080290062 0x65c20a82290456 0x8fc2aa852709ea))) (q (q (w 0x156c2b585570ada 0x1be201cc0390346 0xdec321419782c6 0x1b7c32f863305b7) (w 0x58c25882b103d6 0xac20cbc197015a 0x58c06f43118962 0x65e0cb8233082b)) (q (w 0x121a035c1d700d5 0x8bc0cb447b885e 0x1b7c0358228832f 0xa3c148806b83a2) (w 0x197c03544f58c86 0x1a9a035c291051e 0x181c361452783da 0x1a9c27a82348d4f))))) (q (q (q (q (w 0xe1430d44f582c6 0x38c33786eb86f6 0x58c06f80ad0132 0x1c5e1bd86028df3) (w 0x58c06f80ad0df2 0x1c6e1bd86388df3 0x58c17086f909e9 0x2b41b646f98462)) (q (w 0x1b0c15b87170e3b 0xb8427a86f9046a 0xc741e344f582c6 0xfcc1fa82eb0736) (w 0xd5c02c439b86ae 0x17437f405986b6 0x17609781070212 0x37c1e3c2e10d85))) (q (q (w 0xa403582348df3 0x2a433c86c301c6 0x58c37c861102c6 0x65c27a406b8c22) (w 0x19ac072406b80d6 0x1c3406480c30cf2 0xac414886de832f 0x1cc09444f58566)) (q (w 0x14c437486448df3 0xa2414e84df0a66 0x17dc38bc4730942 0x4ac332871f8b3a) (w 0x56c2c3825b02a6 0x19f2390c06b0bee 0x642391c4a10512 0x1c5c2ce4725802e)))) (q (q (q (w 0x1b5238bc5f704b6 0x63411646d581da 0xf1e30883c68e4f 0x1894394c3790c89) (w 0x38c04c86910cde 0x8841e3c3c701be 0x1b52390c7210c22 0x45c15f806901d2)) (q (w 0x142426583ff0236 0xfdc19185330a42 0x196c17184f909f6 0xd5c17582d706ea) (w 0x16cc30786110cba 0x1a6235864506be 0xd5c034840f05e5 0x1a632283790c4a))) (q (q (w 0x1a2074c3b706d5 0x1a6322828907aa 0x8407486570c6a 0x8b4008872702e6) (w 0x35406b80c90d86 0x167409586110176 0x152c0ad858702a6 0x9419d40d582c2)) (q (w 0x24c21f800f0056 0xfac1f480f90612 0x10bc24283bb075a 0x8b400b8191004b) (w 0x7440ad815301c2 0x142428c84b4857f 0x13e427e85330a0e 0x412191c3f70826)))))) (q (q (q (q (q (w 0x87c17a80eb00be 0x140428f84d509e6 0x4a075c4b70966 0x3ac00082c300b6) (w 0x6a4247843b08ba 0x12f414e840d0dda 0x145429a84c70a3a 0x148428d84eb09c2)) (q (w 0x143428785110a52 0x104c14483fd0a16 0x1342009c46b07ee 0x134c1fd81c506ca) (w 0x14cc28084c50a12 0x10340008513096e 0x4c0d2817902ea 0xe5c1918375017e))) (q (q (w 0x113421484330612 0x8c1ea835705ba 0xfdc20982d706be 0xd2c227400188d6) (w 0x195c00082df0842 0x184432f865d0346 0x196c32285b30c1e 0x12141f5844c8003)) (q (w 0x7d40198001085e 0x67c11a81ed03ee 0x25406c86790d22 0x79433280d5057e) (w 0x95413d826903a2 0x184432f82210346 0x1c84331806b0bee 0x161c0a9859d0256)))) (q (q (q (w 0x60b0854b02b6 0x642009c435090d 0x68c114801308f6 0x198c000822b0152) (w 0x184411083c70e42 0x152c0b081968003 0x17dc30880010402 0xdb42f6400180d6)) (q (w 0xdec2f6402386f6 0x8b4010802280b7 0xfdc20540238bde 0x19e401186c2817f) (w 0x91403585e90192 0xafc14140238002 0x3560148235049a 0x17a4134802503a1))) (q (q (w 0x6440ad81530bea 0x7740d180e1002e 0x24a012c22b045a 0x56c0128283049e) (w 0x96115822d03ba 0x5c01280d5001d 0x384116822b03ba 0x56c2f485f50346)) (q (w 0x17b41bd85ee804b 0x94075c0ad01ab 0x403582450046 0x416370822c804b) (w 0x8c01280eb01bd 0x60358001048a 0x8e17083ed06d5 0x19e42f7837b0bda))))) (q (q (q (q (w 0x962f480c90d86 0x37c1f6836b00b5 0x2b402d4025804a 0x17bc2fb80250bee) (w 0x161c034854a804b 0x58406b81730042 0xb84116812b02b6 0x1c9c32b80110176)) (q (w 0x184406486790d86 0x4601280c70b3a 0x1992011c6790045 0x1b0c01186350022) (w 0x198a008c6110192 0x8ac12a871f0956 0x199406f81530256 0x12ac38b86628047))) (q (q (w 0x2942c3813d02a6 0x1c342a582010046 0x16e01286110022 0x38c33783790c49) (w 0x884348809900b6 0x1c342a582010046 0x199401286110022 0x1ac01282450c8a)) (q (w 0x119c39140018002 0x1c8a008c25b074e 0x392011c3a704b6 0x13ac274402587da) (w 0x1a629d829d00b7 0x1222035c1eb0469 0xfdc20640eb8956 0x11cc250848082eb)))) (q (q (q (w 0xedc0ef848c82f3 0x7404780b703a2 0x8a40ae828f0522 0x9c427a82ad0456) (w 0x1bcc2af4197895e 0x414116856106f6 0x6ba0d4c1a3034b 0x2fc21c81f90dbe)) (q (w 0xffc28585290a2a 0x159438283f70576 0x9c1c287150aba 0x157c34c802d005e) (w 0x8c42b3856106f6 0x15bc22f855b0466 0x7ec0d4856b032e 0x7440ef8486832f))) (q (q (w 0x8a4156828f0522 0x15ac0fd84af04e2 0x157c0cf86988353 0x716148837b046a) (w 0x7962b5855b0dbe 0x6ba0e2c55b0389 0x12c413141af83f6 0x10342a68373006e)) (q (w 0x12e426685170162 0x14cc27585210abe 0x14ec29b837b07ee 0x62c33685650a62) (w 0x153c0e883d503a6 0x6bc1438293051e 0x15840f28229038a 0x12740d280950ace)))))))) (q (q (q (q (q (q (q (w 0x6a42b7856b0346 0x9242ab8571032e 0xe40d381ad0356 0x65e2fb80378002) (w 0x8b41b682c90321 0xfdc35b83fe834b 0x195c15d80bf08ca 0x7e438187050872)) (q (w 0x1a64016802f004e 0x18d41c38625034a 0x1bdc067865b06fa 0x198c36f82910466) (w 0x9b4138865f0c22 0x6ac32281a30ada 0x69c01b8197035a 0xb6000803903f6))) (q (q (w 0x1fe37e807f017d 0xe40168231035d 0x1ac2016c1970002 0x18441be86350d32) (w 0x7161bc86348353 0x19140d4862503e2 0x1b7c1488235033e 0x197c2b681a304da)) (q (w 0x11cc03f84ce8353 0x18d434c83bd0cc6 0x62c1be83d50cae 0x8a432d864503be) (w 0xa442ce81d10456 0x6bc1438293051e 0x197c2b681fb0352 0xb40cb86650c22)))) (q (q (q (w 0x401c81a7035a 0x148428b402d806e 0x914121856c806f 0x1bba000c001005a) (w 0x9d413281d10522 0xe61c285d6805b 0x1b0c05580e50cde 0x1a3a03fc5d50186)) (q (w 0x38c04d866f070a 0x17642ea807f01be 0x62e014800e80ff 0xf8c356837b00fd) (w 0x1fe000823f048a 0x65e13a826503a1 0x411f807f0bb5 0x38c385818a80ff))) (q (q (w 0x71c0e682848317 0xfcc14c839a8353 0x18941ab866f07ea 0x184432f871106f2) (w 0x31c1b180c302c6 0x78c0e841ad88f2 0x6be158844d051e 0x1ae148806b0561)) (q (w 0x136436b81770445 0x13bc29085070996 0xb6432d417789da 0xda419e82bb05ce) (w 0x6ba0f2c62507ea 0x6be1a583f3066e 0x17c089824b097d 0x88c0d580830102))))) (q (q (q (q (w 0x137429b84d90932 0x5dc29085070982 0x79432d84ed09de 0xe5c1698403081e) (w 0xda41f0833d06a6 0x6bc35983f107ea 0x16cc30786110cba 0x198c239846904aa)) (q (w 0x167409783d5032e 0x17dc32f80d30b0e 0x20600085e1046e 0x65a089c4690e11) (w 0x197c33181778412 0x42f082370bee 0x58c15782b1035a 0x178411882370bee))) (q (q (w 0xdb20d5c00100fe 0x2ac07281ad8032 0x18d425881aa83e3 0x58c30886c303e2) (w 0x42f082370bee 0x16438041ab80fe 0xa3c14f81d103c6 0x2e400481a1046a)) (q (w 0xd8c035865f01a6 0x7c632f826280b3 0x12fc0d3805f0105 0x14dc28c8499081a) (w 0x13bc29085070982 0x8740f2839709da 0xd4c359830908b6 0x1c040d78081067a)))) (q (q (q (w 0x16cc30786110cba 0x105c0cb866308e6 0xf5432d862505b2 0x161c2ce812f0cca) (w 0x8dc2fb865f01a6 0x7740f180010bc2 0xa3c14f81d103a6 0x8d42a582870526)) (q (w 0x26c0c5866b0cde 0x1ac0f880590c6a 0x1c2c308865f0346 0x38c01a80df012a) (w 0x8dc2fb81630356 0x12c403f80010bc2 0x42f082370bee 0x16603f864500fe))) (q (q (w 0xa2423980690dd1 0x1ae27584cc80d3 0x1fe2aa82490bc1 0x20611f823d0ad9) (w 0x6000805900fe 0x1a1a02cc4730dd1 0x1b6c131407f876e 0x9c4115418b89ea)) (q (w 0x6ae1ea866c834f 0xb8a0d7c4270881 0xae416f41dd8572 0x7c615b82d483cb) (w 0x10da0fac2b705a5 0x109c35c4201884a 0x8c615b86ba843f 0x12fa11ec3050ced)))))) (q (q (q (q (q (w 0x136c12542698846 0x9d627882f48497 0x92a13dc4ff0731 0x146c261424b8a52) (w 0x9ee283827a850b 0x9d214cc4eb0991 0x183400742758a46 0xafe17f800e853f)) (q (w 0x3a15bc2b7001d 0xad400742c38b4a 0xae615c800e856b 0x3a169c2f9001d) (w 0x16fc00742d5860a 0xb7e2ff800e85b3 0x3a171c603001d 0x185400742e78bd2))) (q (q (w 0xbe630c800e85eb 0x3a17fc607001d 0x182c00743058ab6 0xcee2ea800e8647) (w 0xc22007c57b001d 0x1c184400d801a 0x2e0058308800f 0x8f202cc4a100b1)) (q (w 0xb24179423d85f6 0x1c92184c3570832 0x1aa21afc22d020a 0x197c003800b001a) (w 0x32406182b686cb 0x32406186a886e7 0xe660c2822c872f 0xe6e04d80ab05b1)))) (q (q (q (w 0xef61ab841f05e1 0x3241b982b905dd 0x60c11643c78186 0x45c383811a87d3) (w 0xb6208dc11b00da 0xcea1f6c0c90186 0x1c62206c0c90186 0xacc15782070422)) (q (w 0x105e14882b08423 0x81e1088197040e 0x8ac0e4801d0451 0x8461e584748393) (w 0xbaa18fc31f00cd 0x2c41b543cb85ba 0x1a22220c3c3086f 0x34173445b877e))) (q (q (w 0xbe222ec0070016 0x119e33080070016 0x9d61a1827509ed 0xada1a1c2710451) (w 0x17d422e446b8042 0xdb418e83c488bb 0x1c00582fe88eb 0xab2246c643001a)) (q (w 0x1ec044448f8522 0x28408281a480f7 0x4541fd41a58cfe 0x1194215830b08fa) (w 0x10ae14382ac8617 0x12661a3835106c9 0xdac1b6831d03e9 0x1600280a10967))))) (q (q (q (q (w 0x7d225ac00b08d5 0x3423344b7800e 0x8240e844678cc2 0x2841b642138426) (w 0xe8419e83e48973 0x11cc24844bd85d6 0x82c039808a897f 0x2c4133822a8117)) (q (w 0xc9c19284088983 0xdec03f85c2864b 0xf6c1a283f2864f 0x130e19981dc8813) (w 0x1724148819704c5 0x131e02082d8898b 0x132606f80e30132 0x132e2dc82e107da))) (q (q (w 0x12bc26244cd8476 0x13162e584cd0b76 0x37c0718097098d 0x1712263c6cb07da) (w 0x1041cd85c30226 0x131c2bb80df01c6 0x44c05585c28737 0xfb402485c501ca)) (q (w 0x127426385770736 0x392089c2870b9e 0x13241cdc0490152 0x173408984ca8993) (w 0x44e2c585cb098a 0x37c072804907d9 0x17141bd85c2898b 0xaaa1f6c3ed0156)))) (q (q (q (w 0x8d402081a10352 0x16ec26383ed01c6 0x11e426582210476 0x6a626281130b96) (w 0x12bc15781770561 0x6a42e684cd0b76 0x44e2e585c90226 0x8d4093833900f1)) (q (w 0x2442dd82930246 0x13c2dc82d90476 0x37c07184c90082 0x172c08980c70e16) (w 0x170c1d08686809f 0x96c2e280230e46 0x16ec2e5845f0b9e 0x162c0ad857702c6))) (q (q (w 0x1212011c5b902a6 0x44e21780798956 0x16e42e583270b89 0x172c11d80230b9a) (w 0x8e02781630b76 0x98a027c42f0909 0x10c4228402d805a 0x8c1c285c08247)) (q (w 0xf92011c5c50b96 0xe042e241278a06 0x6a60cf823482ef 0x19b423984bb0a69) (w 0x172a155c3a504be 0x8e01185c702ee 0x3920bbc4ad0059 0x31407142af808a))))))) (q (q (q (q (q (q (w 0xc9e01d814f05b3 0x39219cc0ad0455 0x101a1f6c0df004e 0x4140c8418d831a) (w 0xda225dc22d0863 0xe242e244c58592 0x8e2e580230aa6 0x1222263c35708a1)) (q (w 0x3fc08b44c9876e 0x45e0b2820681ff 0x81e1b4801f06d5 0x118c30983b70c01) (w 0x54407b446388be 0x14c07040f782b2 0x53c02680da8997 0x11d623a836a829f))) (q (q (w 0x16f2046c2190119 0xd4c1fa44cd8002 0x134e01f81c089a3 0x114226ac0a70d49) (w 0x9c434544d9842e 0x6f40f782b089b7 0x26c15a44dd840a 0x14c1af42b58156)) (q (w 0x13ae197844889d3 0x10fc22444ed88a2 0x13c604c839889df 0x13ce30283810c11) (w 0x38a27ac09b0a55 0x181227bc0c90082 0x13ee30084f986f6 0x183a27ec23b0bcd)))) (q (q (q (w 0xbca27fc6050702 0x14c266450180a6 0x13ea266c4ff0c12 0x38c07280c9056a) (w 0x58c27e45038c1e 0x141e11d860e89fb 0x13342fe83850c09 0x141c2f381630a06)) (q (w 0x133630784ff0c12 0x8b227fc3b706d1 0x13e43074503815a 0x13e438e860089f3) (w 0x184a266c4cd0ba6 0x18141d084630cfa 0x1294144868701d2 0x54c30b85e70b1e))) (q (q (w 0x9541b980df02c6 0x2b4281822b0042 0x7c0704463899a 0x118c27d40198032) (w 0x13e627e84f688c7 0x13e415a84fd01bd 0x17f430082cb06e6 0x174c302838506f6)) (q (w 0x183c27984cd08c6 0x69e05681a6856b 0x382231c05301c5 0x3417144cd89d2) (w 0x13a6319800b000e 0x13ce04c80a905c5 0x83227cc1850451 0xac0ee420d8406))))) (q (q (q (q (w 0x13ee17482f3066a 0x13f600f836703e1 0x1502283c021031d 0xc12284c1470272) (w 0x15ac003800b001a 0x143605080928a17 0x3ee092825101f5 0x496239825f0d91)) (q (w 0x946115808f0585 0x167a287c0a90e4d 0xe242d545118492 0xfa2289c5510b66) (w 0x9242a845178166 0x146e12285a28a33 0x16aa128c27904a1 0x2a41f4451d86f6))) (q (q (w 0x32406182c28a3f 0x2b428e85a88a43 0x2b41bd85a88a3b 0x169a291c5ab0b66) (w 0x16ac2d98385099a 0x148e29183990a53 0x148e291851f0a41 0xb0e04c80a90585)) (q (w 0x148c2a883890b65 0xa4435545238b56 0x14ce235836c8a63 0x14442a880c90186) (w 0x8b4291837b0b52 0x154e11a85b30b56 0x14462d985230a21 0x14a41b682c90b4d)))) (q (q (q (w 0x16ac1bd85a9070a 0x14442a885298b66 0xa4428d45118466 0x167c2d985110aa6) (w 0x148411a45118a46 0x15442d180a90522 0x167c2d98249048a 0x146228dc5110a46)) (q (w 0x144428d819f0586 0x67e291859f0b66 0x9242a880c904a1 0x16cc12285a30dbe) (w 0x67c2d885230b3e 0x154428e8528833f 0x148c2cf819f0492 0x2b4372419f8b66))) (q (q (w 0x97c2ba425182c6 0x5bc04a80a70446 0x67c2d0846902da 0x1b2c29080de82df) (w 0x97c2d1857502b2 0x5bc0cf85a104b2 0xb0e2d385a909ae 0x1482237c46f0b65)) (q (w 0x16b2288c3710596 0x107c25482f307d6 0x11bc1ff85b30576 0x38428883a10902) (w 0x19c40b880530dca 0x5bc29585af0cea 0x5b40cf85a108d2 0x8fc2d9416d89ae)))))) (q (q (q (q (q (w 0x169c161816d0b3e 0x5b62d4819f0b42 0x16ca0b7c49d0b6d 0x5b6289816d070a) (w 0x16da0b8c17f0385 0x16220b6c16d08e6 0xa1c14985b70356 0x16b40b1831082ff)) (q (w 0x85c0b7817f0702 0x9042cf85a30aa2 0x67c2d0823f0476 0xdec2d9816d0a6a) (w 0xcb41fa416d8b66 0x16c40b1802c82df 0x5fe1d88368805b 0x16b2016c4af0059))) (q (q (w 0x168c2a8802d0702 0x16d42d9823b0482 0xb60cf85a102da 0x6ba0b6c04701c9) (w 0x67e2248451065e 0x6ae219835308a1 0x1562016c02d0b55 0xc7427e42b5856a)) (q (w 0xc4605684f28587 0x2fa0bac41102e9 0xec411e40bf8822 0x4962348124847b) (w 0x1a2185c30d0615 0x12bc08b40698942 0xaae24f82aa822f 0xc361ee830107bd)))) (q (q (q (w 0x49218ec2450045 0x11a41554125893e 0xcb60be83428557 0x9f21a1c00d0969) (w 0xd5c1f7427d8786 0xfc0ce81be8787 0x2400180b887bb 0xabe05482ae8173)) (q (w 0xf7e05684310a05 0xdba1f5c16301c9 0xb4c16a82b7078a 0x382237c0ad0863) (w 0x1286056803f0192 0x9c428b84d308dd 0x6dc072446f84de 0x14c00244a9854a))) (q (q (w 0x12a40c281c108de 0x7cc18d446f815a 0xaa423a830703a2 0x5f40c2827104c2) (w 0x39436081b50362 0x8ac05685030366 0x1b1400241b1815a 0x11bc0dc84a10862)) (q (w 0x6c419c827104de 0x2b428b8503030a 0xe041c8861c8363 0x5be0b783f08367) (w 0x6d61aa834d000d 0x1720dcc02d0dfd 0xb4134405d805a 0x46e016811a84c3))))) (q (q (q (q (w 0x1912016c02d0d29 0x840c9426986fe 0x70c179842f086a 0x1912137c41f0896) (w 0x26c15b42a986ee 0xec41b58369040e 0x9bc0e08499033a 0x702137c053083e)) (q (w 0x1892218c03f033a 0x18d4137846f84d2 0x15b4331826f8552 0x125c0fd866d0872) (w 0xaa625383d30512 0x4e426b84e1053a 0xf9223ac289094e 0xaf419f83fb0626))) (q (q (w 0x10ec21e817b005a 0x106c32d86250cae 0x139c3388505083e 0x108c253829d09c2) (w 0x84424b82a9081e 0x88c15a847708aa 0x88411b802308ea 0x1254229823b0472)) (q (w 0x129c09c83d308b2 0x75401642bd8512 0xd041f28083062a 0xd601a80530c4a) (w 0x5ac04b80a30d51 0xbba041c0e101c6 0xddc16b86350596 0x20c05d83c706ea)))) (q (q (q (w 0x9a4312864507c6 0x44421d843d006a 0xf7415a842307a6 0xd603e81730ada) (w 0x152c02682190385 0xa14282865b006a 0x137c27284e70ce6 0x15b415e82a9053a)) (q (w 0x8c23a822302e6 0xa6c11d8239046e 0x116422b81390442 0x11dc2298211092e) (w 0xa2425383d3092a 0x1f6029846e806b 0xb5c16584bd06e1 0xddc1ba86250c6a))) (q (q (w 0x2ec1cb864506fe 0x139c282807d01c2 0x7ec137407d812a 0x15b4331807d053a) (w 0x4e411086d10476 0x19b424b843908ae 0xa241e98239006a 0x8ec1544035894e)) (q (w 0x8e401a84e3053a 0xa2425381390442 0x1f611b8022806b 0xe5c0704035806a) (w 0x18d404d80530596 0x1914179837708d6 0x20a04bc0530656 0xbbc1a4846b0186))))))))) (q (q (q (q (q (q (q (q (w 0x14c1f1809705e2 0xc34048839e8107 0xf9406183a101c2 0xc5c19e846b0686) (w 0x7741f182f105de 0x11bc02981c30106 0x10c432f84a70536 0xf4c08881fb0ada)) (q (w 0x1f414e85390a0a 0x14ec02d82390476 0x129c09c8289006a 0xd420f846e806b) (w 0x112a01ac23b00fa 0xc8a02dc1df03ae 0x193400680070016 0x70400b81bc8107))) (q (q (w 0x71c0e682808123 0x18741c6862a812f 0x2ac1b840a38dd6 0x8fc2e441d58596) (w 0x109c1ab84468423 0xdec3194223884a 0x392137c0ad04d3 0xa7a142c0e3011e)) (q (w 0x1b7214ec0c30192 0xc0c17e84270436 0x924285421b884a 0xaf612485c88553) (w 0xc3621282c90801 0x18ca10dc0010435 0x88c18680830716 0xc1c18185c90436)))) (q (q (q (w 0x20a10dc65f05fa 0xc1c17e83030722 0x106431180010cbe 0x18ca10dc5c90436) (w 0xe4c1c5856b0672 0x20c20084030a0e 0x86c2588445054e 0xc1c18184250396)) (q (w 0x86e32a865f05fa 0xc1c18182fd0919 0xa9e137822c8447 0xb82186c67f07bd) (w 0xa9c0c88279054a 0xbf432f82a90396 0x86c1fc83070606 0x177a0e5c2230b92))) (q (q (w 0xfaa0e5c1cb0422 0x72c32f42118156 0x86e05580e48397 0xa7416d80470c66) (w 0x94612881b08447 0xa7a0e5c2170395 0x8a153c0990152 0x26c06f42a98002)) (q (w 0xbf618e865e85c3 0x14c18ac0c70d01 0xcfe0638234862f 0x188a1a0c02f03b9) (w 0xe241c2856b00a6 0x91c2fa43438c86 0xd041de43498396 0x18cc31180ad01c2))))) (q (q (q (q (w 0xe041bd83850c9a 0xd0c1a4856b0c86 0x8ec2ef43038606 0x197c0e585f50606) (w 0x72c17e85f48607 0x11cc23f41cb8606 0xc0e05380de85fb 0xd0632f83950c45)) (q (w 0x109c224841f0579 0xd0432f81cb084a 0xaf620d82a88397 0x197a0e5c1cb0ad5) (w 0x17d4258864d0726 0xf4421d84908683 0x15ac1a081ca8687 0xd0606586e28397))) (q (q (w 0x15ac32f82470395 0x87610e824a8397 0x197a125c2930561 0xa9a137c1cb04de) (w 0x72c06f80e3007e 0x3e4049829e854f 0x54c0ad803f008e 0xc1c0e782a701c2)) (q (w 0x145c31941cf8396 0x72c32f82db053a 0xa7413781ce853b 0x9a20e7c2a90c86) (w 0x38c01f829f0136 0xaa411180df0e16 0x177c11d85f502c6 0x190c0e5865f039e)))) (q (q (q (w 0x14c1de41cb8c9a 0x72c1c0865e839f 0x79c0f4840a8397 0x7a605580e083cf) (w 0xc0a111c41b0325 0x72c321426982b2 0x9be24e84be8397 0xbd214ec2490045)) (q (w 0x12bc159429f8082 0x98a153c16304e2 0x72c0bb42638396 0x101216dc16302ef) (w 0x17c2181c42f0832 0xbd2183c4ab095a 0x111a1a4c0c30192 0x72c0e84375866a))) (q (q (w 0x8c60e5823083a3 0x9aa18dc1cb0635 0x72c133426b8396 0xf460e586de84cf) (w 0x76a069c1cb01a5 0x72c1f341db8396 0x62e0e5818a87bf 0x65a1f2c1cb0a4d)) (q (w 0x72c36c41978396 0x1e0e5800687cf 0x32005c1cb0015 0x72c25b400d8396) (w 0x10160e584c087f7 0x9fa109c1cb0425 0x72c08b427f8396 0x8360e5820c822f)))))) (q (q (q (q (q (w 0x62a0dac1cb0369 0x33411a41cb8962 0x103e12085568817 0x80c06944238ba2) (w 0x14c20f86d281a7 0x61426e83d0884b 0x10ee132820c884f 0x105a21ec15102ed)) (q (w 0x1a2c1328197041a 0x1dc07d8128882f 0x8ec2f240fb818a 0x111e0ad86e4888b) (w 0x114e123823b0aa9 0x23222ac2470ae1 0x131a046c16106b6 0x107c0e04457883e))) (q (q (w 0x91c2e844598432 0x11de120856288eb 0x742248c0c90d41 0x92a24ac297052a) (w 0x5f4114424b8876 0xd5c20f844e8877 0x128614781d0892f 0x85c254c2ad091e)) (q (w 0xab225ac32d04e2 0x12bc26d44b7895a 0x107c27d8496897b 0x67420544c1842e) (w 0x55c125868a8817 0xa44250424b895e 0x66c01f81ba8943 0x6ec11181c089a7)))) (q (q (q (w 0xcfe24a833e8447 0x1a0226bc2970d55 0x12c413f44db80a6 0x125407881d084ff) (w 0xa4c25886bc81e3 0x137e11d85ea89bb 0x155a270c2410609 0x2fc2b344e38476)) (q (w 0x64c0de40bf832a 0xa541f244e58122 0xf9610b84b6852b 0x111a25bc347035d) (w 0x57413f4447814a 0x1a2c06983de84ff 0x31c0a980de81a7 0x33406586a887bf))) (q (q (w 0xc06480b689cf 0xf9c37340b7811e 0x77417644f38456 0x1166028845885db) (w 0x30606080c50d51 0x3161a6835506c9 0x15b40a9839b0181 0xd6c1fa434d8c4a)) (q (w 0x18941a684da86ab 0xe6e1ed8364869b 0x11321a6c0d10699 0x106c201444d887e) (w 0x107c34f4403885e 0xf8226dc053039e 0x7c419984fd85f6 0x10940e7835707de))))) (q (q (q (q (w 0xeec0f845058956 0x13e20f8c4250a0a 0x6fc0e181eb07ce 0x7ae0c28053083a) (w 0x34a17cc03f05f1 0x129c33240d382ba 0x100e0c28402894f 0xbbc179832b03b9)) (q (w 0xe5c06482cd0a0b 0x1092283c053083a 0x14461ab81cf0462 0x5bc1ec835306c9) (w 0x17da289c3f507e2 0xeec1b24519895a 0xeb41b2451b875a 0x189437883f10812))) (q (q (w 0x193c37886248a3b 0x10241ec83648a43 0x15b40a9851c8813 0x1484204451d8c9e) (w 0x15b40a986250a3a 0x40407f44098c9e 0x85c21a84a881ff 0x12a602086a88203)) (q (w 0x8a0c6c2cd0319 0x8340e042cd847e 0x42402f805c841b 0x17e154864e80bb) (w 0x15a196c32d0941 0x6642724057804e 0x12a602484a889cb 0xd161a283db07dd)))) (q (q (q (w 0xa0228ec0c701c5 0x6c18f4281849a 0x6ae25581aa8037 0x3ea046c04d0119) (w 0x12b408040fb8012 0x46e097811a8203 0xfba07dc30101f5 0x113a18fc3d9075a)) (q (w 0xe6a1d6c347087e 0x1be4078439b87b2 0xb0c17540f1892a 0xddc02f42eb81ca) (w 0x6411981be80bf 0x107c21281f10042 0x193c1b1840900a6 0xde4312805f06ee))) (q (q (w 0x12ac1fc837d0ada 0x118a119c3770c9e 0xde4312805f0a0e 0x8cc32b837d0ada) (w 0x10bc1ba81dc8813 0x12ac20e83bd06ae 0x56c28384cb0172 0xd8c11986570812)) (q (w 0x17c02983770c9e 0xdf42b683790c4a 0xd3428f81f08173 0x15b41b180b903d6) (w 0x18941bb864f06fa 0x1bea02fc05f06f2 0x144c1dd851b0736 0xdec02f40b982a6))))))) (q (q (q (q (q (q (w 0x1594208856680bf 0x8ce1f3848883d7 0x3cc09081b5010d 0xf6c03a81288243) (w 0x2440ef819280eb 0xefc1b24129837a 0x7b40e841b58762 0xd3611c85f683db)) (q (w 0x486030814d0241 0x133a0a6c2f709f9 0x3415b43758712 0xb3e16882cf0016) (w 0xd32168c3fb06dd 0x904327434d8482 0xde6120863486df 0xeee04d80ab0645))) (q (q (w 0x13fa1fdc06f010d 0x2c003800d056e 0xfd40b7823d06a6 0x5be25583b70d1a) (w 0x129a0fac1f509fd 0x40424343f58702 0x7040cc8101832e 0x172c20f821700a6)) (q (w 0xdaa204c5f70ada 0x6a2208c6a90136 0x12240d4c1970542 0x5dc0ea83970822) (w 0x120c152844c8823 0x68411a42a5832e 0x94c07b80090186 0x5dc10482130546)))) (q (q (q (w 0xab400984a081ef 0x6d424c82a501ee 0x68c0bb84110762 0x126c1fa85f70812) (w 0xdfc31283830ada 0xe7c1b240138702 0x94e02986c481ef 0x1774327823f0b8d)) (q (w 0x10260b1816e87eb 0xfd2208c3850c3d 0x158a1fac2a90026 0x12942f88249034e) (w 0x171c32783f50ca6 0x2221fac2a90026 0x59c105803d00e2 0xda400d845b0736))) (q (q (w 0x1a341e18357076e 0x65c244401b876e 0x2ac0c984d2807b 0x71c10b836b0776) (w 0x193c2ee8477007a 0xcc415240718d3a 0x664250869b03f2 0x10fc0e38217082e)) (q (w 0x4041df83b10106 0x1c424d80130113 0x40600983f50936 0x7e62f884a50ca5) (w 0x406009864f0202 0x20e1d883bf0105 0x13bc0cb420b809e 0x82c23d81f9042e))))) (q (q (q (q (w 0x193c080842f0836 0x4e1fa80130936 0x107c06780570445 0x128427281990d56) (w 0x71c10b824b022e 0x33e1db8057807a 0xfd4009849b0812 0x404138848e8203)) (q (w 0x126c1db803d042e 0x15a201ec3f50026 0x10cc16841018712 0xfba08bc23d090a) (w 0x88e1f081f986a6 0x5bc0a9823d08ce 0xf740ee424b876e 0x73c0ea86bf0326))) (q (q (w 0x15c41258357083e 0x90423a424b876e 0x45a125c49b0496 0x115208bc3b7015a) (w 0xa961db85fb0d0e 0x88c22e424b8496 0xedc0b78153047a 0xae2111c5d1081e)) (q (w 0x64c1b5809b09b6 0x108c168c1cf03aa 0x88c1ab841f0d7e 0x45c0804223876e) (w 0x11640b341178446 0x7cc22e831f0d0e 0x1a3420f84970356 0x8cc102811706ae)))) (q (q (q (w 0x92c252822304fa 0x17ea08bc3b70936 0x59a0d5c2a5088a 0x81410c848904d6) (w 0xcdc1998497039e 0x7ce34683c3068a 0xbdc1db820703e9 0x12941c285ea83eb)) (q (w 0x126c08b81f30356 0x7e41b24117876e 0xedc05c823d07c2 0x2e41ba856c8173) (w 0x126c009803d022e 0x14403d40b987ea 0x2d40b380090432 0x42c1ab82d1012e))) (q (q (w 0x28400d86a880a3 0x19c02882330d0e 0x10cc1cd836b0216 0xf0c10386bf00f2) (w 0xd5c34680eb083e 0x45c1db849b0172 0x6e1fa8013007a 0x6c0f9801303ea)) (q (w 0xedc1fa849b007a 0x4c1db804f0026 0x23c05a40138936 0xf61a783ee8037) (w 0x17c00984a30c71 0x4c02f862d0c6a 0x1762033c2a900a3 0xb6c2af8241096a)))))) (q (q (q (q (q (w 0x126c31c84a50bda 0x18d4033805f0026 0x4e028805f0026 0x1042028c1630a21) (w 0x57c0bb40678702 0x158c0d385dc80f3 0x1ee1c08389059a 0xe0403d831d0be1)) (q (w 0x25e1b980e080f7 0x12b426c40b986e2 0x14c20e82f281d7 0xcb41f2410b8592) (w 0x116c005411784e2 0x5fc177832b03ba 0x57e16480530216 0xcbc02783bf06b9))) (q (q (w 0x12b407580790892 0x100203cc42f042e 0x83c0c941ab859e 0x5aa0f9c43107ba) (w 0xaa403d416b867e 0x7e618f850a80f7 0x83e179802b05d1 0x1c210cc6930ae1)) (q (w 0xe042f883070112 0x7d4111407180f6 0x102403f8381060e 0x1fc35f82d08113) (w 0x22403fc41f06ae 0x2261c08307076e 0xe041838117019d 0x1c403d80890aae)))) (q (q (q (w 0x7cc1dd40718712 0x14c20f81d50172 0xb2c1b380968113 0x20e041834705e6) (w 0x2e204bc3c701c1 0x20c0ea8089015a 0xe04033841f00a6 0x20e03d83810ac6)) (q (w 0x116c1ab834503f1 0x33e05983048113 0xedc11d86870bad 0x12ac1db807e83ab) (w 0x1c403d838503aa 0x12ac1db808880ff 0x59c0cc84588113 0x22422984410466))) (q (q (w 0x12ac03f81010d1a 0xedc038829b00f6 0x26c17c407f8106 0x1a041c70b01c6) (w 0x1fa044c34706a2 0x44a038c071048e 0x10740af407f876e 0x44c20d80788227)) (q (w 0x1ec1c085f10ac6 0x8ec038807f00e2 0x1e420185dc80f3 0x1fc1c0807b00e2) (w 0x13ac105407980e2 0x10bc183821701d6 0x91c1c085f10836 0x1ec038807900fe))))) (q (q (q (q (w 0x193c1bf862480e3 0x5040a3853e80f3 0x3ae02481e880f7 0xaa2089c0b30e4d) (w 0x7bc3874147883e 0x176402f85da82bf 0x1584120864482cf 0x176403885e083ab)) (q (w 0x12bc08b805683df 0x15e03f82a9076e 0x7ba03fc1170551 0x15c2af807f06f2) (w 0x1fc02b862a80ff 0xa84355819680af 0x45c0ea85da80ff 0xb6c154805700be))) (q (q (w 0x123402f84e880af 0x4c24f8662822f 0x3d607a82828027 0xd20f7c24f0505) (w 0x96401a41f384ae 0x7d60ab84dc806b 0x7e602f80710c59 0xa8c04280a702d5)) (q (w 0x10c427b80e10302 0xc4017849107ba 0xb2408582ef0a0a 0x59a018c053083a) (w 0xb2042c5db00e2 0xee41b841678652 0xe2438e850a82d7 0xf6c0a980fa8303)))) (q (q (q (w 0x82e055836c81f7 0x88e04c80a905fd 0xe6435384cd0365 0x18ec33480ad0a2e) (w 0x91c2b0823b0bb6 0xfc17f423d863a 0x133407080a3000a 0x92e0c18185044a)) (q (w 0xe9c12d811502f1 0x7c415d864707fe 0x18ac31e8649084a 0x28c2238581062e) (w 0x18fc1fb824b0672 0x6140c1863d0d4e 0x91c2b0831d02e6 0x11b411e823b0bb6))) (q (q (w 0x136c17f411588e2 0x147c35384cb0132 0xc7408a85030146 0x8ec2ed82470ac2) (w 0x11c17f4115847a 0x77c0cf4179807e 0xbca0cfc1c703ae 0x87c02d40898112)) (q (w 0xed426841f1838e 0x20e04180de843f 0x8f633283890c91 0x1b1c26583850c51) (w 0x8ec2f282190306 0x15c43328649063a 0xe043294219847a 0x5b600e816c8497)))))))) (q (q (q (q (q (q (q (w 0x58c0b686c70105 0x192433286390496 0x8f42b882190bf6 0x5b60e482128107) (w 0x194c32483810cc9 0x82a041c0830552 0x29c0b541c98596 0x82e050836a82d7)) (q (w 0xf1210cc3b906d5 0xd5211ec2f70602 0x7dc0e8424b82c2 0x2d600180b484d7) (w 0x9aa13ec3570071 0x934228844f03c6 0x85c15882b304fa 0x3fa135c2a90bc2))) (q (q (w 0x11fc23e82550856 0x14ec29a806b0cea 0x125c214843904de 0xe142eb821708ae) (w 0x15e42c683d5017a 0x58c0ae81570aaa 0x117c23982a904d6 0x178404285e3093a)) (q (w 0xd4409140858962 0x8240cb847a817b 0x48e1c085dc81ff 0x176a0aec3810bb5) (w 0x107c280426b86f6 0x3fe25680fe84df 0xaa20d6c0ab0359 0x2405a427d807e)))) (q (q (q (w 0x2d622f82fc8013 0xa0e06480c305c5 0x76612681d903d9 0x18720f6c25b0a99) (w 0xdd43228101072a 0x15b418e8556849b 0x152409b85988543 0x9ae13585e08547)) (q (w 0xa9631a805f0c89 0xace04d80ab057d 0x1e2067c0a1019d 0x344126407980ce) (w 0x33e05680ce849b 0x1d215dc26d0875 0xed401e407582aa 0x1462588050807b))) (q (q (w 0x2d205ec4190179 0x54428e40b5893a 0x3c60a580f082ab 0x1720a5c1c709c9) (w 0xe9433e405d825e 0x17c317412f893e 0x35606a85f6838f 0xe7a118c2310da5)) (q (w 0x1312079c0f3075e 0x12c0b842cf8756 0xb461bd866282e3 0xa7a0c3c1870385) (w 0xfa41a4429f8092 0x1a5c08281ee85b7 0x124417a41ef8126 0xb6c0f783e90dce))))) (q (q (q (q (w 0x6c20f7c2d10c6e 0x18dc16d81ef082a 0xeac34341ef85a2 0x8640f782a885b7) (w 0x7be3288647015a 0x38426581a5053d 0x6cc33141a5815a 0x140a0d2c1ef034a)) (q (w 0x2b406180c90a66 0xb4432341a5834a 0x18ea0d2c1a50c6e 0x106417541ef8552) (w 0xb8e05380e4853f 0xaa2091c2a90245 0x76a175c2c5084a 0x55c34641db866a))) (q (q (w 0x18c10a41578962 0x8560ae85dc80c7 0xcec1ee81f10325 0x107c0e7810b0136) (w 0x178418e84cb01d6 0x175c1ab826b0bb2 0x176c1c483850aaa 0xe42f0410b8bc2)) (q (w 0x5742f040398bb6 0x57408585dc82bb 0xb2c13781228217 0x10341c285d706ae) (w 0x178413585d90bb6 0x8542f084530216 0x12c0c3410b8bc2 0x179415e80848247)))) (q (q (q (w 0x17742ed810b0ba2 0x51c210418782ba 0x42c2e885e5010a 0x61c0ae85dd0bb6) (w 0x51c20f8038828f 0x17442ed85e5010a 0xe60ae85dd0216 0xa9c25e80ff02d9)) (q (w 0x1912042c16304e2 0x216042863b0716 0x21604281a70c55 0x18ac14d838b0d5d) (w 0x3fe32281630362 0x109c18d410b8d16 0x5e20a3c26d042e 0x2b40d883eb000a))) (q (q (w 0x51c20d838d0c56 0x57c0fb82530c3a 0xf4432280ff0562 0x1610b80850216) (w 0x12c40d886690c89 0x14ac0d94005800a 0x18ec33480ad0cd2 0x3fe1208560810b)) (q (w 0xe2085c6bd0551 0x15c323414787a2 0x12740aec5ef0c76 0x57e32484a50946) (w 0x12320b6c3570981 0xfc41f983ab0696 0xe242b74187843e 0x1c40e341a7834a)))))) (q (q (q (q (q (w 0x73e02082d8838f 0x7c622884b70891 0xba2079c3d901e5 0x19d405a41f785ba) (w 0xc8410042158ae2 0x107c02582ec843f 0x9ae16382f70006 0x9be2af837b0ac1)) (q (w 0x9c61c4838f0c55 0x9ae1ab826b0551 0x115c0b881230401 0x12c402b8217083e) (w 0x15fa091c26b0552 0x13a20b8c58106f6 0x8d2135c48d06f6 0x5b2014c029004e))) (q (q (w 0x15c15d82010592 0xa9e258821708ae 0x1452158c2c909f5 0x4a42b280bf042a) (w 0x15bc2a6825f0562 0x15c15380390482 0x107c069805106ae 0x115c21484970872)) (q (w 0x2fe25882a9042e 0x2fc069c27104dd 0xf82028c2a900a2 0x12c401e83b502ae) (w 0xaa201ec2fb05ee 0x2fe0178027077a 0x2fc16980c301a5 0x6bc24b403d807a)))) (q (q (q (w 0xbdc25882170a62 0x48c028803d0552 0xe4120855c807b 0x2fe0fa82a880a3) (w 0x34e30e81630201 0x12c4069818b00a1 0x9f416f4051807a 0x1c2c07180df0136)) (q (w 0x92c2a1811b0176 0x14ec1d083a900d6 0xf5424e866d0cfa 0xa4c0e985930c52) (w 0x18842fe82870942 0x15f402b862708be 0x12c4131825504fe 0x187406980510216))) (q (q (w 0x1872028c03d0962 0xf4028861b06f6 0xf40d9861e807b 0x42e0d3864681a7) (w 0x1582091c1a50add 0x21425d41298702 0x19a400280ad01d6 0x34c01c81290702)) (q (w 0x60c1e34005807a 0x85c20f80530386 0x143c1868668810b 0x30c064838105fe) (w 0xe4c0948005010a 0x1601c80d3007a 0x18b405680eb0975 0x2b429540eb86f6))))) (q (q (q (q (w 0x3ae075837b0c5a 0x3ac128837b0c59 0xc3431640eb8c76 0x18ec191850f06f6) (w 0x3ac06480c3010a 0x3ae1c4863a810b 0xf400280850ac6 0x1922002c03901a6)) (q (w 0xb34002408586f6 0x4a420f81f08253 0x34c2508213086a 0x55e148828f095a) (w 0xb320c5c1f90c75 0x55c25680050d36 0x6960e3863c82af 0x14ac06582d5022d))) (q (q (w 0x10c05e81690036 0x52c12984590122 0x1fc0cc820d075a 0x824094841f082e) (w 0x55c13b819704ca 0x1411080d3007a 0xd5c118401b895a 0x2460f1820080ff)) (q (w 0xe205ec2cb0a09 0x9e401c40d38672 0x2c60588038822f 0xe2052c0a50071) (w 0x8a401c412982fa 0x55e11680388297 0xe20b4c1890071 0x9b401c417d8456)))) (q (q (q (w 0x2b605680388313 0xe20cbc2270071 0x26401c40af815e 0x28605080388133) (w 0xe2054c0a90071 0x60c01c40b38166 0x6160c280388307 0x64a0c7c221031d)) (q (w 0x89401c41938442 0x6be3438038834f 0xe20e3c2670071 0x1c7401c41e38a7a) (w 0x416082803883e3 0xe20fcc6e70071 0x1c9c01c420987ce 0x84e1cc8038841b))) (q (q (w 0xe210ac35f0071 0xc4401c4225880a 0x8a62668038844f 0xe2115c50d0071) (w 0x6c401c422d89e2 0x8c615780388363 0xe2125c5170071 0x13cc01c42518a1e)) (q (w 0x27604e803884a7 0xe2132c4f90071 0x63401c41cb8396 0x99e1108280831b) (w 0xe2136c30d0071 0x82c01c42338466 0x6060c080388417 0xe2137c4b90071))))))) (q (q (q (q (q (w 0x33c01c42718d2e 0x261108008819f 0xe2089c1130071 0xfa401c422185b6) (w 0x9e6281803884ef 0xe2091c1230071 0x42c01c42238446 0xe621b80388217)) (q (w 0x12c4346829f05e1 0xf213ec16306ae 0x5e2140c62b071a 0x2ec07180df0136) (w 0x2d424083130236 0x23403586750a8e 0x74c0f0853b0a6a 0x165c14384a10cda))) (q (q (w 0x19040af81f50d7a 0x9fc2c0845f0c0a 0x11cc13182550792 0x58c25881870c92) (w 0xaa402b86470502 0xa0402883950ac2 0x3e2028c6450c76 0x49c092408d873a)) (q (w 0x17b205ac49f074a 0x17c16840f9848a 0x49e0b8858680bf 0x19a20afc1630395) (w 0x5e41f541718502 0x5e6056822d0362 0x5e432281b303dd 0x5e6056852b0bde)))) (q (q (q (w 0x5e2044c4190111 0x19120bcc645022a 0x5c42f74187822a 0x19140bc818702e3) (w 0x72e053852a82f3 0xbcc17480410571 0x72427a86a883a7 0xf3c05a866483c3)) (q (w 0x193c2a5813f0b3a 0x1f42fb413f8b0e 0x198c322813f0d06 0xbbc1d8802f0062) (w 0x7c40f080410016 0x131418c833d0396 0x74c1a3835906ae 0xb2427a81c90832))) (q (q (w 0x74c1ab803080fb 0xb2420c84f50392 0xb240f8807d059a 0xf1421781aa8063) (w 0x11dc1c080fe80fb 0x193c1c18644827f 0xc409f81ab8ada 0x106416482e906ae)) (q (w 0x1c411e81dc827f 0x3fa0e5c3e3027e 0x11da07fc1cb0062 0x5b207fc0ff0062) (w 0x5402a416d8962 0x5b41f981650a56 0xd5c01882c90986 0x14aa02ac4b10612))))) (q (q (q (q (w 0x1542714015802a 0x4fc01880ff0482 0x5960db818e81ff 0x77411e80550699) (w 0xc42b6813f00ab 0x594225416d81fe 0x7419a850500b6 0x14ac21781b50932)) (q (w 0x1064164816d02fe 0x15200ec0ff027e 0xb242b6801d0606 0x7607f813f0062) (w 0xc400e80090a55 0x7da004c2c906d2 0x1aa200ec00b068e 0x14ac04f83050482))) (q (q (w 0xf041d9801d0062 0xb2420c8009098a 0x15400a808880ab 0xb2400484c50766) (w 0x24058852a8013 0xda41ab807c802b 0xae416982bf05d2 0xb24004826f0832)) (q (w 0xd441074015802a 0x6341648015003a 0x158a00ac4190012 0x7614e85610702) (w 0x15632283830ad9 0x1b340c2801d0355 0xc40048015059e 0xa7415040098832)))) (q (q (q (w 0x760508156802b 0xca008c01100bd 0x54c0b7403380ee 0xb94074807880b7) (w 0x99c2644077854a 0x1aa415484910206 0x6bc03b80ab0136 0x16c255816f02b6)) (q (w 0xedc1c3856d0812 0x16e15282e500f2 0x1aa203bc0ad0451 0x135c0e3809d022e) (w 0x2bc13b407d8816 0x1c4a03ec07d09ce 0x76411a40898496 0x157c067819d037a))) (q (q (w 0x84c0c2841b06f6 0x40204fc23b04ca 0x8d40ec81bd083e 0x157c06781a7033a) (w 0x158411d801506f6 0xe8401c40ff8aae 0x7e424a854f0e46 0x157c08280710ade)) (q (w 0xe62ab823b06f6 0x744182824f0455 0xe411a86ab033a 0x95407f81050ae2) (w 0x157c2b284610112 0x158400a809f06f6 0x1cc5570476 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1843241),(2,106110992842804),(3,119860593524869),(4,15369674953),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(8,4685864854623413854237),(9,581034178973016151),(10,105564391800953),(12,108312164221061),(13,139101173915720),(14,117108995416116),(17,1376296),(18,9482639885309171630216),(20,12751806599),(22,262470492037476332793191841836),(24,125908377215129),(25,62569216823395208158838919),(26,4686035998006323879967),(27,3449191),(28,7084400988206991876120),(30,123708011126856),(39,140754468774108),(40,12952797270),(42,10201530465),(43,16980385985),(44,14093884498192089227295),(45,139096274690121),(46,386578382959305066761281567924922548912145),(47,8322211925),(49,7674624745370176069774),(51,123158725075031),(52,314474552120375782775898505247),(53,3547423),(56,139102516093015),(58,8301967182756440096913),(59,8412674674843372929076),(60,15034024023),(61,702640713217089569),(62,7010523943768366710836),(63,77379812758006898846072968),(64,10200981545),(65,11073994836),(66,8456708181),(69,7674633752569565028492),(70,995397782834741403),(72,1135037413527748797),(75,8560194557848906170500),(76,84122639949876),(78,103364630306868),(79,567027620717068688864531980312),(80,117107988783156),(81,14228717689),(82,86321931657268),(84,84122639835188),(86,117108257234996),(87,86321663090740),(88,117108525670452),(89,117107988668468),(90,314474552489441279634735104029),(91,954848893044170887),(92,8117526743275405377668),(94,8560248627431908360325),(95,15101075615),(96,716156463525953656),(98,1013429776952729720),(103,959348643239198744),(105,117110606078004),(106,14228652096),(116,139103322153108),(117,123153423269913),(119,716158662482231443),(120,8191129075284660371601),(121,123709756268701),(122,623979815212817127169307402387),(123,8191345273908451557496),(124,954868682239672361),(125,8301967165713808564359),(128,109961364316247),(129,105565935476894),(130,11611045940),(133,138546787590196),(137,125908376657972),(138,8120877121),(141,389300641935232441916208542080267184160785),(144,557121078272726585324201902213),(145,138546787024920),(146,14020097521897922011165),(147,14228357148),(148,95119098552372),(150,107901352330105554903859260),(151,2576175539736011317931827882352669),(163,106115557081140),(165,12617809972),(166,14966956190),(167,6235715653377287422097),(170,106113543643272),(171,11007066164),(174,68176164077632),(175,123708011388980),(179,2150170653798176453410861072367660),(180,95118292983860),(181,1013427027301343385),(184,116556353421376),(186,13208413748962578186278),(187,16980123808),(188,125904349741108),(190,12617678900),(192,539806240029297679312150519860),(193,92919806599220),(194,125905424130100),(195,704577),(196,106115557072948),(197,139103254290528),(201,1026915284114505781),(203,103365100077108),(207,140753059029157),(210,139103522725988),(212,9334921799939770204295),(214,117108257136773),(215,120960574496820),(216,8265100717856723771444),(217,13422764129),(218,1139532216055480440),(220,2150128559605231334346751075393563),(226,116556286320713),(227,103915527053364),(228,117111478493317),(231,905311496703254663),(232,12483674284),(234,10201251893),(236,12819341489),(237,633901471001066607665733009607),(238,13826056326),(241,103363288014900),(242,13826064583),(243,13208337187768711503919),(244,959350843336884357),(245,1026904286045216792),(246,5756068766864579731480),(248,117111142948916),(249,4685909879623765975069),(256,1135037413527748780),(259,14765695109),(260,139100905914420),(261,120960574447668),(262,125904014581812),(264,8301994206003068993669),(265,125905423990836),(266,1026913083950440500),(268,123709353599124),(269,959354691828908165),(270,126035017979635242799374362),(271,1135037413527888044),(272,1013430326977044532),(273,689132665597247540),(274,117109666586676),(275,689132665597231156),(277,959351393092788276),(280,720660062750679092),(281,1153060607593136180),(286,1135030266232430748),(293,117109330845748),(294,1638425),(296,125904350126132),(297,7084410007501277397044),(304,314470321470415540720478142508),(306,125906699231284),(308,959372834039341206),(309,981901280825409657),(310,8412674674844379586612),(312,117110606028852),(313,8456052761),(314,262470492148165809933201719312),(316,117108995465268),(317,129661795582611912733114394),(318,8301940165559004110984),(321,954847243776589908),(322,87971199082632),(330,105015240073375),(332,3547421),(337,8264852992934283845665),(338,16980279416),(340,1843368),(341,38388006895683748747452445),(345,959380530352267398),(346,548888),(347,108311694327940),(348,109411205955716),(351,113809252466820),(352,107601666485341776270606372),(353,125359158239381),(361,112709740839044),(362,120406322233476),(367,900800198816596040),(368,959354691829022867),(369,959354692097482888),(371,864771401797632064),(373,1013427027905683609),(383,80273342496854),(386,684627416702812184),(389,316950433490394291414177030221),(394,123705729687688),(398,11275280449),(401,1008886589873487968),(402,13208337187768711651407),(403,87421443252359),(416,117108659953811),(417,115457138711704185628008527),(434,119860593524856),(439,123151745196057),(441,108312164229252),(442,13422485529),(459,84122774044792),(461,1013432525396369528),(477,8265100695865148883040),(478,1013420430365892744),(481,1153045214564942025),(483,8560194557849107497092),(485,7674777890300112208007),(495,123705729687700),(502,87971199090823),(509,62870046294216368882516103),(542,139101174227097),(557,139102516781257),(565,108312969494662),(567,13422755937),(586,12819202207),(588,119860794826872),(596,905307647540011128),(601,1026937826451816580),(607,14093889002893778731102),(611,9445795942809799827632),(618,139102516387993),(623,900825486711128117),(624,5608467797629438206005),(627,87421308928120),(630,1153051262549876912),(635,110511657263239),(637,1076487868250661060),(644,711647912471830561),(652,141304223694912),(712,711649014467035166),(819,123158188204096),(820,15034122361),(824,3416421),(829,3383679),(833,869282149525799048),(834,13208364209916567396422),(840,689132664657707060),(849,7305671843998910709895),(851,84122774044758),(852,80273342496888),(858,3383655),(869,905311496569036933),(871,1044952225297277064),(873,1044958822098567304),(890,116556286320665),(905,954846692007141400),(909,116556689252439),(913,314474553190408551085539557407),(916,8053760073)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2755307,get4 s2755307 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2755307 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x14d433882c106d1 0x153c39180590742 0x15c411a825b092a 0x33c058819d0a9a) (w 0x52c0be81730252 0x157c038856f0072 0x7ac23083f706f6 0x159c2b0809f0aca)) (q (w 0xe62ab823b002a 0x4bc2b183bd0201 0x15342a785710512 0x15bc066802f004e) (w 0x5403880cf0162 0x118401c85570476 0x155c11d80b103da 0x5f4017c0710ade))) (q (q (w 0x9942b2837b0abe 0x4542ab823b002a 0xdec08a40898aae 0x1c408a409f8aae) (w 0x1c8c1d0836a819f 0x118412a80ff8ae2 0xbc04480cf0ade 0x32c2a785650ac2)) (q (w 0x27c2af824b060a 0xe42ab80150476 0x33407f854e8197 0x15bc2b0802f0196) (w 0x118404f855f019e 0x95401c85570aca 0x9c0df402f8112 0x7c2034027833a)))) (q (q (q (w 0x106c0478027060a 0xe40178213030a 0x562ab823b002a 0x46200fc2650045) (w 0x12013c3d700da 0xa6c32285ef0722 0x70c011402f80a2 0x1b610b80228073)) (q (w 0x55a044c1850045 0x8c42a5408f8132 0x32e1f18078813f 0xbc316837b0c9d) (w 0x33c1bb802e819f 0xbc06783810c6a 0xbc1c28004819f 0x1894018826c81ff))) (q (q (w 0xdfc07f80cf0362 0x57c07f864f005e 0x33e0a881ce805f 0x2d201fc03f0045) (w 0x29c10c40ff87a6 0x45e0df80228203 0x4661df83b10015 0x1502094c1b50911)) (q (w 0x1aa2097c13d0262 0x5ac141409f813e 0x30c064800f06e6 0xc8c0a0800e827f) (w 0x50409c857282bf 0x3c09885908283 0x165a0b2c0a90132 0x15020b5c59506f6))))) (q (q (q (q (w 0x15cc2c8813d008a 0x3c022853e82db 0x30c0b68131026e 0x4ac06f83ed01ca) (w 0xec0978126801f 0x2b40b280b701c6 0x1512007c12b001e 0x2de2a3854b06f6)) (q (w 0x94c0568127027a 0xa6c01d8029052e 0x1a8c154403b801e 0x49c09e80b700de) (w 0x79401d80db015a 0x31c09580fb09ee 0xdec111403b801e 0x2a404c82270d52))) (q (q (w 0x3e007803b07be 0xee00780a507bd 0x3ee01481050929 0x37a00bc01702ad) (w 0x4be095800f014a 0x4ac2ce8137013d 0x1a9c1bd813e813f 0x2dc09b816a827f)) (q (w 0x27c09f8045035a 0x3f409780c90186 0x294072803b001e 0x1642007c12b001e) (w 0xa8a01dc3230272 0xec11880458a12 0x4ac06380c90186 0x5c06d403b801e)))) (q (q (q (w 0x5e01d812b0152 0x36c07d80ef0645 0xc74327409f814a 0x4f42a4814f0153) (w 0xec00b809f0b06 0x57a05bc00f0256 0x2dc04c80ef864e 0x27c2c1813d0a92)) (q (w 0xec007812b0b32 0x3bc03d409f802e 0x3c05280990282 0x4ac06f4017802e) (w 0x5e04f80170076 0x29406d804d0151 0x4c409c80450b06 0x3c01d80170222))) (q (q (w 0x484087400f8256 0x5200bc06103c6 0x3c14d803b848e 0x193c0a2856c808b) (w 0x21a03dc00f008a 0x2bc1068061042a 0x3cc27380c500fa 0x5a030c29700e6)) (q (w 0x1840e384e7015e 0x167409a856c802f 0x114095807b002e 0x3c2b64017801e) (w 0x50c2a54061808a 0x11400b807380c2 0x1ce0228072802f 0xa41cd806507f5)))))) (q (q (q (q (q (w 0x1bc031849501e2 0x1941b2406386b6 0x1f40d080f30116 0x18c1ad823500ea) (w 0x5a404e86a880cb 0x19414b8495038e 0x18409a859d00c6 0x11403d801700e6)) (q (w 0x4ec2b640178256 0x3c00b80450b0e 0x5e20f8022801f 0x16a009c4a30025) (w 0xc403b4045870a 0x186101802280b7 0x8a031c41b0045 0x8140114065883a))) (q (q (w 0x136026802280df 0x8a029c0530045 0x10c0114047808e 0x1ce0c180228087) (w 0x8a03ac1990045 0x12c01140778336 0x1ee0ce80228097 0x8a03ec1bd0045)) (q (w 0x70401140878376 0x22e0d181a08047 0x8a04cc1a30321 0x1ec173409d80da) (w 0x14c00b82ee813f 0xb7c1c282fe814b 0x8fc15c82b7014a 0xb5415f8180814b)))) (q (q (q (w 0xadc05282ff05a6 0xafc16a82d304d6 0x1aa427080a58d52 0x2941c483048153) (w 0x262057c2ff0d52 0x14c01140b7820a 0x36e0298116818b 0x2f2077c07b015d)) (q (w 0x5c17840038006 0x11c10840bd80a6 0x38c06480ae81e3 0x30c17040f3850a) (w 0x15bc038855e81f7 0x3cc01f80ae81fb 0x44602885ee821f 0x8a075c39301d5))) (q (q (w 0x1cc13c412180f6 0x4c602381e8825f 0x193c1ca80050be1 0x8fc029400586de) (w 0x193c31d8067005e 0x4d600285630be2 0xf1c03d83bb01c1 0x4d400b8003013a)) (q (w 0x193c31d80670cd2 0x8fc2f880050ac6 0x142b1802f0c9e 0x4d611d80058be2) (w 0x2ba09cc0ad0cd1 0x30c0648669025e 0x4d4122813901c2 0xc403340c9800a))))) (q (q (q (q (w 0x3ca033c63b0cd2 0x32432741358436 0x14123864e8193 0x32606481398ac6) (w 0x193a002c2430009 0x142b1864b00ce 0x2b405b827880cf 0x1e4334823f0092)) (q (w 0x158c31d80c90c9e 0x1603383f9000a 0x18ec064805300f1 0x55a002c139000a) (w 0xc04b40678112 0x12fc0f38166812f 0xfdc13084930d0a 0x5ec1fe40b788e6))) (q (q (w 0x10b40968469085a 0x272064c46904ba 0x4b6021801700f6 0x2ba09cc0570bd9) (w 0x1e006800b000e 0x58c07d80f1021d 0x3601480868017 0xfe01f80470151)) (q (w 0x3ca023c2410029 0x2a60ad80530d96 0x14c0b1807f04f9 0xbc2b2407f802e) (w 0x2ac05240f18be6 0x5c02986ce814b 0x3ee031819281e7 0x272027c519009d)))) (q (q (q (w 0x64a015c07b0056 0x6d204ec02303ae 0x13c031842f09da 0x13e14d851900da) (w 0x3b4187805d04e9 0xa3408381090686 0x2d415582990cf6 0x11cc1e9852f0a4a)) (q (w 0x17612f849f024a 0x12c01c846b0da5 0xfa05ac017015e 0x4cc07f40ed8136) (w 0x41e394863481ff 0x77c156822f00f9 0x13ec16282010122 0xdf431a800900ae))) (q (q (w 0xd5c036844f098e 0x17dc02a864f0962 0x15b43228375002e 0x1562b682390102) (w 0x302019c2dd0065 0x54434180e50156 0xc0cf81928103 0x32c02980170072)) (q (w 0x15403685190c8a 0xe615285f7009e 0x4a416183470795 0x26c05781a90912) (w 0x240e4839701c2 0x13e02a82a502ee 0x734147808b0469 0x1aa4049836b011a))))))) (q (q (q (q (q (q (w 0x12402080d901ae 0x56421e82a5009e 0xe4237805502ee 0xe62fb86630a32) (w 0x1061bb80810c69 0xb2c11e82b30171 0x2f4179802b03ba 0xddc07f8635067a)) (q (w 0x14c23c83e30b0e 0x1914332801700aa 0x13e1bb86348057 0x1674015815905c6) (w 0x15423780530082 0xae01c85f70c8a 0x564365839704d1 0xb8435440418b0e))) (q (q (w 0x20406780490182 0xd8413d404982a2 0x19ec19280b70372 0x14b4146828b0d6a) (w 0x494155830b0a4a 0x3241e783a501fe 0x104c020847307ee 0x2432b865d0c1e)) (q (w 0xddc31a80490b3a 0x1914332801300aa 0xe4015846f0cb6 0x26c05240138bee) (w 0xe622d80f68057 0xd0405384a901b9 0x1060a480c70c6a 0xaac33181190071)))) (q (q (q (w 0x8d4143811f023a 0x26c354807b0066 0x14c09880e101c6 0xddc31a846f079a) (w 0x7cc2ce80c70c8a 0x8dc02a86650026 0x135433140338026 0x161c020859d006a)) (q (w 0x11bc1bb86350066 0x4c02a86450cca 0xf7c07681348027 0x30c01f403382a6) (w 0x1540058106806b 0x191201cc0130c9e 0x8a020c625008a 0x1a40fd808701f6))) (q (q (w 0x17dc32286650206 0xac03d82350b3a 0x4ac019813101c2 0x4d40ad858704ae) (w 0x17dc02a80130c9e 0x1ac08d40458072 0x1a429d83a903fe 0xa2402c83d50e46)) (q (w 0x11a402280bb0cca 0x161c12b80410cc6 0x4ac0b0815b0a96 0x191432e860f026a) (w 0x167431280390bee 0x154009864f0066 0x9c10e802c8083 0xea40fe81ff00d6))))) (q (q (q (q (w 0x1a429d85350746 0xa2402c872308e6 0x199412c8469026e 0x198c073815b0b0e) (w 0x152c074809301be 0xfc026809b0186 0x183c019859d0082 0x4c32786450cba)) (q (w 0x189401c85f700aa 0x9e3228625038a 0x64a016c4b100fd 0x1ec06d82350206) (w 0x4431a80090056 0x2a42c386450cca 0xb42fb83150b3a 0x14c369801901c2))) (q (q (w 0x5c009864f00aa 0x443324019804e 0x641cb82cb0c6a 0x161c2ce802d0bee) (w 0x5c05483150da6 0x154322802700a6 0x193c00080130c9e 0xedc15240138026)) (q (w 0x12c02180ae8033 0xae06680ae804f 0x18da016c3830009 0x90400940338272) (w 0xfe11d80128073 0x106009838503a9 0xca00dc01b0bdd 0x62c0ae837b00e2)))) (q (q (q (w 0x11601e85ea8067 0x158a024c05f01f9 0xe40238041007a 0x75400983810026) (w 0x37c07680e28073 0x56417140418072 0x4d401a8040808f 0xfc2fd40358072)) (q (w 0x12e1c080048083 0x4c01c80410016 0xe1426f40418c92 0x27406d404d8026) (w 0xf1c070809b013e 0x14c01880170006 0x4c11d8039009a 0xc61c080128007))) (q (q (w 0xe4001800b000a 0x1440d980128007 0x2e001803f0bde 0x17400b8095012d) (w 0x16040958597074a 0x14c023803502aa 0x17bc028800b05ca 0xe406882b5007e)) (q (w 0xc31f86410082 0xb9401f801a806b 0xc01a86470016 0x8ec06a40038026) (w 0x8a005c0030026 0x6e11a8117052a 0x1401ac3850079 0x2e00580130062)))))) (q (q (q (q (q (w 0xc009803f02e1 0xe009823f0016 0x2241648065080d 0x5e42b0400b8006) (w 0xc00e40138006 0x9e4005855c803b 0x4c1c280030112 0x4c000804a8017)) (q (w 0x764014400b8016 0x18c03d807d022e 0x7c08980af0053 0x2c1248089003a) (w 0x403c400b8006 0x15b405680670c8a 0x934001800b0012 0xbc2f740098012))) (q (q (w 0x55a005c0030ac2 0xc0be40318006 0xfe00181888073 0x2c2020c003032d) (w 0xc05040478006 0x13600180b28097 0x1a42028c003035d 0xc0a540558006)) (q (w 0x196001814680bb 0x822035c0030209 0xc112407f8006 0x21e00181f08103) (w 0x942045c0030455 0xc129408d8006 0x24e00182328123 0x9c204ac0030415)))) (q (q (q (w 0xc13c40978006 0x27600181228137 0x88204fc0030215 0xc11340a18006) (w 0x29e00180ac814b 0xba044c0030111 0xc039402f8006 0x3e001800e80e7)) (q (w 0x23a02dc00300b5 0xc00f408f8006 0x19e0018066803f 0x4ba055c00301a5) (w 0xc07840ad8006 0x157c01480a48007 0x19c00f80890012 0x23404780ae80cf))) (q (q (w 0x542b6408d8112 0x23e1bd8012802b 0x2242b680290119 0xa6033808f003e) (w 0xa400482470c69 0x236123802880cf 0x19c046837d0c89 0x1d403e40298052)) (q (w 0x18c06a806d00ca 0xa400f80890012 0xddc3348634803f 0x400280130012) (w 0x92400f4009803e 0xa600486450027 0x2400983830c9d 0x2600f80010052))))) (q (q (q (q (w 0x4e025804d015d 0x7e02680730061 0x102014c1870bdd 0x25c057804d00e6) (w 0xa6c075800a8063 0x1a005c6450052 0x1264178800783b6 0x2400b805301e6)) (q (w 0x10600b80c48053 0x12ca025c07500de 0x2b403a806f0082 0x3ba026c009014e) (w 0x24412782350116 0xe5c02681d10102 0x29c05680ab00d6 0x2c1c0856d009e))) (q (q (w 0x1d414b8234809b 0x10c221802280c7 0x1fc04980310916 0x2540134067802e) (w 0x5c033806f0046 0x2c016804c8047 0x26c0108086809b 0x15404d806b0132)) (q (w 0x13404e80710ada 0x86004800b00be 0x19e2fb80710bf1 0x13400580210486) (w 0x8407c86348043 0x86005804d00be 0x264365810d040d 0x154055809b00d6)))) (q (q (q (w 0x16a02ac00906c6 0x96c391859d018e 0x119402a8587074a 0x1e41c086570ada) (w 0x17da02ac0090016 0x8402680550cce 0x90c12485f68043 0x13a010c04d0042)) (q (w 0x8406a800b048a 0x1242b64021809a 0x13604f86628093 0xb401783810ad9) (w 0x1962005c00b0042 0x860048657034a 0x18f2002c00b0009 0x1c8c2cd400b8012))) (q (q (w 0x1441ef825b0742 0x159405381010b0a 0x18bc010845f0006 0x24005800506f6) (w 0xd0401580628007 0x17ca010c01f0102 0x140018247006a 0x2432b80090016)) (q (w 0x2e00980e88007 0xf8c32281150221 0xcc026402b800a 0x1dc011402d87c6) (w 0x2e25580930016 0x96c01c80470b0d 0x10c00d402384aa 0x3d4045401b80f6)))))))) (q (q (q (q (q (w 0xc400980af00d6 0x5341e14013803e 0x5c228821f0402 0xce004800506ae) (w 0x4b4019803f0061 0x1b400280bf0962 0xce1c4802a8063 0x27402880710031)) (q (w 0x28401440358092 0x1c05e40298ada 0xec05082eb000f 0x5c1ab829b0052) (w 0x142014c0090002 0x960538053004a 0xd423c8029002a 0x12ca014c29b0002))) (q (q (w 0xa6c0148015014e 0xa60048001003e 0x4a005c0190015 0x7c01084e70036) (w 0x2d401381208027 0x1a41d081fb012a 0x8c009859d0e46 0x5c005866308ca)) (q (w 0x3c14d80010006 0x140158029048e 0x14015802906ea 0x1fc16180388017) (w 0x2404e84ab0126 0x6540ba86308027 0x14dc0fd80370082 0xdec2ca805900d2)))) (q (q (q (w 0xb5c007802b0006 0x14c18a8357017a 0x1672001c0050002 0x96c00186350022) (w 0xc54369804b0026 0x5c0548053024e 0x2c00280010056 0x1892001c29b002a)) (q (w 0xac00180a3038a 0x91c37a40038016 0xe015800b0006 0x2841758025000d) (w 0x1e004801706ae 0x262fb802f0ad9 0xb403380570cc5 0xc400385568017))) (q (q (w 0xe140224007800a 0x11e40008009000e 0x1401580030016 0x3e1c2802a800f) (w 0xcc2fb803106e9 0xac0058479000e 0x600180050002 0x35401787130011)) (q (w 0x14007803c800f 0x406a80070dea 0x1924000c0030056 0x1600085708007) (w 0xd8c00280830135 0x4001871b0002 0xe0008665048e 0x1ec03082910019))))) (q (q (w 0x17400e80af00ca 0x17ec31c8083003e 0x1992002c0010006 0x160008005010a) (w 0x42b8802f0bf5 0x400282730006 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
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
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h44 h81 h91 h120 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755307 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1199,(R (R Z2588 u113 113) u122 122),Z4081⟩,⟨Z378,Z1547,Z3181,Z378⟩,⟨Z687,(R u101 Z1895 101),Z3756,Z687⟩,⟨Z922,(R u44 Z2229 44),(R Z3951 u107 107),Z922⟩⟩,⟨⟨(R u65 Z71 65),Z1288,(R (R Z2697 u115 115) u124 124),Z4108⟩,⟨Z495,Z1635,Z3268,Z495⟩,⟨Z761,(R u101 Z1939 101),Z3861,Z761⟩,⟨(R (R Z985 u81 81) u115 115),Z2329,Z3983,(R (R Z985 u81 81) u115 115)⟩⟩,⟨⟨Z176,(R u28 Z1410 28),(R (R Z2858 u115 115) u127 127),(R Z4127 u107 107)⟩,⟨Z539,Z1731,Z3394,Z539⟩,⟨Z793,Z2029,Z3897,Z793⟩,⟨(R Z1040 u92 92),Z2373,Z4022,(R Z1040 u92 92)⟩⟩,⟨⟨Z284,Z1527,(R u57 Z2948 57),(R Z4161 u127 127)⟩,⟨(R (R Z615 u92 92) u108 108),(R (R Z1815 u107 107) u115 115),Z3615,(R (R Z615 u92 92) u108 108)⟩,⟨Z821,(R u57 Z2076 57),(R Z3930 u107 107),Z821⟩,⟨(R u85 Z1110 85),(R (R Z2434 u107 107) u127 127),(R Z4047 u124 124),(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u120 Z1217 120),(R Z2615 u59 59),Z4085⟩,⟨Z402,Z1563,(R (R Z3207 u122 122) u125 125),Z402⟩,⟨Z697,(R u101 (R Z1904 u69 69) 101),Z3775,Z697⟩,⟨Z926,(R u44 Z2233 44),Z3961,Z926⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R Z1336 u89 89) u92 92) u122 122),Z2753,(R Z4113 u127 127)⟩,⟨Z499,Z1648,Z3276,Z499⟩,⟨Z775,(R u37 Z1969 37),Z3875,Z775⟩,⟨(R u28 Z997 28),Z2349,Z3995,(R u28 Z997 28)⟩⟩,⟨⟨Z182,(R u28 Z1414 28),(R u120 Z2907 120),(R (R Z4132 u107 107) u127 127)⟩,⟨(R u91 Z546 91),Z1752,Z3458,(R u91 Z546 91)⟩,⟨Z804,Z2044,Z3909,Z804⟩,⟨(R u85 Z1062 85),Z2382,Z4029,(R u85 Z1062 85)⟩⟩,⟨⟨Z305,Z1533,(R u57 Z2953 57),Z305⟩,⟨Z619,(R Z1865 u108 108),Z3619,Z619⟩,⟨Z825,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3934,Z825⟩,⟨(R u21 Z1144 21),Z2465,Z4066,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨Z35,Z1222,Z2649,(R Z4098 u124 124)⟩,⟨(R u65 Z437 65),(R u91 Z1584 91),(R Z3232 u59 59),(R u65 Z437 65)⟩,⟨Z724,(R u37 Z1911 37),Z3783,Z724⟩,⟨(R Z932 u81 81),(R u44 Z2240 44),Z3968,(R Z932 u81 81)⟩⟩,⟨⟨(R u65 Z130 65),(R u123 (R u91 Z1386 91) 123),(R u120 Z2791 120),(R Z4117 u115 115)⟩,⟨Z504,(R Z1657 u92 92),(R u120 Z3310 120),Z504⟩,⟨Z780,(R u101 Z1988 101),Z3880,Z780⟩,⟨Z1016,Z2361,Z4006,Z1016⟩⟩,⟨⟨Z186,(R u85 Z1487 85),(R u120 Z2911 120),Z4139⟩,⟨Z565,Z1758,Z3521,Z565⟩,⟨Z809,(R u120 Z2049 120),Z3920,Z809⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2390,Z4035,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨Z332,Z1539,(R u44 (R u28 Z3072 28) 44),Z332⟩,⟨Z647,(R Z1869 u108 108),Z3661,Z647⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z2169 u108 108) u122 122),(R Z3939 u127 127),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1167 85),(R Z2484 u108 108),Z4070,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u120 Z1227 120),(R u120 Z2685 120),(R Z4102 u127 127)⟩,⟨Z488,(R Z1603 u127 127),(R Z3237 u59 59),Z488⟩,⟨Z748,(R u101 Z1933 101),Z3791,Z748⟩,⟨(R u91 Z967 91),Z2299,Z3972,(R u91 Z967 91)⟩⟩,⟨⟨Z158,(R u28 Z1406 28),Z2806,(R Z4123 u127 127)⟩,⟨Z510,(R u101 (R u65 Z1698 65) 101),Z3329,Z510⟩,⟨Z787,(R u101 Z1999 101),Z3885,Z787⟩,⟨Z1031,Z2368,Z4017,Z1031⟩⟩,⟨⟨Z190,Z1513,(R u57 Z2925 57),Z4146⟩,⟨Z602,Z1773,Z3569,Z602⟩,⟨Z815,(R u120 Z2056 120),Z3926,Z815⟩,⟨(R u85 Z1104 85),Z2412,Z4039,(R u85 Z1104 85)⟩⟩,⟨⟨(R Z349 u69 69),Z1543,Z3158,(R Z349 u69 69)⟩,⟨(R Z668 u69 69),(R u101 Z1890 101),Z3716,(R Z668 u69 69)⟩,⟨Z899,(R u44 Z2225 44),Z3944,Z899⟩,⟨Z1180,Z2541,Z4077,Z1180⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1213,(R (R Z2589 u113 113) u122 122),Z4082⟩,⟨Z379,Z1550,Z3204,Z379⟩,⟨Z692,(R u101 Z1896 101),Z3759,Z692⟩,⟨Z923,(R u44 Z2230 44),Z3952,Z923⟩⟩,⟨⟨Z88,Z1313,(R u37 (R u21 Z2716 21) 37),Z4109⟩,⟨Z496,Z1640,Z3270,Z496⟩,⟨Z771,Z1958,Z3866,Z771⟩,⟨Z989,Z2339,Z3987,Z989⟩⟩,⟨⟨Z177,(R u28 Z1411 28),(R u120 Z2900 120),(R Z4128 u107 107)⟩,⟨(R u91 Z541 91),Z1732,Z3395,(R u91 Z541 91)⟩,⟨Z794,(R Z2034 u56 56),Z3906,Z794⟩,⟨(R Z1041 u92 92),Z2374,Z4023,(R Z1041 u92 92)⟩⟩,⟨⟨Z287,Z1529,(R u57 Z2949 57),(R Z4165 u124 124)⟩,⟨(R (R Z616 u92 92) u108 108),(R (R Z1817 u107 107) u115 115),Z3616,(R (R Z616 u92 92) u108 108)⟩,⟨Z822,Z2117,Z3931,Z822⟩,⟨(R u85 Z1111 85),Z2435,Z4048,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u120 Z1218 120),(R Z2616 u59 59),Z4086⟩,⟨Z403,Z1569,(R (R Z3209 u122 122) u125 125),Z403⟩,⟨Z709,(R u37 Z1906 37),Z3776,Z709⟩,⟨Z927,(R u44 Z2235 44),Z3963,Z927⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1337 u89 89) u92 92) u122 122),Z2770,(R Z4114 u107 107)⟩,⟨Z500,(R Z1653 u92 92),(R u120 Z3304 120),Z500⟩,⟨Z777,(R u101 Z1985 101),Z3876,Z777⟩,⟨(R u28 Z1000 28),Z2356,(R Z3997 u107 107),(R u28 Z1000 28)⟩⟩,⟨⟨Z183,Z1470,(R u120 Z2908 120),Z4133⟩,⟨(R u91 Z550 91),Z1753,Z3463,(R u91 Z550 91)⟩,⟨Z805,(R u120 Z2045 120),(R Z3915 u124 124),Z805⟩,⟨(R u85 Z1064 85),Z2385,(R Z4031 u124 124),(R u85 Z1064 85)⟩⟩,⟨⟨Z308,Z1536,(R u57 Z2954 57),Z308⟩,⟨Z621,(R Z1866 u108 108),Z3620,Z621⟩,⟨Z827,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3935,Z827⟩,⟨(R u85 Z1156 85),Z2476,Z4067,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨Z61,(R u120 Z1223 120),Z2651,Z4099⟩,⟨(R (R Z455 u89 89) u105 105),(R u91 Z1585 91),(R Z3233 u59 59),(R (R Z455 u89 89) u105 105)⟩,⟨Z735,(R u37 Z1913 37),Z3784,Z735⟩,⟨(R Z934 u81 81),(R u44 Z2242 44),Z3969,(R Z934 u81 81)⟩⟩,⟨⟨Z139,(R u123 (R u91 Z1387 91) 123),(R u120 Z2793 120),Z4119⟩,⟨Z505,(R Z1658 u92 92),Z3321,Z505⟩,⟨Z781,(R u101 Z1995 101),Z3881,Z781⟩,⟨Z1018,Z2362,(R Z4011 u124 124),Z1018⟩⟩,⟨⟨Z187,(R (R Z1496 u89 89) u125 125),(R u57 Z2915 57),(R Z4140 u127 127)⟩,⟨(R u44 (R u28 Z585 28) 44),Z1761,Z3524,(R u44 (R u28 Z585 28) 44)⟩,⟨Z810,(R u120 Z2051 120),Z3922,Z810⟩,⟨Z1076,Z2392,Z4036,Z1076⟩⟩,⟨⟨Z334,Z1540,(R u57 Z3106 57),Z334⟩,⟨Z648,(R Z1870 u108 108),Z3665,Z648⟩,⟨Z883,(R u44 Z2179 44),Z3940,Z883⟩,⟨(R u85 Z1168 85),(R Z2486 u108 108),Z4071,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u120 Z1228 120),(R u120 Z2686 120),Z4103⟩,⟨Z489,Z1606,Z3264,Z489⟩,⟨Z749,(R u101 Z1934 101),Z3830,Z749⟩,⟨Z968,(R u101 Z2304 101),Z3973,Z968⟩⟩,⟨⟨Z172,(R u28 Z1407 28),Z2823,(R Z4124 u107 107)⟩,⟨Z512,Z1712,Z3331,Z512⟩,⟨Z789,Z2009,Z3886,Z789⟩,⟨(R Z1036 u92 92),Z2369,Z4019,(R Z1036 u92 92)⟩⟩,⟨⟨Z258,Z1516,(R u57 Z2927 57),(R (R Z4151 u115 115) u124 124)⟩,⟨(R Z612 u92 92),Z1782,Z3591,(R Z612 u92 92)⟩,⟨Z816,(R u120 Z2057 120),Z3927,Z816⟩,⟨(R u85 Z1106 85),Z2417,(R Z4040 u107 107),(R u85 Z1106 85)⟩⟩,⟨⟨(R Z352 u69 69),Z1544,Z3172,(R Z352 u69 69)⟩,⟨(R Z669 u69 69),(R u101 Z1891 101),Z3719,(R Z669 u69 69)⟩,⟨Z901,(R u44 Z2226 44),Z3948,Z901⟩,⟨Z1182,Z2562,(R Z4078 u127 127),Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z1215 120),(R Z2590 u113 113),(R Z4083 u107 107)⟩,⟨Z399,Z1551,(R (R Z3205 u122 122) u125 125),Z399⟩,⟨Z693,(R u101 Z1898 101),Z3762,Z693⟩,⟨Z924,(R u44 Z2231 44),Z3953,Z924⟩⟩,⟨⟨(R u65 Z115 65),Z1331,(R u101 (R u85 Z2736 85) 101),(R Z4111 u124 124)⟩,⟨Z497,Z1646,Z3271,Z497⟩,⟨Z772,(R u37 Z1959 37),Z3873,Z772⟩,⟨(R u28 Z991 28),Z2345,Z3990,(R u28 Z991 28)⟩⟩,⟨⟨Z178,(R u28 Z1412 28),(R u120 Z2903 120),(R (R Z4130 u107 107) u124 124)⟩,⟨Z543,Z1749,Z3451,Z543⟩,⟨Z796,Z2042,Z3907,Z796⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2379,(R Z4024 u107 107),(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z288,Z1530,(R u57 Z2951 57),(R (R Z4166 u124 124) u127 127)⟩,⟨(R (R Z617 u92 92) u108 108),Z1818,Z3617,(R (R Z617 u92 92) u108 108)⟩,⟨Z823,(R u44 Z2128 44),Z3932,Z823⟩,⟨Z1129,Z2459,(R Z4049 u127 127),Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1219,(R Z2618 u59 59),Z4094⟩,⟨Z405,Z1573,(R Z3210 u122 122),Z405⟩,⟨Z713,(R u37 Z1907 37),Z3778,Z713⟩,⟨Z929,(R u44 Z2237 44),Z3964,Z929⟩⟩,⟨⟨(R u65 Z125 65),(R (R (R Z1338 u89 89) u92 92) u122 122),Z2771,Z4115⟩,⟨Z501,(R Z1654 u92 92),(R u120 Z3305 120),Z501⟩,⟨Z778,(R u101 Z1986 101),Z3878,Z778⟩,⟨(R u28 Z1007 28),Z2358,Z3999,(R u28 Z1007 28)⟩⟩,⟨⟨Z184,(R u85 Z1475 85),(R u120 Z2909 120),Z4136⟩,⟨(R u91 Z555 91),Z1754,Z3467,(R u91 Z555 91)⟩,⟨Z807,Z2046,Z3918,Z807⟩,⟨(R u85 Z1066 85),Z2388,Z4032,(R u85 Z1066 85)⟩⟩,⟨⟨Z309,Z1537,(R u44 (R u28 Z3068 28) 44),Z309⟩,⟨Z622,Z1867,Z3654,Z622⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R Z2167 u105 105) u108 108) u122 122),(R Z3937 u124 124),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1157 85),Z2477,Z4068,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u120 Z1224 120),Z2656,Z4100⟩,⟨Z459,(R u91 Z1591 91),(R Z3234 u59 59),Z459⟩,⟨Z738,(R u37 Z1914 37),Z3786,Z738⟩,⟨Z936,(R u44 Z2243 44),Z3970,Z936⟩⟩,⟨⟨Z141,(R (R u91 (R Z1388 u89 89) 91) u92 92),(R u120 Z2794 120),(R Z4121 u124 124)⟩,⟨Z506,Z1659,Z3322,Z506⟩,⟨Z783,(R u101 Z1996 101),Z3882,Z783⟩,⟨Z1019,Z2366,Z4013,Z1019⟩⟩,⟨⟨Z188,Z1500,(R u57 Z2923 57),Z4143⟩,⟨Z592,Z1763,Z3560,Z592⟩,⟨Z812,Z2052,Z3923,Z812⟩,⟨(R u21 Z1082 21),Z2401,Z4037,(R u21 Z1082 21)⟩⟩,⟨⟨Z335,Z1541,(R u57 Z3117 57),Z335⟩,⟨Z656,(R u37 (R Z1888 u5 5) 37),Z3668,Z656⟩,⟨Z896,(R Z2196 u59 59),Z3941,Z896⟩,⟨(R u85 Z1169 85),(R Z2487 u108 108),Z4074,(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u57 Z1242 57),Z2689,(R Z4104 u107 107)⟩,⟨Z491,Z1630,Z3265,Z491⟩,⟨Z753,(R u101 Z1936 101),Z3839,Z753⟩,⟨(R u91 Z970 91),(R u101 Z2311 101),(R Z3978 u124 124),(R u91 Z970 91)⟩⟩,⟨⟨Z174,(R u28 Z1408 28),Z2824,(R Z4125 u107 107)⟩,⟨Z519,Z1724,Z3338,Z519⟩,⟨Z791,Z2011,Z3895,Z791⟩,⟨(R Z1037 u92 92),Z2371,Z4020,(R Z1037 u92 92)⟩⟩,⟨⟨Z261,Z1518,(R (R u57 Z2929 57) u59 59),(R Z4156 u124 124)⟩,⟨(R Z613 u108 108),Z1798,Z3593,(R Z613 u108 108)⟩,⟨Z819,Z2059,Z3928,Z819⟩,⟨(R u85 Z1107 85),(R (R Z2431 u107 107) u127 127),Z4041,(R u85 Z1107 85)⟩⟩,⟨⟨Z353,Z1545,Z3179,Z353⟩,⟨Z671,(R u101 Z1892 101),Z3722,Z671⟩,⟨Z920,(R u44 Z2227 44),Z3949,Z920⟩,⟨Z1190,Z2563,Z4079,Z1190⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1216,(R (R Z2591 u113 113) u122 122),(R Z4084 u107 107)⟩,⟨Z401,Z1553,(R (R Z3206 u122 122) u125 125),Z401⟩,⟨Z694,(R u101 Z1901 101),Z3763,Z694⟩,⟨Z925,(R u44 Z2232 44),(R Z3958 u124 124),Z925⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1335 u89 89) u92 92),(R u101 (R u85 Z2742 85) 101),Z4112⟩,⟨Z498,Z1647,Z3274,Z498⟩,⟨Z773,(R u37 Z1961 37),Z3874,Z773⟩,⟨(R u28 Z994 28),Z2348,Z3993,(R u28 Z994 28)⟩⟩,⟨⟨Z181,(R u28 Z1413 28),(R u120 Z2906 120),(R Z4131 u107 107)⟩,⟨(R u91 Z544 91),Z1751,Z3454,(R u91 Z544 91)⟩,⟨Z797,(R u120 Z2043 120),(R Z3908 u107 107),Z797⟩,⟨(R u85 Z1060 85),Z2380,Z4025,(R u85 Z1060 85)⟩⟩,⟨⟨(R Z298 u69 69),Z1532,(R u57 Z2952 57),(R Z298 u69 69)⟩,⟨Z618,Z1841,Z3618,Z618⟩,⟨Z824,Z2161,(R Z3933 u115 115),Z824⟩,⟨(R u21 Z1140 21),Z2464,Z4065,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u120 Z1221 120),Z2647,(R Z4097 u124 124)⟩,⟨(R u65 Z434 65),(R u91 Z1580 91),Z3213,(R u65 Z434 65)⟩,⟨Z718,(R u37 Z1909 37),Z3780,Z718⟩,⟨(R Z930 u81 81),(R u44 Z2239 44),Z3967,(R Z930 u81 81)⟩⟩,⟨⟨(R u65 Z129 65),(R u123 (R u91 Z1385 91) 123),(R u120 Z2790 120),Z4116⟩,⟨Z502,(R Z1655 u92 92),Z3306,Z502⟩,⟨Z779,(R u101 Z1987 101),Z3879,Z779⟩,⟨Z1012,Z2359,Z4001,Z1012⟩⟩,⟨⟨Z185,(R u85 Z1481 85),(R u120 Z2910 120),(R Z4138 u124 124)⟩,⟨(R Z560 u107 107),Z1755,Z3508,(R Z560 u107 107)⟩,⟨Z808,Z2048,Z3919,Z808⟩,⟨(R u85 Z1073 85),Z2389,(R Z4033 u127 127),(R u85 Z1073 85)⟩⟩,⟨⟨Z331,Z1538,(R u28 Z3070 28),Z331⟩,⟨Z645,(R Z1868 u108 108),Z3658,Z645⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z2168 u105 105) u122 122),Z3938,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1166 85),(R Z2482 u108 108),(R Z4069 u107 107),(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u120 Z1226 120),Z2657,(R Z4101 u127 127)⟩,⟨Z486,(R u91 Z1596 91),(R Z3236 u59 59),Z486⟩,⟨Z747,(R u101 Z1932 101),Z3787,Z747⟩,⟨Z943,Z2276,(R Z3971 u107 107),Z943⟩⟩,⟨⟨Z153,(R u28 Z1405 28),Z2804,Z4122⟩,⟨Z507,(R u101 (R u65 Z1692 65) 101),Z3325,Z507⟩,⟨Z785,(R u101 Z1998 101),Z3883,Z785⟩,⟨Z1027,Z2367,(R Z4015 u127 127),Z1027⟩⟩,⟨⟨Z189,Z1512,(R u57 Z2924 57),(R Z4145 u124 124)⟩,⟨Z596,Z1765,Z3564,Z596⟩,⟨Z813,(R u120 Z2054 120),Z3925,Z813⟩,⟨(R u85 Z1103 85),Z2402,Z4038,(R u85 Z1103 85)⟩⟩,⟨⟨Z344,Z1542,(R u57 Z3118 57),Z344⟩,⟨(R Z666 u69 69),(R u101 Z1889 101),Z3689,(R Z666 u69 69)⟩,⟨Z897,(R u44 Z2224 44),Z3943,Z897⟩,⟨(R u85 Z1170 85),(R u57 Z2490 57),(R Z4076 u124 124),(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z1256 u27 27),(R u120 Z2692 120),Z4105⟩,⟨Z492,Z1634,Z3267,Z492⟩,⟨Z760,(R u101 Z1938 101),Z3854,Z760⟩,⟨(R u91 Z979 91),(R (R Z2325 u105 105) u125 125),Z3981,(R u91 Z979 91)⟩⟩,⟨⟨Z175,(R u28 Z1409 28),(R u120 Z2842 120),(R (R Z4126 u107 107) u115 115)⟩,⟨Z525,Z1729,Z3393,Z525⟩,⟨Z792,Z2022,Z3896,Z792⟩,⟨(R Z1039 u92 92),Z2372,Z4021,(R Z1039 u92 92)⟩⟩,⟨⟨Z262,Z1519,(R u57 Z2947 57),(R Z4157 u124 124)⟩,⟨(R (R Z614 u92 92) u108 108),(R (R Z1812 u107 107) u115 115),Z3614,(R (R Z614 u92 92) u108 108)⟩,⟨Z820,(R u57 Z2067 57),Z3929,Z820⟩,⟨(R u85 Z1109 85),(R (R Z2433 u107 107) u127 127),Z4045,(R u85 Z1109 85)⟩⟩,⟨⟨Z374,Z1546,Z3180,Z374⟩,⟨Z681,(R u101 Z1894 101),Z3739,Z681⟩,⟨Z921,(R u44 Z2228 44),Z3950,Z921⟩,⟨Z1196,Z2565,Z4080,Z1196⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
