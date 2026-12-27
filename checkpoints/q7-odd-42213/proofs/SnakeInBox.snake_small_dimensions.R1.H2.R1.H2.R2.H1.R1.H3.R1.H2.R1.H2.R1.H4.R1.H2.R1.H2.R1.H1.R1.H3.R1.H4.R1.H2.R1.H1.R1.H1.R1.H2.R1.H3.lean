import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2687977 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424537) (lf 57349) (lf 57349)) (node (lf 122606352326807) (lf 13423263816) (lf 122606352326807) (lf 122606352326807)) (lf 68723570810909) (lf 68725987057755)) (node (node (lf 110510650499207) (lf 3490133) (lf 110510650499207) (lf 110510650499207)) (node (lf 55528088969221) (lf 15302574180) (lf 55528088969221) (lf 55528088969221)) (lf 55530236715013) (lf 12986944728738332016672)) (node (node (lf 29138736029715) (lf 123154966773776) (lf 29138736029715) (lf 29138736029715)) (lf 4094042157) (lf 5436448837) (lf 68727060930637)) (node (node (lf 119307280507029) (lf 11274616867) (lf 119307280507029) (lf 119307280507029)) (lf 132503030800529) (lf 132505178579089) (lf 17249018041))) (node (node (node (lf 4630585349) (lf 3424553) (lf 4630585349) (lf 4630585349)) (node (lf 53328528793629) (lf 123158187999296) (lf 53328528793629) (lf 53328528793629)) (lf 9298023808194401697964) (lf 123709890978005)) (node (node (lf 7379454317793297612932) (lf 3424613) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 25841275035655) (lf 15772450916) (lf 25841275035655) (lf 25841275035655)) (lf 1468216364241534982) (lf 59930430971973)) (node (node (lf 117108257235091) (lf 13087473688) (lf 117108257235091) (lf 117108257235091)) (lf 3288719399) (lf 15906611405) (lf 8855504637150434525356)) (node (node (lf 102815008792731) (lf 15033172003) (lf 102815008792731) (lf 102815008792731)) (lf 101717107859607) (lf 12544200349672429617172) (lf 1153060608667254972))) (node (node (node (lf 1105927) (lf 3522869) (lf 1105927) (lf 1105927)) (node (lf 53330676293649) (lf 15301640259) (lf 53330676293649) (lf 53330676293649)) (lf 864796144299262110) (lf 9298167940976811344028)) (node (node (lf 25840603766799) (lf 3457393) (lf 25840603766799) (lf 25840603766799)) (node (lf 10920940888539839889416) (lf 138554572243056) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 99135164195684672269221896) (lf 1908841)) (node (node (lf 7822230220957885309060) (lf 98966515908636) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 16040452239) (lf 13893165199) (lf 62129856913489)) (node (node (lf 85837127537679366701088780) (lf 105564391079976) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 136901614297241) (lf 123709622509781) (lf 1157563658807279808))) (node (node (node (lf 7305658333200028598407) (lf 3408201) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 123708011454621) (lf 15436677192) (lf 123708011454621) (lf 123708011454621)) (lf 7121298999747529801888) (lf 123710025097375)) (node (node (lf 114908697059465) (lf 3383707) (lf 114908697059465) (lf 114908697059465)) (lf 385069) (lf 8560262142083443769480) (lf 128108608430249)) (node (node (lf 118209782145171) (lf 10940039198) (lf 118209782145171) (lf 118209782145171)) (lf 62126769446929) (lf 53331750363153) (lf 9445818464107210014896)) (node (node (lf 8117414157133615939732) (lf 12080144436) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1414164371881811994) (lf 136904298930329) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3244315) (lf 1204357) (lf 1204357)) (node (lf 105014032031887) (lf 15302312036) (lf 105014032031887) (lf 105014032031887)) (lf 103916399665309) (lf 53332555767885)) (node (node (lf 84122371432581) (lf 3277149) (lf 84122371432581) (lf 84122371432581)) (node (lf 99517413531813) (lf 16107880560) (lf 99517413531813) (lf 99517413531813)) (lf 97926681115943859833552900) (lf 141302345490641)) (node (node (lf 15944596496389) (lf 131951059927056) (lf 15944596496389) (lf 15944596496389)) (lf 3020201997) (lf 6241755205) (lf 110016382146554406048989228)) (node (node (lf 101715094446217) (lf 1490979) (lf 101715094446217) (lf 101715094446217)) (lf 8855234388183685070992) (lf 132506252353681) (lf 141303956054201))) (node (node (node (lf 78582687194285503361908741) (lf 3162411) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 35736342749201) (lf 15772155968) (lf 35736342749201) (lf 35736342749201)) (lf 4362592315) (lf 121510733455517)) (node (node (lf 9887797121270329483268) (lf 3228009) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 100616656707719) (lf 1884267) (lf 100616656707719) (lf 100616656707719)) (lf 118210990497927) (lf 1603340847951945764)) (node (node (lf 99516339658901) (lf 123155503644696) (lf 99516339658901) (lf 99516339658901)) (lf 4228243495) (lf 5436465223) (lf 7584210991)) (node (node (lf 120409073885339) (lf 1884195) (lf 120409073885339) (lf 120409073885339)) (lf 101167352037526) (lf 119311441649815) (lf 141304224751841))) (node (node (node (lf 1543626759) (lf 3375425) (lf 1543626759) (lf 1543626759)) (node (lf 123705863954589) (lf 1597547) (lf 123705863954589) (lf 123705863954589)) (lf 1441187619047702576) (lf 6510338139)) (node (node (lf 113810124972175) (lf 3252619) (lf 113810124972175) (lf 113810124972175)) (lf 101716705222823) (lf 99135754527527676485861384) (lf 62129453998121)) (node (node (lf 1252017190627065862) (lf 109961632350236) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 26941189333009) (lf 8781650092566125265038) (lf 13577312605488510795824)) (node (node (lf 88521223397517) (lf 116559507521576) (lf 88521223397517) (lf 88521223397517)) (lf 101716973658265) (lf 123709622509769) (lf 3195139))) (node (node (node (lf 40133852209159) (lf 3539273) (lf 40133852209159) (lf 40133852209159)) (node (lf 123708011454609) (lf 16644636744) (lf 123708011454609) (lf 123708011454609)) (lf 9445602264933327044768) (lf 1008928926708908190)) (node (node (lf 7674638247921714299016) (lf 3539327) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 10994736881380318609442) (lf 12175328519692063703106) (lf 136905372803273)) (node (node (lf 118209782145159) (lf 13087522846) (lf 118209782145159) (lf 118209782145159)) (lf 132503030849705) (lf 101553901350691461298487312) (lf 9445818463007429755056)) (node (node (lf 1302559) (lf 14362771508) (lf 1302559) (lf 1302559)) (lf 104466222637210) (lf 9150562459341049888920) (lf 3178765)))) (node (node (node (node (lf 1335431) (lf 3522845) (lf 1335431) (lf 1335431)) (node (lf 7010483411371519295630) (lf 16107618416) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 139101174472885) (lf 53332555702301)) (node (node (lf 110511187370117) (lf 3375457) (lf 110511187370117) (lf 110511187370117)) (node (lf 125905424130181) (lf 15436873824) (lf 125905424130181) (lf 125905424130181)) (lf 117111478853765) (lf 123709890961569)) (node (node (lf 46730922074117) (lf 86871619387416) (lf 46730922074117) (lf 46730922074117)) (lf 15906250925) (lf 7315496973) (lf 132507057823917)) (node (node (lf 7969714099905612644488) (lf 1335363) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 169328817643556) (lf 1744981) (lf 68726792364093))) (node (node (node (lf 13221568645) (lf 3309867) (lf 13221568645) (lf 13221568645)) (node (lf 35736342732825) (lf 13422362691) (lf 35736342732825) (lf 35736342732825)) (lf 11732417495893935505438) (lf 123709890928797)) (node (node (lf 95118293082253) (lf 3342701) (lf 95118293082253) (lf 95118293082253)) (node (lf 127005875298439) (lf 16913318012) (lf 127005875298439) (lf 127005875298439)) (lf 127007486173319) (lf 1062977070777794724)) (node (node (lf 117110136316053) (lf 15771828248) (lf 117110136316053) (lf 117110136316053)) (lf 12819243183) (lf 7449731143) (lf 132507192058031)) (node (node (lf 837756402579759250) (lf 16107044899) (lf 837756402579759250) (lf 837756402579759250)) (lf 101717107974313) (lf 118761685827734) (lf 141304224555201))) (node (node (node (lf 10134560903) (lf 3506497) (lf 10134560903) (lf 10134560903)) (node (lf 106113677910161) (lf 2031683) (lf 106113677910161) (lf 106113677910161)) (lf 1441187618913386528) (lf 6510338079)) (node (node (lf 927837191354310790) (lf 3375485) (lf 927837191354310790) (lf 927837191354310790)) (lf 101716168319113) (lf 119310502125705) (lf 136904835916005)) (node (node (lf 87421443301511) (lf 125354795368476) (lf 87421443301511) (lf 87421443301511)) (lf 35737416605737) (lf 44535523123217) (lf 132507192107185)) (node (node (lf 121506572230797) (lf 15436415016) (lf 121506572230797) (lf 121506572230797)) (lf 136902151184553) (lf 119311441666201) (lf 3293443))) (node (node (node (lf 40133852209157) (lf 3260747) (lf 40133852209157) (lf 40133852209157)) (node (lf 319523) (lf 125358553464916) (lf 319523) (lf 319523)) (lf 581699) (lf 53332690051153)) (node (node (lf 1204243) (lf 9663963152) (lf 1204243) (lf 1204243)) (lf 1433763) (lf 1925325) (lf 8855486620552901755048)) (node (node (lf 1253401) (lf 123155906297886) (lf 1253401) (lf 1253401)) (lf 106114751766697) (lf 132506252353743) (lf 2039989)) (node (node (lf 17044242358287) (lf 12080472116) (lf 17044242358287) (lf 17044242358287)) (lf 68723570860085) (lf 6241869851) (lf 3522833)))) (node (node (node (node (lf 873787397950718084) (lf 3309861) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8191210140627843072142) (lf 13087801408) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 103915996946589) (lf 68725718491165)) (node (node (lf 110512261177481) (lf 3490145) (lf 110512261177481) (lf 110512261177481)) (node (lf 8412526040113757855906) (lf 16644833376) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 8412634141899923931268) (lf 9445746397716005126304)) (node (node (lf 46732801122309) (lf 98966247473176) (lf 46732801122309) (lf 46732801122309)) (lf 15906349229) (lf 14027432077) (lf 139104127590605)) (node (node (lf 7969822190145161560200) (lf 14227767331) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1387141674136010772) (lf 12544200349672429617172) (lf 1711436585126035516))) (node (node (node (lf 11074183301) (lf 3391797) (lf 11074183301) (lf 11074183301)) (node (lf 53330676293661) (lf 1753155) (lf 53330676293661) (lf 53330676293661)) (lf 106115691372703) (lf 139103053717709)) (node (node (lf 112710479093893) (lf 3342703) (lf 112710479093893) (lf 112710479093893)) (node (lf 1384489) (lf 2031851) (lf 1384489) (lf 1384489)) (lf 8486466157489704943750) (lf 130857454854310)) (node (node (lf 7822122132367603810436) (lf 86871887822876) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11745419407) (lf 16040730831) (lf 1974385)) (node (node (lf 981886983952621714) (lf 16912449571) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115288719513) (lf 53332287332425) (lf 141303419248833))) (node (node (node (lf 13355835527) (lf 3227973) (lf 13355835527) (lf 13355835527)) (node (lf 106113677893785) (lf 116561655005256) (lf 106113677893785) (lf 106113677893785)) (lf 141300197744817) (lf 123710025195735)) (node (node (lf 44533509398537) (lf 3473789) (lf 44533509398537) (lf 44533509398537)) (lf 8560081976655523119240) (lf 8560262142083443769540) (lf 132506789404873)) (node (node (lf 118207768879239) (lf 131951865233436) (lf 118207768879239) (lf 118207768879239)) (lf 62126769446957) (lf 62127843418185) (lf 132507057660081)) (node (node (lf 121508719730837) (lf 16644374568) (lf 121508719730837) (lf 121508719730837)) (lf 9150449853405433594024) (lf 136903762026697) (lf 3416479))) (node (node (node (lf 40134926082057) (lf 3375445) (lf 40134926082057) (lf 40134926082057)) (node (lf 29140078370853) (lf 131955623329876) (lf 29140078370853) (lf 29140078370853)) (lf 46734412161093) (lf 12986944728738600517712)) (node (node (lf 10403094675) (lf 105562780467216) (lf 10403094675) (lf 10403094675)) (lf 1925307) (lf 1794243) (lf 1941739)) (node (node (lf 10330573011789929414664) (lf 15771877406) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 132504104607917) (lf 132505178579145) (lf 1876181)) (node (node (lf 86441664369572614550765582) (lf 138550545711156) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 68723839311917) (lf 14967070875) (lf 3293463))))) (node (node (node (node (node (lf 155653) (lf 3473689) (lf 155653) (lf 155653)) (node (lf 122608365609119) (lf 14228570196) (lf 122608365609119) (lf 122608365609119)) (lf 106115557187765) (lf 53332555816989)) (node (node (lf 92919001325703) (lf 3539285) (lf 92919001325703) (lf 92919001325703)) (node (lf 55528894341157) (lf 1884374) (lf 55528894341157) (lf 55528894341157)) (lf 55531042086981) (lf 12986944727638820388896)) (node (node (lf 46730922074131) (lf 125353990062096) (lf 46730922074131) (lf 46730922074131)) (lf 3288702989) (lf 6241787981) (lf 68727060930605)) (node (node (lf 101715631349911) (lf 11275624488) (lf 101715631349911) (lf 101715631349911)) (lf 132504104607889) (lf 132506252353737) (lf 16712016089))) (node (node (node (lf 1409392645) (lf 3457321) (lf 1409392645) (lf 1409392645)) (node (lf 18144022437905) (lf 125357211287616) (lf 18144022437905) (lf 18144022437905)) (lf 9298010295745849426076) (lf 139103322218715)) (node (node (lf 7379454317793767399558) (lf 3457381) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1324083581831888902) (lf 131956697071716) (lf 1324083581831888902) (lf 1324083581831888902)) (lf 118211393167559) (lf 59930430971941)) (node (node (lf 99516339626131) (lf 109961363914776) (lf 99516339626131) (lf 99516339626131)) (lf 4228259887) (lf 15906480269) (lf 9298226494919463764140)) (node (node (lf 120407194837147) (lf 15033720928) (lf 120407194837147) (lf 120407194837147)) (lf 105015642742935) (lf 121510330671253) (lf 7449862207))) (node (node (node (lf 1543577607) (lf 3391803) (lf 1543577607) (lf 1543577607)) (node (lf 88521357631641) (lf 15302418532) (lf 88521357631641) (lf 88521357631641)) (lf 1581121) (lf 9298154428528259072156)) (node (node (lf 87420906365063) (lf 3482023) (lf 87420906365063) (lf 87420906365063)) (node (lf 10920940892388331929608) (lf 16913465468) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 99135754491495030974873608) (lf 62129454227529)) (node (node (lf 1237015) (lf 12215091228) (lf 1237015) (lf 1237015)) (lf 8781505959783715618958) (lf 16040845519) (lf 62129722499121)) (node (node (lf 85837127663781805736280084) (lf 11274838056) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115288703145) (lf 119311441764553) (lf 1157561459784024256))) (node (node (node (lf 1122313) (lf 3424585) (lf 1122313) (lf 1122313)) (node (lf 106113677861009) (lf 13422649416) (lf 106113677861009) (lf 106113677861009)) (lf 9445602264933595545776) (lf 122610245099679)) (node (node (lf 97317584773257) (lf 3408255) (lf 97317584773257) (lf 97317584773257)) (lf 483373) (lf 8560262142083443753096) (lf 132506789388489)) (node (node (lf 100615985488007) (lf 92369580261406) (lf 100615985488007) (lf 100615985488007)) (lf 91882494582086001678942224) (lf 62127843385361) (lf 8892402629997261095088)) (node (node (lf 8117414157133615939724) (lf 13087703092) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12819341499) (lf 136903761928345) (lf 3547567)))) (node (node (node (node (lf 1335429) (lf 3326235) (lf 1335429) (lf 1335429)) (node (lf 122606218076303) (lf 1884342) (lf 122606218076303) (lf 122606218076303)) (lf 139100906021021) (lf 68725987057749)) (node (node (lf 92918464454789) (lf 3293533) (lf 92918464454789) (lf 92918464454789)) (node (lf 95119098552453) (lf 2031830) (lf 95119098552453) (lf 95119098552453)) (lf 117111747322053) (lf 123710025113761)) (node (node (lf 29139004497941) (lf 16644177936) (lf 29139004497941) (lf 29139004497941)) (lf 7315365933) (lf 7315497029) (lf 110016824881924623630434348)) (node (node (lf 119307280490633) (lf 1491107) (lf 119307280490633) (lf 119307280490633)) (lf 1482805) (lf 8855446076609906966728) (lf 136904835801273))) (node (node (node (lf 9463472261) (lf 3195179) (lf 9463472261) (lf 9463472261)) (node (lf 53328528793617) (lf 131954281152576) (lf 53328528793617) (lf 53328528793617)) (lf 35738356146207) (lf 139103053766813)) (node (node (lf 9887797121271134789636) (lf 3342697) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 127005875314855) (lf 1925350) (lf 127005875314855) (lf 127005875314855)) (lf 127007083520135) (lf 1603338648727093284)) (node (node (lf 117108525703317) (lf 125354526933016) (lf 117108525703317) (lf 117108525703317)) (lf 7449468967) (lf 6376005711) (lf 7449731119)) (node (node (lf 102815008776339) (lf 1884323) (lf 102815008776339) (lf 102815008776339)) (lf 855785096552431766) (lf 122609976533143) (lf 141304224751809))) (node (node (node (lf 2617434119) (lf 3408193) (lf 2617434119) (lf 2617434119)) (node (lf 88521357598865) (lf 1925315) (lf 88521357598865) (lf 88521357598865)) (lf 1441187619047702560) (lf 53332690034719)) (node (node (lf 96217938911367) (lf 3449251) (lf 96217938911367) (lf 96217938911367)) (lf 128104984289447) (lf 114912455614661) (lf 1621357445551784008)) (node (node (lf 87421443301523) (lf 116558702215196) (lf 87421443301523) (lf 87421443301523)) (lf 62125695688745) (lf 1712209) (lf 13577312605488242360368)) (node (node (lf 103914654638235) (lf 14362673192) (lf 103914654638235) (lf 103914654638235)) (lf 136901614280873) (lf 136904298930391) (lf 3227907))) (node (node (node (lf 40134925950983) (lf 3162443) (lf 40134925950983) (lf 40134925950983)) (node (lf 7084274890716363292816) (lf 138551887888456) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 9445602263833815416992) (lf 1004422578034032798)) (node (node (lf 7674638256168252850316) (lf 83572547584016) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1433773) (lf 1695949) (lf 136905372803241)) (node (node (lf 6715326495144419672198) (lf 109961766567966) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106114751783057) (lf 123709085573321) (lf 2072825)) (node (node (lf 18144022454295) (lf 123157382692916) (lf 18144022454295) (lf 18144022454295)) (lf 1548349) (lf 9150593986187708924056) (lf 3244301)))) (node (node (node (node (lf 1597575) (lf 3359007) (lf 1597575) (lf 1597575)) (node (lf 8191075032088930599054) (lf 2031798) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 106115557073053) (lf 68725987057693)) (node (node (lf 110512261111941) (lf 3408225) (lf 110512261111941) (lf 110512261111941)) (node (lf 99517413499013) (lf 15033262176) (lf 99517413499013) (lf 99517413499013)) (lf 117111747289221) (lf 9445746397716005191888)) (node (node (lf 46732801155093) (lf 10200834072) (lf 46732801155093) (lf 46732801155093)) (lf 12684992677) (lf 14027432133) (lf 139104396091597)) (node (node (lf 7969822190145161576596) (lf 1597603) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 169328817643540) (lf 51133264076821) (lf 208915598770268))) (node (node (node (lf 10000375941) (lf 3326251) (lf 10000375941) (lf 10000375941)) (node (lf 53328528777241) (lf 13423370312) (lf 53328528777241) (lf 53328528777241)) (lf 106115691405495) (lf 139103322218701)) (node (node (lf 112710479126669) (lf 3211631) (lf 112710479126669) (lf 112710479126669)) (node (lf 6715398561535624495238) (lf 16107044971) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 127008023044231) (lf 128108608413863)) (node (node (lf 99516339626117) (lf 131951596797976) (lf 99516339626117) (lf 99516339626117)) (lf 11879702671) (lf 7449731087) (lf 1080995317913796814)) (node (node (lf 981871590655615122) (lf 16107462768) (lf 981871590655615122) (lf 981871590655615122)) (lf 101717107974297) (lf 999917878962077846) (lf 141303956250849))) (node (node (node (lf 11208302727) (lf 3522881) (lf 11208302727) (lf 11208302727)) (node (lf 123705863954577) (lf 2031811) (lf 123705863954577) (lf 123705863954577)) (lf 106115691421857) (lf 6376087583)) (node (node (lf 1187857) (lf 3391869) (lf 1187857) (lf 1187857)) (lf 101716705222793) (lf 128106595147913) (lf 128108608659657)) (node (node (lf 100615985504407) (lf 15436316700) (lf 100615985504407) (lf 100615985504407)) (lf 26941055115281) (lf 62128917192783) (lf 141303419363537)) (node (node (lf 88521223348365) (lf 11275165736) (lf 88521223348365) (lf 88521223348365)) (lf 136902151184537) (lf 136903762043033) (lf 3318163))) (node (node (node (lf 22541666230281) (lf 3293515) (lf 22541666230281) (lf 22541666230281)) (node (lf 1351843) (lf 15436775508) (lf 1351843) (lf 1351843)) (lf 1614019) (lf 53332690051105)) (node (node (lf 1543675923) (lf 92368640737296) (lf 1543675923) (lf 1543675923)) (lf 1532079) (lf 1695939) (lf 9150666052578913616040)) (node (node (lf 10330320810210796666888) (lf 125354929586206) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 97318390276241) (lf 123709085573265) (lf 2072805)) (node (node (lf 34636696870935) (lf 15772057652) (lf 34636696870935) (lf 34636696870935)) (lf 35738221977645) (lf 1558297154291458074) (lf 3178773)))) (node (node (node (node (lf 1089541) (lf 3211559) (lf 1089541) (lf 1089541)) (node (lf 1318945) (lf 109964048269376) (lf 1318945) (lf 1318945)) (lf 139100905971869) (lf 105180088500219139439820828)) (node (node (lf 110512261243017) (lf 3514795) (lf 110512261243017) (lf 110512261243017)) (node (lf 8412490009117514285188) (lf 138553498501216) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 8412670170696942895236) (lf 9445746397715736690848)) (node (node (lf 83418980732527781374738436) (lf 12215058456) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 15906218125) (lf 14832738501) (lf 139104127590573)) (node (node (lf 32437673631771) (lf 14228414548) (lf 32437673631771) (lf 32437673631771)) (lf 846777897163456660) (lf 1531274456747122708) (lf 1711436585126035516))) (node (node (node (lf 13221666949) (lf 3424565) (lf 13221666949) (lf 13221666949)) (node (lf 35736342700049) (lf 1753283) (lf 35736342700049) (lf 35736342700049)) (lf 106115691307167) (lf 121510330736797)) (node (node (lf 112711552966797) (lf 3375473) (lf 112711552966797) (lf 112711552966797)) (node (lf 57727649128457) (lf 16912449643) (lf 57727649128457) (lf 57727649128457)) (lf 1646665) (lf 127558852591782)) (node (node (lf 7822230220957885309074) (lf 10469269532) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 16040452263) (lf 14027448463) (lf 62129856946281)) (node (node (lf 1286173) (lf 16912769148) (lf 1286173) (lf 1286173)) (lf 136902151184567) (lf 53332287332377) (lf 1157563659344281824))) (node (node (node (lf 11208417415) (lf 3211591) (lf 11208417415) (lf 11208417415)) (node (lf 123705863938201) (lf 14362935368) (lf 123705863938201) (lf 123705863938201)) (lf 141300197744801) (lf 123710025195679)) (node (node (lf 82209907356971112272592904) (lf 3506557) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 8560118005452542083208) (lf 7969930299079227113608) (lf 132506789404841)) (node (node (lf 118209782161559) (lf 16644276252) (lf 118209782161559) (lf 118209782161559)) (lf 35737416572945) (lf 62128917192781) (lf 141303419314385)) (node (node (lf 121508719730829) (lf 138549740404776) (lf 121508719730829) (lf 121508719730829)) (lf 9150418326558640242840) (lf 136903762026649) (lf 3449251))) (node (node (node (lf 79791760605864921497911300) (lf 3391829) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 55528357437477) (lf 16644735060) (lf 55528357437477) (lf 55528357437477)) (lf 55530505183301) (lf 106389051217826615441096736)) (node (node (lf 10403111059) (lf 109960827043856) (lf 10403111059) (lf 10403111059)) (lf 1053944579064430754) (lf 1925339) (lf 1958123)) (node (node (lf 10330573015638421454856) (lf 131951999451166) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 132503030833297) (lf 114912724066449) (lf 1876149)) (node (node (lf 88521357615255) (lf 12886392896) (lf 88521357615255) (lf 88521357615255)) (lf 68723839311901) (lf 122060556427418) (lf 3326231))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3490073) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 87421577519247) (lf 1753270) (lf 87421577519247) (lf 87421577519247)) (lf 106115557187741) (lf 68725718605909)) (node (node (lf 110511187370119) (lf 3359067) (lf 110511187370119) (lf 110511187370119)) (node (lf 55528894275589) (lf 1753195) (lf 55528894275589) (lf 55528894275589)) (lf 97926090784102505085681668) (lf 123710025212065)) (node (node (lf 29139004465171) (lf 15436218384) (lf 29139004465171) (lf 29139004465171)) (lf 7315267629) (lf 7315529805) (lf 68726792429645)) (node (node (lf 101715094462601) (lf 12080021539) (lf 101715094462601) (lf 101715094462601)) (lf 7084346957107568115856) (lf 123709085524113) (lf 16711884985))) (node (node (node (lf 2483134469) (lf 3506473) (lf 2483134469) (lf 2483134469)) (node (lf 35736342749209) (lf 15436611648) (lf 35736342749209) (lf 35736342749209)) (lf 1564735) (lf 123709890977949)) (node (node (lf 7379454317793767399556) (lf 3506533) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 100617059377319) (lf 16644866148) (lf 100617059377319) (lf 100617059377319)) (lf 127007486189767) (lf 59930162274341)) (node (node (lf 117108525670547) (lf 116558433779736) (lf 117108525670547) (lf 117108525670547)) (lf 3288719375) (lf 8707854109071898083468) (lf 1957999)) (node (node (lf 102814874558611) (lf 15301640227) (lf 102814874558611) (lf 102814874558611)) (lf 104465954168998) (lf 990910679573102740) (lf 210014103650366))) (node (node (node (lf 2617319431) (lf 3211583) (lf 2617319431) (lf 2617319431)) (node (lf 88521357631633) (lf 1884227) (lf 88521357631633) (lf 88521357631633)) (lf 35738356260913) (lf 9298167940976408625308)) (node (node (lf 113809185431687) (lf 3506545) (lf 113809185431687) (lf 113809185431687)) (lf 10920940892388331913224) (lf 99135754527523827993837576) (lf 62129454227497)) (node (node (lf 17044108140563) (lf 105563585773596) (lf 17044108140563) (lf 17044108140563)) (lf 1450033) (lf 14966972559) (lf 13577312605488510992464)) (node (node (lf 85837127663781805736230924) (lf 13087604776) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 106115288703129) (lf 136903762043093) (lf 3162371))) (node (node (node (lf 13745036271623) (lf 3457353) (lf 13745036271623) (lf 13745036271623)) (node (lf 123705863905425) (lf 15772221512) (lf 123705863905425) (lf 123705863905425)) (lf 9445602264933595545760) (lf 122609976598687)) (node (node (lf 6493974569610265067656) (lf 3473791) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 483375) (lf 647245) (lf 132506789388457)) (node (node (lf 118208171532423) (lf 98966650126366) (lf 118208171532423) (lf 118208171532423)) (lf 91882494649641645491191824) (lf 62128917192721) (lf 9445818464107209818288)) (node (node (lf 8117414155484147122316) (lf 109963242962996) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 12685107355) (lf 9150593986187843240136) (lf 3178761)))) (node (node (node (node (lf 1597573) (lf 3440925) (lf 1597573) (lf 1597573)) (node (lf 122606218043535) (lf 1491051) (lf 122606218043535) (lf 122606218043535)) (lf 106115557138605) (lf 53332555767837)) (node (node (lf 110510650499205) (lf 3211615) (lf 110510650499205) (lf 110510650499205)) (node (lf 125905692598437) (lf 16913186940) (lf 125905692598437) (lf 125905692598437)) (lf 125907840344261) (lf 141302345490593)) (node (node (lf 46731190542357) (lf 138548129792016) (lf 46731190542357) (lf 46731190542357)) (lf 11879686309) (lf 5167947789) (lf 139104396091621)) (node (node (lf 119309428007049) (lf 12885426211) (lf 119309428007049) (lf 119309428007049)) (lf 33538661720085) (lf 8265082710607389065360) (lf 1153058409375531192))) (node (node (node (lf 10000343173) (lf 3244331) (lf 10000343173) (lf 10000343173)) (node (lf 53330676293663) (lf 16644571200) (lf 53330676293663) (lf 53330676293663)) (lf 4362592303) (lf 123709890928845)) (node (node (lf 86321394720901) (lf 3244397) (lf 86321394720901) (lf 86321394720901)) (node (lf 127004935774343) (lf 16108011632) (lf 127004935774343) (lf 127004935774343)) (lf 127008023109831) (lf 1603340847750348836)) (node (node (lf 99516071190661) (lf 15436283928) (lf 99516071190661) (lf 99516071190661)) (lf 7449468943) (lf 7449747535) (lf 13503521126143666798638)) (node (node (lf 120409073901723) (lf 1335403) (lf 120409073901723) (lf 120409073901723)) (lf 104465886920854) (lf 122060287959238) (lf 141304224686305))) (node (node (node (lf 4765048839) (lf 3440961) (lf 4765048839) (lf 4765048839)) (node (lf 106113677910169) (lf 16107044931) (lf 106113677910169) (lf 106113677910169)) (lf 11806208975238779502624) (lf 6510338127)) (node (node (lf 113810124955783) (lf 3187075) (lf 113810124955783) (lf 113810124955783)) (lf 101716168335497) (lf 119311039013063) (lf 1621357445551554600)) (node (node (lf 100615582834835) (lf 14362574876) (lf 100615582834835) (lf 100615582834835)) (lf 35737416622097) (lf 53331750412361) (lf 13577312604388730732592)) (node (node (lf 121506840682651) (lf 123156577386536) (lf 121506840682651) (lf 121506840682651)) (lf 136901614280857) (lf 123709622509721) (lf 3252619))) (node (node (node (lf 13745036271621) (lf 3195211) (lf 13745036271621) (lf 13745036271621)) (node (lf 8264866511433774596240) (lf 14363033684) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1597507) (lf 1843297)) (node (node (lf 7674638256168252850312) (lf 85771570872336) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1532077) (lf 1679555) (lf 132506789159081)) (node (node (lf 7895918115861830975622) (lf 116558836432926) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 132504104607919) (lf 132505178595529) (lf 2040037)) (node (node (lf 34636831121431) (lf 125356405981236) (lf 34636831121431) (lf 34636831121431)) (lf 35738222026805) (lf 1794139) (lf 3326221)))) (node (node (node (node (lf 1335443) (lf 3522847) (lf 1335443) (lf 1335443)) (node (lf 8191210140627843104918) (lf 16912924796) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139101174472877) (lf 68725718556749)) (node (node (lf 92919001391241) (lf 3440993) (lf 92919001391241) (lf 92919001391241)) (node (lf 125905692565637) (lf 15772418144) (lf 125905692565637) (lf 125905692565637)) (lf 125907840311429) (lf 8302034753247350751392)) (node (node (lf 29139004465157) (lf 10939990040) (lf 29139004465157) (lf 29139004465157)) (lf 11611185293) (lf 14832771277) (lf 139104396091565)) (node (node (lf 7969822186296669536392) (lf 13422362659) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 169328347742228) (lf 51132995510293) (lf 208915598770236))) (node (node (node (lf 11074117765) (lf 3178801) (lf 11074117765) (lf 11074117765)) (node (lf 35736342732817) (lf 14227767363) (lf 35736342732817) (lf 35736342732817)) (lf 106115691405471) (lf 123709890863261)) (node (node (lf 112711552868493) (lf 3285391) (lf 112711552868493) (lf 112711552868493)) (node (lf 8486285992611741450374) (lf 16108052592) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 7896134315035445444742) (lf 131407143297191)) (node (node (lf 117108525670533) (lf 16644243480) (lf 117108525670533) (lf 117108525670533)) (lf 16040468655) (lf 14027448519) (lf 1080995317913600174)) (node (node (lf 981886983952629915) (lf 2031651) (lf 981886983952629915) (lf 981886983952629915)) (lf 136901614297269) (lf 122060220711062) (lf 141303956250817))) (node (node (node (lf 13355786375) (lf 3547567) (lf 13355786375) (lf 13355786375)) (node (lf 123708011454623) (lf 16912449603) (lf 123708011454623) (lf 123708011454623)) (lf 106115691389105) (lf 6375989279)) (node (node (lf 26939175837705) (lf 3416479) (lf 26939175837705) (lf 26939175837705)) (lf 6789194545579406164104) (lf 119310502109321) (lf 128108608659625)) (node (node (lf 118208171548823) (lf 10469859356) (lf 118208171548823) (lf 118208171548823)) (lf 62125695672361) (lf 53331750412305) (lf 141303419363505)) (node (node (lf 121506840682645) (lf 15771959336) (lf 121506840682645) (lf 121506840682645)) (lf 136901614182553) (lf 123709622493385) (lf 3326211))) (node (node (node (lf 40133852274697) (lf 3342667) (lf 40133852274697) (lf 40133852274697)) (node (lf 1368227) (lf 14227955796) (lf 1368227) (lf 1368227)) (lf 1630403) (lf 53332689952801)) (node (node (lf 1812127763) (lf 98965710602256) (lf 1812127763) (lf 1812127763)) (lf 1925295) (lf 1794255) (lf 893035)) (node (node (lf 84628054144109948558278664) (lf 15436333086) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 132503030833321) (lf 132505178595473) (lf 2072789)) (node (node (lf 86441664369572614550798358) (lf 131953475846196) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35738221977629) (lf 14967087323) (lf 3227927)))) (node (node (node (node (lf 872488965) (lf 3227943) (lf 872488965) (lf 872488965)) (node (lf 18144022470681) (lf 116561118134336) (lf 18144022470681) (lf 18144022470681)) (lf 139100905906333) (lf 105181121531399715726917660)) (node (node (lf 6198790635083801870468) (lf 3539297) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8412526040113556504708) (lf 15436906596) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 8412670172895966150788) (lf 9445746396616225063072)) (node (node (lf 86321931657363) (lf 105563317338136) (lf 86321931657363) (lf 86321931657363)) (lf 8707709976289488437388) (lf 15906480325) (lf 139104127393965)) (node (node (lf 10404369013426366930962) (lf 1753123) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 105015777091751) (lf 1531272257522401300) (lf 1711436585126035516))) (node (node (node (lf 13221798021) (lf 3473717) (lf 13221798021) (lf 13221798021)) (node (lf 53328528744465) (lf 15033172035) (lf 53328528744465) (lf 53328528744465)) (lf 105015911309471) (lf 139103053652125)) (node (node (lf 918828892453732493) (lf 3408241) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 10920688686960707141640) (lf 16913358972) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 57729796874249) (lf 1071984270166769830)) (node (node (lf 7822230218758660702340) (lf 10940022812) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12819226767) (lf 14966972615) (lf 62129856946257)) (node (node (lf 51129237069845) (lf 98967321215016) (lf 51129237069845) (lf 51129237069845)) (lf 101717107875993) (lf 48933972287513) (lf 1157563659344281792))) (node (node (node (lf 13355901063) (lf 3227975) (lf 13355901063) (lf 13355901063)) (node (lf 106113677893777) (lf 123158724870216) (lf 106113677893777) (lf 106113677893777)) (lf 141300197728441) (lf 123710025162959)) (node (node (lf 82209907429036952849072136) (lf 3539325) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 8560118009301034123400) (lf 8560226109437932765320) (lf 136904835915977)) (node (node (lf 100615985488019) (lf 138548935098396) (lf 100615985488019) (lf 100615985488019)) (lf 62126769446953) (lf 53331750395921) (lf 141303419117745)) (node (node (lf 6936696433977169445004) (lf 12215287860) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 9150449853405299277976) (lf 136904298930377) (lf 3457285))) (node (node (node (lf 84122371432583) (lf 3424597) (lf 84122371432583) (lf 84122371432583)) (node (lf 29139809902597) (lf 138552693194836) (lf 29139809902597) (lf 29139809902597)) (lf 55531042054213) (lf 12986944728738600517664)) (node (node (lf 84672462880915) (lf 116557896908816) (lf 84672462880915) (lf 84672462880915)) (lf 1417261) (lf 1053962173398220994) (lf 1941613)) (node (node (lf 10330573015638421438472) (lf 16644292638) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 106114751733905) (lf 132506252353741) (lf 1745077)) (node (node (lf 105014166282395) (lf 1491011) (lf 105014166282395) (lf 105014166282395)) (lf 33538661785629) (lf 1810525) (lf 3375385))))) (node (node (node (node (node (lf 1106053) (lf 3522841) (lf 1106053) (lf 1106053)) (node (lf 122606218076311) (lf 15033876576) (lf 122606218076311) (lf 122606218076311)) (lf 139101174472891) (lf 68725718605853)) (node (node (lf 110512261111943) (lf 3178845) (lf 110512261111943) (lf 110512261111943)) (node (lf 88255274378863047984037892) (lf 1925334) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 97926681079912863791333380) (lf 141302345490649)) (node (node (lf 46732801122323) (lf 15771762704) (lf 46732801122323) (lf 46732801122323)) (lf 4094009381) (lf 5436448781) (lf 68726792429613)) (node (node (lf 119307280507017) (lf 12080930868) (lf 119307280507017) (lf 119307280507017)) (lf 8855301943827497320616) (lf 132505178546321) (lf 141303956185305))) (node (node (node (lf 4630683653) (lf 3522857) (lf 4630683653) (lf 4630683653)) (node (lf 53328528793625) (lf 12885778496) (lf 53328528793625) (lf 53328528793625)) (lf 35738356244511) (lf 139103053766869)) (node (node (lf 15944059559941) (lf 3539301) (lf 15944059559941) (lf 15944059559941)) (node (lf 127005338443943) (lf 138553766936676) (lf 127005338443943) (lf 127005338443943)) (lf 127008023060679) (lf 1603340847951945796)) (node (node (lf 86321931657349) (lf 14362542104) (lf 86321931657349) (lf 86321931657349)) (lf 7449485359) (lf 1695823) (lf 7584211023)) (node (node (lf 120407060603027) (lf 15302156388) (lf 120407060603027) (lf 120407060603027)) (lf 104465954168982) (lf 122610110881991) (lf 141304224751857))) (node (node (node (lf 4764803079) (lf 3350935) (lf 4764803079) (lf 4764803079)) (node (lf 106113677910173) (lf 1884355) (lf 106113677910173) (lf 106113677910173)) (lf 11806208975238779502624) (lf 1826911)) (node (node (lf 96217938927759) (lf 3539313) (lf 96217938927759) (lf 96217938927759)) (lf 92919941079177) (lf 99135754527527676485877768) (lf 57731139051561)) (node (node (lf 17044108140551) (lf 13087506460) (lf 17044108140551) (lf 17044108140551)) (lf 35737416622121) (lf 16040714383) (lf 13577312605488510992432)) (node (node (lf 88521223397525) (lf 109962437656616) (lf 88521223397525) (lf 88521223397525)) (lf 136902151184565) (lf 119311441764505) (lf 3187075))) (node (node (node (lf 22541666164743) (lf 3490121) (lf 22541666164743) (lf 22541666164743)) (node (lf 123708011454617) (lf 131954818023496) (lf 123708011454617) (lf 123708011454617)) (lf 9445602264933595480224) (lf 1008928926708973774)) (node (node (lf 7674566190327676371080) (lf 3506559) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 876591) (lf 745551) (lf 136904835899561)) (node (node (lf 118209782210711) (lf 12215107614) (lf 118209782210711) (lf 118209782210711)) (lf 106114751783081) (lf 101553901283135817486237712) (lf 9445818464106941382832)) (node (node (lf 8117414157133615890572) (lf 116560312827956) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 12819325083) (lf 8265118743802991411352) (lf 3293449)))) (node (node (node (node (lf 1204359) (lf 3490077) (lf 1204359) (lf 1204359)) (node (lf 122608365592719) (lf 1925302) (lf 122608365592719) (lf 122608365592719)) (lf 106115557138589) (lf 68725987057741)) (node (node (lf 92919001325701) (lf 3318163) (lf 92919001325701) (lf 92919001325701)) (node (lf 99517145063557) (lf 125359358771296) (lf 99517145063557) (lf 99517145063557)) (lf 112713432342661) (lf 123709890961617)) (node (node (lf 29138736029701) (lf 85772107743256) (lf 29138736029701) (lf 29138736029701)) (lf 12685025453) (lf 7315628109) (lf 132507057823949)) (node (node (lf 6789122479188201341064) (lf 12886237248) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1387141674136010772) (lf 8855378520966094717072) (lf 2072701))) (node (node (node (lf 11074084997) (lf 3260715) (lf 11074084997) (lf 11074084997)) (node (lf 18143888220177) (lf 138551351017536) (lf 18143888220177) (lf 18143888220177)) (lf 4362592287) (lf 139103322218709)) (node (node (lf 95117487743109) (lf 3309933) (lf 95117487743109) (lf 95117487743109)) (node (lf 127005875364007) (lf 2031846) (lf 127005875364007) (lf 127005875364007)) (lf 118211393151111) (lf 13134568226422339960868)) (node (node (lf 117108257235077) (lf 10201423896) (lf 117108257235077) (lf 117108257235077)) (lf 11879702695) (lf 6375989319) (lf 132507192058063)) (node (node (lf 120409073868947) (lf 1925283) (lf 120409073868947) (lf 120409073868947)) (lf 106115288719541) (lf 122060287959190) (lf 141304224686273))) (node (node (node (lf 9597689991) (lf 3473729) (lf 9597689991) (lf 9597689991)) (node (lf 123705863954585) (lf 16107724912) (lf 123705863954585) (lf 123705863954585)) (lf 1441187619047604256) (lf 53332689936415)) (node (node (lf 927837190414786694) (lf 3219847) (lf 927837190414786694) (lf 927837190414786694)) (lf 128105521160359) (lf 114912455614601) (lf 132506789404901)) (node (node (lf 118207768879251) (lf 123155772080156) (lf 118207768879251) (lf 118207768879251)) (lf 62126769446959) (lf 62127843434569) (lf 132507192107217)) (node (node (lf 103914386186381) (lf 125355600674856) (lf 103914386186381) (lf 103914386186381)) (lf 106115288604825) (lf 136903762043081) (lf 3260675))) (node (node (node (lf 22541666164741) (lf 3244363) (lf 22541666164741) (lf 22541666164741)) (node (lf 303139) (lf 123159530176596) (lf 303139) (lf 303139)) (lf 565315) (lf 53332690051161)) (node (node (lf 7674638256168252833928) (lf 86871082516496) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1925293) (lf 1794253) (lf 136904835670185)) (node (node (lf 7896026202252887867526) (lf 14362591262) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 132503030849681) (lf 114912858284177) (lf 2040021)) (node (node (lf 52229017165847) (lf 15436513332) (lf 52229017165847) (lf 52229017165847)) (lf 68723839311931) (lf 6376104027) (lf 3457297)))) (node (node (node (node (lf 1597587) (lf 3227941) (lf 1597587) (lf 1597587)) (node (lf 8191210140627843104910) (lf 12885450816) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 139101174472861) (lf 68725718556701)) (node (node (lf 110511187435657) (lf 3473761) (lf 110511187435657) (lf 110511187435657)) (node (lf 6641602578041397330052) (lf 131956428636256) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 8412670172896167502018) (lf 9445746397716005191840)) (node (node (lf 46732801187861) (lf 92369177608216) (lf 46732801187861) (lf 46732801187861)) (lf 15906218149) (lf 15906513101) (lf 132507057627309)) (node (node (lf 7969822190145161576584) (lf 13423108168) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1387141674136010772) (lf 1531274456747122756) (lf 208915598639164))) (node (node (node (lf 13221601413) (lf 3211569) (lf 13221601413) (lf 13221601413)) (node (lf 53328528777233) (lf 14228676692) (lf 53328528777233) (lf 53328528777233)) (lf 106115691372719) (lf 139103322218653)) (node (node (lf 95118293049477) (lf 3309935) (lf 95118293049477) (lf 95118293049477)) (node (lf 8486322024707295297670) (lf 2031723) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 8486430125394151096454) (lf 130857454854342)) (node (node (lf 117110136348821) (lf 138548666662936) (lf 117110136348821) (lf 117110136348821)) (lf 12819226791) (lf 14966989007) (lf 1076488969238724782)) (node (node (lf 981886983818403986) (lf 2031779) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115288719529) (lf 1777753) (lf 141303956119745))) (node (node (node (lf 11208351879) (lf 3178821) (lf 11208351879) (lf 11208351879)) (node (lf 88521223381137) (lf 16913031292) (lf 88521223381137) (lf 88521223381137)) (lf 106115691323553) (lf 12913153249393756454942)) (node (node (lf 44533509398541) (lf 3441021) (lf 44533509398541) (lf 44533509398541)) (lf 8560118009301034123428) (lf 119311039013001) (lf 136905372803303)) (node (node (lf 100615582834823) (lf 15771861020) (lf 100615582834823) (lf 100615582834823)) (lf 35737416605713) (lf 53331750395977) (lf 132507057856721)) (node (node (lf 121506840682637) (lf 131952670539816) (lf 121506840682637) (lf 121506840682637)) (lf 7084382990303170461848) (lf 123709622493337) (lf 3350935))) (node (node (node (lf 40134926016521) (lf 3178833) (lf 40134926016521) (lf 40134926016521)) (node (lf 1351717) (lf 15772319828) (lf 1351717) (lf 1351717)) (lf 1613893) (lf 53332555800609)) (node (node (lf 10134659219) (lf 12214992912) (lf 10134659219) (lf 10134659219)) (lf 1532067) (lf 1925327) (lf 909419)) (node (node (lf 10330573015638421454868) (lf 10604077086) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 106114751766673) (lf 123709085556937) (lf 2072757)) (node (node (lf 86441664369572614550798350) (lf 16644472884) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 68723839311925) (lf 14832853147) (lf 3277079)))) (node (node (node (node (lf 2483101701) (lf 3408169) (lf 2483101701) (lf 2483101701)) (node (lf 35736342749213) (lf 14362869824) (lf 35736342749213) (lf 35736342749213)) (lf 7084401006900703232156) (lf 105181121517887267174711324)) (node (node (lf 7379454313395251101828) (lf 3391845) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1368103) (lf 15301697636) (lf 1368103) (lf 1368103)) (lf 1630279) (lf 1876069)) (node (node (lf 99516071190675) (lf 10201096216) (lf 99516071190675) (lf 99516071190675)) (lf 1433647) (lf 13758931085) (lf 9298240007368016167084)) (node (node (lf 87421711769747) (lf 1753251) (lf 87421711769747) (lf 87421711769747)) (lf 105015777091735) (lf 1531274456545656852) (lf 16980484317))) (node (node (node (lf 7231862348606289805445) (lf 3506485) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 53330676293657) (lf 15033983072) (lf 53330676293657) (lf 53330676293657)) (lf 105015642808479) (lf 9298167940976811344076)) (node (node (lf 1171471) (lf 3441009) (lf 1171471) (lf 1171471)) (node (lf 10920940892388331929636) (lf 16644964464) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 99135754527527676485877828) (lf 130857387475110)) (node (node (lf 7822230220957683957892) (lf 92369446043676) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16040583343) (lf 16040714439) (lf 62129856946225)) (node (node (lf 33537050976269) (lf 12215189544) (lf 33537050976269) (lf 33537050976269)) (lf 136901614297257) (lf 53332287234073) (lf 1157563659344150720))) (node (node (node (lf 13356032135) (lf 3342663) (lf 13356032135) (lf 13356032135)) (node (lf 123705863938193) (lf 125357748158536) (lf 123705863938193) (lf 123705863938193)) (lf 106115557105825) (lf 123710025162911)) (node (node (lf 97316511015053) (lf 3359103) (lf 97316511015053) (lf 97316511015053)) (lf 8560118009301034107016) (lf 8560262138234951729288) (lf 136904835915945)) (node (node (lf 118208171532435) (lf 10603487262) (lf 118208171532435) (lf 118208171532435)) (lf 62125695639569) (lf 62128917192777) (lf 9445818464107210014928)) (node (node (lf 8117288054694580748428) (lf 105565196386356) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 4228341787) (lf 123709622395033) (lf 3482023))) (node (node (node (lf 92918464454791) (lf 3473749) (lf 92918464454791) (lf 92918464454791)) (node (lf 55528894308389) (lf 15034138720) (lf 55528894308389) (lf 55528894308389)) (lf 46734143692805) (lf 12986944728738600452128)) (node (node (lf 1220629) (lf 14362476560) (lf 1220629) (lf 1220629)) (lf 3288703013) (lf 1679437) (lf 68727060930661)) (node (node (lf 84122774184073) (lf 138549069316126) (lf 84122774184073) (lf 84122774184073)) (lf 132504104607913) (lf 123709085556881) (lf 17249018073)) (node (node (lf 122606352326811) (lf 1597622) (lf 122606352326811) (lf 122606352326811)) (lf 68723570810925) (lf 53332555817045) (lf 3408153))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2004562c8cb1129 0xe6a564c67d158f 0x2b2e09982930832 0x2b36189831503b9) (w 0x2b3e3ed88d70f25 0x1b0c3578ad19142 0x62569c6ff08fa 0x227a56ac0850122)) (q (w 0x44c1c94ad791aa 0x2b6e46a88d295b3 0x2b7e3c98add9126 0xd040674ae18cfa) (w 0x71c07c81b095c7 0x79c1f281b895cb 0x238446f4ae783be 0x772468c8d115d3))) (q (q (w 0x62575c19f0246 0x16ca0a5c14b02a2 0x5ca576c65d0946 0x22f2577c231021a) (w 0x42c1c94af195b6 0x28b41ea89c095e7 0x2bde3bb8ac295eb 0x1ea45104af98ee2)) (q (w 0x1edc5174afb8f56 0x270257dcafb1536 0xbea1e4c3c9078a 0x65a57ec4350876) (w 0x232c4064aff849a 0x23544254b019076 0x1e341e98af49607 0x2c16467886c95eb)))) (q (q (q (w 0x1a0446f88e11121 0x2c26465883a960f 0x2c2e3ec88930cfd 0x21ea586c6ef0f19) (w 0x2c464498b0f91aa 0x2c060e28b01072d 0x129c589c2ab0d75 0x226644d8898962b)) (q (w 0x2c663408b1790a2 0x2c0c41c4b1b889a 0xe3e1c78447163b 0x21ea58fc4a70b61) (w 0x1132585c59f1616 0x232c43e4b219096 0x1f8441f83949647 0x197c2d74b259102))) (q (q (w 0x1f644498682964f 0x12a42d94b2990f6 0xf2e1e58b0c9657 0x2122596c2ad00c1) (w 0x1ba43c64b2f91c2 0x2cce1b882fa9663 0x22ea59ac48b0b49 0x1dac4fc48bb91c2)) (q (w 0x1e8259cc771166f 0x1f4c3fc4b3b8e1a 0x1fe63f0880e8fa7 0x1dac407c77514f5) (w 0x2cfe1bf8760967b 0xf244ef83cf1379 0x20c444788728793 0x27da5a0c2e909d2))))) (q (q (q (q (w 0xea25a1c7770ed6 0x1dc44f24b458552 0x12a400c4b4794d2 0xba43eb88329693) (w 0x1f6443d859c9067 0x2d3625485b09697 0x13823fac8c90fe9 0x1fea5a7c4df0a26)) (q (w 0xc3417d47fb8fae 0x2d4e46a883896a3 0x294e4db8a530031 0x2d561de83d51425) (w 0x18f45abc7130f41 0x220444d883e96b3 0x2c96592859c96b7 0x2d762e885e31515))) (q (q (w 0x2d7453485d314b5 0x2d7e15283aa96bb 0x1142597cb2f11bd 0x2ca42d04b61963a) (w 0x2d8e44d88809653 0x2d964f5826713bd 0xb7a5a4c4751691 0x9645104b6786fe)) (q (w 0x9d416d4b6984b6 0x1bf43d04b6b84e6 0x2dbe32f85b296db 0x2dae5b586ed1365) (w 0xba25b8c6330d25 0x22ec46f48319062 0x237e29f87369177 0x1d7a5b9c7b90ecd)))) (q (q (q (w 0x146c27e4b758a3a 0x1a6c34e853d0bea 0x2de60d385fa96ef 0x2dee12c81290331) (w 0x25864b089690031 0x25a60aa8159029e 0x267c51d814b12dd 0xea44c5414b92d2)) (q (w 0x7f407e496984ea 0x55c0a6801883fb 0x1bb41bf82dc96fb 0x2e0658488d696ff) (w 0x2e163cb8b838726 0x2e1e08586130802 0x1e5a5c4c8cb11ad 0x2e361cc8b8b9702))) (q (q (w 0x9fc1ae8b610731 0x2e3e3b78a5896c3 0x1e5a5c8c2ab1409 0x1dbc5364b938c26) (w 0x16ec5c784a7172b 0x18ec59a4b978b7e 0x2e6e04b81909733 0x11425cec3c11409)) (q (w 0x6645cfc3450436 0x9fc4e5809b05be 0xe4c1c880ff04ee 0x86c03181989743) (w 0x20ec2db8ba09747 0x235c3ec87db1096 0x2e861fb879711a6 0x1aa25d2c2370cfd)))))) (q (q (q (q (q (w 0x2ea613f8ba78d8a 0x1f6c4508b911396 0x2a2437f879311ae 0x1e345d08a1f0f6a) (w 0x29b4540860b173a 0x1dbc3b68a8d13d2 0x129c493876b0ee2 0x2e465cb85b70d66)) (q (w 0x2e525d0c8bd0e99 0x29f25d5ca5b0b72 0x279a5d6ca6b0b72 0x1e5a5d7c9e50b72) (w 0x279a33bc44b0cee 0x246a5d8c925079a 0x27725d9c919076a 0x2ecc1e6c3c1079a))) (q (q (w 0x24941e08a029767 0x248c1e08a00976b 0x280a5dacbb50b72 0x24925dbca010b72) (w 0xe425dcc9230b72 0x2eee46b87db1076 0x297c13f8bbd8f2e 0x2efe1fb85b90c16)) (q (w 0x1f6c42588d70ced 0xe4441c883b0fb2 0x280c0ad83a7084a 0x2ee45df8a7104fe) (w 0x1db45d68baf07ee 0x1e043b587710ede 0x1ed437f8a788cef 0x1e543058a1d14e2)))) (q (q (q (w 0x9fc1c84bbf8f2e 0x297a5e1ca711783 0x20ec5e185b91782 0x1db45df88d70fb6) (w 0x1dc45d7876b175a 0x1f6c45086a89787 0x1b143c98bc591ae 0x9fc3da8a670dfe)) (q (w 0x16e43058a5f1436 0xcdc1978460978f 0x49c08e80189793 0x56c5e6c1931797) (w 0x252c12c8bc90566 0xfac2008bc7143a 0xae42db82751786 0x1dac5d687810eda))) (q (q (w 0x1dbc5dc8771175e 0x2eac02f84750cee 0x246a33bcb971722 0xf544df4bab8556) (w 0x16e44e44bad8782 0x2c0c4694bc3938e 0x2eda5e4c44b178f 0x19dc3b78bc30556)) (q (w 0x1dbc5da46779722 0x2e5c5c886770f1a 0x207a33bc5b70d66 0x2e5e41c8b9191aa) (w 0xd743628391057e 0x49c0cc4bb584fe 0x5345be8ad5179f 0x64c08e8ad496fb))))) (q (q (q (q (w 0x21325becb7d032e 0x11445e8c8211196 0x10043098bbc97a7 0x2f562538926977b) (w 0x113a5ebc22d1221 0x218a5ecc22d085e 0x2f7644a8bdb9196 0x131a5efc681098e)) (q (w 0x23aa5f0c7db10c6 0x232c4104be380ee 0x19e25f3c8bf17cb 0x234c3cb4adf95be) (w 0x2b743cb4be98fb2 0x21825f6c68317d7 0x165a5f7c87b11aa 0x18ac2fd4bf19622))) (q (q (w 0x107417d4bf38346 0x9fc3554bf58816 0x1f563eb87d497ef 0x1f5e3ec887b0b2d) (w 0x1b145fcc27f057d 0x2f565ea892297f7 0x1e5c1fb87711231 0x2ffe3b6892a97fb)) (q (w 0x235c5fe4c0188fa 0x30042cb887d0fb6 0x182c49384a71246 0x1ed43d3891d126e) (w 0x2ff63b789250cee 0x245c600c27f15a5 0x24dc5d589191256 0x24943b587710eda)))) (q (q (q (w 0x2f545fe89330ede 0x2f563b589369757 0x1dbc4928bab0c16 0x183408b859a9757) (w 0x300e3af893297fb 0x165a602cadd0d05 0x301e46b87db10fa 0x302e1fb8c098f2e)) (q (w 0x303613f86c70d55 0x248c607c47d180d 0x24ac3058927094e 0x24943b589370eda) (w 0x1192608c6770ede 0xbec1dd8c138866 0xcbc1bf83790566 0x1bf437f89330ec2))) (q (q (w 0x9d43cb879307d6 0x1acc02f8c111262 0x302c48e8bab0d6a 0x249c253892308fa) (w 0x24643b6892b0c16 0x24943b589370ee2 0x300a605c6770ede 0x1e4c2a5855f0dfa)) (q (w 0x1f6c44988d70d06 0x165c43d887d0fb2 0x182c23e8c0b0436 0x1dac3b689371256) (w 0x1acc49384a71246 0x1dbc49286770d6a 0x11f450d4bab9756 0x2c4433e4c039446))))))) (q (q (q (q (q (q (w 0x282437f8a109817 0x2f265e487969823 0xe4c60acb1d0895 0x30662af8682982f) (w 0x1d7a60dcbeb0cf9 0x1d7c39187670622 0x13343b38a78983b 0xb241594c1f8bb2)) (q (w 0x2f1c3ca4c21865e 0x30961fb84511847 0xed450f89e9047e 0xb2437e82b30776) (w 0x9d43b3875f068a 0xfdc5e982c2984f 0x1e4364823f06ba 0xed44e58a1f13d2))) (q (q (w 0x2a2450282ab0776 0x219a5e9c29f184e 0x30a64128c279136 0xaac5014c2b898e) (w 0x201e3f18806985b 0x30c646e8c2f82fa 0x1d82619c3bb1405 0x11443ca83450dfa)) (q (w 0x1f643ed884b11ae 0xe4453c88391076 0x30d61fb827f176a 0x30de1ae86ff1849) (w 0x30cc50e823f1869 0x279c5388c2d1392 0xa7c3b8876f0eda 0x30ce5d586b50d66)))) (q (q (q (w 0x213403c86c717c1 0x152c266845114b2 0x127c3b0875f068a 0x30d636384c697c3) (w 0x152c52c886100f2 0x234c3b38c1f0fb2 0x1bf46128795068a 0x127c61b8a7917c2)) (q (w 0x30b44e44be187ee 0x1acc11f8be1186f 0x2bf25f0c6770d6a 0x91c23584690826) (w 0x1cc1c188fc9873 0x9fc5fd82bd14f2 0x50c0bd4c3b868a 0x10cc11e8073074e))) (q (q (w 0xde41c182fb11fa 0x1bfc5d34c3d94ee 0x227c4018c3d14f2 0x207c41187d90fbe) (w 0x9d419782b31876 0x272413f805f053e 0x2e9e2b28680913f 0x9744b688fd0ca2)) (q (w 0x11ac4a584390436 0x1e541f5840108c6 0x1aa261dc89711b2 0x30ec61ec7df1146) (w 0x272436286ff04fe 0x30ac1604c3b985a 0x152c03c8c2b8d8e 0x29e460f876714b2))))) (q (q (q (q (w 0x9fc44f8a031876 0xa7c24f8c2d1392 0x2f8450e86770d6a 0x1dc44f3876d14e2) (w 0x30cc359876f0f1a 0x129c500489f9756 0x2cfe59f8c1097c3 0x1bf437f876113e9)) (q (w 0x30b623e8596983f 0x2772619c10d1281 0x2c8c46b4c3b8556 0x166a620c599187f) (w 0x1e5c621c8db16c6 0x44c30583f7188b 0x31260898c42988f 0x1f2e3e687cb0009))) (q (q (w 0x1e4c37e8b3f13f5 0x1ad43598c471892 0x1db4155860b0cee 0x13023e6c7711876) (w 0x1e3259fc59917de 0xcbc26682b30776 0x17c13a87610ebe 0x9dc3588a80899b)) (q (w 0x1e4c1ca86fd0dfe 0x1f6c3f088d7107e 0x182c2cd887d1102 0x9fc3b68a8097df) (w 0x13345f78a88988f 0x1e4c2d086fd08ee 0x1f6c3f088d71102 0x311c1ca883b107e)))) (q (q (q (w 0x1ad435984a7143e 0x19dc3058b8507ee 0x2b4c3b38a88899b 0x1db45e98a81065e) (w 0x296c623878d0a6a 0x19b423a85e7096a 0x164435a86b300be 0x1f3408984cd0c16)) (q (w 0x21ea41dc89f1756 0x1b1c2cc82c11722 0x1db45514b9188fa 0xa7c53380791722) (w 0x30c25e9c60b0226 0x1bf423387930436 0xcbc157876107ae 0xcdc1594bef866e))) (q (q (w 0x11ac618c4670776 0x286c4a4838304ba 0x9d4039807911f6 0x288c5c88a1a9893) (w 0x2fbc1dd82b29723 0xcbc2314c4b84ea 0x11f44a44c4d866e 0x86c12e8b2912a2)) (q (w 0x11ac2a585170b1a 0x313e33687670ec2 0x13c437c858d0ebd 0x313c1bc838305f6) (w 0x313415983a70866 0x2e44625878d0b52 0x9d4336876d1892 0x1ad4359805f053e)))))) (q (q (q (q (q (w 0x10041fb83eb0716 0x133433b860b170a 0x227c5d587cd0226 0xe52624c83b095a) (w 0x11ac5c84c4b9072 0x30c450d4b918eda 0x86c1a286c91722 0x9d40be82bd0582)) (q (w 0xcbc2334b91853e 0x2fec52f4c31866e 0xeec235876d068a 0x23ec12e8c310566) (w 0x1cc03c8a1b1292 0x1f643ff881f1722 0x9d46248bd31896 0xfdc1f5805f053e))) (q (q (w 0x19dc3058b850802 0x2eac3e68113099a 0x2b240be4b91913e 0x25cc11386511593) (w 0xe9c52f843900f2 0xeec3c6876d0b52 0x157c3588aa297a7 0x1e4c34184770dfa)) (q (w 0x21ec46988950b42 0x1ffc40087d90fb6 0x182c03c8bef02fa 0xacc6268c310436) (w 0x1db452f8a2317a6 0x20ec5c8827704fe 0x2e141f583f7099a 0x1ad4359805f04ea)))) (q (q (q (w 0xe2c3e6860b0cee 0x133644f8bab0226 0x275c25f854b0ebd 0x1e4c37e86ff0d46) (w 0x1f643ed886111ae 0x11f42cc887b10fa 0x1a0a41dc76d139e 0xe0c2a588f3047a)) (q (w 0x1bf44e087610ebe 0x235c3cb879307ee 0x21f43ec87db1126 0x2b4c2cc89d710f6) (w 0x2e46089860b08fa 0x20ec5c8876d139d 0x13344e584a7138e 0x1ad4359849f0226))) (q (q (w 0x227c3e6860b0cee 0x145c39144cd9756 0x131241dc7610ece 0x1f5c4304b918d8e) (w 0x1e43638bd3898a 0x30c60d0821497df 0x1e4c60f83450585 0x1f643f088d3104a)) (q (w 0x11f4262886110ce 0x26f44f680790d8e 0xa7c24f87710eda 0x182c33b86b50d66) (w 0x13345d5889f0f9a 0x2d1c25389e88f9b 0x129c502489f8ee2 0x13343e6889e968f))))) (q (q (q (q (w 0x1f36328896e899b 0x27b444fc0791721 0x1e5c1fb89bd13ca 0x1f643ed886111ae) (w 0x2e462cb887b10fa 0x307e4f2847d13d9 0x44c624c3f71709 0x282423e8a00989b)) (q (w 0x31462858792989f 0x307a629c54b0ec5 0x182c626876d0ee2 0x11f44e74c55894e) (w 0x315e62782ab138e 0x208262cc56111e9 0x1f8c4134ac5958a 0x315424f8b90904f))) (q (q (w 0x19dc305876d094e 0x1dc43058c4d1876 0x1a9c36389bc9723 0x2e465c88baa9877) (w 0x44c4f28c3b13d9 0x1f6c43e88a10b32 0x27d261dc79311ae 0x27b44ef86ff0f6a)) (q (w 0x299c60689d698ab 0x286c60689c098b7 0x316e37f8c5b0f6a 0x1ed426286c91545) (w 0x273c52f8a2300f2 0x1f7c43088a318b6 0x168443d887f0fb2 0x1f7e61d8c550226)))) (q (q (q (w 0x1f7a61dc6c90989 0xaac253849f0eda 0x1f6443d859a8fbf 0x1b24263886118b7) (w 0x1bfc52f80790abe 0x11f45334c5d8c16 0x131a62ecc5d1546 0x1e462fc55f0d92)) (q (w 0x310e621879298c3 0x44c60187b518ba 0x1db43058c1f18ae 0x129c33b849f0fbe) (w 0x6840f147df8c16 0x3176089859a98af 0x2102631c1a105f5 0x304456747e38fc6))) (q (q (w 0x27ec2cd87b510fa 0x182c33b8113159f 0x1f6443084be98cb 0x27d446986c30abe) (w 0x315460f87b50f26 0x27944f68c5593be 0x127c3ef876d18ca 0x1f7e30584a70cee)) (q (w 0x31563058c5513c9 0x13345d58b910fbd 0x2e461dd89dc8fbf 0x312a632cbdd0d05) (w 0x31344de4c678226 0x157c25f4c699382 0x20b641682e898d7 0x13a2636c6c71545)))))))) (q (q (q (q (q (q (q (w 0x100c17d486f90de 0x1e4c56d886098df 0x157c37f847d097e 0x25444ac89490d86) (w 0x102417d4c718c16 0x1dc43ef4c738832 0x31d65e3879c8fbf 0x225c460c8c31181)) (q (w 0x31e6341874d18ef 0x31ee23e86c3097d 0x1ffa63ec06302f9 0x218263fc83911aa) (w 0xd745fd4c8195ae 0x32163ec8c4a9907 0x207a643c17d0ffe 0xbc0504c8995ae))) (q (q (w 0x2c0e5818c4a9917 0x2192646c1130729 0x323e40188659186 0x5da619c1131865) (w 0x113a648cc7b191e 0x1d44794c93909a 0x2b1c3414c9580f2 0xeec5004c9782fa)) (q (w 0x326e1da83a69933 0x9fc64ecc85103d 0x328658787fe993f 0x1f163e387c50009) (w 0x44c3e3c27f190d 0x1e43b68b39154e 0x285415589db190f 0x129c5358677047e)))) (q (q (q (w 0x89c21c897e9947 0x1e3464385a9074e 0x1acc15583bb13b6 0x1ed42538a6b0cee) (w 0x28545608ca3145e 0x2ce413f8aa6945f 0x20941608c878eda 0x1e462f88670fc2)) (q (w 0x285415589db0d92 0x1f7c3b58a6b145e 0x19dc14f849f094e 0x230c41147df9756) (w 0x2a32517c8031047 0x1f8c6464ca38fbe 0x1bfc3c988dd194b 0x9fc50f87b51512))) (q (q (w 0x27a44e58a81189a 0x1db43b8860b0556 0x32840bb4ca7940a 0x32842cd4ca98b36) (w 0x32b61378c8c9957 0x2eaa657c6470cf9 0x328c26687df194e 0x200646588008fbf)) (q (w 0x329e0bb8ca3909a 0x1dac3ef4cb1889e 0x308613a8c208fbf 0x319e13f87d918cd) (w 0x287c659c3bb1409 0x32de3b78a02996b 0x5ea615c27f1855 0x1e40bd4cb99946))))) (q (q (q (q (w 0x32f63b68a709977 0x5f265fc781074d 0x9fc65e4cc1821e 0x219c3f088250582) (w 0x1e424f8c5f0d92 0x30ac53847e194b2 0x127c3b1876d0a96 0x1b1c1604c2b94b2)) (q (w 0x109465f4c5f84fe 0x212c0bd844b0286 0x1e5446987d90ffe 0x28741fb80790dfa) (w 0x317c65e4cc38f6a 0x114442687db1042 0x280c6618c2b068a 0x1ed450e823f07ee))) (q (q (w 0xa7c03c87e114f2 0x2eac33b86b50d66 0x29f4266877113ce 0x29b42538a590ed6) (w 0x1dbc3ef8c370fbe 0x1f6e0cf81e0899b 0xe4a3efc0b101d5 0x5ea3ecc7d91072)) (q (w 0xdec07547e1991e 0x20e613b83909043 0x317a5d5c02b0031 0x30a462f4c2b80f2) (w 0x3f261bc079113e 0x330e0928cbd833e 0x33164fd82ab1381 0xe4a663cc2f1139)))) (q (q (q (w 0x2cc2c54cc9907e 0x332e12b80e501da 0x27a258bcb170d05 0x174c5024ccd8ba6) (w 0x33463b58a8c999f 0x2f2c59f860d12b9 0x64c2af806301fe 0x1ed422d8ac1032e)) (q (w 0x317c07f8ba2967f 0x22544128c4b0d02 0x2184465889b11aa 0x11f425f886310ce) (w 0x95c4ae48678d8e 0x2e8e07f81170326 0x1bf444d88a50d5d 0xd142ce87631102))) (q (q (w 0x312c46a881f057e 0x152c2b0890d1746 0x1b1c59f87c110ce 0x2a9c3238c8708fa) (w 0x16bc53e8a6b13b6 0x56c65f876b0eda 0x127c13a829f0ba6 0x1ad4359805f08ea)) (q (w 0xaac59c86770cda 0x1102433c4cd0782 0x320a440c19f034a 0x3342486cc7b1852) (w 0x174c668486790ce 0xf0435988670f1a 0x129c6684867899a 0x2e8e3b58abc967f)))))) (q (q (q (q (q (w 0x219e3b78b3f10cd 0x2804508855f1219 0x68c0f0490d9412 0x312e3b58a14967f) (w 0x90c0c9486790ce 0x45c5c24c879796 0x64a669c40119a3 0x2efa66ac0ff0436)) (q (w 0x251420081171882 0x182c3b7876d1806 0xfdc1168c1a977f 0x28142af8be09883) (w 0x234c46a88930cf2 0x1ed46088a110f26 0x182c3288c4113f6 0x64c0aa8a049823))) (q (q (w 0x27ec567824d01fe 0x182c3bf87810eda 0x1682567c76f1406 0x321c43e8943022e) (w 0x129c0aa88cb189e 0xfdc3cb8a0511ae 0x182c6088967159e 0x17c23a82751406)) (q (w 0x1db443384cd0cee 0x16863bf87810ede 0x80c0c980ff0b35 0x16bc668894c959f) (w 0x235c465887d159e 0x21f61fb860b0f2e 0x252c30982391791 0x1094643887d07ee)))) (q (q (q (w 0x2efc2538a1e90fb 0x321c3b7887d143a 0x10e423a87810efe 0xe4243ec153197e) (w 0x2df44a64acf982a 0x224c33e821b0442 0x1e4c52d88d311aa 0x9fc54486ff15a6)) (q (w 0x29b450f8a810f6a 0x56c32884751882 0x234c3058a6c91a7 0x2eac0f248d382b6) (w 0x11041f383e301fa 0x2f2c0c9819504b2 0x17f430586131296 0x10041108c1a96fb))) (q (q (w 0x252c22d8bcc9757 0x300c2cb4bbf943a 0x235407e887b15aa 0x19f4220889307ce) (w 0x64c0ca821b04b2 0x129c4a6487b9796 0x21ec4a287b518e2 0x2df46208bab177e)) (q (w 0x1db423a849f197e 0x19443bf87810ede 0x56c46989ca95ab 0x1e043b7876d15aa) (w 0x1bfc3c948d38efe 0x2df60ad896e95ab 0x24e420081171719 0x2e1243dc60b10f6))))) (q (q (q (q (w 0x21ec1fb8c1b19aa 0x21ee4b9827f0c16 0x21ec32385af12dd 0x25b44b18b7d197e) (w 0xaac157887d11a6 0x1dbc3c0877f0b42 0x17c23a82750eda 0x168643384cd0cee)) (q (w 0x29dc54385db0b5d 0x1c0c1ff879490f7 0x13a4582888c90fb 0x10861f28420911b) (w 0x662469c339019d 0x2c162f183d50136 0x2ed25bec35b08a1 0x8e460d4bb587ee))) (q (q (w 0x321c323894107f6 0x19f25dfc1550b5e 0x19441168bcb97e2 0x1db460f8bbf12ca) (w 0x17c23a8275079a 0x2efe2e987710c16 0x2efc3b68c5513d9 0x279a5dfc771093e)) (q (w 0x1dc45df8bcd8ede 0x219c2668677094e 0x16844f44bbf8b42 0x103463745a1977e) (w 0x16863b885a0977f 0x2d745448ad31501 0xf54667878c9823 0x1acc02f82750566)))) (q (q (q (w 0x272a620c5a1099a 0x174c4f48c11188e 0x30745368c118c16 0x12d427b84eb0a6a) (w 0x1db43b885d30bc6 0xaac1e0876f0f1a 0x1ad4359805f08ea 0x1684433878f099a)) (q (w 0x29c45da8a78988f 0x2ec43b68a1d1076 0x29b42e9878d07a6 0x1dbc3c78171053e) (w 0x30425d8c76f1392 0x14d43b3876d0ee2 0x11d42e985e3096a 0x286c6008a2a9823))) (q (q (w 0x2772600c9df1446 0x26fc3058c01121a 0x1db441d8b9d094e 0x30443c6877107a6) (w 0x2ec43c7849f053e 0xbd419782a700be 0x16846238c4105d6 0x1acc35a8677099a)) (q (w 0x11f461b42a790ce 0x168632f8694899b 0x19de1fd823108a1 0xe9a41dc61719a5) (w 0xe52433c3c102a6 0x210646e88551082 0x1d82486cc3f0f2d 0x5f25cec7670a2e))))))) (q (q (q (q (q (q (w 0x1e436482c3145e 0x300603c82c29763 0x4344a14c118d92 0x310630b8c44986f) (w 0x5d245dc8bb0e95 0xbb42204c459942 0x1b4435d4c4785d6 0x24003816c98ab)) (q (w 0x434622859c98df 0x2e244504c45843a 0x31c635787951713 0x16b2643c65d0b59) (w 0x5842d84cd18cb2 0x335623e859c99a7 0x23ea66bc16114a5 0xbea66cc07900e6))) (q (q (w 0x11aa66dc4050826 0x17c1d44cdd84c2 0x14fc39a4cdf80ba 0x338e46588be99c3) (w 0x65a672c3370569 0x337c6724ce780a6 0x56c2d883a9074e 0x33a6200839699cb)) (q (w 0x10dc66d4ceb822e 0x304a676c46908d6 0xde41b682fb19b6 0x15dc34e4c1399da) (w 0x232c4504cef8c66 0x11ac1bc8afc9143 0x197c34d48cb88ca 0x33ce0ad896899e3)))) (q (q (q (w 0x197434d4ce599ca 0x18d434e4cf58ae2 0x1964312869699ef 0x33ee0488bce99f3) (w 0x1afa67ec6ff0f29 0x1bfc6384cff893e 0x2e243cd4c7188fa 0x20f46754d018d5e)) (q (w 0x16c435983a89a07 0x228a683c15b1a0b 0xb40c948a39186 0x1b5c3c64d09832e) (w 0x218a686c7b31a17 0x13243a6886399c6 0x11a2671c0770ac6 0xddc57e4d0f865e))) (q (q (w 0xd0a688c46508d6 0xde417d4343818e 0x11942358433086e 0x345615783a49a27) (w 0xfa268bc43305f5 0x17042d74d198342 0xb4017839a9a37 0x2d461988b509a3b)) (q (w 0x1d3268fc0550d75 0x1e4a690c79315e2 0x158c2644d23987e 0x349e28b869c9a4b) (w 0x34a637185830ecd 0x34823eac7d50009 0x1b3c35d4d2b8ac6 0x34be03b84c89a5b))))) (q (q (q (q (w 0xe92698c36d177d 0xea2687c4371a1e 0x10dc5df4d338562 0x86269ac46b08d2) (w 0x30c0764d37818e 0x34ee30b87969a73 0xea269ec33b0749 0x131a69fc3a7066e)) (q (w 0x12ac2704d4190c6 0xd741ad89089a87 0x214e42a88529a8b 0x8626a3c42f0899) (w 0xce621f83ab0672 0x1d326a4c32f0755 0x16240774d4b8ac6 0x23ac1af89329a9b))) (q (q (w 0x2a8c1af89029a9f 0x95457e84689aa3 0x105420382fa9aa7 0xbac17984229aab) (w 0x10dc6a484688847 0x205642a88149a93 0x254a6abc5dd1661 0x344a6accab107f6)) (q (w 0x11aa698cd351a62 0xa6a69ac40d06f2 0x2b8a6adc035062a 0x15c4694ae38a8e) (w 0x234e1398d5a80af 0x1cca39bc6fb0e6d 0x11d425c47338df6 0x12de23a84b68973)))) (q (q (q (w 0x125a25ac4750969 0x11cc24e449788e6 0x12662398498893b 0x2bb224dc4730935) (w 0x9d41594aed8b92 0xade13a82b68567 0x1cd215ac2750569 0x1be439047358df6)) (q (w 0x1c7e37c871e8e43 0xa6a391c6f90e45 0x9cc14b429b84e6 0xa76139829c852f) (w 0x237a14cc2730531 0x9cc5a848df8df6 0x338637d8ce096a3 0x1c2a6abc7b31aad))) (q (q (w 0x1bd4384470b8dea 0xa8e13882a28e13 0x121a244c46f0911 0x11c4250448788de) (w 0x121623784848943 0xa1a396c6f70e59 0xf145bd428784de 0x356e2e78b4c96f7)) (q (w 0x2dda630c5bf18c1 0x9446884b7788e6 0x31c63618c709a23 0x2eaa266c5bd0999) (w 0xd7c6714bab8c26 0x1f463e8800499c7 0x123e4c7c90009 0x1f7401440058f9e)))))) (q (q (q (q (q (w 0x1f3e41482e88053 0xba23eec82b05d1 0x210c1f042e9905e 0x20a643584e887c3) (w 0x13a2415c86d09d1 0x21cc274482f90e2 0x13a643a84e89087 0x204a2f9c8850be5)) (q (w 0x23842f9481391c2 0xf8646a83e08be7 0xa23f7c8c30fdd 0x226c40240299186) (w 0x204642a8810900b 0x1f3a3f8c8550fe1 0x233441447cf919a 0x1f2646787c89053))) (q (q (w 0x20aa3eec8cf0fb9 0x232440b482b919e 0x2076464881c902f 0x217242ac8c910b1) (w 0x232445448599192 0x1645a800490bb 0x20ba174c8b505d1 0x223c3f3482f916a)) (q (w 0x21ae447888a8fcf 0x210a3e8c88f0fa1 0x211c4054843911e 0x1fb642387ec9017) (w 0x62423ca4b0031 0x11cc00c44f389e6 0x21b6524801888e7 0x62236c46d0031)))) (q (q (q (w 0x13b400c447588ea 0x13e627c801889db 0x62438c9c50031 0x28cc00c48739486) (w 0x221651b801890eb 0x62445ca190031 0x293c00c488f94ae 0x22a651d80189137)) (q (w 0x6245ac9ff0031 0x248400c48c3948e 0x233651f80189193 0x62467c9e30031) (w 0x5c27e4019928e 0x23564c984fc802f 0x13f2006c00d09f9 0x26bc46a40138026))) (q (q (w 0x211e4d7884689fb 0x11b2436c9ad10d9 0x260c438446d9322 0x21ce4d3887290e3) (w 0x221243ac99710e9 0x263c44548859336 0x223e4dd888e9117 0x22a244dc9b31135)) (q (w 0x262c45a48d5933e 0x230e4d588c2916b 0x2332464c9151191 0x261c46748cd9346) (w 0x6649e8018919f 0xe52470c6c919c5 0x9fc357492184fe 0xfd41fb895c927b))))) (q (q (q (q (w 0x260e017829a928f 0x294a4c8cb531781 0x2ae40068013002e 0x55c0a684729327) (w 0x27163ec884a935b 0x278e08b83f508a2 0x9fc37f8bbb0f29 0x1c3c2be875e93ff)) (q (w 0xb6c186829c9433 0xd8437f8d4a9467 0x160c37684e0946f 0x26b423a84de9477) (w 0x25024d6c14d02ae 0x1a4a51fc3f707f6 0x5344674a438ae2 0xaac35c4a4782ae))) (q (q (w 0x292e5f3874c9493 0xd7c0398565058a 0x295e61e883c949f 0x11941b583771a2d) (w 0x10dc2344bbb88d6 0x2eec6aa836b17cf 0x338e2dd8a7a987b 0x306268bc3eb13fd)) (q (w 0x352e11f8c198b7e 0x33f26aec1430b61 0x234c0f34d5f95b6 0x2b5c35448d38736) (w 0x358e08685989ac3 0x2ca26b2c55f0991 0x35a63068d67821a 0x5f46b5cca10b31)))) (q (q (q (w 0x35be306810d1adb 0x5f2632cc650991 0xdac17d4d719956 0x18f40f14d7386ee) (w 0x154c2ad84e89aeb 0x426084817c9aef 0x1a02325c64b0cf9 0x11426bcc74b0f46)) (q (w 0x1bdc3a34d7b86ba 0x9bc15f4d7d8dea 0x198c5f94d7f84e2 0x36060af80fc97e7) (w 0x36160918d83833e 0x26dc55c8d731215 0x22744638d789b0f 0x52400287f69af3))) (q (q (w 0x444081804b000b 0x201c0be817b0586 0x166a3fbc8271afe 0x36262dd860d021a) (w 0x59c6c5c439074d 0x284c4be83af1b1b 0x1f526c8c2271b1f 0x1fdc0888103028e)) (q (w 0x364e403817d02f6 0x19f26cac6c51549 0x36662ff8d978c92 0x5da325c5ff0c95) (w 0x224a6cdc103028a 0x367e33e8d9d98b6 0x1f2a6d0c7250e95 0x364c03780671b36))))))))) (q (q (q (q (q (q (q (q (w 0x16ec325886f1aee 0x364e2ad8553100e 0x365a6d1c4a7155d 0xc3414d46038c06) (w 0x369643184c89b2f 0x369e33286631325 0x3400980171115 0x1e423e84c89b53)) (q (w 0x2b404680ee9b57 0x34e60408d389b5b 0x1a0a6d7c3af074d 0x51c0bd4db18ab6) (w 0x1aa44d24db380ce 0x364451646a984de 0x2cae0b28b2a9b23 0x1a0a6dac6ff0d4d))) (q (q (w 0x1e5455d4db78c16 0x33f45384db98dea 0x1eec2354dbb94fa 0x147c01b84989b7b) (w 0x147e0b28b4c806f 0x294a5a6c6650b65 0x36f26dfcdad1a72 0x103c12e8a13075e)) (q (w 0x235c5918d8912b6 0xd1439c866d0f26 0xd74516835f1216 0x2a9437f8ac30c16) (w 0x2a2a6c4c7771586 0x29ea6dec6511b1e 0x36266c48dc18efa 0x2b0a6c8c23f1b21)))) (q (q (q (w 0x1e8c2274dc395aa 0x19f46c98d8f145a 0x214c46088990e8e 0x370c46e88d911b6) (w 0x26d42dd8d9118f2 0x1bfc5458a51156e 0x5945294c799586 0x5a466b4d9382be)) (q (w 0x365463c8dc099af 0x31e66c48777154a 0x31e46c4c60b1b81 0x165a63cc7771586) (w 0x1f3c41a4dc388de 0x9c357436586ca 0x1f3e4148876804f 0x129c2d645678ace))) (q (q (w 0x21de2e185ae906b 0x227a1a1c43f0685 0x1e4a6e2c47108de 0x9bc1604dc78dea) (w 0xc043ce4dc984e2 0x120e24187d69b97 0x5f26e6c3ef0f2d 0x12126e7c06f0222)) (q (w 0x6740fb44858a02 0x9e14080269ba3 0x131a140c4a70d6d 0xc043ca4dd380f2) (w 0x10a422543018e0e 0x375e01e84729bab 0x37426ecc07902f9 0xabc1d64325864a))))) (q (q (q (q (w 0x376e081859a9ba3 0x21ca6eec6510cf9 0x377e00680170026 0x2c7a182c3051b95) (w 0x28bc1624dcb8b86 0x375a6f1c17d1bc3 0x59c1d64dd784e6 0xeb402f85b49bcb)) (q (w 0x37a632385b29bcf 0x37a26d4ca291b51 0x113a6f4c143093e 0x1fd40a44deb8856) (w 0x113c6e68329105a 0x12c6e38d7f10a6 0x5f407988270586 0x1a9a3fac80702f6))) (q (q (w 0x15d40754dc78dea 0x12b42a44ded8192 0x199406485750e5e 0x50c14f83ac9bdf) (w 0x37ce00b84749be3 0x1c22282c5050f25 0x5ea6fac843115e 0xfbc6ea4df7958e)) (q (w 0xd1c1a888309bab 0x37ee15786b89bf3 0x4c46a4dfd8e62 0x37fe5438017001a) (w 0x1322700c43708c5 0x37c41604bdd97ba 0x380e39687a49be3 0x318a702c2451b7d)))) (q (q (q (w 0x36fc10a837b06de 0x1cc4858587048a 0x25f43fa8d8502ce 0x2b6c5458ab9136e) (w 0x113c21283f91126 0x214c22883fb12b6 0xdec6314e07913a 0x26dc1228dbf042a)) (q (w 0x37545a04c639572 0x224c42984831b7f 0x301c3c94e09913a 0x1a0c2b387050a02) (w 0x29a443b8a7b1c12 0x301e5288ab7136a 0x227423d88531b7d 0x1924326868318ca))) (q (q (w 0x37345e38dd488f7 0x1e42ab847a9b7f 0xd1c1a88c071682 0x294455b89b506b6) (w 0x192432686471b7e 0x38265e882c288f7 0x10b41508e0b889e 0x1e5c3e583f91682)) (q (w 0x35c446e81030222 0x21bc2b380730fee 0x10b460342a19b7e 0x212c228844f07f2) (w 0x29ec150855d0906 0x29a470388770d06 0x2afc5288ab7136a 0x11ec324864d0c8e)))))) (q (q (q (q (q (w 0x284c328897d02ce 0x17ac2d742a19516 0x59c15084bb0efa 0x5c4323865112fa) (w 0xa865098a8b0cda 0x14c42c38dd314d1 0x1c9439687650a5a 0x242c41987a51172)) (q (w 0xd141ad8347088a 0xfe455f8ab7136a 0x294c09981dc888b 0x2cc07380c30416) (w 0x381c2c382451b4e 0x1e40398a691216 0x25f43fa8d8500c6 0x1bf4222844f085e))) (q (q (w 0x2ba45ed895b0f26 0xfec1fc885315b6 0x224c448889507d6 0xa8433e8c1b113a) (w 0x284c6c487bf1b7e 0x31e455f8a8b0cda 0xa865168aa50f1e 0x25f4222c1670b69)) (q (w 0x11ee25386470ca2 0xd6c3b485871215 0x146c0f347f5868a 0x318c12284dd1b4e) (w 0x4cc4858587015a 0xaf4529806300e6 0xeb414f82af0562 0x10bc4be81671b0a)))) (q (q (q (w 0x256c3fa844f084a 0xfac1fd86fd0d46 0x2b6c3cb87bf0f26 0x22744498853104e) (w 0x19b4509847b0cfa 0x129c3608a2d0f1e 0x1b1c5348d89155e 0x2afc54582a1154a)) (q (w 0x335c2d742a198f2 0x1fd60b485b088f7 0x16ec6e047f78952 0x214c22542a18542) (w 0x301e2568aae9173 0x380a631c29f0581 0x20ac5a088b30852 0xa861508af89b7f))) (q (q (w 0x3706400884d0895 0x1e92701cca302f9 0x2cbc3d24e0795d2 0x264a706c44f165f) (w 0x25f2707c63d0c56 0x21942644e1182ce 0x32241604e139006 0x36f66de82a09c2b)) (q (w 0xe6c1d4827718c5 0x5f40bd80ff0286 0x22741f58807104e 0xebc6c4867d1836) (w 0xa846de8a1318c7 0x1e455286c70b7e 0x1a9a70bcaf914d2 0x9442334b899712))))) (q (q (q (q (w 0x36245e54e198706 0xe6a70dc7af1586 0x12745df803b007a 0x1da43b3851d0e62) (w 0x129c26e84771c36 0x29ec55c89b70db2 0x29ec2dd83af155e 0xe0c0318a130efa)) (q (w 0x2afc039890b0b0e 0x318e6318af8807b 0x2b6c3c986a10b2d 0x362433e8893161e) (w 0xf46318af70b76 0x284c3be8a7b0b76 0x170c41a403d954a 0x31e401e8a8a906b))) (q (q (w 0xf66de8e170542 0xa86306810d1b3d 0x2bde36c84a709c1 0x318e2b685791325) (w 0xf263cc0ad01d5 0x212a01eca8b1b22 0x19444bf4d898fae 0x32e60a18cb89b23)) (q (w 0x1f2a6dece03089d 0x36ce6d98d9b1b9e 0x9ec1fc87071a01 0x5ec65085969c2f) (w 0x386e3288c1a9943 0x387630983fb1791 0x210a611cc230895 0x21ba70fc64d0c92)))) (q (q (q (w 0x111a710c64d0c92 0x32243554e2397a2 0x2242644c26f1b92 0x127c6ae4dc99c0e) (w 0x31b63648c6c9abb 0x162a517ca2f02f5 0x182c33e4e258a6a 0xde41b682fa9c4f)) (q (w 0x5f456386809c53 0x38b625985b09c57 0x2f2e23e860b1795 0x19e2717c8930cf5) (w 0x182c3eb4bdd97ba 0x38ce1c1846a9c63 0x37ce25184a91be5 0x226a71ac36f01d5))) (q (q (w 0x38de55a80170026 0x38e62bd848f09c5 0xfe43818c7508a1 0x38ee0d181dc98eb) (w 0x16ca71ecbc708a1 0x19942d64e3f894e 0x2042704e418946 0x2d3c24e84de9c87)) (q (w 0x1adc19d82b29c8b 0x20046494e478d76 0x38e60468e389927 0x3926040858709c1) (w 0x392e270803109b1 0x3832726c49d09b1 0x16ca727c42f0ca2 0xf2728c4a902d2))))))) (q (q (q (q (q (q (w 0x2cc0f3403d8ee2 0xdbc06380ea9ca7 0x2b4e3058ad29cab 0x153425f852f0d01) (w 0x39661a68dea9caf 0x16b272dc5bf14d1 0xac0754e5d893e 0xd5c2284e5f81da)) (q (w 0x193e32786809cc3 0x1e52731c2a50749 0x16ac25a4e6587ee 0x6e2733c05d0a7a) (w 0x13bc3204e6981f6 0x1ed43c646418c8a 0x2cc2735c6e90c8b 0x158434045d98bb2))) (q (q (w 0x15ac34d4b31847a 0x84c19e80ce9cdb 0x39be27a865b042a 0x662738c53d0971) (w 0x27a739c091025a 0x39d60cb813f001e 0x101c6aa8e2917cd 0x34146724e779a26)) (q (w 0x235c591859e9cf3 0x369451b4e7b8f3a 0x2d8c2cf4da58ac6 0x39fe35388a51cfb) (w 0x12da740c15b0325 0x16c432e8e8380aa 0x14c68f4e858b5e 0x3a1e38786b09a3f)))) (q (q (q (w 0xe5a744c70f0ed1 0x2b7433f4e8b8fc6 0xea402981949d1b 0x1bfc5c4879c9d1f) (w 0x56c2d74e9187ee 0x2eae3288baa9d27 0x66273bc7af1ced 0x18346cf4e958112)) (q (w 0xd846a34e97822e 0x3a660ad85b09a8f 0x12da74dc5650e99 0x16c42d78e9d8a7a) (w 0x1d2c63b86829d3f 0x64c02881989d43 0x1f1442b84869d47 0x215e602879c890f))) (q (q (w 0x1ae2602c41308c1 0x63a752c6b7054e 0x389a753c1270112 0xcfc69e4e278b76) (w 0x358e23e8d629a7b 0x3aa62028d731871 0x179a755c6d11d49 0x11aa2f3c78d0ede)) (q (w 0x1362756c25d1ae6 0x3442757c5cf094e 0x35cc2304ea99d52 0x1d46924eb184a2) (w 0x3ad62c187689d67 0x358a61ec2691879 0x3ade30b8d638b7a 0x16e475cc47d0b31))))) (q (q (q (q (w 0x80410381de9d77 0xfe418284508403 0xc162c1869a840f 0x11ac23283e716a1) (w 0x3af61fb89fe96a3 0x35ba75fc7b70d2d 0x35ac0bb4d6f8466 0x2f3e0478bce9d83)) (q (w 0x3b0e37786df096d 0x370a762c80702ed 0x8ac5d34dc38c16 0x3b2607d816a9d8f) (w 0x3b2e2c185c90d25 0x3b3609a84910b49 0x3b3e3d685890d31 0x3b461fd86171791))) (q (q (w 0x1a52769c0b915cd 0xe4a76ac65d0ad6 0x105c3d04ed7822e 0x3b6e12681929db3) (w 0xe6a76ec09b0329 0x392c7264b5196a2 0x160c2e487131c9b 0x1f8c1c94edf9d6a)) (q (w 0x2fde2378bf69dc3 0x229a771c5730d35 0x3b9e1ca8ee58fc6 0x3ba62d7853d0b61) (w 0x2e6a775c5c50b5d 0x16043b44eed8496 0x2c9e2e58b269ddf 0x3bc61e982590325)))) (q (q (q (w 0x113a779c22d0cf9 0x1edc3c64ef586b6 0x1a6277bc5e107a6 0x9fc7734ef984c2) (w 0x16b402e85ae9dcf 0x11c42dc8c6a9df7 0x173c2d8447188de 0x5942da4c6b80b6)) (q (w 0x16c2e585b09dfb 0x16c277fc4b30d76 0x347c7224f0180b6 0x1b74255876f0eda) (w 0x92434b4f03800e 0x11bc089859c9e0b 0x3c2603a817a9e0f 0x2fe21280bf0431))) (q (q (w 0x19f2257c4af0b69 0x152c33c4f0b8436 0x3c3e113867c9e1b 0x2caa693cd270f41) (w 0x15dc34a4f118cbe 0x3c56112844a9e27 0x3c5e0a7811f01f9 0x136a78cc6590bf5)) (q (w 0x129c35e4f1b8122 0x1a5278fc6e11e3b 0x1d2a790c6350492 0xfdc1c84f2386ba) (w 0x391c63586ba9e4b 0x1e92635c6dd094e 0x2cc0774b07960e 0x772794c5811e4f)))))) (q (q (q (q (q (w 0x8e42254f2b815a 0x3cbe25b85ac9e5b 0x3cc612c812903c1 0x2c7c04d818919c9) (w 0xaac7424f3382b6 0x3cd64fe815b0752 0xb6a79bc58309c5 0x2140cb4f398556)) (q (w 0x3a3a79ec1571e77 0x96c0c94e8f82ae 0x3d063b68a509e7f 0x28e27a1c3c114a1) (w 0x152c34c4f458ba6 0x3d267a189fc9e8f 0xe9a7a5c5f50cd1 0x3d3e4fe8f4d82b6))) (q (q (w 0x26c4498f0d09c5 0x12dc15a8b0f0dde 0x337c1538dc30c16 0x16c452a86470a7a) (w 0x174c0ad876b0b5e 0x29447a7833713fa 0xea451a8a391e92 0x28e47a489fd02b6)) (q (w 0x3d3e3b78a509b87 0x152c10d80ff1615 0x182c2718197032a 0x295432386ef0136) (w 0x1dac2d78b1f19ca 0x28d46e185b91462 0x3d2452885d31e9e 0x27f42378a3902b6)))) (q (q (q (w 0x3ccc79a89c29463 0x29340c98197176a 0x3bdc3d9868d142e 0x29547a08a410f1a) (w 0x28f42f085af0ed6 0xa7c3b889e11462 0x27f41e0815b0752 0x285c7618e78942f)) (q (w 0x16bc2d8865d19be 0x28c451e85e10782 0x285e51c89fd02b6 0x2942518c2ab0751) (w 0xec0ca4a17942e 0x15474c4a3d8062 0x29562778668949b 0x56c58f8a3d0935))) (q (q (w 0x3d3c50b8a451472 0x285e7a289fd0eda 0x65a51cc09b032d 0x96c0c74a3d8436) (w 0x285e50b8a509617 0x3f26e1c81d0545 0x3d0c50b41a7834e 0x6ac1f44a1793fa)) (q (w 0x3cce1fb844a9cf3 0x1364725851d0939 0x12cc0618b2c9e6b 0x4740938884965b) (w 0x18d405981de9e83 0x3d1619a87349e87 0x12e2599c3671665 0x1364271853f00aa))))) (q (q (q (q (w 0xec2d1849c9e93 0x2ff41108c0a8b47 0x182c5704c0b8c1a 0x3d461df8b0c9e9f) (w 0x1f525ebc23f17ad 0x23227a9c1070232 0x24c40068013002e 0x3c663118f189eab)) (q (w 0x38da0dbc3e7036d 0xb5271bcab5001a 0x84a01ac0350056 0x10045c941b7836e) (w 0x158411586809727 0x12b42a285b49eaf 0x25c2f240cf819e 0xb622f2c18f0326))) (q (q (w 0x3d66045828b06e6 0x3d6e0ad85cd0b65 0x26727aec26f1e49 0x56c4c44f5f8ba6) (w 0x9640c98f61933a 0x116c64d89889ec7 0x2ef44c28f610326 0x26e47af8f631276)) (q (w 0x1edc3d583d31342 0x30547ae445b84de 0x10bc3b8898507ee 0x24ea60ac98d045a) (w 0x1dc41218985177a 0x262413783c10326 0x257e7af8c1512be 0x26125dec3c11311)))) (q (q (q (w 0xfd421289891936 0x30564298451089e 0xd7447880951301 0x1dac4dc4c9b86c2) (w 0x257e07f845b12be 0x2692055c5110155 0x237467e85118eda 0x96c49d83fb182a)) (q (w 0x6540c98c9b0436 0x1ea44d889b9177a 0x257c4d085e10f66 0x3d8407f845b131a) (w 0x22ce459872c88b7 0x24ee30983fb1835 0x398a4afcdc102ed 0xd6c6de4bbd886e))) (q (q (w 0x74c0744c1580e6 0x1b5c4d440e981da 0x1bfc56886a883a7 0x341c6724ad1934a) (w 0x2d160b48b449937 0x1aaa683c7711369 0x37061378dbd88fa 0x112a6bfc35f1afd)) (q (w 0x8846cf4f5f843e 0x3d827b1c60d1ec3 0x3d963068f618ca2 0x65a7b3c07302f9) (w 0x1fc5964f69949a 0x3dae2b08682965b 0x1aa64d286ff0d51 0x12d2117c22f02f9)))))))) (q (q (q (q (q (q (q (w 0x26127b6c6b90a7e 0x1c827b7cd071eba 0x36c27b8c5230636 0x37044d24db18c12) (w 0x116c4894f73932a 0x26141378cad072a 0x14dc34e445b9a0e 0x187e281861e9eeb)) (q (w 0x26546e08ee51edd 0x1dbc4cc86c10dd2 0x1dac4dc876d134a 0x3de63638dc09eef) (w 0x2e7e75a8b9f0d39 0x26047bc89950b06 0x26842e5878d077e 0x26242fe860b0dfa))) (q (q (w 0x212c46e87970f2a 0x20f45a987e31146 0x1dbc4cc899d1eba 0x26141fb876d134a) (w 0x1dac4dc8f771a0e 0x23743f18f6e9eef 0x1ecc4d0860b0f2e 0x26644dc83f71eee)) (q (w 0x341c4c2876f0ed6 0x3dde3b789989edf 0x1da410d854b1651 0x1ab41f586fd08d6) (w 0x21fc3f188a3072e 0x11f40898ebb1106 0x268448989950c16 0x174c2e789b9134a)))) (q (q (q (w 0x26643b685b70b96 0xf443b7878d0ed6 0x2614137837f0dd6 0x26343da899d1a0e) (w 0x1e46444f799ede 0x244c4ca847d0d8e 0x1db42e985cf134a 0x26343da899d0f1a)) (q (w 0x32267bc89811ede 0x263464483bb1311 0x32b44c249899ede 0x74c4c44c899a0e) (w 0x1b7c4d441d39eee 0x32b63058b849313 0x26e47b7c6ff1cc9 0x26c43b6876b134a))) (q (q (w 0x2374683898503a6 0x1bbc7b94f778fc6 0x1dbc4cc86c10dce 0x26c43618dc08dcf) (w 0x26543b7899903a6 0x1e343b685cf134a 0x1bfc2884dc1933a 0x26e44d0860b0f26)) (q (w 0x1b9c6e087ab0f6e 0x26640e989b107a2 0x237441e88a30ede 0x14467bb898d0fc6) (w 0x26944dc86c50d51 0x74c4d8876d0ed6 0x14444c0883d1146 0x1dbc22d89988a23))))) (q (q (q (q (w 0x32244cc445b8a22 0x26e2373c5110ede 0x26146e0c76b1eba 0x11aa7aec5111a0e) (w 0xfac1a288f104c6 0x26041c882bf1afe 0x1aa445388271312 0xf4c3b5876d1372)) (q (w 0x74c4d8826f04e2 0x1b042888d07130a 0x9c67ae898d08b6 0x26641388c891225) (w 0x137a138c5110ede 0x1ab404d84a708ee 0x22844c089951352 0x2b4446b86c50d86))) (q (q (w 0x182c4d286ff0f26 0x3bdc4dc89a10eda 0x1b9c48985d30ed6 0x74c4d8899d04de) (w 0x74e138876f1332 0x14440e98dc11319 0x2c7a0e9cd07130a 0x15f43b4426f829e)) (q (w 0x174458f42718e26 0x116e3198d26857f 0xda288c41716b1 0xde0f385a50ef2) (w 0x26d2354ca4d09d9 0x285c48f41d383a6 0x168e28d85a28d5b 0x1ab2373c5c91e21)))) (q (q (q (w 0x174413748f19e0e 0x14463d7851084df 0x3b52489cdc50d59 0x594596491f8b92) (w 0x26162078f309303 0x35ba4c4c25f1e85 0x1b0c51b498d8b76 0x26660078e9e932b)) (q (w 0x39624cec5bf1661 0xebc69849a18452 0x26a63638daa934b 0x393a4d8c2391c39) (w 0x1ec461e49b5845a 0x285e11d8c149373 0x31d251bc2331ad1 0x1b0c6d24ad186b2))) (q (q (w 0xa8611982a0965b 0x292598c7ad1dbd 0x502051c0a3000e 0x26a2052c13b0012) (w 0x1854241413b8b7a 0x120e2dd8a368283 0xa82282c6150a09 0xec72242a18b76)) (q (w 0x26448549a989be 0x21c5294a3793b2 0x3dc2d84c1593b2 0x17fc30484e8987b) (w 0x33645f1892298eb 0x32267b881e697c7 0xa141ca4cd98f42 0x121e0e984869a0f)))))) (q (q (q (q (q (w 0x1aaa693c5850d39 0x377a355c3951dca 0x35844494d319542 0x4fa6b4c6ff1832) (w 0x3a526b7c00f000e 0x47c0c94d7f825a 0x171c5454da5829e 0x29946b988fa9b57)) (q (w 0x28c26e0c55f0aca 0x3dd434b4dc5877a 0x38763c8859a9bbf 0x393e2be86350d31) (w 0x398272cc3f90f2d 0x22ec3d24e618476 0x3a562538cd09177 0x112274fc2530425))) (q (q (w 0x3276ac8dd10a6 0x19f276fc57f0ae6 0x1f12772c6810a06 0x74c3e447c583a6) (w 0x1f560e987d48f93 0x1f423e5c1d30f95 0x74c41847d183a6 0x20ce0e988329063)) (q (w 0x1f72416c1d31059 0x74c17447dd83a6 0x160e9800485d3 0x2d026dfc1d31b7d) (w 0x74c6fc4b4183a6 0xd960e983649bf3 0x3d4a6d9c1d31b65 0x15345a041d383a6)))) (q (q (q (w 0x3c462178f149e0f 0x367a78ac167164d 0xfdc3cb4f318b76 0x36ae6d589349e87) (w 0x36ac2e285db124d 0x1dac7528ab09b57 0x29b42e989249ea7 0x4740938a529ebb)) (q (w 0x7dc02487d49ee3 0x4540de810503ea 0x7d402481f69ee7 0x41c0e9819d0093) (w 0x202c4438f730c3e 0x3b9429684e91052 0x204c37b867d0d02 0x67642888991092))) (q (q (w 0x20c230fc6d30501 0xd5c5a0480b8fa2 0x36ac7ae43578ace 0x3dce1168ace9ebb) (w 0x1dbc7bac76b14f9 0x3de60ad8dc49eef 0x29627b9c42f1ee5 0x127c2538063098a)) (q (w 0x1b7c5ed86bd05b6 0x1a9435183bf0556 0x112c61189c9109a 0x29c47b9827704fe) (w 0x1dbc5018a731d56 0x3ddc21787a50e4a 0x1a8e5ca822d0ca2 0x2b0c36d8cfd157d))))) (q (q (q (q (w 0x1de43ba86b9154a 0x1de45524f778556 0x3ddc4ec827f1ef7 0x3dcc225884b15b6) (w 0x1a8c5578a1314f6 0x10bc3d28725045a 0x56c1d446a38ca2 0x284c49a82ab1ee7)) (q (w 0x305a7bbca8b155e 0x26644614f7d8226 0x174c041809b011e 0x3aac3b58aa69eff) (w 0x3e0e3b68a9c9f03 0x1d0439e86a71f02 0x67417182e51b7e 0x3b9430585950a5a))) (q (q (w 0x2264325867d0d02 0x305c425885115ae 0x1e9437b87250896 0x19443518f7d0d5a) (w 0x2b3a171c42f045a 0xafa39ec9d904fe 0x1d0654582bf82b6 0x24d45098dc50e79)) (q (w 0x1b5435c4dc59efa 0xb946df4f818556 0x182c296855f033a 0x192c33e86811dca) (w 0x2b3c13c88511132 0x3e044ec844b182e 0x1d045348dc5154a 0x2abc509893502b6)))) (q (q (q (w 0x3df435682e31516 0x1bdc392822d0d46 0x676328842f0f4a 0x16e4171c77914f5) (w 0x3dda172c61f14d2 0x2a9439e817116aa 0x1a8e5458aaf05ca 0x1a8c49a8f1f1cb5)) (q (w 0xb94552873d0556 0xb965458aaf1426 0x29ca351c6df1d49 0x1d062dd873d8ede) (w 0x113433f834518a5 0x236c39188531132 0x19a43cb84ef11ba 0x182c2d787c1188e))) (q (q (w 0x3d4c3b58cbf0946 0x1bbc3b68f511352 0x16e47bf8a61032a 0x1dbc4968a7302b6) (w 0x282c54183bf0e82 0x16dc33684430d46 0x1e94392819d05ca 0x7a4217822d0ca2)) (q (w 0x274413f8f82889b 0x2a0413f89ca8d47 0x29c42dc8a5e8e83 0x3a924d4cbc304fe) (w 0x3aac3b789a90dba 0xb942268acf0d46 0x10bc3d28725033a 0x23a20cec22d0ca2))))))) (q (q (q (q (q (q (w 0x8b4217819d1172 0xc5c1868762833b 0x1ec3e287e485cb 0x20c44048324889b) (w 0x1d2a192c7d10f96 0x20c0cb46a38abe 0x3400988cc8fcb 0x13a2404ca95002e)) (q (w 0x336c66e48b98faa 0x2f0e12e84669353 0x79a629c1610b5d 0xb5a0f2c1e503fe) (w 0x271a0ffc2dd005e 0x29ea66ec9c90b7a 0x42c4a54dc58b7a 0x99c2e6869c9e3f))) (q (q (w 0xc6c18c81e69ea7 0x3dfe1d98d3e9eef 0x186e41488870c35 0xc4618c831108cd) (w 0x2e6a14ac2950d61 0xc9c39648298ba2 0x221e1df83a68e5b 0x3b5a5cdcb531dad)) (q (w 0x11e445c4ed787ea 0x22e63058ef288f3 0x12442d2802d09b5 0x2b4e13f8ad29de7) (w 0x3a9267fc29f19fd 0x2a1a3c1c6fb0f06 0x1e0c7c0ca950b96 0x47402e88468f07)))) (q (q (q (w 0x24c40cc8197024e 0xa7c03180790d7e 0x340c5fd82c512ae 0x24f445388a3104e) (w 0x275437f847d04fe 0x2af453b8ab514ca 0x1b0436b86dd0dbe 0x1e343b5876f1a62)) (q (w 0x1dc44f987830eda 0x13dc27886fb068a 0x116422b845509f6 0x116615586be88ab) (w 0x1e0e48383831569 0x1ada423c27f0589 0x241e37d86b900be 0x2ae2498c4b31df9))) (q (q (w 0x3dc0cc445588aa 0x1bfc73f4bfb832e 0x88c0be4e7f8c2e 0x115622a8aaa9dfb) (w 0x2d027c2c11302f1 0x9fc1cc47038e06 0x1e341dd8c209f0f 0x3c0c36e86b91843)) (q (w 0xe927c4caab0df6 0x1a727c5c2c3053e 0x2a543db8f8d84d2 0x1d342fe854b1b82) (w 0x209c56d88c70f26 0xbe44d78345103e 0xbbc36f83890d82 0x1b5c55a86ff05ea))))) (q (q (q (q (w 0x13ec55586d11a62 0x2af47c584f709e2 0xd1450783bb0ed6 0x275403c86c108aa) (w 0x3e3e5328aab0dbe 0x370423282691529 0x1bfc67e874d07d6 0x115417c89af068a)) (q (w 0x209c463881f15b6 0x11541a28f8b1746 0x1b446988ab50d82 0xe2427b84f109f6) (w 0x1e436b82f505de 0x299455586df13aa 0x283c7c787870f16 0x1edc2e58c208f0f))) (q (q (w 0x241c75284b5152a 0x1bec3c386b90d6e 0x3e223c3caab09ee 0x3a9454a87b70bba) (w 0x2aac37d87870dba 0x37042b087828f0f 0xbe653282f9135e 0x13c47aa87871571)) (q (w 0x20223c1c4fb09ee 0x27ca3c3cef71d4a 0x2af41f5877113fe 0xf4c3db876b08ca) (w 0x66401884988f17 0x255c2ed812b0b4a 0x17f4305861314ee 0x13ec69886ff15be)))) (q (q (q (w 0x21ea24cc4f709e2 0x1944305897902aa 0xbe424c8d210c8e 0x2af43c586ff1012) (w 0x34c44ea876b04c6 0x1b0436e8ab50712 0x1e1c36b86d10dbe 0x1bec177834507a6)) (q (w 0x37fc3c1845505ea 0x2aac27884f709f6 0x1dbc55c42f99572 0x2ad43c58aa08933) (w 0x34343b6826713aa 0x2a5477b83d31d86 0x126453b85b91572 0x129c53282f90b6e))) (q (q (w 0x1e0c22a84f7150e 0x12cc54344559556 0xaca22acaab08aa 0x16c4165815b00b6) (w 0x16dc54386bf0d6e 0x2aac3c182f50df6 0x339a159c2f908aa 0xee474042cb80b6)) (q (w 0x53c090819485f3 0x1ae41558a0e88ab 0x126655c86fb0dbe 0x2a543d985890ebd) (w 0xe141c386d71d4a 0x1bec1778ab90932 0xace15986f905ea 0x11d2177c15b032d)))))) (q (q (q (q (q (w 0x95c0c88127023a 0xe1644080fc85eb 0x12d224cc6fb1491 0x113a278c5cb0bba) (w 0x63a27bc42f044a 0xfcc41944fb82aa 0xacc55545db87da 0x1e0e77d8f2e8567)) (q (w 0x1e4a3c3c23f089d 0x1e4162478b8c0a 0x16c4741819090f7 0x17e02f8f009103) (w 0x3132483c38d08a1 0x2ed455049798c16 0xa7c3b5876d157a 0xeec514877113e6))) (q (q (w 0x1d8455a83bf13aa 0x1be637c86fb0566 0x1bec37c86b91555 0x3a9455546f9941e) (w 0x3e04543c6fb135f 0x2a5237cc6f90f1a 0x1bec3db89af935e 0xeec5074adf8df2)) (q (w 0x1bec3d489ae9747 0x126450746fb8df2 0x27fc4ea44999556 0x1be43d98ab50932) (w 0x2a543b889f307ee 0x28a437d8abd150e 0x1db4550449995be 0xefc50744998932)))) (q (q (q (w 0x1bee1da8a0e8df3 0x2ad24d7c2770731 0x1b5c4ea8a6515a6 0x2aac24c86df0dba) (w 0x1dc43b789f314ee 0x31c2507c76b157a 0x255c130846b07d6 0x1bfc35788a31a06)) (q (w 0x299455a827f08fa 0x1b7c36e86d713aa 0x2af424c86c10566 0x1edc3b78a770ed6) (w 0x1dc44f98a0f152a 0x1b4455542b39556 0x12641598aa112af 0x283e08987d88567))) (q (q (w 0x29963538c81097d 0x12644ea86df1555 0x2a1e3b889f294ef 0x126455a86d71555) (w 0x2ad67018450952b 0x2a1a569cc0f0f25 0x29dc54a8aa11d7a 0x16ba159c2b31452)) (q (w 0xacc55e4a7782aa 0xace24c89570ed6 0x255e2288bd10589 0xaca543ccc71831) (w 0x1be41594adf9746 0x3af437d89f28df3 0x126415986d11542 0x1be44ea876b157a))))) (q (q (q (q (w 0xace54a8adf1452 0x12da24cc8531af1 0xacc55546f980b2 0x1bee180880a8567) (w 0x202e23e86050b2d 0xb124eac7d11bf1 0x15a213dc27b06a2 0x57466145698f9e)) (q (w 0x132428486828f9f 0x1f2441b49f38aae 0x28a61b1807100d2 0x122d0c5c90b41) (w 0x1c9c3a54a959bb6 0x1e42644aa18a56 0x2af62c286949557 0x1e5256fc35d0891))) (q (q (w 0x2ed65a08ba387e2 0x3cca5e8ca31096d 0xedc2344c21847e 0x330e30486829903) (w 0x1a6434b85850bd1 0x339e281874c998f 0x370621684291061 0x1692640c4391901)) (q (w 0x18dc76c4e818062 0x16243b24e838f62 0x3b762e88edc9db3 0x28e2780c5551681) (w 0x1f8c76b4f2f8ba2 0x3e065e885b49e67 0x2ae27c4c1190f95 0x222430e42b38566)))) (q (q (q (w 0x139c30e482f905e 0x1c1e38387949573 0xb0416283210545 0x3e3e03982c49f17) (w 0xe627c8c1a10421 0xe627c9c27f07ea 0x1c1a141c3f30506 0x160c26c470787f2)) (q (w 0x1b6426c4f958db2 0x4a420788d29f2f 0x1b8c3b44f99878a 0x370c416470d8e1a) (w 0x3e6612c8f989b87 0xbea7cdc2b10d75 0xea4219843704ea 0x3e2a7cec2b3074e))) (q (q (w 0x14c43a24f9f9036 0xd2441645298a52 0x9e41f983988693 0x3e8606180608a63) (w 0x20b27d1c3b90325 0x21ba7d2c3550696 0xd227d3c6150c0a 0xfc41c8434986a6)) (q (w 0x109c215882c86a7 0x2ae62728ab8884f 0x339a7d4c3c50735 0x2a842f7882f0a1e) (w 0x3eae1ad88ea99cf 0x2dda17dc2b305f5 0xacc57e4b778566 0x30e61598c3895fb)))))))))) (q (q (q (q (w 0x31ca5fac2b317e9 0xacc5df4c738566 0x336e1598cda977f 0x33b260ec2b31839) (w 0xacc4654ced8566 0x269615989a49197 0x3442689c2b31a25 0xacc6a94d118566)) (q (w 0x35561598d549aa7 0x2eea006c2b30019 0xacc6b94bbb8566 0x4e15980129ae7) (w 0x38a200bc2b3002d 0xacc73b4e298566 0x304e1598c129cef 0x3ac26f9c2b31be5))) (q (q (w 0xacc5a84eb18566 0x3aa61598ea896a3 0x3ab24dcc2b31371 0xacc5994ead8566) (w 0x3b7e1598ede9667 0x246a159c2b31351 0x2efc1cd83af078a 0x964133894e9353)) (q (w 0x26963dc89a49f5b 0x1d327d7c00d119d 0x5c45a4fb186ba 0x1cc41a14fb3801a) (w 0x230a1a1c2af06de 0x3ed600680170026 0x5c7d7c0131f5d 0x3ee62038b329f6f)))) (q (q (q (w 0x11ac23284331665 0x35545998be69f77 0x246a5f3cfbb080e 0xfa7dec9dd0226) (w 0xfdc3ce4fbf815a 0xfb41f988308f3b 0x24a408989ea9f83 0x24cc08989f49f87)) (q (w 0x243c08b89189f8b 0x44c4954fc79866 0x6627e5c9ed1f93 0x2fd43d04fcd812a) (w 0x3f463768eb49f9f 0x23327e9c6ff0d5d 0xbea7eac11d024e 0x79c0f080b10342))) (w 0x10ac5a04fd797ea 0x857 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2435105338364073656324),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(19,107598382910851807147368453),(20,128450877253388956818538501),(26,6789194545579405975685),(27,544758907139040309621623595156),(30,1026920227352682521),(36,86441664369572614550798343),(43,113260906021007),(47,118761685573767),(81,900812294652559497),(82,954862087519273109),(85,9887945740058838016004),(95,8191075032088661450767),(103,69823398966405338145874054),(116,62870636581021727692275848),(132,84628054144112147782762501),(157,99135643833552435346219033),(160,15385147562958430838861),(165,84122774044702),(206,436884902009806879),(211,986374640124461203),(219,4503234731599910820776388678795406),(233,15089819494550180372486),(242,67405731857672160349945996),(254,7047381403118297317523),(255,8560118009301034123397),(256,67405731727066671241920652),(259,114859759342597481028755488),(279,84628054130599149541924872),(311,1040449724912705683),(312,77380587593332632860598448),(317,89464348029149190027550728),(320,1071984270166909129),(321,11363649248705133256724),(323,10773348923201055662084),(330,8707908163811694452869),(331,810742502202318980),(332,1026919682631073957),(333,1026915284316102788),(334,1026919682631049348),(336,436900846605934617),(337,161631296610310),(339,1121523314164293729),(345,633893309312739995191453434013),(346,1035923583082487942),(347,1035927981531652230),(351,1040449724912951449),(357,7969822193993922060423),(369,16644874324),(370,8892402627796626940069),(372,1806001728584532012),(375,65289927187904618030112904),(378,4381493223491685054086858595696774),(380,65289927228437014676447380),(381,102266259734690),(384,1711436584655921197),(386,77380144799411771631280288),(392,9445800424966601416864),(402,1753254225954763819422961832527388271059811970501207703556),(412,67102172214685994126139542),(417,8892371075658985758865),(420,14610298719827592028177),(425,1387177408666705956),(427,1248986025796747394734326425294449235749904430),(434,277330607695589446404865884176),(450,58035486781451014327402643),(455,160950945671151468505186172948),(484,833250047998459944),(485,9445854480807251845289),(486,136901614051380),(496,1878035133500973082),(528,9298023808193998979227),(529,1135011022027219100),(531,14610298723676822274079),(533,17614096554156082120668585983861948447),(546,999917328065290399),(550,178283314408939000453610389508),(554,65289927318509556509859976),(556,1071983718196240553),(557,77380587521266241387331744),(566,80273342496835),(568,99136086640987943949901891),(569,887298196832829572),(570,896305396087570564),(572,17614096571487847391846150224063021060),(573,9150584978438899556484),(577,3579051200253008257049),(578,11953868506667541897220),(579,247610980104290664207699984388),(580,11953940565911115702276),(587,1026937276964864197),(588,6510933288656715076720604962226208),(589,1026937276696404100),(590,1026937276964839556),(592,179225630400518),(599,999917328668999815),(602,963883583378350214),(603,1035941177416278150),(604,1035945575865442438),(614,250089580302853542274905980953),(628,15053020595190753755202),(630,923326993851793540),(632,9187491977934352736390),(633,932334193106534532),(635,1441187618107940889),(636,986377388634980484),(637,64986551926768805078007944),(638,119860593524899),(642,1711436583582441549),(648,1139543210634780829),(655,972895730502197383),(660,13577312604388730724423),(664,11363487112520941248532),(691,2271892346101135253292025345753104),(692,2271892347914856037619194541916176),(720,68010194889103605864071327),(721,125359158239381),(748,9445854494551952662712),(749,15089914069593136472110),(754,41210611658986026705897795244264685713),(755,633900564306683885593407455384),(761,1860038329325281306),(769,12986944727089064181789),(781,2150173130585465956269840052797468),(783,1071983720276877513),(800,1135030266232471708),(802,9187564043775398912184),(805,106389051204313617334009887),(807,106389051190798420002734111),(827,11806479192864883712025),(849,111225344864159682557190192),(852,4381532850569854018338797873340548),(853,3837377668280903565332),(854,548888),(883,1013428127148531847),(892,1035941177416278159),(893,517249969057446105599272303691146228449284),(897,20771479616327491572077834781940203566),(899,1711436584656052269),(900,13429734148748914294828),(901,13429788193594314162220),(902,77380587593330982452273328),(911,1135039063399366828),(912,1080994217999302828),(913,1135037413527748780),(918,1648379043718479921),(921,131957436235982),(922,131957436039342),(923,131407076245678),(926,16711991380),(928,1026938374059368485),(961,8486502191785355886792),(963,11806353092076257017881),(965,1711436585126027349),(974,14020088505352482988085),(994,1751936540138848260),(995,250090486259217874363265220616),(996,1769950938648330244),(997,1787965337157812228),(998,117658348167263),(999,959367336615452819),(1000,1823994134176776196),(1001,3318039),(1002,1842008532686258180),(1003,1878051628054650948),(1004,229252201357332),(1005,66497856775239681491239059),(1006,1769972931565568044),(1007,62870636653085369849487502),(1008,12138353934861957513224),(1009,3547445),(1010,65288783422205408773849223),(1011,3318025),(1014,3350797),(1015,3481873),(1016,3547409),(1018,972895730301067399),(1019,972895730502393991),(1020,3514653),(1021,3350807),(1024,3449113),(1026,3514649),(1027,3547417),(1028,1008926177124515936),(1029,102763306808175503287689289),(1031,16980574292),(1032,3547421),(1033,3383583),(1034,3547423),(1035,3252517),(1038,3252519),(1040,72845455256526777146785932),(1041,3481897),(1043,3547433),(1044,64987179116064012466552977),(1045,14499618272979467206722),(1046,1783483730447679532),(1047,2515281263158786803703400460992540),(1048,1819512527466643500),(1049,1842030525603495980),(1050,1040453574143418569),(1052,169335864131637),(1053,68725181423645),(1056,209460522156052),(1057,14942340130748496445506),(1059,89464348029142593159110664),(1065,3547457),(1066,3252549),(1067,309517654397557393561750044704),(1068,3252551),(1070,3252585),(1073,3023177),(1074,3481929),(1075,1121500773102117017),(1077,3318109),(1078,80273342496875),(1079,14610298737421724516418),(1080,756685010740740136),(1081,1026900988382969956),(1082,900800198816596040),(1083,999917329072070806),(1085,89464347903039054343864345),(1086,1711436585461260333),(1088,4665489063924219245439207366377620),(1090,954843394345042004),(1091,1121500773102198934),(1093,864771401797632064),(1094,12950091770787864870978),(1095,1134987379439861884),(1100,3514721),(1101,1080944183911415920),(1103,812119194395110487953636663321),(1104,3449189),(1105,3481957),(1108,963859390498128004),(1113,1765472634030112814),(1114,100065357119620),(1116,871547570167862407739535269919),(1117,34156213156235533949059120),(1120,3481969),(1121,126453636186244),(1124,684627416702812184),(1125,633898145016036472503902929055),(1126,1008886589873487968),(1127,810728206269186100),(1128,3137917),(1129,4624934140076169162931527503552660),(1130,117657543164036),(1135,131407076188334),(1136,34156139297190099395354641),(1144,1531272257522393141),(1155,96716463884617087231197205),(1158,187475121897532),(1161,12101519024299241398313),(1167,8302025743298712903840),(1168,1387164214124421140),(1176,1040453574142976135),(1181,37782510954694209209368605),(1182,107598382910851808959569961),(1187,1134992872366907445),(1195,257511175429753319072771342344),(1199,217897094246462164817825415188),(1200,711649014467035166),(1204,12349366422),(1212,4612122914324849532953),(1216,8523364128893101547655),(1217,1026915284316102793),(1218,8117436686676624883865),(1220,8301958157414907936913),(1222,3579051193653321211912),(1224,1878056573977665577),(1225,136354073264332),(1226,111225787599526599590420497),(1228,8486475169636828758163),(1230,12986944728737324933137),(1232,1441187618040832017),(1234,72846082535909922618753184),(1236,58337349301477046526050328),(1238,4706053878899433496267874852995204),(1239,1387199398966370324),(1240,563003284097843229),(1242,495449289687171103),(1244,76472859994754360032903313),(1250,176475643224084),(1258,2150098845719447346883892655210500),(1265,3136239255646682480669),(1273,7140220300586809573379527779024904),(1279,4612194980714644938793),(1287,1878047777884643353),(1291,26598766387497142648471569),(1292,77380144857964065217847501),(1300,152458630924802334858062705820768063848457),(1303,10957762314144546209800),(1304,1040432681274646678),(1305,4706083584322330999130647692378244),(1307,1117003217700716560),(1308,65289410679062857581273238),(1309,72846082639502610793832584),(1310,7969822186296669437985),(1311,810733703222796349),(1313,77380144799411771899838671),(1315,6752319063033396625460),(1316,1071984270166646953),(1317,10957874945921974403120),(1318,7969961814377993674887),(1319,279807093712985176152765308945),(1321,136349240836228),(1322,1008928925903593630),(1323,1391671665465532452),(1330,267426484283590783378655854660),(1339,999917878961758361),(1347,2292152473388800928553180386721800),(1354,56494056020445599575089881925162156036),(1360,13577312602189103489072),(1365,812120101089506725772176728089),(1370,217897094172621145327458746376),(1372,12839492374438441771036),(1374,68010268698602296885641361),(1378,2892073),(1379,2892057),(1380,240188780772721961039665725448),(1381,828761848849604741),(1382,6383316631413488566420),(1383,2398355985748044578848),(1384,4612194975767178092576),(1385,37782916814591228778291273),(1386,1711436585461653596),(1387,3416421),(1388,1387155418501259289),(1389,3416445),(1390,3121505),(1391,11806425149670295044137),(1392,37782916796577930048897056),(1393,131401304367238),(1394,837758051981418645),(1395,544759509646406076895413289100),(1396,3383679),(1397,56826191963905616159858828),(1398,1013428127551529110),(1399,84627943612266493228793864),(1400,3121521),(1401,1387141674135953433),(1402,77380439978838845611835432),(1403,72846304000439192561197192),(1404,1482876),(1405,1157562001754161216),(1406,869299742987010207),(1407,65289115531152180200521864),(1408,227799103071321209012989624332),(1409,176475173322772),(1410,9187383865151929393300),(1411,33249039131139350811099168),(1412,3449141),(1413,68008866462291280396451976),(1414,9445854480807251869865),(1415,3416405),(1416,2892117),(1417,1044962120432017577),(1418,8560329699926144901289),(1419,11843246595068828188704),(1420,11843246596168339816480),(1421,1967626490880917485956264448360480),(1422,2629941),(1423,1040450275608436886),(1424,15347983837391013412896),(1425,3449173),(1426,3247009800328159985684),(1427,1121520016703086742),(1428,240188176162224716727684694036),(1429,8191327264457543114887),(1430,2535581005433961199962053710848008),(1431,176478999003198),(1432,42041724001885539835292774635983650992),(1433,869296994543542434),(1434,8117540287063462060180),(1435,136901278269492),(1436,16711122996),(1437,9445872508951536042172),(1438,2072660),(1439,66499000599473590939918484),(1440,262470492037476332793191841836),(1441,2072628),(1442,968375087236718727),(1443,127007083520182),(1444,7933005284632488460420),(1445,1878049428829929492),(1446,7969961827575153287318),(1447,8560262140434176327816),(1448,633883637721715640168799756436),(1449,3416373),(1450,12416524441),(1451,9445872508950931939516),(1452,9445872508949925167261),(1453,2793781),(1454,14563876936),(1455,7010591510958125162646),(1456,279804976653788186213557207060),(1457,3514709),(1458,6641553030194527731764),(1459,72846340790327503502999688),(1460,725165861937872960),(1461,7416419872882348327024),(1462,1153060607593250925),(1463,8302007728899599098006),(1464,77380587521269540660576461),(1465,72846562326919316090921136),(1466,77380144857964063808397509),(1467,77379554463061318557016224),(1468,999920078253432979),(1469,7969862734086948462728),(1470,11806208974137992675345),(1471,72845197092194933510815880),(1472,3121461),(1473,209460992057364),(1474,563000534983155732),(1475,563003283292266521),(1476,1715930838636208196),(1477,169882935853116),(1478,4612100382582011887636),(1479,136902620119112),(1480,1121502422503948340),(1481,1711436584387518493),(1482,16711860308),(1483,2531625),(1484,7969952819276588228756),(1485,1878047777884643357),(1486,9445818464106941358256),(1487,3568467720956407339791542307979041972538581052),(1488,15348200035464847687728),(1489,1711436585125765173),(1490,106389051217826614903808017),(1491,106389641527148872540094481),(1492,13134590746619499946025),(1493,4612122915973311488029),(1494,136901614051368),(1495,7822320306140880773172),(1496,2292130184724220264900957787332628),(1497,136901613223960),(1498,517249969098023311461261407400700556984364),(1499,954873084379930713),(1500,7822320290747717984280),(1501,633883637721715641268445642897),(1502,869295895434617001),(1503,869298644079460514),(1504,1387164214594281513),(1505,77378373754336014173970577),(1506,1715930838636208164),(1507,3121473),(1508,4612100385331395133472),(1509,309515538777382075160284700704),(1510,136901277941812),(1511,65288783422205409042309253),(1512,510091749819190309001668771974),(1513,257519336712220036728116248584),(1514,136899399221272),(1515,711652310518341665),(1516,1441205211434975263),(1517,3449161),(1518,2109610787560546446077945300156424),(1519,2109610787560398836092710112460808),(1520,1040449724778725448),(1521,900803498021822473),(1522,3449129),(1523,633901771793477301443631530144),(1524,229256563753020),(1525,194072191664188),(1526,37782510945687010961489952),(1527,2048751177535551529604886554812441),(1528,1589821251902939204),(1529,1139531116677685405),(1530,1139514621251829917),(1531,13134550210372281212969),(1532,89464348029142593159110694),(1533,7969822190145161552008),(1534,12544222867670566346781),(1535,136899399024664),(1536,89464347903039054343880729),(1537,8412616123095850721344),(1538,58337681387912967379746973),(1539,136353871945927),(1540,4612100397977322422332),(1541,29319919509904114892136477),(1542,13134536684180303421481),(1543,14056873898312483905609),(1544,89464679944432381115809817),(1545,633898145016018457555637633181),(1546,9150490364358582894632),(1547,2398355985748044546068),(1548,106389641527147772021833753),(1549,37782510954696409776357408),(1550,633901471333153050184327495884),(1551,8412616116498780954676),(1552,96718677692073663508422681),(1553,4612172442925433061408),(1554,4612172442924828983328),(1555,3514697),(1556,2695465),(1557,89464237222577360865640473),(1558,12544240884268300673097),(1559,15975276702193544232968),(1560,67102393593621030745907350),(1561,810733700538114069),(1562,812119194395142014800429916168),(1563,819740899792855061),(1564,77378373727307818400473245),(1565,812122821172569331841160781832),(1566,972895730300788883),(1567,3121493),(1568,4612082381927867457556),(1569,4612172457770585071636),(1570,217903139096790560809752379400),(1571,105565935476894),(1572,563000535318700052),(1573,16711598204),(1574,4612100396326712680473),(1575,1026930678417760325),(1576,1711436584052170821),(1577,999917878961954963),(1578,1121523316177813670),(1579,66497856896837421320347788),(1580,6641476438213530296372),(1581,1878051628054650900),(1582,12544200349672429494297),(1583,89464237222577360865640456),(1584,99136086609449551411879961),(1585,1117025213370474697),(1586,2109610786955935926285395390889992),(1587,15385039467768931754009),(1588,475423382946137693177195593753),(1589,9187518998432269648040),(1590,1080989261941514281),(1591,963857191877664901),(1592,37783101282028116576272420),(1593,851279847053607069),(1594,123314344747336099095494722),(1595,3023201),(1596,62870636594536924620898437),(1597,812122821652252239999162458182),(1598,10330793722806957973524),(1599,2531609),(1600,77378373722804219242872991),(1601,89464680070542517336350758),(1602,229251731456020),(1603,1013428677844263110),(1604,594282856124500891624589729940),(1605,7379454324941129851014),(1606,1387155418031357977),(1607,2695449),(1608,153824413136773489157576177274299103756308),(1609,1265547233580154912),(1610,756683907134595081),(1611,240188176162202172338382995464),(1612,1121506271331557448),(1613,70427898954367079189643417),(1614,163281033789460),(1615,1337624618223345684),(1616,227807566732794247322431307784),(1617,2629913),(1618,1950105371452669977),(1619,11843206029682604687380),(1620,27808540860917006089764884),(1621,1265562078732263444),(1622,4612122914324513988628),(1623,12987512183940916641824),(1624,217897094246408121622296969236),(1625,136903560536249),(1626,136903560470592),(1627,16711598164),(1628,11843489787245924392968),(1629,84628054328766330044620822),(1630,716158662482231443),(1631,1157562006184059030),(1632,84628054238689389224984581),(1633,106389051190801168849281056),(1634,1040437078246555688),(1635,42540326459839134726127979782523256977),(1636,235299515310100),(1637,39881383643390443131807643919503704200),(1638,1121515616307716148),(1639,136903761772697),(1640,1013430327178879174),(1641,972895730301067411),(1642,12544240882069075992596),(1643,1117010917370028164),(1644,5192923328738667914020240177209492),(1645,869298643609600157),(1646,7822320299543273734169),(1647,109413756493959),(1648,131957435981998),(1649,1117009262330716185),(1650,69521204589656107308613785),(1651,500916249433730844350698202408922258997276),(1652,11363757328497979400212),(1653,11363757346091306352669),(1654,633883637574137181230851162269),(1655,77380587521266241387438240),(1656,77379554463065167451390111),(1657,968375087236669593),(1658,77380144799408473029337248),(1659,77379554463061318959366301),(1660,77379554476576516559077533),(1661,65289410679057909577621637),(1662,1711436585461653564),(1663,130857386434599),(1664,309517654655852345188548050980),(1665,15643401971191922327581),(1666,70428452361209932601024662),(1667,1387164214124249093),(1668,7969822190145161576581),(1669,9445854494553160745144),(1670,9187564043226247266488),(1671,9445602261634725044384),(1672,77378373745326614956466321),(1673,633898145016036472505312231584),(1674,1040435979876753583),(1675,6973432271944817221673),(1676,855787295844065437),(1677,1013431976379195542),(1678,846777897163235461),(1679,127558852092039),(1680,37783101313563760603562032),(1681,187475122028636),(1682,812122821762932697843544236040),(1683,77379554481080115246923921),(1684,77380144857962415681773744),(1685,309519165960714326863910404113),(1686,1085494519158849702),(1687,812120101089506725772176728081),(1688,1026940575633997924),(1689,1040432681274491015),(1690,77380144655275690485457056),(1691,67102393539577835217404049),(1692,62871559003799854343397511),(1693,1711436583582269469),(1694,131403989049519),(1695,101167352111254),(1696,111527244178577625526616072),(1697,70126220906302428157116551),(1698,1080943079768596521),(1699,96718234826097955610812433),(1700,77378373727311667563593878),(1701,106389641527147772022104089),(1702,72846082459336082153635976),(1703,8855121781692070961176),(1704,8855464055267173736489),(1705,633893309312739995191319216287),(1706,1139516821281816738),(1707,1121528813467541688),(1708,1135033560404074557),(1709,1121514518205350023),(1710,118761684787223),(1711,1878069771674361916),(1712,1878060425221546020),(1713,102762421323924269040902169),(1714,812122821762973238486863740936),(1715,1967621539120944879433193013616665),(1716,20771479603946580280266979521916567577),(1717,10367484548974702526484),(1718,227807566732794247322431291400),(1719,954862087519248519),(1720,27808540860917006089748488),(1721,869296994543485073),(1722,76472122102460217629556876),(1723,123314603042287727034376258),(1724,8762280754662050493778749854973984),(1725,11806425149670160670752),(1726,1657386792460812336),(1727,65288783476248604302254213),(1728,968361341395042451),(1729,968361341596369043),(1730,968373436358566035),(1731,1116998822943662096),(1732,1445706063827083332),(1733,869295895434485910),(1734,968380035106267295),(1735,1117010918041362462),(1736,1134993975838253151),(1737,1117010915759415428),(1738,1117018059497611305),(1739,1026918033095172228),(1740,12986944727089064615968),(1741,84628054382804577703632915),(1742,1589821251902939156),(1743,29319919527920164816551956),(1744,13577880060690558484528),(1745,136353871896775),(1746,65289927187903518518485139),(1747,1117015317564457119),(1748,981897982156210240),(1749,14564368408),(1750,62871559003799854209179781),(1751,869299193969549462),(1752,106389641527145573804253216),(1753,8052809885671217246535492279984153),(1754,13134644792564009181252),(1755,106390084249003342833516576),(1756,208924121587772),(1757,114857251049340192068108348),(1758,13134550210373489336356),(1759,519970067997303138912428745599190470869036),(1760,1819512527936544812),(1761,3910970977696532979718),(1762,1117009261793714201),(1763,1603340298196131908),(1764,194071185047614),(1765,1040449725718405270),(1766,1711436584052072507),(1767,84628054382809525573066757),(1768,1040435979809579158),(1769,812120101089506725772310945817),(1770,1441220604597854240),(1771,108312969494662),(1772,84628054328766330044620820),(1773,12544200349672429264915),(1774,12986944727638819995679),(1775,9445746396616225054880),(1776,10367538570177045364744),(1777,2109588490735310581555671108583432),(1778,968378385771577503),(1779,8191322747112812363911),(1780,972895723387936791),(1781,11806208967541325561887),(1782,72845418376549429549342860),(1783,8892371093253319286929),(1784,732917933985353545507426983944),(1785,65894390187793823386845316),(1786,2271899778577775274351287710793772),(1787,13023797650400015990792),(1788,14905446628855839596585),(1789,1071984270166646959),(1790,1085495069048758447),(1791,119861130412236),(1792,77378373745326616365891759),(1793,11843206029682604670984),(1794,614081131044552415654418989201),(1795,227056533880894),(1796,11843278096073809510408),(1797,257511175503540295367743766536),(1798,4058707070319363227680),(1799,1139547059999326365),(1800,1117010917370028062),(1801,84930876147055783683063816),(1802,13171443665532405186568),(1803,309516445619311720526128717865),(1804,77380144655278989489987729),(1805,37782510945687009619083295),(1806,102763306844202650837688340),(1807,14942340134597927993410),(1808,14610298741271156064322),(1809,10957658747848140128288),(1810,8855446076609772716231),(1811,106390084249006641368006681),(1812,1085473625552068770),(1813,240188780625111979652970348552),(1814,1040450275608019079),(1815,125731864331660682236395552),(1816,15385147560759407583300),(1817,77380144655277889709932689),(1818,72845455265533976401526924),(1819,1080983771162443888),(1820,8560262140434175893637),(1821,66195625320336024197562508),(1822,1715907196182986784),(1823,8523395679932774949014),(1824,972895730905194655),(1825,70125667467947571359654023),(1826,574473094970082794893887996036),(1827,8560329690579020873862),(1828,72846340893919642727358599),(1829,8560262142083443769477),(1830,574473094970082798742581878982),(1831,77380144799411770892746909),(1832,8191327264457543311495),(1833,66498484090639526938181777),(1834,72845455265533977341075596),(1835,7140220300586809573380627290947616),(1836,1711436584052072493),(1837,1117002665260949529),(1838,122060287959111),(1839,7674638256168252850309),(1840,11806208974138261053457),(1841,855785096552505513),(1842,1711436585125814325),(1843,122608969900183),(1844,981886983952621719),(1845,9187564034978299257016),(1846,77379554490087314904653984),(1847,557139212270719285252192338054),(1848,1035950524204638342),(1849,65289410679069454651039877),(1850,19732636255214703073706296736872616951727806087300),(1851,76473450290564718738555040),(1852,855787295844065427),(1853,37782916774054982498877460),(1854,1932094823381630996),(1855,309519165813126859626725482516),(1856,8117540287059636330629),(1857,1139540463197888669),(1858,69521536635570077278847113),(1859,8892375604549394137252),(1860,77380144830940816776732848),(1861,1950091627557322772),(1862,14056855885013754445856),(1863,7969822202789545279623),(1864,309519165813126863475016474677),(1865,999917878961954969),(1866,8523409192380991725769),(1867,29319919509904114892144669),(1868,972895730301067417),(1869,111225344855152483302244369),(1870,1035950523265114246),(1871,68010268423848631332905102),(1872,2292184663456931934276724996833312),(1873,7969822190145161560199),(1874,1121527164670107745),(1875,55616491367525793297211525),(1876,77378373727300121617735825),(1877,1121527164602982497),(1878,633883637721724649017456173201),(1879,75264192600710592740270276),(1880,477902286077402023408285507729),(1881,812122821762932697843544301585),(1882,77380144848956865694474416),(1883,102763306808172203745714201),(1884,102762421323925919114010644),(1885,102762421346446116274118676),(1886,4612194980714980483113),(1887,75263934305763913476087968),(1888,227807566732794247322431307796),(1889,9187528000683587739782),(1890,15975276702193544249364),(1891,106389641527148872540086289),(1892,6715326496793754263686),(1893,77380144799411771899830473),(1894,8117540287063193264261),(1895,76473450434700800018350225),(1896,4612068860134003310621),(1897,4462669916623847844076646281920645),(1898,1715907196317302832),(1899,1387155418836803613),(1900,77380144857966263972266129),(1901,65289115531152180200521876),(1902,64987179224159199817810068),(1903,1013429776952729733),(1904,238048294379540),(1905,77379554490087314904318097),(1906,12986944728738331992096),(1907,1607840595865575444),(1908,118761685901462),(1909,1121518367436087446),(1910,65289410566464070132859025),(1911,77380144848956864352092305),(1912,75263602133731558665928852),(1913,66498890031625530464845957),(1914,11806208975237504303121),(1915,1121523865665151129),(1916,77379554490089513994952861),(1917,122060287959175),(1918,84628054139606348796665864),(1919,9187523510829600923783),(1920,17614238560735380151424580822902341649),(1921,1121523315305422983),(1922,77379554490089514531545245),(1923,17614238560735380151456110419145769004),(1924,84628054328761381772509201),(1925,12987232960764153921624),(1926,12987449133546267705432),(1927,106389051217826615440695321),(1928,1441187618913247257),(1929,68010268698602297154412704),(1930,1121520016703283359),(1931,968373436022988947),(1932,1139534415481462938),(1933,65289669010057028514816133),(1934,8781695141207319584934),(1935,7822122094977765023765),(1936,68010268680583500598075549),(1937,111225344864159681416273961),(1938,1387177409069359140),(1939,62871706577752443885592712),(1940,72845344589573134576918664),(1941,56825417187140972093513861),(1942,11806353092076257116189),(1943,64987179224159200287596694),(1944,29319919527918511992283156),(1945,1950105372258115613),(1946,586853704731496090487578239174),(1947,72846340934460285912645768),(1948,70126220762173494038659208),(1949,65289410679057909309161607),(1950,65289410679070554162667655),(1951,68010047175511386971357332),(1952,7822126636516986896468),(1953,1711436584052072501),(1954,131957436039345),(1955,9445746397716004733009),(1956,591805464962424588981524570308),(1957,1008928926910234782),(1958,968378385838825625),(1959,37782916796577929780437024),(1960,9445854480807251861673),(1961,77379554481079565961142425),(1962,981897982155882520),(1963,106389051217824415410806801),(1964,8560068465856640852101),(1965,8302034750497363517593),(1966,136903760969752),(1967,11806208975238779363357),(1968,29319845722927818577518612),(1969,29319919509904113415725076),(1970,3579064713798186410004),(1971,84628054184646193696636945),(1972,534855083523314630902685024391),(1973,106389051208817216156074001),(1974,70126220897290830721892486),(1975,14020088508101866037301),(1976,1116979029519540358),(1977,968375087236694169),(1978,136903425753172),(1979,8744747577974843482260),(1980,1040449723704877209),(1981,16644743268),(1982,25692072022796618007052313),(1983,824258249356419222),(1984,4503227308494622784180330819666054),(1985,16711991396),(1986,84628054382816122173046792),(1987,11363649245956354154516),(1988,119989023840511190087385094),(1989,89471357805394803795492870),(1990,77379554481080115716956305),(1991,89464347790445215033270289),(1992,57430876234641815261855886),(1993,93091014645392451370721300),(1994,72846304040972138493558980),(1995,72846304000435343800713412),(1996,68916889154720540321357977),(1997,1044962120432017543),(1998,869295895434592406),(1999,118485651263122198826647558),(2000,59847953106111429574983815),(2001,65289115526649130328965268),(2002,14610330271413866733609),(2003,119688268305299409180672066),(2004,7121289988698641997972),(2005,5608458752491461615640),(2006,869283249036984348),(2007,8043708269822869651508),(2008,111225344855152482161532969),(2009,981897982156128390),(2010,126458468614348),(2011,981897982156111924),(2012,9334921799940844101794),(2013,633883637721715641268915421344),(2014,819754098429173781),(2015,59243416400319521383055493),(2016,14905446628856040955950),(2017,8264952076524132671509),(2018,8855247886883912065045),(2019,810733705034899477),(2020,8412399899736201928725),(2021,8412526029114077519893),(2022,65288783422205408773832849),(2023,77380587570808034231074973),(2024,77380144848953015792959657),(2025,107599010140684363212816420),(2026,8264848494286016135264),(2027,5131994375935408803559223275454609)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2687977,get4 s2687977 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2687977 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3f66133825b1289 0x3f6e21f843d05f5 0x3012640cfb91901 0x30dc48d4c0586e2) (w 0x96c13288ec986f 0x3ece0098fb29f73 0xe927eec43305f5 0x32047dd4fdf8556)) (q (w 0x2bf2640c7b104aa 0x10dc7ee4fe186e2 0x3cf62ef8f3c9fbb 0x1f5223cc47f08f1) (w 0x304a23fc1030222 0x30c417d4fe38f72 0x1ca43a34c319fb6 0xc1e18382869fcb))) (q (q (w 0x336a7f3ce2908cd 0x3eee7dd8ced06ce 0x3fa60a9824f0325 0x3fae4c38771136d) (w 0x3fb60b1815d14a5 0x1b7c7b6cf6d0d75 0x3fc667086b89fdf 0x3fce4ad810d1269)) (q (w 0x64a7fac5dd1619 0x1d2a7fbc25b0bc2 0x1b7c4f74ff998ee 0x3ff619f8ce09ff7) (w 0x3ffe2bb848f09b5 0x400613087b71f75 0x2cb25decbbd177d 0x4e2596c47d00ea)))) (q (q (q (w 0x4e607b800702ae 0x33f251cc5e31471 0x18944c94af195e2 0x15cc2bf8992a007) (w 0x401e0d282faa00b 0x32f27b5c2411ed5 0x19844c950098246 0x403660c8a68a017)) (q (w 0x1e5a807c25d08c1 0x1ecc3c64c0f981e 0xe6a809c6eb2023 0x231a80ac12918e6) (w 0x2c44616501790a6 0x32a63058ca8a033 0x3fd2380c7010e05 0x1c14e47038f52))) (q (q (w 0xb6c16e830d1fde 0x189431a8016861b 0x28ce51982dca037 0x1d1a80bd017089d) (w 0x5ea80ec74d0a5a 0x384c0bd4c939926 0x407e31b8f049c27 0x3eea810c5e12025)) (q (w 0x18d48014fbb84c2 0x1c3c24686b0a007 0x40962f18b0ca047 0x3ebe312901b1f5d) (w 0x12e27f2c34f1fc9 0x409e26f84e30a6a 0x294a770cee11105 0x15dc4c95029833e))))) (q (q (q (q (w 0x40b61558feea057 0x31ea443cfdb110d 0x337c23a502f90c2 0xb6c19782b6a063) (w 0x1c9c5a042b785be 0x18543028b40a067 0x10e46028886a06b 0x15044c9488787a2)) (q (w 0x8f42b28682980b 0x221e1238886a06f 0x2ad281cc7cb084d 0x2ad611d807506c2) (w 0x10fc1d6503b9216 0x166c5888678a07b 0x40fe2be869c9623 0x3eea820c5790ed1))) (q (q (w 0x380c2254fbb876e 0x40861ea9020a087 0x3ad2182c5dd0609 0x1b7c3c650459e6a) (w 0x40b468f830ca08f 0x1db436f83bf0556 0x40961ea9024861b 0xb5a824c617121d)) (q (w 0xb72139c27304ea 0x412e1558b1309a2 0x41365478ef71255 0x413e31186331325) (w 0x79a74dc3611d35 0x3f6c1d6505187d6 0x41567ee8462a0a7 0x415e1db837f0e2a)))) (q (q (q (w 0x28c2646c2771919 0x15644175059877e 0x41762f0869aa0b7 0x31de3a28c770d01) (w 0x91c61c8fe108c9 0x34be2b08d2e9fc3 0x2b1c82fc23d1ecd 0x5e25d3c23d174e)) (q (w 0x11bc23c4de19bc2 0x41863f1892088f3 0xf1c5c850639106 0x419639786bc9723) (w 0x419e50385dd1401 0x256a065c0cb05f5 0x1ca45a050699816 0x41b63638aa4a0d7))) (q (q (w 0x41be55286c3157d 0x1aea838c08514a5 0x3554233405b80b6 0x41d64498678a0e7) (w 0x41de12681531a91 0x1aea83cc6b11549 0x9fc552507b9fe2 0x41fe3b98aa4a0fb)) (q (w 0x1c32640c3b71901 0x4c43a470d8b06 0xe62840c017001a 0x12948324c7f98fe) (w 0x420e3958e0ca0cb 0x79c0d180bb1325 0x244838508583c2 0x18c14f8c5ea0e3)))))) (q (q (q (q (q (w 0x422624f8a64a10f 0x39a845cfdb0431 0xccc1c3508d8ade 0xe9a847c0ef01ce) (w 0x54c0cb50919fb6 0x8ec6f150938782 0x1ca48194de380e6 0x42564258448a067)) (q (w 0x10bc4b350979322 0x8fc03c8e2aa133 0x178412d869ca137 0x107e1f1841ea13b) (w 0x2fd417d871d0f41 0x40f6157903ca13f 0x3592850c34f1f81 0x2cc2924c299852))) (q (q (w 0x1c64246863d0af6 0x2d861188b60a147 0x1122852c5f90371 0x4ac7a050a7938a) (w 0x3a562e48e949e83 0x28c2854c5c71d25 0x1b8c81150ab8762 0x419636c9064a047)) (q (w 0x1152138c7ad04e1 0xf5451c44558b8e 0xc163d983049473 0x121a386c7ad0e19) (w 0xeec800446f88de 0x2ef61e18bbc890f 0x2f9a7f1c2611fc5 0x19447634be7876e)))) (q (q (q (w 0x400632f8a769d8f 0x412a596c5bd1659 0x1bd4380504b8dc2 0x415e3d790568e03) (w 0x32a2386c70d1661 0x1b0c6b44b318b76 0x339e6be8ce69953 0x40025cdc4011735)) (q (w 0x178c3c64d698b9a 0xf541df891a9afb 0x8ec03a817ca003 0x402e32d900aa15b) (w 0x34de7ed8d371861 0x42be2bb856b0019 0x852858c23102ed 0x3dc40c950b38346))) (q (q (w 0x42de1dc8e76a16b 0x324e039823b1925 0xb1285cc06309b9 0x2240c84c299852) (w 0x4236064908ca177 0x1a6285ec2490d31 0x45c4a150bf8ae6 0x45c4a950c193ba)) (q (w 0x43163948e0ca187 0x20ca863c19f03b9 0x35ba864c359069e 0x1b1c4f650cb84b6) (w 0x2d4c49050cd937a 0x37048628830a19f 0x431685083ed07e6 0x1f7440d80450545))))) (q (q (q (q (w 0x1161f683f30652 0x1a02151c3471681 0x433c3ff481b9ff2 0x1e42af8e2a9ff3) (w 0x434e13a83a8a1a3 0x113a86acd7301d5 0x3704850c44b2142 0x349e2ea8d26a1af)) (q (w 0x79a869d0d32121 0x39a86cc0ad026a 0x8160d182051dbe 0x198486dc0c90431) (w 0x437e29b80eca1bb 0x1b7c816805d1625 0x7fc18b829ca05b 0x18e44c950e185ae))) (q (q (w 0xcc417d46278c4e 0x18e61ac8dc08663 0x3ce2871c4751625 0x438c1cf8fdb0516) (w 0xbea872c16302ba 0x92410250e78626 0x18e42284205815a 0xb847e046398896)) (q (w 0x305a170d0d70c72 0x4943ed4639885e 0x435e0928a528fb7 0x114262acff118a9) (w 0xbfe1f9839905fe 0x3b3a7f8c2531d9d 0xd6c16250e984be 0x43b66e08786a1d7)))) (q (q (q (w 0x30023e4c7c91f3d 0x241c1624f9f853e 0x299c3628a5e920f 0x10a46fc4c6d98da) (w 0x5a877c4510896 0x209c48350f196f2 0x9e4416490790a6 0x1f143f9811aa1e7)) (q (w 0x9147eb411b8d5a 0xef40a68a308fe7 0x43d606180e69faf 0xe6287bcfdd074d) (w 0x941434b97972e 0xf3c04d8b7e804b 0x242c03a8a68a1f3 0x43f61908364a1f7))) (q (q (w 0x131a63fcc7f02f9 0x15ac34947e18fc2 0x42de13390b6a1ff 0x3552880c0590431) (w 0x1534274510386da 0x8cc49651058aae 0x1844341510792a6 0xd1c22746118aae)) (q (w 0x43ae03b90eaa213 0xbea884c42d2211 0xc44390436f86de 0x442e07f83988623) (w 0x63a83bc3b920ed 0x1bc084510d80fa 0x1be0378cc08213 0x330613a90f9132d))))))) (q (q (q (q (q (q (w 0x43e608781010fa9 0x3d7a887c1630759 0x15e40064f5f87ea 0x97c55e51118ada) (w 0x3e3e1af8f8e957b 0x443a889c43307d1 0xec41d2510f8562 0x1ebc51651158556)) (q (w 0xd0c3f951178f4e 0x3ec435282c48687 0x208c2af835d1aca 0x23b2352c8c110ca) (w 0x38c288cc2390482 0x97c34c511b88fa 0x129c37086baa23b 0x44861fb8c22a23f))) (q (q (w 0x310a891c5d30b61 0x182c5494c438c16 0x1b1c23e86aaa24b 0x17042d646ab84fe) (w 0x474526886ca24f 0x3f647d18d09032e 0x39942008a2712aa 0x21b62e6815b0dea)) (q (w 0x44927a6c3c11e99 0x21b667e8ad510da 0x289c43687b51565 0x2a7c4f88a751cca) (w 0x2b6c3b687710ede 0x1bdc37a87a511c6 0x2aec7a684250782 0x191c2d7486d8ed6)))) (q (q (q (w 0x21b62e9815b10da 0x16c402f853d1d85 0x21b43c68c9b0b5e 0xea42e983c102b6) (w 0x283455b815b0782 0x3d363b58ab690db 0x4372892c5cb156d 0x128c2d6512982ce)) (q (w 0x11f46e3512b8b92 0x44b639786b69b8f 0x16b277cc7b91df1 0x129c554512f8a6a) (w 0x3ae2899ca632263 0x44c8988a630b7a 0x235c591877113e2 0x2aca75cc6f50f26))) (q (q (w 0x274c36183bf2026 0x2f6c450889f1b8e 0x3afa559c47d0b7a 0xfdc4f84dc784c2) (w 0x2acc8994ebf8ee2 0x289c75f8db911ae 0x17f430b89551b8e 0x2aec2e5849f1d72)) (q (w 0x2a7a4aac5cb0b5a 0x1dbc53a89550eda 0x2a14436892f156e 0x298a4aacf4d141a) (w 0x1b7c36e89d30d56 0x1e344f88aa90226 0x44824e9c3bb0ee2 0x2a7a554c225085e))))) (q (q (q (q (w 0x2aa4513876d13a6 0x1dbc53a877113e2 0x274e7a68abb0dea 0x2b6c732877113e1) (w 0x289c21787a511c6 0x274c37b86f50f6e 0x2adc4978f4d1576 0x191c32f8977224a)) (q (w 0x2834542886d12aa 0x25563b88ab68def 0x2aea4e9c3bb1b15 0x29d47a78a9f8ed6) (w 0x221a559c6f50ede 0x59c4e9488782ce 0x8fc4bb8a271b17 0x1bd46214a27844e))) (q (q (w 0x3bac53a8a9f0226 0x191c328897702ce 0x2acc53185bf13e2 0x2adc5138a630b7e) (w 0x191c2dd8f4e92ef 0x1dbc2d68abb14ea 0x5da531c6f50ed6 0x298a53ac5bb0226)) (q (w 0x25dc2e78a272262 0x1bdc5498955156e 0x2834542886d125e 0x21b636e86b68def) (w 0x1912497c6ff1e9d 0x100460d46458776 0x1cdc17249558c26 0x289e17584eb0af2)))) (q (q (q (w 0x21bc7d386070235 0x2b0208dc6ad0f96 0x1a8a303ca9b0f66 0x56c1d64a638d92) (w 0x142e2858708950b 0x16bc2d88665096d 0x1bfc36287469527 0x16a466f84b4953f)) (q (w 0x1ae435d83a90e5e 0x354c2018e289567 0x6c2201cd351196 0x7ec07d83e50396) (w 0xc5c572803e9577 0x133c23a82ed0636 0x16b477d87210996 0x7ec55d87a10ee6))) (q (q (w 0x3c642d784cb81f6 0x3c640fd85ae899f 0x1dac31186971516 0x337e17b81b09887) (w 0x3c642d780fb0996 0x1a4c2c18c4309de 0x132e311869704b6 0x1ae46fe827505f5)) (q (w 0x16b477d816b096e 0x1c543ab874f0b5e 0x3c640d481cb0f42 0x310c349869709ea) (w 0x1ae20e5c62316f2 0x1d5c3a784630742 0x6c43d084330eb2 0x3bec07d8abb02d6)))))) (q (q (q (q (q (w 0x13d478c87830b5e 0x1a5c1308c430d26 0x1c842c4826b0c46 0x6c43d082ed0ee6) (w 0x13bc2d780fb1576 0x310c31186930d2e 0x72c2c7474f9e32 0x13bc27a874f04be)) (q (w 0x72e31186930d2e 0x72c3a7c76b1515 0x26dc2678a8a8397 0x13bc0e585830ed6) (w 0x72e31186930d2e 0x72c3b584cb1515 0x60c6868a128997 0x1d3c3c185af02b6))) (q (q (w 0x72c13284cb0b1e 0x1a4c34b84ef09ea 0x51c3ea41cb8c46 0x392265c4e9028a) (w 0x1dcc18844cf81a2 0x2d6c66a47578f42 0x310e60f859c8eb3 0x34d611d822511dd)) (q (w 0x114c6aa8abb16bd 0x6c407d8f8096bf 0x1dcc5a2872105da 0xedc5af87a120ae) (w 0x337e00a8cde96bf 0xfc27c81691bcd 0x2f43b984970532 0x13bc0d882ed07ce)))) (q (q (q (w 0x374417d40bd99be 0x13344ec43e79fba 0x2cf45348935154a 0x1bcc35c829f0ee6) (w 0x12dc24f871519c2 0x1e843b982eb09ea 0x16d425b83e7082a 0x2f400780fb035e)) (q (w 0x29466f8b5f0146 0x13d412a826904c2 0x3c64311877709de 0x17242e085cd0b96) (w 0x13363d886590396 0x2d7e38a84150f41 0x6bc2da84b707ce 0x28c05e800f01f6))) (q (q (w 0x29427784f50b1e 0x1ae425b40bd8eee 0x1dcc007839d0de6 0xddc39a81b108ce) (w 0xe7617582ed082a 0x3c0d783e7096d 0xf943ab41af89ea 0x3f740d783e78362)) (q (w 0x13bc27a85a9073a 0x2f476789b90b96 0x17042e4869917ce 0x1ec478c81cb0b9a) (w 0xf9a0d7c6590c46 0x6bc2da8161073e 0x13bc05e89b91d9e 0x17242e085cd1e32))))) (q (q (q (q (w 0x196431186990396 0x41ca05ec7b117ce 0xeb20d7c0c71ae6 0x59c10c81af00ae) (w 0x15e27a81ad0872 0x38a438a8fdd08cd 0x10dc00384ce835b 0x2c46b9813d005a)) (q (w 0x163c64483110e42 0x3a0c0d48773035a 0x15c05e8b79082e 0x3c643bb84ef09ea) (w 0x72c2e485c10b9a 0x196431187b10d32 0x19640e585cb136e 0x13344fb40578f62))) (q (q (w 0x72c02b87770b96 0x1dac54587b10cb2 0x317c19082c480af 0x43fa05ec27f00f2) (w 0x5847ce41ad8cba 0x3f421981b4835f 0x2aba188c161074e 0x371453443218ed6)) (q (w 0xedc5188320873b 0x118c1f48b3287cf 0xa2c01a831c899b 0x163a01ac5ad08ea) (w 0x16b434984d30a6a 0x29a423e8d24899f 0x2194552890b157e 0x24c2db81751006)))) (q (q (q (w 0x264c32e84f3099e 0x438416a86c100c6 0x1e7c82b871d062e 0xedc4dc876b00ae) (w 0x3eec6198be70436 0xd218bc7730f62 0xc5c3d086850d22 0x13347ee84570746)) (q (w 0xedc18881b317ce 0x15c64087b11f76 0xd61f381690286 0x35520d9c5910739) (w 0x29401a84531cc6 0x1ec47dd8be70eee 0x26dc1db8b3d0b22 0x1d3c3b589350ed6))) (q (q (w 0x29652b8920806b 0x1f1a188c65d2255 0x25f455281130446 0x1cc3b587731686) (w 0x5e218bc439167a 0x433c3ff881f1be2 0x2d0c552811304fe 0x1cc59e83170ee6)) (q (w 0x1aaa18bc76b1216 0x29a483f839d8226 0x1a741f3c5c90747 0x40141348b3d0f62) (w 0x26e41d789f700ae 0x1d3c3b589b7062e 0x1e40898d7088af 0x25f421c9128899b)))))))) (q (q (q (q (q (q (q (w 0x172453484cd043a 0x413c4ad865d0d36 0x27dc22b85fd0c6e 0x9a44dc9005075e) (w 0x2cf402b87b1062e 0xc5e3a7876b136e 0xc5c0d98311209d 0x1d3c3b5803513b2)) (q (w 0x114c1d64457967a 0x2afc0a187130f42 0xb047c78173053e 0x9fc86787ff103e) (w 0x86c0898773154a 0x33bc134890b00e6 0x15c22b81ad1326 0x16dc59e81b30f62))) (q (q (w 0x1dac01a89d9062e 0x1ddc4fb43178e9e 0x1e8218bc76b062e 0x1a7479a870d08be) (w 0x29a463184a70b92 0x36543638abf155e 0x1dcc36087b1154a 0x1dcc836445393b2)) (q (w 0x114c827831114d2 0x15c4ec8935062e 0x1dac01a8b3d0b22 0x197c34c40358e9e) (w 0x172432e8e6c862f 0x11cc6f98f9488a7 0x5c0068e371f6a 0x267a22bc5c90026)))) (q (q (q (w 0x5c09f445f99e6 0x56c2298fa31a12 0x1d3c2ef83b904ce 0x15c2ef8cef0c6e) (w 0x99c3d887770c5e 0x3a646ff44cd806a 0x13f400b800d08ea 0x3cf467784cd1bbe)) (q (w 0x99c02b87b10bbe 0x19aa266c0350772 0x355483b8d4902b6 0x377c34e858f08b6) (w 0x99c02b87b10d2e 0xee44dc90b7099a 0x17345454057806a 0xd43b5805708b7))) (q (q (w 0x15e01a83b908be 0x56c7d18d091ce9 0x26e43bb874f0b9a 0x18bc31b845f17ce) (w 0x99c1dc84cd00ae 0x12da01ac7b1006a 0x284a02bc5350026 0x13363b5845f806a)) (q (w 0x3b8a267c4750b59 0x19640e545a98cba 0x5f401085988397 0x2c3c44e88070222) (w 0x584239462f9126 0xfe44ab447382d2 0x1ada342c23f06a2 0x105457e46918da2))))) (q (q (q (q (w 0x1c762038e788de7 0xe2617682f30711 0x159e1a6834f0acd 0x2c6a390c16101f9) (w 0x5c47ae474f86ba 0x1e7e1fa819c8eaf 0x10045c98e8b11b9 0x27fa3d8c76b14fa)) (q (w 0x29f453c89578802 0x1ec4537876b1a1a 0x1d5c3b68a7104fe 0xac44e48f411296) (w 0x279c1e083a91462 0x36ea3d8c0ff0ee2 0x1e3c20083971702 0x28f60318a3c9373))) (q (q (w 0x295e537879f1439 0x272413f89b91ee9 0x279c36b86df14f2 0x3d044a580ff0ee2) (w 0x1ec43b68a7102ae 0x29c413f89b89637 0x34343da8a569373 0x29f43b689b914f2)) (q (w 0x1e3479c876b1392 0x22144a580391636 0x6040bf896d1e82 0x1ec40a98157029a) (w 0x1dc44f383c101fe 0xf0464d8a6c82ff 0x29b20c0c7570dbe 0xabc1d4475782b6)))) (q (q (q (w 0x448c15383a88f63 0xf043ab8a6d1373 0x27247bc8a6c8eaf 0x1db450e8a711d7a) (w 0x29bc3b58ef714fa 0x6043b889e70eae 0x295e2f08d0c8eaf 0x109412189b11295)) (q (w 0x25b40a988670326 0x191450e83f7033a 0x1dc44f3818102fe 0x295c537876b14fa) (w 0x3d741e0875714f2 0x1ed4609417f82e2 0x1d5e1fb819c8303 0xd6c03b8e230589))) (q (q (w 0xf0412c81809637 0x32062b08bde97cf 0xad474790cb0595 0x40841d383a9066e) (w 0x1122644c3c10bc2 0x5fc5394cdf87ee 0x338614582d482ff 0x984677ccdb08c9)) (q (w 0xc363b8830c9aa7 0x3ce26b8c23b16f9 0x404a6dcc3bf0dbe 0x1bac5b34dc78b96) (w 0x1d7401d84e29ba3 0x2aaa6f3c09305be 0x307c4f289bd219a 0x9d435d4aab93ce)))))) (q (q (q (q (q (w 0x13f26f8c99f094e 0x1ba46be4e238c4a 0x9ce1bf82729afb 0x2c00a8cf31169) (w 0xf0445a4e638022 0x398c008800b002a 0x39b64db899f1cc7 0x245262ac6d118a9)) (q (w 0x18d47114e6d9cda 0x9d40088f6c9c47 0x195e44686569ceb 0x56c8548e9d0b61) (w 0x18d4789488d8b8e 0x3a0e0838f889cf3 0x2e4a269c4d3096d 0x191c72e4e8b9702))) (q (q (w 0x3a3e29a84b69cbb 0x3a761e987b51af9 0x1a8a75cc04d0009 0x387c6e046a3a02e) (w 0x33ce1dc8cf29d7f 0x157c305911b20e9 0x26ac36e907a9d9f 0x3b8e39c82f104ea)) (q (w 0x3fd2789cb531a0d 0x230a78cc7b707a2 0x398c46a4f358dba 0x1dc4467839d122a) (w 0x3b8c43a876f1336 0x266e12a8cf0922b 0xbc413a873920f5 0x2c00a89149cc7)))) (q (q (q (w 0x145434b49158022 0x1b7c48a88709dc7 0x1ce462a88731cc6 0x2c00a82f104ea) (w 0x2c00a88c30022 0x188434b42f18022 0x114262ac659122b 0x3d9a731c3610476)) (q (w 0x10e41d64f398476 0xbc45294f4182ce 0xbc600a800b0022 0x34da7a6c5850b41) (w 0x172c2d64f5d82ce 0x258432f8a531ecf 0x3db61788475044a 0x2dbe2e6815516dd))) (q (q (w 0x16c47bac15b1169 0x3db47aa85cd1f03 0x13b4279847509f2 0x174c5294f6d85e2) (w 0xbc423a85b11f13 0x8fc1168f550296 0x13cc27c8f6d1012 0x2fd20a5c2f109da)) (q (w 0x3d527b6c7a1207a 0x16e47674fbb9f12 0x21cc09d88709d9f 0x1c9475286910dbe) (w 0x2ba45ed87a51186 0x157c3408891112a 0x173c2e28875110a 0x194433484cf0b6e))))) (q (q (q (q (w 0x13cc23a84f90cda 0x2584217814b05e2 0x21d46368f9ea02f 0x2f9443686910d7e) (w 0x383442688c30e4a 0x11d439c835d089e 0x1b7c871469185e2 0x1a444388f9f9186)) (q (w 0x405c4048f670c8e 0x11d427c8961085e 0x52c17884ed09e6 0x3e7e1788f9e8d23) (w 0x30040bd81031d71 0x1e486886c918c2 0x3e7c438835d1b9e 0x2254403882717b6))) (q (q (w 0x22142af8681113a 0x173c2e2880910ea 0x16c459386470b6e 0x1a440f481670b6a) (w 0x13cc23a84f908da 0x52e0a582f109da 0x1c9446186df0d6d 0x11b617884750f4a)) (q (w 0x11620a5c14b1169 0x11d43d288c30e4a 0x52c529445985e2 0x13cc2768fbb0297) (w 0x3e02348c2f109f2 0x52c7aa8eb988ea 0xbc427c84f309da 0x11d42d8414b8d22)))) (q (q (q (w 0x1a467c48f7505e2 0x3d5608181110fa1 0x1cd2368c6d114a5 0x3dd635d86b70676) (w 0x22140898771119d 0x327c62f4f818ede 0x1e47c08771119e 0x21c452986dd10ea)) (q (w 0x232414f88b50556 0x3dd436888730d22 0x1ce4178847509e6 0x36a41dd83a48d23) (w 0x109427684f90296 0x294c17884f30d22 0x3e12348c8c3116a 0x4ec43946d180f2))) (q (q (w 0x230c39288711d56 0x2ba45ed87a508da 0x157c3408891112a 0x173c2e28875110a) (w 0x194411384cf0b6e 0x59c46489610cd2 0xbc427984f902b6 0x19a2236c66d0d22)) (q (w 0x19b423685b513a6 0x13cc0a58da908ea 0x11b617884ed09f2 0x13e41ce8f352101) (w 0x327e17884ed09e6 0x6443a8b0f1d6d 0x11642438f1911c6 0x21cc4648c9f10e2))))))) (q (q (q (q (q (q (w 0x1db4467888502b6 0x223c32385b10f1a 0x1edc2e587710ede 0x11b440480351ece) (w 0x52c6d484750776 0xbc427684f909e6 0x52e52988b50d22 0x1166361847d1cfd)) (q (w 0x13cc27c814b1bfd 0x40ba0a5c2f109da 0x1e52236c55f2236 0x2b6c66a86af071a) (w 0x1a4623e8b0f15ae 0x3e32357c6591df5 0x2352404c7b90b12 0x235264fc11f025a))) (q (q (w 0x2c2a6d4c14d02ae 0x2d4c76b4b0b8252 0x20604090f49bff 0x35ea75bcadb0f31) (w 0xfec1188799178e 0x1b742528e4c9daf 0x2df61208b7c894b 0x3cd61ad822908a1)) (q (w 0x3e062ab860f0d05 0x3927c2c4ad2259 0x336a29dc0ef0a76 0x198c2d74f8986d6) (w 0x3e7e1fb8ace9f1b 0x2c5e2b08b1716f9 0x16b266fc35d19bd 0x5ea7ddc6b70a86)))) (q (q (q (w 0x391a80bc0690096 0x28bc62f405b80b6 0x18a40064a2f80f2 0x12b4643502f8c76) (w 0x415e57e8460990f 0x77281fc62d207d 0x33a2836c0f701f6 0x17dc0dc4ce98216)) (q (w 0x41ce21283a48373 0x10860ef842103cd 0x41d61fd823508a1 0x416a7b4c3b91ed1) (w 0x19642d7505b8a9e 0x15c43d98692a0ef 0x42de2dd8db2a103 0x3e5265dc5bf1975))) (q (q (w 0x17c15b4f95894e 0x1434237405f85b6 0x16646ed806700f2 0x2d8c084817d038a) (w 0x42608688050ff2 0x429a086c76b20fd 0x11be4ae8947022e 0x37aa77ac2291de9)) (q (w 0x15344218b411bf2 0x81c341864b0aae 0x2b6c428889d1b9a 0x182c3ff8805100e) (w 0x1e4c72c87089bd7 0x157c2a6886f1016 0x2c3c456860b0aae 0x109c22750cb95b6))))) (q (q (q (q (w 0x1a0c44e8853040e 0x2b6c6e68df92196 0x192c88242078c16 0x1f5410388930d06) (w 0x373c65d81470fa2 0x8fc6f590b71b36 0x173c4f442078c16 0x20c23eac9e5084f)) (q (w 0x16c26f5d1091c3e 0x16ec6db50b7829e 0x37cc251800c9b6f 0x13ac29c84a49be7) (w 0x3eda436c86d1eea 0x432e2fa85370a2a 0x43863408ac71975 0x3eda75bceb71179))) (q (q (w 0x3b4a87fc57f0ae6 0x27a2769c4ef0c6a 0x2772882c9dd02b6 0x16bc4f4512182b6) (w 0xf343c68d090d1a 0x342892d1050bc2 0x87c5e443418682 0xcc0775129947e)) (q (w 0x99404485890332 0x40844de835b11ea 0x26f2895c3450bc2 0x27d41ae8ffb9ff6) (w 0x39ea895d1252256 0x49c4f38a3f183e 0x23d273dc0ff025e 0x17840cc80891a56)))) (q (q (q (w 0x39ec4f283cd2256 0x2cdc2fe89ed0dfe 0x34ae3b691250d82 0x23d451f8eb71329) (w 0x1bfc695826504b6 0x17f459b876d13da 0x10bc5e4499593ca 0x27d452b89ee9a57)) (q (w 0x34224cac3cd132a 0xf344ca8b65220a 0x27ba4cac5e10cda 0x44944ca8b658dba) (w 0x2d965b29124932b 0x158c1f58af10e99 0xac47a81e706be 0x2bc609386ff0112))) (q (q (w 0x5c45788bb30331 0x1b043b689ed0bc2 0x27944ca8b37224a 0x2656093825b16ca) (w 0x44943608b8915a9 0x27b437f8b65183e 0x1dbc4f386170eda 0x3fec4ca8941166e)) (q (w 0x1b5c4f74995a24a 0x2656892899513ea 0x134a578c3fb1a55 0x29344678cd31a0a) (w 0x3b0c64d44d3948e 0x6543b78d6f0b62 0x265452385e109a6 0x10bc89444d38cba)))))) (q (q (q (q (q (w 0x25942698ef713be 0x27741e689410cbe 0x29344f443cd93d2 0x3fdc0cb811d119e) (w 0x27745d98a4709a7 0x17840b883cd04b6 0x96c26943cd932a 0x291c0b88bb30bc2)) (q (w 0x2f32269c99513ba 0x134c4a08a478c2e 0x1c9c81a43cd879a 0xf361e68b3689a7) (w 0x16bc0ac814f119d 0x2d9608e8ff6966f 0x26541e68b3713d1 0x1e44c643cd8bc2))) (q (q (w 0x265619f82fa931b 0x395259bc25d11e9 0x57c2674e7b8b02 0x27b275bc5af02ca) (w 0x2c3c6164ec3985a 0xf5a882c8611ff7 0x38ca892c15502ce 0x15f47db4e3384ba)) (q (w 0x94c67851298ae2 0x1a7432c90fea257 0x18d47db512d8d2e 0x97c89686250b52) (w 0x3b5e30b8ed6a263 0x185c3cd8c3f1ac5 0x23d48988941147e 0x1bfc3b789e7165a)))) (q (q (q (w 0xf3448c8b3913da 0x1a5a899c76d13be 0x92467a8e4f1f5e 0x35742624faf8cbe) (w 0x20042de8c1f02f6 0x1dbc42689e717b6 0x8ec25d876d089e 0x246489888f500ea)) (q (w 0x3ebc4b2842f079a 0x3ebe1df89dc9abb 0x23d46ae835b137a 0x277c89989f52262) (w 0x1a7432c91289abb 0x291c59c51358d2e 0x44ac47a4a479282 0x26f483b835b2252))) (q (q (w 0x25941df81670cee 0x237421789dd10a6 0x8c452387971792 0x27d46ae8941147e) (w 0x246459c89df2266 0x23d2523cb91079a 0x152c2b1869b04d2 0x218e4318fb09abb)) (q (w 0x177439c869f10d9 0x27943b784a70dba 0x44ae3b689ec9f63 0xc447ba4fb19f62) (w 0x2992899c4a70dba 0x279c24f8c1f0b7a 0xf3448c876f0b5a 0x2ce437f8d5d0976))))) (q (q (q (q (w 0x1edc3b689ed0d86 0x29964f78fb10b96 0x35b26aec3d1208d 0x25047e385fd043a) (w 0x23d41349131225a 0x12ec60f85bd11c2 0x26f45e6891900f2 0x1db44f686ff1aba)) (q (w 0x2ce43db83cd1f62 0x411e32f89650b96 0x26527a3c5fd1e8d 0xf8c3b487670632) (w 0x44b60b38d1a932b 0x44de3af836d0e6d 0x302623583eb1811 0x44aa241cc590905))) (q (q (w 0x19f262ccb391d9e 0x12cc3fa5139a032 0x44ee0b389dc8feb 0x178c8908b1f13dd) (w 0x27ba890c9e913ca 0x2fac33c513d894e 0x336c2334beb8c16 0x45062e78b0ca27f)) (q (w 0x227a89bd1370ed1 0x127c25389e5183e 0x2e444fb514393da 0x342e3da8d0aa28b) (w 0x25948a3c1670b5d 0x24ba8a4c6470ca2 0x279c4f6892f8b76 0x2594113876f0eda)))) (q (q (q (w 0x2ce40ad81671232 0x89c497514b93ee 0x1db448c89e713da 0x27dc59c91210ede) (w 0x316662c89e6925f 0x27dc8a4892f0ede 0x274c4b2492f93ba 0x27748a4914b125e)) (q (w 0x27ba497c9e913ee 0x27dc49789f51a16 0x1db44fb492fa28a 0x45263b789f6a243) (w 0x30e412884831281 0x86c5e5865112ca 0x27a42e989191812 0x45244f3860b08fa))) (q (q (w 0x1ed449785b7130e 0x44844f6837f07a2 0x27dc3ea89f71672 0x1f544fb4483925e) (w 0x24bc2e289e89797 0xdb466d4c0993ee 0x30e661c82471196 0x27a4890cd8b12c9)) (q (w 0x452e4fb89dd0ca2 0x25042b08b370301 0x261c03c898d17ba 0x182c4de892f0b6e) (w 0x307c24190cd1672 0x45144fb89dd0eda 0x452c25d8c0913ce 0x60466689188303))))))))) (q (q (q (q (q (q (q (q (w 0x27dc3ea892f13ee 0x19448904181925e 0x27d449785c518b2 0x27a44fb89dd0302) (w 0x2eea0c0c92f1796 0x291a241cced1f12 0x191463589e5219a 0x1db46ae86d71a16)) (q (w 0x27ac4f787b70b96 0x29923eac9f70302 0x27bc3ea89f5208e 0x6064fb818113d6) (w 0x1f562ee86dd0f19 0x19e20c0c18113d1 0x151c1a0492f8aaa 0x1c403487ca8683))) (q (q (w 0x59c12382148a8f 0x299674989dc931b 0x3a3c02e80c30425 0x1e5c76288dc966f) (w 0x28fc7e381430462 0x18942d789e71282 0xf3448c85fd0c42 0x44bc7db4bcb9672)) (q (w 0x145486589e91796 0x1a3c0c089df13ee 0x27942de89e69797 0x2f7629a856b224e) (w 0x279c2de913d13c9 0x2f747db86210b5a 0x246434785152196 0x27a45e589f7079a)))) (q (q (q (w 0xaac559468f93d6 0x27741df8d3d0e6e 0x1d8637583810ec2 0x1bf43b0876d1555) (w 0x225456d8bdb0f26 0x1a0c2c5858d1126 0x152c2db85cf0b8a 0x13d433685150bfa)) (q (w 0x277c347823f1672 0x22ca3b0c9f70302 0x1e4c72c87dd0e02 0x1e94299832d1b9a) (w 0x205456d8ae903f2 0x19fc44e88931122 0x25920fcc651085e 0x50c196c1f92276))) (q (q (w 0x27843b085af1167 0x432c2fe854b13e2 0x8fc4fb8b390bda 0x27a40c089df0d1e) (w 0x27a42e98a648ec3 0x7e44b24bcb9232 0x16bc0a1815517bb 0x17b459c89f113c2)) (q (w 0x29de2e98a769813 0x27dc86587611795 0x2f2e2e285ac8ec3 0x3edc31f853513d2) (w 0x1e3c28a90cb0ec2 0x27dc59c868f0cda 0x2f2e5e5863e8ec3 0x14542c58e2509ea))))) (q (q (q (q (w 0x13d429a8bca8b17 0x8e41964bcb8a2a 0x18a477589410286 0x2ce42fe89f113c2) (w 0x3cac75b432d8bda 0x5dc4b280ff048a 0x30240a1891903f2 0x27c44f087890b5e)) (q (w 0x227440385ed130e 0x22ca604cb390d06 0x2ce42f689f113c2 0xa9c16e8aaa9167) (w 0x84c59b80e11d56 0x2f6c3a9875d048a 0x1e5c1f58c09112a 0x16d42fb858d0c82))) (q (q (w 0x22cc2d785d31232 0x2ebc341889315b6 0x1d842c5875b065a 0x152c2fe818113be) (w 0x1a3c3368bcb1f6e 0x14548658b390f1e 0x113a070c9e913ee 0x3cc0a38111064a)) (q (w 0x19440fc842f1b3e 0x174c48c80e112ca 0x39646e688b30b5e 0x224c429881515b6) (w 0x27c44f08683113a 0x279c5d785ed0bfa 0x3edc19686410376 0x277c4f485151796)))) (q (q (q (w 0x1e3c2a590cb0302 0x1a3c33689f71672 0x246453b896481c3 0x16ba079c23f045a) (w 0x3cc07085cf2276 0x1a3c4f4818113be 0x50c5ee90cb13ee 0x3cc07085cf0b5e)) (q (w 0x27a45e58fb70bda 0x277c3c7868f0cda 0x14544fb81811672 0x27c44f085fd2196) (w 0x15945d240e18a96 0x162e3318964865b 0x1636328842f0f49 0x190633186651f6d))) (q (q (w 0x1a02347c1551dd9 0x1aea3adc651044e 0x1cd425386d30676 0x21426d433b8e66) (w 0x1d762758a548e67 0x123c3b0c0b90a49 0x22ce14089ee891f 0x27da52ac3831785)) (q (w 0x1b3c7c24aab9672 0x2e9603e90f4966f 0x12fc26480470941 0x2f0e1228f5c808f) (w 0x2f2e326854d0cf1 0x2f7634d80e10d2d 0x3b62604c1610751 0x3a0269ec3830f72)))))) (q (q (q (q (q (w 0x191c5ef4dcd825e 0x38962d885af093e 0x3c3a0d5c1ab1b01 0x15487a4e598ca2) (w 0x196432e8fb69d03 0x1b6c7ac90529d57 0x8f47844ec58556 0x3bb666d84609db3)) (q (w 0x315a784c0c301d5 0x315e1b58d7319b6 0x193a787c25f0d29 0xcf4068464f8a9a) (w 0x224c5878bfc867b 0x3d6619f87349e57 0x3d7624884731b95 0x96c00481271da5))) (q (q (w 0x310e5878c429da7 0x2bfa7c2cb0f19a9 0xc3c1984aff82aa 0x15ec040430f87c6) (w 0x35cc21a8f908663 0x8e449d4f89848a 0x1c0418a329277 0x178c2e987711fde)) (q (w 0x59c5184a338dbe 0x5140a390389f23 0x5140a387ca9fdf 0x97c3188d26a073) (w 0x411e2558f9a9a4f 0xeb27accf590d71 0x37ee1578dfb067e 0x3e6a44dc14b1135)))) (q (q (q (w 0xbc44d94f9b8966 0x432e0b48d329367 0x448609181331135 0x2532458c8b10a15) (w 0x29b44f48a8d1076 0x451641d8948a25f 0x138a83ac35b20e9 0x9a42d4514b8af2)) (q (w 0x8be085822ea29b 0x44720a8c1512219 0x1804783510d8b12 0x3b96772867d0d02) (w 0x2d140b08bd119a5 0x28c425b85b097a3 0x41dc76f4f07968a 0x93c2f090929dbf))) (q (q (w 0x18843168992a127 0x44760d082168c43 0x2daa8a7cc5701dd 0x33044d942f185e2) (w 0x9ce13989b296d7 0x44b2660c15b1b51 0x198c53b4da98cbe 0x437612990dc94ef)) (q (w 0x6b2874c63721d1 0xf446e841ad8b92 0x448e0ad91229ba3 0x3d3221ac4350e39) (w 0x17247ca471d84a6 0x3e562e78b1e9e9b 0x446a84fc63d213d 0x12b47dd511b8b72))))) (q (q (q (q (w 0x11b62dc846c9f77 0x2652368c5bd0da1 0x55c7b44995861e 0x263621c898c9ed3) (w 0x34da76cc5bf1db1 0x1ee42014d37848a 0x115e27e84568807 0x3b12252c4eb0949)) (q (w 0x97462b4ec58016 0x378e1ad8de298af 0x379a649c35b1925 0xb9c2b34de78dda) (w 0x159e774888085cf 0x4342440c5bf2135 0x16fc870509b8b7e 0x2c5e1208b16a1a3))) (q (q (w 0x1a92173c2e706ad 0x8b40fc43578d8e 0x1a960898b4a83f3 0x3425a5c1251669) (w 0x438607780e70666 0x177e04d85df09c1 0x27e649b811313f1 0x2fa61fb859517d1)) (q (w 0x6a666d81a92225 0x42f6312865b2179 0x307285cc4772171 0x15c42a44b7596ea) (w 0x44b6006889aa227 0x330a8a8c1a3033e 0x1c5c2924cc38aae 0x3f741d251538176)))) (q (q (q (w 0x2828abc3af22ab 0x2bca8acc009001e 0x4b47d4515b8802 0xcc60598330a2bb) (w 0x2bf466d80b103c5 0x295c644515f8876 0xeec6094c898782 0x197c7718cf0a2c3)) (q (w 0x38d62c48e349dc7 0x1a5274fc19f1d3d 0x429a8b1c5730cba 0x90c8595165885e) (w 0x459e2fe9050a167 0x190a48ac65b1229 0x3bae2e58eeb20ee 0x2ac28b4c4a71561))) (q (q (w 0xefc7ef516b8dbe 0x24637816f21ca 0x3f7c8098f5898df 0x321c50a83bf0556) (w 0x3d66546916b0b96 0x3f7e546815b1429 0x3d664ed8f591561 0x3f32872c11319a9)) (q (w 0x1b1c4234fcd84ca 0x45ae431813a908f 0x3d6415c8c9b1429 0x45b654685e10f1a) (w 0x45b68b683c11429 0xf0479e8d09111d 0xf041d44f3d8bc2 0x86c5b28f3ca2df))))))) (q (q (q (q (q (q (w 0xd74224844f128e 0x320c411884f0782 0x2a9c7ac916f053e 0x45b43038afb0eda) (w 0x10941d34f3d8cda 0x3cf61e08f3d22df 0xf040cb8a4d1519 0xa7c7048448a2e3)) (q (w 0x223c08e83a9128e 0x64c684806322e2 0x1b241e0835d032e 0x96c237494794d6) (w 0xf0479e916f128e 0x181c1ae85e1142a 0x3d64336916d15f6 0x29f2237cb391fbe))) (q (q (w 0x11be23786078ede 0x251e26c851b1c99 0x3d64535839d1671 0x181c553846f126e) (w 0x2ddc79b446f8eda 0x392c129808d15f7 0x392c4474e098b06 0x160c3fb916919a6)) (q (w 0x2b043748a150bba 0x11ba447ca8d08de 0x2ac444787392266 0x18942fd446f951a) (w 0x174471f488f8346 0x1a3e2e8868e9c7f 0x3cf6155904b1565 0x382a7efc4b51c8d)))) (q (q (q (w 0x10e4433513386b6 0x45b64518dbca2d3 0x6d20a8c24b02a1 0x174479d41b58bf2) (w 0x3e143ff424b82b2 0x34964308d249e77 0x2d8c41588db0f15 0x12c2508cd510b6)) (q (w 0x5e444f85590a9e 0x218445e874d1802 0x1bfc1ae87ff103e 0x1e423e86c71f0a) (w 0x181430a85689057 0x27a43b88a8aa2e3 0x228c46c8cfca2e7 0x45ce1ce9172a2eb))) (q (q (w 0x10cc7ee8b3319c1 0x16fc03c8ac89667 0x33868a489e69593 0xc6e18d85230e45) (w 0x148e7db84b719a1 0xfbc2148ed50f29 0x12ae2558e429dab 0x27ac09d83cd1231)) (q (w 0x22f445f911b17b6 0x2aac37f86c50e9a 0xc7c80388ce9c87 0x20cc02080ad0162) (w 0xfe43e581e103ce 0x3e9c27483eb07de 0x3fc01381030bfa 0x3e143eb880b0f2a))))) (q (q (q (q (w 0x261c5878ad715b6 0x1bfc36289e113e2 0x165a013c5bd1556 0x45d45b183ef206a) (w 0x2a7c19586a7114a 0x207c45e8c0104f6 0x1e41ae86ff0d8a 0x97c013427b8b7a)) (q (w 0x16f413d8f851866 0x27ac47a83cd1232 0x157c2ac854f0ac6 0x27c44f28c1f1c86) (w 0xd74555869f13c2 0x2b5c6da8aaa804f 0x1b74757427b8d8a 0x9ec23b89e90d4f))) (q (q (w 0x27a213dc54b004e 0x9c25d87959f62 0x1f2e4f789f719c2 0x1c943e58ea513d5) (w 0x2aac13d88bd153e 0x338401386dd06ba 0x348213dc9ef13ee 0xd741e689eb0c16)) (q (w 0x1f2e55586ff0d8a 0x27aa452c23f1b6d 0x1f2c48c88a50f2a 0x9ec3a688c51132) (w 0x27dc67080270976 0x2aac37f86c506ba 0x6044ef402793de 0x17444d4027804e)))) (q (q (q (w 0x9ee0cb8cfb17f6 0x34323cac60b19c1 0x1f2e3d985cb148e 0x1692405c80b0545) (w 0xb4c7e848c58926 0xdbe1bd836e948f 0x3102555c24919ed 0x2ce44a08a3f1f8e)) (q (w 0x142a600c18113be 0x1e4c4f288af185a 0x2b6c5768f550b2e 0x50c0a383f9161e) (w 0x324c50b8bc91096 0xf3448c89e11dea 0x10bc59c89e90e72 0x3072457c18113be))) (q (q (w 0x1bac2d6876d0a7e 0x22ba620c7b30b96 0x27a42e58bdd0436 0xc444f248af8f66) (w 0x16f44574ce193d2 0x3edc62089bd19c2 0x189447a89e712ca 0x1e3c89886310492)) (q (w 0x2f741e689191672 0x1ecc75586930bfa 0x190a457c9e90b96 0x2ce43c784f52292) (w 0x172c3d98eab0d26 0x4332321c8af13d2 0x279429187cb0eda 0x27a42e58fb70d5e)))))) (q (q (q (q (q (w 0x449469589648a47 0x277c59c85231aae 0x3aac5ee821b0302 0x31063d989e90b96) (w 0x3104670cfaf1b8d 0x22bc51f8eeb0c86 0x1e3c75586930bfa 0x172c0c089df1672)) (q (w 0x3cda321c7b313d2 0x22be28d8521148e 0x27ba523cce113d1 0x1db44f290cd0f96) (w 0x28fa3e5ca4713d2 0x3bd422588f52262 0x8944f485cb1672 0xf3448c818113be))) (q (q (w 0x1e9439288b29883 0x10bc620884915d2 0x27a4323865f12ca 0x9aa459c18113be) (w 0x18d489288cf1c72 0x2f7434985af18a6 0x1ba41eb87f71166 0x291c4de87cb1aae)) (q (w 0x172c1e681810c86 0x3b22321c7b313d2 0x371c1df85fb03f6 0x3aac89a90770d5e) (w 0x15c407091290a46 0x1ecc32185830afa 0x7ee4f485cb079a 0x3b0c291cc3f15a9)))) (q (q (q (w 0x3fc621464393da 0x2b463d81df10c2 0x33440d18eb7093e 0x94c34a854b21fe) (w 0x27944f689870cbe 0x43fc8448cd08f97 0x1b0c37f8c1f0a96 0x1db44f68b2d11ea)) (q (w 0xf3448c89e50b7a 0x7ec4fa914913ce 0x277c59c89e90b96 0x3fc82848b38302) (w 0x27b456d8c4319fa 0x27bc36f8a48948f 0x238c3d289dd0e4a 0x191c75580b3148e))) (q (q (w 0x259421788b30d2a 0x185c4a087cb04be 0x26f447a86430bfa 0x1db44f68027165a) (w 0x6044ef89e50b7a 0x27d42e583cd1232 0x45244f38b3903f6 0x3ec44f743cd93d2)) (q (w 0x27a40fd89f50976 0x8b42c541fb879a 0x45245d740f381e6 0x27ac3ca8b38879b) (w 0x59c549458b83f6 0x2fc472c46439f22 0x7ec4f5864312ca 0x1db460f83bf0b16))))) (q (q (q (q (w 0x2432321c9dd000e 0x3fc0938ebb147e 0x24640ad808f032a 0x7ec4f589e50c86) (w 0x27b41df818113be 0x2ce42c589dd0eda 0x1bbc58a89ee8c87 0x190c5e6479593ba)) (q (w 0x379c3e046438f2a 0x24640ad8edd0072 0x3d443b789e70b76 0x190c1e689dd077e) (w 0x27ac59c878f0302 0x14f45e8464383f6 0x2d144678cd318a6 0x190e3ca8643077e))) (q (q (w 0x11b67678e5d08d9 0x307a321c64313b9 0x7943b680e10d4e 0x10446780b913de) (w 0x165c07f8f5508ee 0x36cc4b286411b3e 0x2c3c884882d1062 0x22744498853100e)) (q (w 0x19f418583eb07de 0x246411f8f4f1836 0x27c449d89412246 0x277c0fd89eb13c2) (w 0x190c4de858b0302 0x279c4ee8cd30c8e 0x2462070cb392292 0x279c07085bb2246)))) (q (q (q (w 0x27740fd89eb2292 0x1a7c8a189ee81c3 0x16ec44a8bdb2256 0x27ac48c823f1c4e) (w 0x26f40c089df03f6 0x279c07086470c86 0x44e2320cb392292 0x7ec4f589e5079a)) (q (w 0x384323913d0b16 0xbd23cad14913ce 0x2f4a04bc4a9012e 0x127c4c382f500c6) (w 0xf3460f86c71d02 0x1604059809713ca 0x3edc33488f51282 0x86c07982410472))) (q (q (w 0x1a7c01389f50f2a 0x27ac0c089df130e 0x190c4de858b03f6 0x279c07085ab0a7a) (w 0x9e89586412292 0x44f42d6409794ca 0x127c5f740e1804e 0x13d431f40f38b66)) (q (w 0x25c48c42f589d6 0x307c89d80f2812f 0x81c4b2858b13da 0x27c4013914913ce) (w 0xf344f0818113be 0x25c59c81fb13d6 0x190c4de80e113ca 0x1c1a013c9e90eda)))))))) (q (q (q (q (q (q (q (w 0x25e1fc83511c7a 0x22c2070cccd004d 0x10b461685971066 0x2ba475287250f4a) (w 0xfbc1fc86d7161e 0x306c4fa88931122 0x27c462c8e271e9e 0x27ac11f80270b6e)) (q (w 0x279c0c089df03f6 0x30b489540f39672 0x279c2c585b7161e 0x322a103c0270b8a) (w 0x1e241f5831d1462 0x1bf446d87690f2e 0x27b46168ad316c6 0xdec05880ef0eda))) (q (q (w 0x23d47cd8bc3048a 0x27d42a585610dae 0x81c4498d4b114a 0x261c60089dd02ce) (w 0x279c2db818113be 0x19444b286471672 0x27a42e2858b01e6 0x27ac4f28919004e)) (q (w 0x109c4f780e103f6 0x2c44104027804e 0x12b432e8f5a81c3 0x606018829481e7) (w 0x5f40bd814708fd 0x366c274886f0a8e 0x7ee3258cc30c9e 0x7ea103c1272175)))) (q (q (q (w 0x1ebc7f341fb844e 0xe0c2c38d38879b 0x17441e48afe87f3 0x9e01389f68793) (w 0x9a213c5410df1 0x1044013458b977e 0x14262848c508823 0x29f22d5c5c118a9)) (q (w 0x73c72a463f8c1a 0x19060638245042e 0xf62321c7ad16e1 0x1be60c88193012a) (w 0x1c1e32d86611a61 0x1e2633286631a61 0x2cfa3cacfdb1411 0x1e2454047cb8c52))) (q (q (w 0x3462448c0b31043 0xbec4398b7903b6 0x32406380c31a62 0x2b405980b1134e) (w 0x58c50441db9122 0x85c10c819f10e6 0x2244056824503b6 0x76e4d380b10f2a)) (q (w 0x28223cac2770639 0x22464bc8a230872 0x18ac80d8aa7151e 0x48c013811d1256) (w 0x34c42fd812514e2 0x18ae10780c9033e 0xc6429284d50935 0xc3c1f180ef05f6))))) (q (q (q (q (w 0x406c2bf81e30d2a 0x2246448802689ab 0x22445538bf51ae9 0x24ac31584d5151e) (w 0x49408e812314e2 0x67c0ed8245134e 0x83e10780c70192 0x67c1078d811501)) (q (w 0x145429b8d30841f 0x77c18785f501d6 0x84a26ac9a703ba 0x2a9a315c2451042) (w 0x18d431e8a8f1122 0x1d3a315ca710c56 0x2a3c55185bb047e 0x273c05085850b0e))) (q (q (w 0x38aa3a7c54b1256 0x15fc3834891847e 0x297c2de8891151e 0x18c2a5874f0132) (w 0xc3c51180e501d6 0x18ac0f1915f07d6 0x4740918a711256 0x191c26a80ff024a)) (q (w 0x9144d3820f0426 0x10940cf800f03b6 0xc3e21d8cda841f 0x83c21dc15d1411) (w 0x28243908a80841f 0x2a020ecc19f03b2 0x25e454784d58cbe 0x49408e8a711256)))) (q (q (q (w 0x9c55381d903be 0x8440638c7317ea 0x9144d3843b042a 0x766107819f03b6) (w 0x77c2fa85151a61 0x84407580f70a6e 0x336c063836b042e 0x9144d381d91446)) (q (w 0x766107819f03b6 0x118455283bb1411 0x2a9c54789791446 0x1a9c52f443b9256) (w 0x19e454e855f154a 0x199c2cd8b0f1126 0x288c21d83831546 0x2a3c55389790b76))) (q (q (w 0x24ac80d85150c7a 0x191c0648d3114e2 0x3fc092811d0b46 0x8442fe85f5004e) (w 0x78c57581dd042a 0x67c10781d920da 0x3f2a0ecc1db048a 0x3e242cd80e500fa)) (q (w 0xfdc4498a23161e 0x199c5f5867902ca 0x19b430585b90abe 0x191c06181db134e) (w 0x297c27784eb0716 0x1c7a072c2450662 0x2e94292813d1eee 0x39454786350afe)))))) (q (q (q (q (q (w 0x76c12283310936 0xe2c2c881d910e6 0x39641087390f1e 0x9145d285811041) (w 0x83e0ec887303b6 0xe0c4498f0d01d5 0x16ec2cd8a23161e 0x83c4958fcb12f2)) (q (w 0x30c0ed82450c16 0xe2c32381d910e6 0x4f41c18420841f 0x2e94075849b22a6) (w 0x1c1c2c483310c6a 0x394551820f151e 0x21cc06181db048a 0x1e3c1c5859103b2))) (q (q (w 0x6442d3806081cb 0x1fcc03e8ccb065e 0x30c4d380ff1f96 0xcc432f81650cca) (w 0x2a043c4863d048a 0x79c20b8a22841f 0x10ee495813d047e 0x1843e1832f1f9d)) (q (w 0x2a72030c5a70ba6 0x315c03085b10966 0x10ec030c07d1996 0xe2c06181db134e) (w 0x1ce431e81650cca 0x21cc12287890662 0x168e32f8a8f03b2 0x30c0ed89a700c1)))) (q (q (q (w 0x1ce431e81650cca 0x197c12287890662 0x79c1f5839280c3 0x22743f18061027a) (w 0x76c28b85a30d02 0x16e431e85910c8e 0x1e241988a5f0abe 0x2a0432f8a8f048a)) (q (w 0x3945538739041e 0x1860ec88730716 0x24ac21d80631c55 0x83c0308ba521ea) (w 0x191c0ed87390abe 0x16e431e838b0b22 0x9143c4833114be 0x197c54781d910e6))) (q (q (w 0x1860728aa71502 0x83e2c087130a49 0x18f424d80611546 0x2a9c54087890662) (w 0x21cc0ed824501ca 0x4472030c59103b2 0x3966b9837715fa 0xc2c0df80230155)) (q (w 0x2ae7ae84de8047 0x23120dfce2d1135 0x56471641d98c5a 0x25bc5d5894c83b7) (w 0x10ee79586828617 0x1db44a8449b8c16 0x1a0c449911b0936 0x96410d860b0abe))))) (q (q (q (q (w 0x25645d5897a89bf 0x137e12c824d09be 0x1bac6858ce514b5 0xf4c5ae87b50f1a) (w 0x284228bca0114ce 0x2a222d1c5171d3a 0x3e54556462b82b6 0x3a742d1862b1512)) (q (w 0x1dc401345178a2e 0x18ae1dd8e468b47 0x1b7478187d5094e 0x199e2ee87b71e32) (w 0x1a9e5338a89155a 0x1e32383c3d12281 0x1b7478184a70c56 0x18ae5448707155a))) (q (q (w 0x18ae31585cf1511 0x25ec38fcd8b1421 0x1dbc53c860b1cb2 0x166a3a7c83f1132) (w 0x1d3c54447898c16 0x299c31587ab1582 0x145c49986a7152e 0x20863b78a788e9f)) (q (w 0x224609a81251135 0x1d3c452c5bb1041 0x145c49986a7152e 0x2c3c4498e588e9f) (w 0x1db44908aa29163 0x275c3a788210226 0x1d3e2d185171266 0x2086544888712f5)))) (q (q (q (w 0x367a443c9b30ca2 0x1dbc53c860b0226 0x22cc11388209167 0x2b0450889b3110e) (w 0x1c7c54448218f56 0x20844ac8bab12f6 0x1eac560874f114a 0x24cc3538a970c56)) (q (w 0x18ae2d1851714ce 0x2dfc6e8833721cd 0x11ac1f1899509ae 0xdfc1398b0d08d2) (w 0x9ce37487b507a2 0x44ba1f1cfdd1409 0xf8c20984150716 0x1ed42ec846908d6))) (q (q (w 0x28121f1ce6b0b9e 0x44c65644158866 0x101c5468a6d09af 0x38a420a846507d6) (w 0x173c3da85d907c6 0x39ac2e7899f1cd6 0x168c3158cb307c7 0x10564208792880f)) (q (w 0xeec2eccc6b1415 0x168c203827307c6 0x45848a242738c56 0x1dac52c8a6b1402) (w 0x9cc4cb87b50ede 0x246a139c62b0b46 0xf8e49186e90c8a 0x248c1f185cf124d))))))) (q (q (q (q (q (w 0x18ac28b827307c7 0x101e290913684e7 0x2ddc73880551e6d 0xf4480945218b06) (w 0x355c2e78a7e8d4f 0x1c7e37483bb0c8a 0x114c33384071f65 0x17d42c186e90f6a)) (q (w 0x355c34e8cb5060a 0x110c50390670b06 0x18ac139871f0f6a 0x199e6858a60880f) (w 0x172c52d471f8776 0x101c52e8a010e3e 0x296a139c62b04e6 0x25aa203c3d11b8e))) (q (q (w 0x29742f38d8b1c36 0x1dbc52c8617080e 0x16dc10d84011402 0x1ed41e886eb0f1a) (w 0x1c7e3b58a6a880f 0x19446cf4407880e 0x2964089860b0e9f 0x29743da878d0b6e)) (q (w 0xf44375876b14d6 0x984123896b0ede 0x101e10d84071292 0x20863b7883b14b1) (w 0x1db43ff90cf14bd 0x97452e88fb20be 0x44c410894904c2 0x271c2db876f14b2)))) (q (q (q (w 0x145c1398667080e 0x3fe453a44079932 0x101c38f46678226 0x101c2ec8a04880f) (w 0x1c7e0898b308bb3 0x50c6cf89d30f99 0x44c53f860b0e3e 0x173c5468a6d0436)) (q (w 0xeec3228d570b6e 0x101c3b586e90bb2 0x2a0a139c76f04e6 0x281482587b50e0e) (w 0xf44586870706fe 0xf8c20382730f6a 0x33a2139c5a30a2e 0x9cc31543e39d16))) (q (q (w 0x176632d888e880f 0x40ba315c15f10ed 0x18ac44d8ecd1c82 0x226a315c5c31656) (w 0x174413784a70e66 0x18b63168b348c8b 0x39cc6d2824b1135 0x1c7e751889a8e0f)) (q (w 0x1c1e1e285d10e0d 0x1cce08f814f1db9 0x342444d826f19c9 0x56c2e8824b1e5e) (w 0x8542a2821084df 0xebe1d780269043 0x221e0b481611135 0x392a447c407157d))))) (q (q (q (w 0x3c7a452c6d9094e 0x1a72459c0271866 0xeaa2fac69b0bea 0x1362467c05300a2) (w 0x5a40b0847308ea 0x334c83b8df288e7 0x3b2a26cc5c902c2 0x1b646f848f58cb2)) (q (w 0x17562ea862c921b 0x54c869837908c1 0x3962316c3b90872 0xa4c8ae49199132) (w 0x182c309894a8527 0x1f7442284309277 0x35ec08488508863 0x21166ce8c188213))) (q (w 0x246a4a0c5cb1409 0x1534440494d92f2 0x8fc8848deb1682 0x25961f68ad89103) (w 0x14c46618d991102 0x201c5a98851113a 0x44c0be87ff100a 0x298c079047e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,2435105338364073656324),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(17,1207024627612819469),(18,10773348923201055662093),(19,1474612),(20,128450877253388956818538501),(26,139103321989303),(27,544758907139040309621623595156),(30,1026920227352682521),(34,32038932580277570557501449),(35,812187197062827180696059584580),(36,86441664369572614550798343),(43,8486484173537817460935),(45,8560329690579020873879),(47,4706088545755186001186284773867656),(48,4624941558950696396677753244131381),(55,84628054238694337497210885),(64,62871558931741709610090631),(75,4612140917726900461600),(81,900812294652559497),(82,32644834507255021478117396),(85,38552297649236088443385209427043041416),(94,732891939054826197901163962393),(95,8191075032088661450767),(101,6862963503626974257287),(103,69823398966405338145874054),(112,72845455256526777952116878),(114,4503172830366779974592985813885070),(116,62870636581021727692275848),(121,8523409190181364228249),(132,153824247064411083608796539857914082598937),(134,2072676),(141,20771337599837721755763337266649415684),(156,7822243731756700311687),(157,99135643833552435346219033),(160,15385147562958430838861),(165,80273342496881),(168,6789117975588439728263),(191,1121512867729973332),(192,8707908163810150654085),(206,436884902009806879),(211,986374640124461203),(212,66195809909387146512580765),(213,968376734893375635),(214,9445746396616157946057),(215,7932969247590541787283),(217,1117002664724045849),(218,1004404982089482395),(219,4503234731599910820776388678795406),(220,995397782834733202),(223,72544072545535531374755972),(229,9445872500154771898583),(233,15089819494550180372486),(236,8302007727800557142149),(237,1040450275608043655),(242,67405731857672160349945996),(252,20771337609745473827176091053120020502),(253,58491711151697928902122291996607635481),(254,7047381403118297317523),(255,8560118009301034123397),(256,67405731727066671241920652),(258,557121078272726585324201902213),(259,65287897924442826694860933),(263,76473450412173454421926028),(279,84628054238687739957616648),(293,7933005276386017091719),(311,72543482182154138043023513),(312,9335137996365679403184),(313,1121528811319328840),(317,4868313155729237254552852064575624),(320,1071984270166909129),(321,11363649248705133256724),(323,10773348923201055662084),(329,7121289988699245977733),(330,8707908163811694452869),(331,810742502202318980),(332,1026919682631073957),(333,1026915284316102788),(334,1026919682631049348),(336,436900846605934617),(337,17614096554156082120668583234478899241),(339,1121523314164293729),(345,633893309312739995191453434013),(346,1035923583082487942),(347,574473698252265855907775185030),(351,1040449724912951449),(357,7969822193993922060423),(368,122113314206249757130006560),(369,16644874324),(370,8892402627796626940069),(371,152464114477142015958780081212701322723377),(372,1806001728584532012),(375,65289927187904618030112904),(376,905324691513958536),(378,1135030266232471759),(380,65289927228437014676447380),(381,102266259734690),(383,96725429056282854917668884),(384,1711436584655921197),(386,9187564039927510933664),(387,10773348932546904498180),(389,64683361223140220921905205),(390,9187518997882446733481),(391,7121303503895436451997),(392,123709488226505),(395,77379554481079565960872095),(397,138554371768461),(400,2072806),(402,1753254225954763819422961832527388271059811970501207703556),(406,106389641527148872808505361),(408,61964864567030738534408327),(412,67102172214685994126139542),(413,8855513641600037798089),(414,927846537203146886),(416,131402243891334),(417,42041723999407240355317562715971682449),(420,14610298719827592028177),(425,1387177408666705956),(427,8620303886529794436096299058405384),(434,277330607695589446404865884176),(439,1085469776657268881),(450,58035486781451014327402643),(452,1080966726785761424),(455,160950945671151468505186172948),(462,3726625148993387438105),(465,76473708576452513513152537),(471,106115288719412),(484,4361215775017439414165979865186344),(485,9445854480807251845289),(486,626470504780333200254396809376),(496,1878035133500973082),(497,4612122896730717134873),(499,5132063715993442374446538249543705),(508,72845197092181738700021895),(513,596755108134178589692453453983),(515,136902150586440),(520,139101174472756),(522,4612172457768235859988),(527,7084410015749225414812),(528,5111711971772587458231506138464396),(529,1135011022027219100),(531,126457260597391),(533,17614096554156082120668585983861948447),(536,32038895686787773401235486),(538,1139516821147476115),(541,240188176162224716726678061085),(546,999917328065290399),(550,178283314408939000453610389508),(553,9445746393866841956512),(554,7933059319581075726472),(555,68010121102126211715899504),(556,37783101282028116576018452),(557,136354543116441),(559,139104865755329),(566,534855081346283545791690350665),(567,138555177050236),(568,99136086640987943949901891),(569,4706053883131596377779641322233988),(570,896305396087570564),(572,262470492295739760873408970758),(573,9150584978438899556484),(575,15089819494548301324294),(577,633883637574137173534135525521),(578,11953868506667541897220),(579,75263934175139180162859165),(580,11953940565911115702276),(583,71334740861516989435453573),(587,1026937276964864197),(588,6510933288656715076720604962226208),(589,309514329519480530407497400349),(590,1026937276964839556),(592,179225630400518),(594,616563963442890313427863593161),(597,70126220906302428157190279),(599,999917328668999815),(602,963883583378350214),(603,1035941177416278150),(604,1035945575865442438),(613,2150158270771006118226982751887364),(614,16980385985),(615,67103352950414751847989380),(617,20771479621279251839931340023090495532),(618,1026944425065177188),(619,4612122914324513988633),(620,68010010372119423368839315),(623,338961118208031973529155230659727956975669),(628,15053020595190753755202),(630,923326993851793540),(632,9187491977934352736390),(633,932334193106534532),(635,1441187618107940889),(636,986377388634980484),(637,64986551926768805078007944),(638,119860593524899),(642,1711436583582441549),(644,208915598516293),(645,13429734148748914237484),(648,1139543210634780829),(651,1121502420355907656),(655,972895730502197383),(656,348489191426502555652731212554983773364384),(657,1535796199994204252),(660,13577312604388730724423),(664,17614238555784828809422213758983675929),(669,7637744768020833730696),(675,14647043593583743614985),(691,569517707998534876020811677844),(692,2271892347914856037619194541916176),(709,869298643609600052),(710,1720435537305149471),(720,68010194889103605864071327),(721,2039860),(724,77379554463065167384281233),(725,9445746396066402181280),(746,1013427027905683604),(748,123709756268701),(749,15089914069593136472110),(751,70125999509340898131779737),(754,41210611658986026705897795244264685713),(755,633900564306683885593407455384),(761,1860038329325281306),(762,9445746396066469249184),(769,12986944727089064181789),(771,138555176222804),(776,106389051190796770332639261),(781,2150173130585465956269840052797468),(783,1071983720276877513),(784,1117016417478811854),(787,1139547059999383758),(789,72543740499637508886487197),(790,72844901921771205661286553),(791,106691098178264085825789957),(796,2398346974699089813524),(799,9298113844446847803421),(800,4888610422728648514998616997470353),(801,76473450434700799750308045),(802,594281042256102087718092349572),(805,106389051204313617334009887),(807,106389051190797869844267039),(811,262472306053458110236139733022),(819,250093207522957676140120186902),(827,11806479192864883712025),(834,2535558721303479567159450793091080),(839,7933005262641651941521),(840,8458074322377402419128994452021301),(849,2292184663456931848695686485114912),(850,15384980920974782668825),(851,9187564039927108214953),(852,4381532850569854018338797873340548),(853,3726625148993387438100),(854,548888),(855,1013430327178879111),(872,84627943648308485461057558),(883,1013428127148531847),(889,9334921801041160978591),(891,107),(892,41210449345230768672756609262206222481),(893,517249969057446105599272303691146228449284),(896,309519165997544756919495245870),(897,9335174021312796885161),(899,72543482182159085711130777),(900,13429734148748914294828),(901,13429788193594314162220),(902,5132046386948807711423298992128176),(910,8302025743298309906577),(911,594276507640364201115080867972),(912,968374535534575763),(913,1135037413527748780),(918,1648379043718479921),(921,64987179224165797961343123),(922,131957436039342),(923,131407076245678),(926,16711991380),(928,1026938374059368485),(935,29319845722927818644643860),(939,563003284097769503),(940,11400542749499083792404),(941,12986944725439259861017),(942,123160269267102),(944,71334740861516989099909253),(961,8486502191785355886792),(963,11806353092076257017881),(964,12544348973408136634388),(965,1711436585126027349),(970,8707709976289488240677),(974,14020088505352482988085),(975,436884901539864605),(984,1040432681274695830),(994,1751936540138848260),(995,250090486259217874363265220616),(996,6003850754157854623380473691291652),(997,66196547783641049131622548),(998,117658348167263),(999,959367336615452819),(1000,1823994134176776196),(1001,3318039),(1002,9445854489055199830200),(1003,1878051628054650948),(1004,229252201357332),(1005,66498779238544706425299091),(1006,1769972931565568044),(1007,62870636653085369849487502),(1008,2109588500407897883215809248149512),(1009,3547445),(1010,65288783422205408773849223),(1011,3318025),(1014,3350797),(1015,3481873),(1016,3547409),(1017,626464157218677831915835392145),(1018,1040450275608289415),(1019,972895730502393991),(1020,3514653),(1021,3350807),(1024,3449113),(1026,3514649),(1027,3547417),(1028,8892344074404938391697),(1029,2084287481365972679897392408163465808743493519574215000105),(1031,16980574292),(1032,3547421),(1033,3383583),(1034,3547423),(1035,3252517),(1037,2292184663456931943283924251574304),(1038,3252519),(1040,7637807818416556556438),(1041,3481897),(1043,3547433),(1044,64987179116064012466552977),(1045,1393950400152331895954711253466991300538736660),(1046,1783483730447679532),(1047,2515281263158786803703400460992540),(1048,1819512527466643500),(1049,1842030525603495980),(1050,1040453574143418569),(1052,169335864131637),(1053,68725181423645),(1056,209460522156052),(1057,14942340130748496445506),(1058,2292152473388800982618916373340180),(1059,89464237222577361335427080),(1065,3547457),(1066,3252549),(1067,309517654397557393561750044704),(1068,3252551),(1070,3252585),(1073,99438318113909847708147753),(1074,3481929),(1075,1121500773102117017),(1077,3318109),(1078,5050914272654343878444839620649158),(1079,14610298737421724516418),(1080,756685010740740136),(1081,1026900988382969956),(1082,900800198816596040),(1083,999917329072070806),(1085,89464347903039054343864345),(1086,1711436585461260333),(1090,954843394345042004),(1091,1080982120351064196),(1093,864771401797632064),(1094,69521167687169556727668870),(1095,131954348261448),(1096,1080981019094589574),(1100,3514721),(1101,131951194325124),(1103,812119194395110487953636663321),(1104,3449189),(1105,3481957),(1106,72846304000439192561197189),(1108,963859390498128004),(1111,42540184500303976445697538473367904425),(1112,12581116358017209851929),(1113,954862087518232597),(1114,100065357119620),(1116,871547570167862407739535269919),(1117,34156213156235533949059120),(1120,3481969),(1121,126453636186244),(1122,8117540287063461625989),(1124,684627416702812184),(1125,633898145016036472503902929055),(1126,1008886589873487968),(1127,855785096552194183),(1128,3137917),(1129,4624934140076169162931527503552660),(1130,117657543164036),(1135,131407076188334),(1136,34156139297190099395354641),(1144,1531272257522393141),(1146,77380144799410672321093833),(1155,8782540869556344792471200375939080),(1158,132506654941347),(1161,12101519024299241398313),(1162,77379554476576516424859807),(1164,15827743314990090936345),(1167,8302025743298712903840),(1168,1387164214124421140),(1175,106389051217826615441088529),(1176,1040453574142976135),(1181,954848891298914397),(1182,107598382910851808959569961),(1184,136904298930358),(1187,574473095154568256077478568134),(1190,55011733165667320592867381),(1194,37782510954694208404062237),(1195,4612194980714175078429),(1199,217897094246462164817825415188),(1200,711649014467035166),(1202,11363577191111498047513),(1204,12349366422),(1211,64987142326173496997847065),(1212,4612122914324849532953),(1216,8523364128893101547655),(1217,1026915284316102793),(1218,8117436686676624883865),(1220,8301958157414907936913),(1222,67103315957858958371430554),(1224,1878056573977665577),(1225,136354073264332),(1228,8486475169636828758163),(1229,77379554463065167451660447),(1230,12986944728737324933137),(1232,1441187618040832017),(1234,72846082535909922618753184),(1236,58337349301477046526050328),(1238,4706053878899433496267874852995204),(1239,1387199398966370324),(1240,563003284097843229),(1241,1966243),(1242,495449289687171103),(1244,616563962963130836376729337953),(1250,176475643224084),(1258,2150098845719447346883892655210500),(1265,3136239255646682480669),(1273,7140220300586809573379527779024904),(1276,9297969744653746610197),(1279,4612194980714644938793),(1287,1878047777884643353),(1291,26598766387497142648471569),(1292,77380144857964065217847501),(1299,72846340956972236735357093),(1300,152458630924802334858062705820768063848457),(1303,2048741269480584687254327867416598),(1304,1040432681274646678),(1305,616563963442894801631710593177),(1307,1117003217700716560),(1308,9187383865151929393302),(1309,72846082639502610793832584),(1310,7969822186296668594185),(1311,810733703222796349),(1313,77380144799411771899838671),(1317,10957874945921974403120),(1318,7969961814377993674887),(1319,279807093712985176152765308945),(1321,136349240836228),(1322,77380144655278989489971345),(1323,9187564043226247004313),(1329,111225344864155832655675433),(1338,84628386424209449414762518),(1339,1121516718168203417),(1346,968378385771577497),(1347,2292152473388800928553180386721800),(1354,56494056020445599575089881925162156036),(1359,111225787599531549271654441),(1360,13577312602189103489072),(1364,4612172442924828844057),(1365,77379554463061318959358109),(1369,596757225156464094129975386278),(1370,279801047940044865693445947409),(1372,12839492374438441771036),(1373,103914654621847),(1374,68010268698602296885616785),(1378,2892073),(1379,2892057),(1380,240188780772654411993527296020),(1381,828761848849604741),(1382,6383316631413488566420),(1383,2398355985748044578848),(1384,4612194975767178092576),(1385,37782916814591228778291273),(1386,1711436585461653596),(1387,3416421),(1388,1387155418501259289),(1389,3416445),(1390,3121505),(1391,11806425149670295044137),(1392,37782916796577930048897056),(1393,131401304367238),(1394,837758051981418645),(1395,544759509646406076895413289100),(1396,3383679),(1398,1013428127551529110),(1399,84627943612266493228793864),(1400,4612100385329381629981),(1401,1387141674135953433),(1402,77380439978838845611835432),(1403,72846304000439192561197192),(1404,1482876),(1405,42540184500303976261194066740095746184),(1406,869299742987010207),(1408,227799103071321209012989624332),(1409,176475173322772),(1410,9187383865151929393300),(1411,33249039131139350811099168),(1412,3449141),(1413,68008866570379870677942408),(1415,3416405),(1416,29319919527920164816945172),(1417,1044962120432017577),(1419,240188176162170665285282242577),(1420,11843246596168339816480),(1421,2109551357672841624852033526038545),(1422,2629941),(1423,1040450275608436886),(1424,15347983837391013412896),(1425,3449173),(1426,3247009800328159985684),(1427,1121520016703086742),(1428,240188176162224716727684694036),(1430,309519165702374330993159118865),(1431,176478999003198),(1433,3914978002217119378890358059499653),(1435,1085494519158989007),(1437,9445872508951536042172),(1438,2072660),(1440,262470492037476332793191841836),(1441,2072628),(1442,968375087236718727),(1443,127007083520182),(1444,7933005284632488460420),(1445,66498890031623881197068435),(1446,7969961827575153287318),(1447,8560262140434176327816),(1448,633883637721715640168799756436),(1449,3416373),(1450,12416524441),(1451,9445872508950931939516),(1452,9445872508949925167261),(1453,2793781),(1454,14563876936),(1455,9445872508950931841197),(1456,2292162368747832821461460438949908),(1457,3514709),(1458,75263934134592488791523475),(1459,72846340790327503502999688),(1460,725165861937872960),(1461,869287647755051080),(1462,1153060607593250925),(1463,1013428126947205273),(1465,72846562326919316090921136),(1466,633901471333153050184327495877),(1469,7969862734086948462728),(1470,11806353092076122742801),(1472,3121461),(1473,209460992057364),(1474,563000534983155732),(1475,563003283292266521),(1476,1715930838636208196),(1477,169882935853116),(1478,4612100382582011887636),(1479,136902620119112),(1480,136902151184436),(1481,1711436584387518493),(1482,16711860308),(1483,1337602078234935316),(1484,7969952819276588228756),(1485,1878069769794920477),(1486,9445818464106941358256),(1487,3568467720956407339791542307979041972538581052),(1488,15348200035464847687728),(1489,1711436585125765173),(1491,279803768798005822050959261713),(1492,13134590746619499946025),(1493,4612122915973311488029),(1494,136901614051368),(1496,2292130184724220264900957787332628),(1497,136901613223960),(1498,517249969098023311461261407400700556984364),(1499,954873084379930713),(1500,7822320290747717984280),(1501,633883637721715641268445642897),(1502,7121294493398921978018),(1504,1387164214594281513),(1505,549710363957796167558068674705),(1506,1715930838636208164),(1507,3121473),(1508,4612100385331395133472),(1509,12986944727638820380745),(1511,65288783422205409042309253),(1514,136899399221272),(1515,711652310518341665),(1516,1441205211434975263),(1517,3449161),(1519,2109610787560398836092710112460808),(1520,1040449724778725448),(1521,900803498021822473),(1522,3449129),(1523,75264524470949538398707865),(1524,126035128763687424691183637),(1525,37782510954694210551939132),(1526,37782510945687010961489952),(1529,1139531116677685405),(1530,1139514621251829917),(1531,13134550210372281212969),(1532,89464348029142593159110694),(1533,7969822190145161552008),(1534,12544222867670566346781),(1535,136899399024664),(1537,8412616123095850721344),(1538,1117012568047149199),(1539,136353871945927),(1540,968375087236694163),(1541,29319919509904114892136477),(1542,13134536684180303421481),(1543,37782658519639600973553724),(1544,89464679944432381115809817),(1545,633898145016018457555637633181),(1546,9150490364358582894632),(1547,2398355985748044546068),(1548,106389641527147772021833753),(1549,37782510954696409776357408),(1550,633901471333153050184327495884),(1552,96718677692073663508422681),(1553,4612172442925433061408),(1554,4612172442924828983328),(1555,3514697),(1556,18777455051247683161416566340153802760),(1557,89464237222577360865640473),(1558,12544240884268300673097),(1559,15975276702193544232968),(1560,4503148070659668846165739286274198),(1562,812119194395142014800429916168),(1563,819740904289640469),(1564,77380144655275689210273949),(1565,812122821172569331841160781832),(1566,972895730300788883),(1570,217903139096790560809752379400),(1571,105565935476894),(1572,563000535318700052),(1573,16711598204),(1574,4612100396326712680473),(1575,1026930678417760325),(1577,999917878961954963),(1579,544751954487240799467821211788),(1581,1878051628054650900),(1582,12544200349672429494297),(1583,89464237222577360865640456),(1584,99136086609449551411879961),(1585,1117025213370474697),(1586,2109610786955935926285395390889992),(1587,15385039467768931754009),(1588,475423382946137693177195593753),(1589,9187518998432269648040),(1590,1080989268317118505),(1591,338959789750898980033278638524391283015813),(1592,37783101282028116576272420),(1593,851279847053607069),(1594,123314344747336099095494722),(1595,2292184664666116030829683314130976),(1596,62870636594536924620898437),(1598,10330793722806957973524),(1599,217895582757038166813528195080),(1600,2109610787560398804565860903165960),(1601,89464680070542517336350758),(1602,229251731456020),(1603,1040455223477985487),(1604,616566985646740855215235473558),(1606,1387199400644091929),(1607,2695449),(1608,153824413136773489157576177274299103756308),(1609,26598766387497142648487953),(1610,756683907134595081),(1611,240188176162202172338382995464),(1613,70427898954367079189643417),(1614,163281033789460),(1615,963869836328476806),(1616,227807566732794247322431307784),(1617,2629913),(1618,1950105371452669977),(1619,11843206029682604687380),(1620,2535581005434293326926520235851801),(1621,1265562078732263444),(1623,12987512183940916641824),(1624,217897094246408121622296969236),(1626,136903560470592),(1627,16711598164),(1628,11843489787245924392968),(1629,84628386370159656816549910),(1630,716158662482231443),(1631,1157562006184059030),(1632,100615582834820),(1634,1040437078246555688),(1635,42540326459839134726127979782523256977),(1636,235299515310100),(1639,136903761772697),(1640,1013430327178879174),(1641,972895730301067411),(1642,12544240882069075992596),(1643,1117010917370028164),(1644,5192923328738667914020240177209492),(1645,869298643609600157),(1646,7822320299543273734169),(1647,96718677764131257546350633),(1649,1117009262330716185),(1650,69521204589656107308613785),(1651,61147003104702867452716371966354128924),(1652,11363757328497979400217),(1653,11363757346091306352669),(1654,633883637574137181230851162269),(1655,633883637795502612615481524381),(1656,77379554463065167451390111),(1657,968380035038994585),(1658,77380144799408473029337248),(1659,77379554463061318959366301),(1660,77379554476576516559077533),(1661,65289410679057909577621637),(1662,1711436585461653564),(1663,130857386434599),(1664,309517654655852345188548050980),(1665,15643401971191922327581),(1666,70428452361209932601024662),(1667,1387164214124249093),(1668,7969822190145161576581),(1669,9187564043225643098296),(1670,9187564043226247266488),(1671,9445602261634725044384),(1672,77378373745326614956466321),(1673,633898145016036472505312231584),(1674,1040435979876753583),(1675,6973432271944817221673),(1676,855787295844065437),(1677,1013431976379195542),(1678,846777897163235461),(1679,127558852092039),(1681,187475122028636),(1682,1030000268677159626225790099464),(1683,9445746392766927315089),(1684,77380144857962415681773744),(1685,4612100385331260686367),(1686,1085494519158849702),(1687,812120101421584147895967621137),(1688,1026940575633997924),(1689,1040432681274491015),(1690,711647910324084761),(1691,549700692145365843257385468049),(1693,1711436583582269469),(1694,8892402629996791210129),(1695,101167352111254),(1696,111527244178577625526616072),(1697,70126220906302428157116551),(1698,1080943079768596521),(1699,96718234826097955610812433),(1700,77378373727311667563593878),(1701,106389641527147772022104089),(1702,72846082459336082153635976),(1703,8855121781692070961176),(1704,8855464055267173736489),(1705,633893309312767021187264168093),(1706,1139516821281816738),(1707,1121528813467541688),(1708,1135033560404074557),(1709,1121514518205350023),(1710,9445854489054595784873),(1711,1878069771674361916),(1712,1878060425221546020),(1713,102762421323924269040902169),(1714,812122821762973238486863740936),(1715,1967621539120944879433193013616665),(1716,123709487833241),(1717,10367484548974702526484),(1718,227807566732794247322431291400),(1719,954862087519248519),(1720,11806208974137992618001),(1721,869296994543485073),(1723,123314603042287727034376258),(1724,8762280754662050493778749854973984),(1725,11806425149670160670752),(1726,9445854494551147217049),(1727,65288783476248604302254213),(1729,968361341596369043),(1730,968373436358566035),(1731,1116998822943662096),(1732,1445706063827083332),(1733,1121514517668749471),(1734,968380035106267295),(1735,1117010918041362462),(1736,1134993975838253151),(1737,1117010915759415428),(1738,1117018059497611305),(1739,1026918033095172228),(1740,12986944727089064615968),(1741,84628054382804577703632915),(1742,1589821251902939156),(1743,29319919527920164816551956),(1744,13577880060690558484528),(1745,136353871896775),(1746,65289927187903518518485139),(1747,1117015317564457119),(1748,1013428127954034847),(1749,14564368408),(1750,62871559003799854209179781),(1751,869299193969549462),(1752,106389641527145573804253216),(1753,8052809885671217246535492279984153),(1756,9187518980837935972488),(1757,114857251049340192068108348),(1758,13134550210373489336356),(1759,519970067997303138912428745599190470869036),(1760,1819512527936544812),(1761,3910970977696532979718),(1762,1117009261793714201),(1763,9187564039927041032361),(1764,194071185047614),(1765,1040449725718405270),(1766,8117540287059971874949),(1767,84628054382809525573066757),(1769,812120101089506725772310945817),(1770,1441220604597854240),(1771,108312969494662),(1772,84628054328766330044620820),(1773,12544200349672429264915),(1774,12986944727638819995679),(1775,9445746396616225054880),(1776,2109588490735310581551822616559624),(1777,257518126937652015980712460305),(1778,968378385771577503),(1780,972895723387936791),(1782,72845418376549429549342860),(1783,8892371093253319286929),(1785,8043748802220925706402),(1786,2271899778577775274351287710793772),(1787,13023797650400015990792),(1788,14905446628855839596585),(1789,1044962119425319062),(1790,1085495069048758447),(1791,1878047778220187677),(1792,77378373745326616365891759),(1793,11843206029682604670984),(1794,614081131044552415654418989201),(1795,227056533880894),(1796,5192893615759762727192690240397445),(1797,257511175503540295367743766536),(1798,4058707070319363227680),(1799,1139547059999326365),(1800,1117010917370028062),(1801,2109588500407897874208609993408520),(1802,13171443665532405186568),(1803,309516445619311720526128717865),(1804,77380144655278989489987729),(1805,37782510945687009619083295),(1806,102763306844202650837688340),(1807,14942340134597927993410),(1808,14610298741271156064322),(1809,1013431426018992285),(1810,35893516975670961113532713167101362184),(1811,106390084249006641368006681),(1812,1085473625552068770),(1813,240188780625111979652970348552),(1814,1040450275608019079),(1815,125731864331660682236395552),(1816,15385147560759407583300),(1817,77380144655277889709908113),(1818,72846082454832482526281868),(1819,1080983771162443888),(1821,66195625320336024197562508),(1823,8523395679382079217814),(1824,972895730905194655),(1826,574473094970082794893887996036),(1827,8560329690579020873862),(1828,72846340893919642727358599),(1829,8560262142083443769477),(1830,574473094970082798742581878982),(1831,77380144799411770892746909),(1832,8191327264457543311495),(1833,66498484090639526938181777),(1834,72845455265533977341075596),(1835,7140220300586809573380627290947616),(1836,12986944727638819987481),(1837,1117002665260949529),(1839,7674638256168252850309),(1840,11806208974138261053457),(1841,11806425149670160539665),(1842,1711436585125814325),(1843,122608969900183),(1844,981886983952621719),(1846,1335320),(1847,557139212270719285252192338054),(1850,1044962121505898659),(1851,76473450290564718738555040),(1852,68010268680581851062206621),(1853,72845344585069535083765900),(1854,1932094823381630996),(1855,309519165813126859626725482516),(1857,14647097636781151133702),(1858,69521536635570077278847113),(1859,8892375604549394137252),(1860,77380144830940816776732848),(1862,14056855885013754445856),(1863,1035942826683719814),(1864,309519165813126863475016474677),(1865,999917878961954969),(1866,1040455223679312073),(1867,29319919509904114892144669),(1868,972895730301067417),(1869,111225344855152483302383633),(1871,557140118928181498678174949518),(1872,2292184663456931934276724996833312),(1873,7969822190145161560199),(1874,1121527164670107745),(1875,55616491367525793297211525),(1876,77378373727300121617735825),(1878,633883637721724649017456173201),(1880,477902286077402023408285507729),(1881,812122821762932697843544301585),(1882,77380144848956865694474416),(1883,8191327264454925869188),(1884,65289927088808932613865604),(1885,102762421346446116274118676),(1886,4612194980714980483113),(1887,262472608284849956900842233900),(1888,227807566732794247322431307796),(1890,596756921153905564072180588677),(1891,12987016787981636984849),(1893,77380144799411771899830473),(1894,8117540287063193264261),(1896,4612068860134003310621),(1897,8301958157964865118341),(1898,563009331411771440),(1899,309519165960628743625435750425),(1900,10330613570575056158737),(1901,65289115531152180200521876),(1903,68010047315151562520797317),(1904,187470759501844),(1905,77379554463065167250063519),(1906,3925101313739088712783034078501311690052042784),(1907,1607840595865575444),(1908,118761685901462),(1910,477902285929783029324777259165),(1911,77380144848956864352092305),(1912,75263602133731558665928852),(1913,66498890031625530464845957),(1914,11806208975237504294929),(1915,1121523865665151129),(1916,72846082666534654589804701),(1917,122060287959175),(1918,84628054139606348796665864),(1919,9187523510829600923783),(1920,17614238560735380151424580822902341649),(1922,77379554490089514531545245),(1923,534855084335047944535723548822),(1924,62870636594538024132509831),(1925,12987232960764153921624),(1927,68010268698602297355378833),(1928,1441187618913247257),(1929,1878056573507633157),(1930,1121520016703283359),(1931,968373436022988947),(1932,1121520015763841193),(1933,65289669010057028514816133),(1934,8781695141207319584934),(1936,68010268680583500598075549),(1937,111225344864159681416273961),(1938,1387177409069359140),(1939,62871706577752443885592712),(1940,72845344589573134576918664),(1941,13023838213587014688797),(1942,11806353092076257116189),(1944,29319919527918511992283156),(1945,1950105372258115613),(1946,11806208974137992667153),(1947,72846340934460285912645768),(1948,84628054292737532555853841),(1949,10367525081371348901908),(1950,596757225156464085333815197865),(1951,68010047175511386971357332),(1952,968380035039019167),(1953,1711436584052072501),(1954,131957436039345),(1955,9445746397711977652305),(1956,591805464962424588981524570308),(1957,1008928926910234782),(1958,8892371098751414640836),(1959,37782916796577929780437024),(1960,9445854480807251861673),(1961,77379554481079565961142425),(1962,14942245541958624911366),(1963,106389051217824415410806801),(1964,1135044010395533352),(1965,8302034750497363517593),(1966,69823399142073764716929186),(1967,11806208975238309601309),(1968,29319845722927818577518612),(1969,29319919509904113415725076),(1970,3579064713798186410004),(1971,1121520017173307590),(1972,65289927228437014676447367),(1973,106389051208817216156344337),(1974,42540427899124553931712959405897261206),(1975,14020088508101866037301),(1976,1116979029519540358),(1977,968375087236694169),(1978,1080991469421576390),(1979,8744747577974843482260),(1980,1040449723704877209),(1981,16644743268),(1982,25692072022796618007052313),(1983,824258249356419222),(1984,106390084249003342296588320),(1985,16711991396),(1986,15385039469420346941460),(1987,11363649245956354154516),(1988,477898356109135971996419629198),(1989,89471357805394803795492870),(1990,986407080079646870),(1991,89464680084040120937947153),(1992,8523364137141049565343),(1993,93091014645392451370721300),(1994,1121523315238314134),(1995,72846304000435343800713412),(1996,68916889154720540321357977),(1997,1044962121572868231),(1998,869295895434592406),(1999,4611978786491584512032),(2000,59847953106111429574983815),(2001,65289115526649130328965268),(2002,14610330271413866733609),(2003,119688268305299409180672066),(2004,7121289988698641997972),(2005,5608458752491461615640),(2006,869283249036984348),(2009,119860593524918),(2010,126458468614348),(2012,1013398437112283152),(2013,1044962121640239311),(2014,819754098429173781),(2015,59243416400319521383055493),(2016,14905446628856040955950),(2017,8264952076524132671509),(2018,8855247886883912065045),(2019,810733705034899477),(2020,8412399899736201928725),(2021,8412526029114077519893),(2022,68010047175517984041107601),(2025,107599010140684363212816420),(2026,8264848494286016135264),(2027,1040432130579177619),(2028,1013398437112578076),(2029,860288145685758111),(2030,869299743725289634),(2031,574474001590633507422337302662),(2032,633883637721715633571864240285),(2033,72846082535910472508784797),(2034,13577312604388730609711),(2036,68010047175525681025196180),(2037,1335348),(2038,1116993323573371012),(2039,2150098845719631791801134525636612),(2040,76473450434700800018342033),(2041,1116978479696093205),(2042,9445854485755054194857),(2043,75263934134592488791523476),(2044,1265567024185417748),(2045,15385039471619571621961),(2046,131957435982015),(2047,68010047270111171421732997),(2048,136901614182424),(2049,1117016417478754461),(2050,1117016417277452433),(2052,815238954265788563),(2053,1117016417612955807),(2054,871584748436930410112016973849),(2055,58337681405931764137042065),(2056,9187564043776003080376),(2057,9187564039927108141225),(2058,55617266207344130883035289),(2059,84628054328765230532993031),(2060,13023856230184749015113),(2061,1013431426018943123),(2062,13577312604388730724400),(2063,77380587521269540660175005),(2064,1121528813467279513),(2065,1085493418036633764),(2066,1153058407294771353),(2067,574473699433001609407595872390),(2068,9150301219222755262596),(2069,9150598490336890831049),(2070,75264155630653003640676503),(2071,995412629462950021),(2072,7342632904284024488068),(2073,279808000481105357465559973932),(2074,2535563671855448907461402672087084),(2075,106389641527147773028409361),(2076,14647012049144898576388),(2077,5030394142592329814526847285927956),(2078,1040432130981879958),(2079,77380144799408472895103136),(2080,77380144848956864352297136),(2081,217897094246462164817825398792),(2082,348489191426497603892315798599155198771376),(2083,1044962120633344135),(2084,5756068766866458976280),(2086,75264192587187691981635608),(2087,1139547060267884750),(2089,6752283041383941660822),(2090,633883637721715641269385265314),(2091,477901681466873220910678278303),(2092,1121523313090568342),(2093,20605326109423714648438051064108302364),(2094,77380439947316950446899353),(2095,84628386437713650757304337),(2096,1950114167545733140),(2097,1535783001827647508),(2098,1085494517682479270),(2100,614065411171605323936621305887),(2101,2292187139941215097370564656316460),(2103,1117024664284897353),(2104,1117003218775326857),(2105,101167352037439),(2106,11806479192864413949969),(2107,1013430327178879126),(2108,9150648037628500541540),(2109,1080991469421314214),(2110,1117018055470555173),(2111,16980574308),(2112,75264524615086170844102863),(2113,28412671639275495575904288),(2114,5030582337589516297595698359279764),(2115,89466672481051857104838697),(2117,549700692145365843807275499662),(2118,62569327476838052316414088),(2119,4868293345967529398097962876371080),(2120,6789226072425796722838),(2121,9187491959239500570760),(2122,1873533183275270192),(2123,30527775301255134706008105),(2124,100066161860671),(2125,279803768797938268057018507284),(2126,77380439947315850935247001),(2127,77380587431177754084917405),(2128,1000352269977598010409617891360),(2129,9335083938325132976273),(2130,1004404982089474194),(2131,2398355985748044677140),(2132,999917329071923353),(2133,1040432131384615062),(2134,84628054328779523714351121),(2135,1013429776953188485),(2136,84628054292730935486103572),(2137,67103463518287554891948182),(2138,614083548268930287712825688198),(2139,972895730300821651),(2140,8560226109437931724809),(2142,9445746396065931976861),(2143,77379554490089513927573649),(2144,819754098697609237),(2145,1035913681906868245),(2146,1000289707808124493122297569312),(2147,56825417196149820615712908),(2148,15089945617330784911409),(2149,1040449723772100743),(2151,1878056573507805204),(2152,240188780329932554224498057238),(2153,828762948294140054),(2154,515041393876433066745964642444),(2155,9150544413602230616196),(2156,66498779238544706290983045),(2157,67103020796430335752716433),(2158,8301967182756440096913),(2159,67405252188283597323616392),(2160,515045321926098099812703469702),(2161,574474000446768720772995268740),(2162,102762421305909870531616793),(2164,9335137992517186986129),(2165,89464347903048400192700433),(2166,1000352269719303060980098236441),(2167,122113314174702019414401056),(2168,8191345273908451582099),(2169,119687567112829833253822501),(2170,62870046294216368882516103),(2171,7121271975400181088406),(2172,15089733919008555704326),(2173,1117002668414541833),(2174,277330607695589446404731625488),(2176,67102725648525156399890567),(2177,9335137974922786513058),(2178,12138412514646690537545),(2179,1035913686403522593),(2180,1441187618040913952),(2181,1387190602873348132),(2182,77380144799411771899355281),(2183,1040435979809448071),(2184,1085487370991116421),(2185,72846562295392469364818062),(2186,1040435979809628329),(2187,141304224686144),(2188,702640713217089569),(2190,67102393593621030745907342),(2191,1040449724912836774),(2192,1080963426908545158),(2193,1121514518004293785),(2195,1013431976379195590),(2198,8855419053362740609158),(2201,257511175503508768520681955336),(2207,633883637795466583818462560413),(2211,999917878961954975),(2213,72846340893921841952358536),(2214,77379554463065167384551569),(2215,36557989103176568615828316027817656456),(2216,72543150154257864512987270),(2218,7121271975400181121186),(2219,7121267470701042122914),(2220,900812294652584073),(2221,1387177408263856153),(2223,4462608015390717002396293422858385),(2225,68010194893611054184792209),(2226,2398346974700163555348),(2227,5903665250101810143293),(2228,1121502422369558681),(2229,18777536198221187769783248232628166681),(2230,15680200892545407459364),(2231,101167351906367),(2232,20771459326487225480858085001590751248),(2233,7895661373844195975193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2687977 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22068848fc121dd 0x29e24c3c17f1249 0x26564998ac112f2 0x16c24cbc5bf1771) (w 0x174c53f499f8742 0x125400649a79252 0x26f62378a9a892b 0x19f229fc53f09e1)) (q (w 0x3ff435c49d39b92 0xefc36f83a51626 0x329c3c349dd8556 0x43643ed814a93bf) (w 0x182c2918eba93c3 0x174c5018a011f7a 0x282450285c50b9e 0x28545038a110eda))) (q (q (w 0x2b4a291c77113ba 0x21846b249e58dfe 0x1c4240810f1e26 0x182c4f249e78d86) (w 0x27ae70f82e093d3 0x18244f58f851095 0x8fc23e855f1652 0x1a047c2889293db)) (q (w 0x8fc2af89ed13df 0x25043b5852293db 0x2f847ba452393ba 0x280c5028fbb08da) (w 0x28543db876f140e 0x282436f876b1aba 0x148c4ee8a110eda 0x246c3e0902488db)))) (q (q (q (w 0x27ec3b8802712f2 0x277450a8a0708da 0x27a450a49418ed6 0x28044f8cbb70ed6) (w 0x1db450485911282 0x32dc4ee8a071422 0x2d1c436494193ba 0x1db429186df0ede)) (q (w 0x2e2467e452393ba 0x280c37f83f7189e 0x1dc43b78f59004e 0x280436182b90ed6) (w 0x3eca36fc76d1412 0x148c36f49f5990e 0x284423689fb1282 0x292c7c7446d93ba))) (q (q (w 0x9fc6b0452386be 0x25065e28ad48dbf 0x312a4eec57f0d39 0xf4c5d989fb1d7a) (w 0x284423689bf02e2 0x28524fbc76d1412 0xe740138b2d0eee 0xe745a147779236)) (q (w 0x291e4df8a091236 0x33e47d9857f19ed 0x20ac61b825f0b52 0x28344fe8a47142a) (w 0x23dc50285cb0b7a 0x9c01e8a070eee 0x246c1ce8b9113f6 0x291e50489bf1402))))) (q (q (q (q (w 0x10645739159211d 0x18d434a81e70cbe 0x3ecc12f857f0166 0x227c2a588629493) (w 0x334432c849f0d2a 0x97c6438a490c4a 0x1bfc41580ff186e 0x23dc52387a9142a)) (q (w 0x27ec50385cb0eee 0x16f40138b91007a 0x27f45008c4f073a 0x11b44df86c5141a) (w 0x280c3b68a091422 0x28144fb891b0ede 0x1ea64208ad48eef 0x11b45028c6b0eed))) (q (q (w 0x20ae362916a8eef 0x2824431c39d0b45 0x291e4308eb293ef 0x1f524fbc9f7137d) (w 0x31ac50247d58f6e 0x1db423689f71402 0x1b14773893c93ef 0x28544df85a30dfe)) (q (w 0x27d2524ca090ed6 0x1edc75c8cf91da6 0x3fdc4fd8ea3029e 0x9c8608ebd16d2) (w 0x285452480ff0ee2 0x26cc336876b1ad2 0x174c4df8a111412 0x31ac62789f71236)))) (q (q (q (w 0x1db42368777140a 0x1ddc4f88a068eef 0x16445028c6b1402 0x1db45048a1108da) (w 0x27c60b28e2c8eef 0x24723bbc777196d 0x33f24fac3c10776 0x272a4fbc3f71706)) (q (w 0x45c49f8ff702b6 0x245c1e089f701fe 0x1dbc4c3846d1d7a 0x3ae24fbc5a30eee) (w 0x34240cb8b65149a 0x29260ad8fd9128a 0x9fc49e88a31a05 0x300c52485a31497))) (q (q (w 0x287c362815b1f2a 0x26cc3b689c1123a 0x1dbc4c386ff08da 0x29263bb89f713ea) (w 0x23fc1a28077108d 0x229c5dd846b104e 0x31c423e8fd307d6 0x326c4e58a5b0e82)) (q (w 0xb12532c6c104ce 0x9842418be31a9e 0x292c453890f104e 0x248c13f847d1fa6) (w 0x9c3608a65122e 0x1edc3ea87710f1a 0x261c4fb89f51492 0x26cc3b686ff0ede)))))) (q (q (q (q (q (w 0x2a024fbc46d0eee 0xf04336904d1936 0x87c4f14a499256 0x65c526887294cb) (w 0x254412d8b651da6 0x25cc83b8d3114ca 0xf040798d6902b6 0x261c2d1835d1502)) (q (w 0x273c5248a230ede 0x1ddc3b689f71256 0x172c49349f788da 0x272a4fbc9f70bc2) (w 0x2e0c7b74a498b96 0x258a532c3f70226 0x214c4e58da91e22 0x33f475e83f711ba))) (q (q (w 0x3af453289c907ee 0x392c669814a94cb 0x1b742c284a70956 0x1848b289728957) (w 0x1a52030c8870b5e 0x2a4e32f81671dbe 0x25cc1128e031af5 0x1e42de80611526)) (q (w 0x97c54084ab14be 0x29c4089835d07ee 0x2c7c54040618ede 0x5f40a185bd14be) (w 0x398c426880102e6 0x2a4e538823b00e6 0x240c03085fd1899 0x29c408983f71526)))) (q (q (q (w 0x172c54040618ede 0x18653289cf00c2 0x146466d8e6903c5 0x343c6c58d051a62) (w 0x33e43c68ddf0d3a 0x2e142fe8a810b96 0x14661dd87b704c2 0x2c3c4608e1d0e99)) (q (w 0x88c0be87ff1006 0xfac232843912e6 0x16f42b181130a32 0x240c5f1838914e2) (w 0x1dbc52f8c6d1aa2 0x1f54130848319da 0x273c51183bb0f6e 0xe2603081711366))) (q (q (w 0xeec3db82610905 0x1f5228cca1b11f6 0x12ac50f47d58776 0x14642ee87d511f2) (w 0xe74867881f1f1e 0x1ddc4d986c504fe 0x3e145d044ab8226 0x337447986c30ac6)) (q (w 0x1f545dd8345138e 0xeec3db826119da 0x26cc1f584ab1382 0x1ddc1c486ff00c2) (w 0x44c2c8876d08da 0x325469244ab93ee 0x1b044798a0f08fa 0x1e3424189c719ba))))) (q (q (q (q (w 0xeec3db82610faa 0x12ac4ff89c11492 0x1ddc1c480611366 0x27dc2c8876d08da) (w 0x12ac3b78a1c8957 0x11b43bb89f700c2 0x158c29140618eda 0x120c3b78a5911fa)) (q (w 0xeec3db82610faa 0x26cc362827f00c2 0x1ddc4fb83890dfe 0x186255876d08da) (w 0x1841c4c76f1391 0x1862d1846d0956 0x1bfc30b8d231ac5 0x254475e89448957))) (q (q (w 0x185c420879a8a33 0x288c50e86ff04fe 0x29c23cdc4011382 0x271a479c9571076) (w 0x23cc4e789c908b2 0x20ec4e444598faa 0xd744f18a7091e7 0x1e6c11888f31d7a)) (q (w 0x1f544a4445988b2 0x24fc4a58519073a 0x1dbc459845912a2 0x27dc0308771004e) (w 0x1863bb846d0eda 0x11ba22cc65f203d 0x18603085198ed6 0x249c536839d14b5)))) (q (q (q (w 0x1f564e5879b9502 0x288c50e839d1435 0x65c5b286a89167 0x35147dc89591d4e) (w 0x212c2248f351ebe 0x26cc1fb842f1322 0x1aa60ad85e10782 0x23ce2f083c11935)) (q (w 0x23cc77b86a91455 0x56c4bd90771c6e 0x17844eb80f31ad2 0x299c1ce89331512) (w 0x1dac2378aa3004e 0x129c43646a993ae 0x1b742ee8a8910db 0x1dc43b78a790d52))) (q (q (w 0x1ddc236876d00c2 0x10de21b8d1480c3 0x6fa354d16d1079 0x95c0c941bf910e) (w 0x20ec07f890912b2 0x174c0ad8b8d162e 0x29e44ca860b0b72 0x275c551827f0ede)) (q (w 0x2b041fb8a971512 0x1ddc0308771004e 0x23ce515876d08da 0x1dbc25391231329) (w 0x9c54b88f314ce 0x2a243bb80610ee2 0x42da479c76b1456 0x18c44d84c5093e))))))) (q (q (q (q (q (q (w 0x34240cb8f6910c2 0x2b0430584df1ff6 0x24cc2e9815b0ed6 0x29e41ce85b908fa) (w 0x23cc44786c70ede 0x1dc40138a971512 0x1db4551877700c2 0x21b226fc46d13ae)) (q (w 0x2a2436ec6dd0b9e 0x2a8c53c839d14ce 0x1dbc1e08933004e 0x1db44eb877109be) (w 0x2a0226fc77708da 0x9c3b58a8d1d7a 0x1ddc1da84df196a 0x21b623689cb0eda))) (q (q (w 0xb12479d0611139 0x35ec2278c83008a 0x1b1413f884b103e 0x1dbc4c3404586ba) (w 0x24ac75e8bd491f3 0x9c48b84df0eda 0x1ddc1da89f50782 0x433c022490388da)) (q (w 0x1bdc3bb83b5004e 0x2426481823f09be 0x290436e853114bd 0x1db44848a710b76) (w 0x1bdc3bb83b5004e 0x271a298c90310da 0x27242dd86dd13da 0x1db429889c3139e)))) (q (q (q (w 0xed401384df08da 0x240c43686f70eee 0xe7436e8a1a8a63 0x1db44e08a23143a) (w 0xed401383bb08da 0x2426481886d0eee 0xd5c6bc884f0f0d 0x157c2df8079120e)) (q (w 0xd5e362835d047e 0x29c41ab86dd14b1 0x14c408989c90226 0xed4013846d0eda) (w 0x242426f886d0eee 0xe744a843579206 0x10941d645319292 0xd5e3b7835690db))) (q (q (w 0x240e52f8ebd14d5 0x24265388ebd14f9 0x24244bc839d154d 0x271a481c8b31206) (w 0x16442dd86dd13d2 0x1dac4ed8389139e 0x27a43b589da9213 0x56c7ca89c70b72)) (q (w 0x242448b876f130e 0x1ddc236876d139e 0x26e43bb490989be 0x2c645ec494586ae) (w 0x2f524a4c22d0ca2 0x261c49585b913d2 0x1db44a289230ede 0x25167ca84df0eee))))) (q (q (q (q (w 0x1b745dc89e91245 0x2f5447c892b0b22 0x1ddc3b6894502b6 0x174c2d7494589be) (w 0x80c433499582b6 0x317c562875a8407 0x16dc01383a9053e 0x29643b880790abe)) (q (w 0x29c44b685c51f2a 0x29aa2e2cd8b0b8a 0x23ec3058ead0f56 0x14c45d38d9f0826) (w 0xa841768113073a 0x89c4d986510b46 0x26cc87b8f950eb7 0x24244a285c50b6e))) (q (q (w 0x1db43bb84df06ae 0x1eac431896a8f57 0x25142e28d8b1f2a 0x1ddc26f83571212) (w 0x3f2c84d47ab8eda 0x25cc32882270ee2 0x362c2e287ab14be 0x3e544a2817109be)) (q (w 0x1ddc1ab89090eda 0x2c3c7e587888b8b 0x89c71388930ee2 0x5c44b98aa70ca2) (w 0x1e262dd876b1b16 0x16ec4d9875b21ed 0x25ac4f4897e8eb7 0x3e542dd87890eb6)))) (q (q (q (w 0x38923adc76b1b16 0x157c2df8079044e 0x1dbc3ad8a5912da 0x137c3bb85c51b16) (w 0xd5c7ca8c6d128a 0x9a1abc9090eda 0x1dbc48185c5807a 0x33523adcf950ed6)) (q (w 0x137a3c4cb0f01fe 0x24243b689450eb6 0xe742e2435786ae 0x1eae3b786dc8eb7) (w 0x157c113865121a1 0x240e52f897310c7 0xe74333822712d5 0x25b44318a588ccf))) (q (q (w 0x50c3b789030cce 0x24244a287ab02ce 0x1dc4013876d09be 0x425a1abc77706ae) (w 0x2502333c3ed0852 0x1dac54686ff0c16 0x9fc362876f14da 0x1db426f83571502)) (q (w 0x168c1ab846d1396 0x3da47ea8ef086af 0x3eb44a785d302b6 0x1b1423e8a4b14fe) (w 0x273475e8a210dfe 0x1b7453f46c5951e 0x9c2c886c514ba 0x1bfc5d446c58ee2)))))) (q (q (q (q (q (w 0x329445346dd951e 0x9fc36289290dba 0x27345478771004e 0x1b143b58a9a8d8b) (w 0x1b763b78a6e8d8b 0x11b43bb84df0d8a 0x1861ab80610eda 0x2d820dcc1b903b9)) (q (w 0x23321abc3f50216 0x240472485871c96 0xe645a9884b1ae2 0x173c4de8cd307ee) (w 0x44c52e876b094e 0x11b613f86d7073a 0x207c2258a3d0581 0x1b1c14f89911096))) (q (q (w 0x297421283a907ee 0x1e347ca8cbf137a 0xf042e9815b0ed6 0x9fc36b846d1252) (w 0x281c3b68a8f0dba 0x2c741cc446d80c2 0x29fa26fc1131ae2 0xe744d3446d88da)) (q (w 0x342c139876f14de 0x1ce42368a210776 0x1db45478a0700c2 0x59c76290e288db) (w 0x42b44b889011302 0x16f442587ff1e22 0x268c4948fc3141e 0x447c52e46c58716)))) (q (q (q (w 0x30245378f790d8a 0xfdc15586d70ede 0x29fc3b589bd077e 0x184503846d139a) (w 0x342c1bf8f3c8d8b 0x27341df86c51442 0x281c03086d708da 0x15c460e446d8b46)) (q (w 0x1adc278c4f109d6 0x34343d986d70eda 0x14c448746b780c2 0x22cc48e46c59076) (w 0x18d405c82008dbb 0x1764124800d1c9e 0x355c36280268eef 0x201c0bc89268f57))) (q (q (w 0x3a47328be311ba 0x149410686fd0ea2 0xb42be8e4f0c6a 0x3407f80330076) (w 0x176412487770dba 0x1cbc53687ab1fc6 0x16dc2e5816d0d6e 0x1db452b8d0d1aae)) (q (w 0x2c00481430ede 0x1dc4013878f000e 0x13c2005c0610f66 0x1e6a019c7b30a7e) (w 0x1dc4013800b0782 0x32074c76d0ede 0x3eaa106ccf91c9e 0x214c403845102f6))))) (q (q (q (q (w 0x1b1c23e84c289e3 0x23ba261c92b1246 0x44c4af84df085e 0x2f8c27888690986) (w 0x29c461a8a588a4b 0x71c01f82770a4a 0x125c00685fb0392 0x17f4349854b0afa)) (q (w 0x13c443488dd0f2e 0x86c12f8be30146 0x3eec24f8e67041a 0x3a42e581670d76) (w 0x1dbc3b686dd07ee 0x1dc401382b90286 0xf0403086d70f66 0x3a600583a10776))) (q (q (w 0x5b42ec8aab0019 0x160c2ee9065114a 0x13c600380090f66 0x149631a86250019) (w 0x14fe363842f1635 0x29c452c896d11fa 0x23ac29f89108d6f 0x23ea29fc5bd1256)) (q (w 0x1adc29f892309be 0x7240e3803f04ee 0x15f424b800d0bf6 0x97c05185250d26) (w 0x12d410681670436 0x1ae435d872f1cce 0x1b7407483f70b6e 0x1c3b7876d09e2)))) (q (q (q (w 0x1ecc3b880270572 0xeec1e080610dae 0x14c2074c00b0742 0x23f20e3c4c315de) (w 0x2f6c0e389871ae2 0x237446b8853100e 0x1a5c2a585fd0f2e 0xfdc1358be30d36)) (q (w 0xe7448841c78dba 0x10bc4b6897312d6 0x1a6c2fe821b1792 0x399c0e385890d26) (w 0x172c0b386bb093e 0x9c36e83f70286 0x1b5c3d9876f0ee2 0x29b20e3c76d00c2))) (q (q (w 0x1dbc3b681c70d8a 0x41d20e3c771004e 0x243c4758b9b1096 0xae43a084de8393) (w 0x32d41fb81c911fe 0x29b40e4c3c1004e 0x1774452816d1c12 0xe8407481c70b06)) (q (w 0x1dc400583c10776 0x1b5c3d9876f0eda 0x2e003800900c2 0x9fc68188a31819) (w 0xf5c1ce827281d3 0x9c15c87391236 0x8362c18afa838f 0x1a5c4a185710a49)))))))) (q (q (q (q (q (q (q (w 0x313c73380e920ba 0x6140c1820d1402 0x391c019878d038e 0x28245018771004e) (w 0x1ecc3b7876d0016 0xae400380610dae 0x257a005c5190f1e 0x258c66e842f044a)) (q (w 0x1aec4e58167094e 0x27044e4811307ee 0xeec1df83a1122e 0x9c0a1876f0782) (w 0x1dac23786d70ee2 0x272a019c0610016 0x34346ab85cb061a 0xce030800b0066))) (q (q (w 0x20ec2fe8f051285 0x1a9c4fd83f7170a 0x5ac7de85cb0cbe 0x1dc4810802702de) (w 0x11bc01989bf1406 0x1ecc3b7800b0ed6 0x2e003800900c2 0xf441e381c7137d)) (q (w 0x10bc1128c168067 0xf1e1fb896702df 0xcc45a89fb02be 0x3bfc0138fbd08de) (w 0x172c3b8876b0f1a 0x280c005891b140a 0x18436b87b30ede 0x125e3b68a0908da)))) (q (q (q (w 0x3f7c733857120b9 0x17423a820d029e 0x295c0c2818300b6 0x262c24b90210bc2) (w 0x2c03087b30dae 0x3f1c5c2405b88da 0x406c50f8a3f14da 0x7220c1c5fd004e)) (q (w 0x21c44428e2304a6 0x1a4c0c1847502da 0xf043d98771060a 0x12d42c183bf0776) (w 0x5cc488416d80ba 0x3f1c46e842f100e 0x1bf45368e651846 0x97c75a8a1f147e))) (q (q (w 0x138c031809d01c6 0x13bc2fa849d0436 0x5b446a815d0cd6 0x9c0a184b50b06) (w 0xeec1e087b30ee2 0x21d204ec05d077e 0x21c444288c9073a 0x2740b084a710e6)) (q (w 0x1ae4237805d0e5e 0x1db43b587850d76 0x1dc4013800b0ede 0xefc1e080610dae) (w 0x1b744e0400b8742 0x172c81687d4813b 0x2c52b8d0d1aae 0x1db402d8771004e))))) (q (q (q (q (w 0x2e23680610ede 0x1e6a02dc39d12d5 0x1dbc6448d0d0b96 0x1db43b880271aae) (w 0x272c23680610016 0x2c68685cb20b2 0x1f52071c06108da 0x1dbc0058c890eda)) (q (w 0x1842368771004e 0x2e7a0b6c0e3077e 0x1e5c73285fd0dfa 0x2d4c3f1884b11ba) (w 0x29b20c1c3f70b06 0x60c1c980270226 0x1dbc65a802707ee 0x17743b5846f0dae))) (q (q (w 0x1dc40b680610f66 0x258a0b6c0e308da 0x44c0b7897300b6 0x10bc7cf405b87ee) (w 0x29c44b6827f044a 0x2c9c04e805b1392 0x172c3b5846f163e 0x2c644876d02da)) (q (w 0x11b43b880270ede 0x38c1df83bb00c2 0xd0418d80ea80b7 0x16243b387691dfe) (w 0x86c4758345124e 0x212c2258f350892 0x9c3c783f71322 0xefc48b876d1256)))) (q (q (q (w 0x2c6448911085e 0x11b43d987710ede 0x38c4fa80610dae 0x38c593892681c7) (w 0x2c644876b08de 0x18423687710ede 0x2c7c502405b80b6 0x11b402d800b0bba)) (q (w 0x2c9c1e38f5881c7 0xe747de8a050ed6 0xcc4fd8a01004e 0x28243b78a0302e2) (w 0x38c23680610016 0x2812019c05b0eda 0xe744df80331b8e 0x28043b68a09004e))) (q (q (w 0x1dbc02d8a0301c6 0x79a019c46d00c2 0x1dc4019416d98e6 0x15f431a909c8067) (w 0x281464390771f66 0x280462780e91286 0x1dac013846f01c6 0x40842f08771137e)) (q (w 0x282450180331236 0x1ecc3b7800b00b6 0x2e030876d08da 0x9fc4fd86a91e49) (w 0x1dc40e3802707a6 0x1b1c03086d70f1a 0x246a019c76d1412 0x282450285d30eb6)))))) (q (q (q (q (q (w 0x2c501876d0066 0x16e1fb85a28067 0x165c5b188db0f2e 0x18401987b513f6) (w 0x2c30584bb176e 0x1db45048a0308fa 0xfdc60740338ede 0x2edc2d1860b01c7)) (q (w 0x6163b78a030976 0x27ec3da8ccf1ab9 0x2c030891b030a 0xcc4df876d1412) (w 0x250c1f58fe0830b 0x39645c9879712ce 0x2c3c5b1889311b6 0x182c23e81130b32))) (q (q (w 0x1dc43b780271406 0x262c03087b507a2 0xcc4df876d1412 0xce00581850b7e) (w 0x27ec2d18979196d 0xce00581850066 0x6162b685791f65 0x259c2a5814303f1)) (q (w 0x13bc3318e4d163e 0x129c50689fd0bda 0x22d20e3ca030c16 0x19a42d8805102be) (w 0x61457b88a5094a 0x19b436b876d038e 0x1ce420389fb0016 0x280450285cf094e)))) (q (q (q (w 0x16b43b780610066 0x280450285cf094e 0xa72019cc4b0066 0xdd41788db918de) (w 0x28c402e84a709a2 0x28cc35d8f3d1566 0x1db41df82ab0f1a 0x18436b80330ee2)) (q (w 0x6164bc8a1e80bb 0x101c49381c794da 0x19b439c85e70976 0x2a340058771004e) (w 0x18436b876b0ede 0x272c5e08a808393 0x182c3cb88dd0fc6 0x83650f81f987ee))) (q (q (w 0x8348b48be70615 0x1e342db81c902fe 0xcc3b880270eda 0x18436b800b00ba) (w 0x8363b5876f151a 0xeec0c283c1124d 0x178c73a418594da 0x6143c681c9041a)) (q (w 0xcc3b88027151a 0x1b5c005876b0ede 0x3c2c609418580c2 0x2eac7fd890f1126) (w 0x182c49589110ca2 0x35b47198c948393 0x44c1ce847d127e 0x25cc3288ac8841b))))) (q (q (q (q (w 0x344c10d820d139e 0x44c26b883b07d6 0x1ce41398d8b0392 0x1c1440541c98c16) (w 0x2c8c5fc8bcb06a6 0x224c3548e171a02 0x9fc23e88d7103e 0x248c3cb89910d8e)) (q (w 0xfdc35689171256 0x182c0e4809d12f2 0x3b944f98e1e8393 0x8fc34288812212) (w 0x3d5c47e420d80f2 0x304c4b6825d0ca2 0x252c1068a1d1b16 0x22644278ce906a6))) (q (q (w 0x20944118b53184e 0x1e413f82c1103e 0x28d44e48a590d8e 0x9d40e4898714e2) (w 0x173c2e98ab3053e 0x2c3b6878d0b6e 0x1b5c0198771004e 0x1bdc030876f00ba)) (q (w 0xa9c4cf41c9830a 0x3082139c0330016 0x1e9213ac987165e 0x9d4305879711a2) (w 0x16bc1d68647084a 0x386c488427587ee 0x2f5c1fb860b12f2 0xc163ab896c85e3)))) (q (q (q (w 0x27413a816705e2 0x59c3ab896a85e3 0x2741788275132e 0x1e1413986bb094e) (w 0x1db40e483c10776 0x1740198771004e 0x2c75287250ede 0x7260c280610dae)) (q (w 0x129c3c682730d75 0x61403086d70b9e 0xf042e9878c84e7 0x9cc535839d126e) (w 0x72455389db14fa 0x1db43b7876b030a 0x1b5c0198771004e 0x83202ec05d00c2))) (q (q (w 0x2194428889d06a6 0x200c402880716a6 0x1f220c2c6c70ffe 0x1e43638c5f202e) (w 0x1cbc25686bc8393 0x1dbc04e85c484e7 0x1743da800b0eda 0xae425d817100c2)) (q (w 0x9d61868032813b 0x3e6c3aa81ff08e9 0x18436b8ea51626 0xefc604805d0016) (w 0x331413a81ff8066 0x263c25d809d1382 0x276030805d0f6a 0x222c72587531d49))))))) (q (q (q (q (q (q (w 0x173c2538cd30fee 0x1ed4019800b0dae 0x286c50f806100ba 0x18402e87b5013a) (w 0xbc60ad89b8813b 0x2744fa891d143e 0x1743da80330016 0xbc4005409d80c2)) (q (w 0x22e2178c0330782 0x54c3e6896f2032 0xc2e2dc860b0752 0xaac3b881f9004d) (w 0xf0404e876d0616 0x296c178800b0066 0x7e63b682f11502 0x9d452d91731395))) (q (q (w 0x9d63b68a81124e 0xe42185c9790b89 0xfdc186c27f0d52 0xc6e3b886c7004e) (w 0xc6c48b877118d1 0x274030805d0f6a 0x244218dc00b0c16 0x9c3ab89791f22)) (q (w 0xcc00583bf0ee2 0xc2c49543c7813a 0x9d41e3831b139e 0x1db4005809d03f2) (w 0x248c18589c68637 0x7e413a83c70636 0x7e604e800b0eda 0x244c0e44275971e)))) (q (q (q (w 0x9fc3ff881f10c2 0x2264427820c8617 0x7244128823184e 0x2b5c1a98bf7030a) (w 0x404087830b16a6 0x8fc363827f18fe 0x6161fb80790b7e 0x9c0c2876f14e1)) (q (w 0x7e437b876d007a 0x7e41c4800b013a 0x9d40fc803311f2 0x1dbc7c8896c830b) (w 0xefc2d18757172a 0x7e404e80330016 0xe743034185830a 0x1db4553803d004e))) (q (q (w 0x29ac54682f1126e 0x2c030805d0f4e 0x276c15581fe807b 0x6144dd8a8d007a) (w 0x18402e87a70066 0x64c0fe8866807b 0x249c46a896f1982 0x7262398b1e830b)) (q (w 0x3f5c07f87410731 0x1f8c49388d5030a 0xfdc305879711ba 0x1e0404e876d0eae) (w 0x261c3b88027208e 0x1d4c73681c90ede 0x1743bf800b1d4a 0x18436b8033007a))))) (q (q (q (q (w 0x1e9c01981c9151a 0x3a943a9877f007a 0x17473686d70016 0x54c4b7418580c2) (w 0xa9c3ab83a9124e 0x6144528e4b151a 0xf404e87a70066 0x1dc4013877f0f02)) (q (w 0x1b5c0058ea50ea6 0x2a3204ec05d00c2 0x24342394185838e 0x2740c28b1f114a) (w 0x1dfc75280270ea6 0x1b5c01e87710ede 0x1ed43d380330016 0x2d02005c06100ba))) (q (q (w 0xc6439140338a0a 0x3481788c4807b 0x18643e8bb480bb 0x1a4204ec3f32065) (w 0x9a0c2c6c30dfe 0x16e44f441c78efa 0x7f68828d2e83f3 0x2d320ffc1210295)) (q (w 0x7fc0c9420d82aa 0x9340aa89f11a12 0x369468e871e83ff 0x9645bd8129081e) (w 0xa9e68f8d4284eb 0x392a178c63d15cd 0x4c896430ba15e 0x18d480d86250027)))) (q (q (q (w 0x4e00b80128637 0x4a00bc25f13b9 0x97c00b8cf90b52 0xf1e2bf8f0e8713) (w 0x21842a78529097d 0x2b42c74449917a 0x11b6003915103be 0x287a239c727160d)) (q (w 0x1c0223aca210b96 0x214c3c344978e4e 0x15343958b06893b 0x12d61f68c16894b) (w 0x40da261c5770025 0x38ea268d05f158e 0x152c29144f1848e 0x14660058a608a0b))) (q (q (w 0x9c2008d3b1b75 0x2412291c7710ede 0x26c04c892d1cc6 0x138c23b859e8133) (w 0x29cc30b81170132 0x1dc43b78689004e 0x28945058d591ea2 0x237446b88531646)) (q (w 0x177478c86ef0a46 0x2c23785190eda 0x2c4a9800b155a 0x148e0058aac89c7) (w 0x12e226ac4d512e5 0x3ed448284e10662 0x198432d8e630132 0x23744ba88530cbe)))))) (q (q (q (q (q (w 0x2a7437f8cfd1552 0x148c271800b0eda 0x1a3434485dd0dde 0x2662d1846f1fea) (w 0x2c04c83bf1415 0x26c13d85de8133 0x3fd4344868d125a 0x1bbc2ee80992002)) (q (w 0x16c271800b0a32 0x121c50d405b88de 0x3c6451240999402 0x26cc005805b0132) (w 0x34a202dc76b09c6 0x150c7268a3b05a6 0x2662c184eb0a7a 0x251c27e8df30a41))) (q (q (w 0x160c34e85f5115e 0x1c8c75a427b8132 0x307446f833505d6 0x308a243c5831c9a) (w 0x11bc7a883f72132 0x86c1e580270ed6 0x17746ab876d04f6 0x2c02d86eb0f66)) (q (w 0x14747a4865f13f6 0x237c19a8eb50dfa 0x1dac3b684871ea2 0x2c3d98739080e) (w 0x16c2c185dd0dd6 0x2dd41698f3684f7 0x41121e5c5830ece 0xf2c39b833504f6)))) (q (q (q (w 0x1bac00580990eda 0x160c6ab85dd0f66 0x29843b7805b0ed6 0x2c496405b8016) (w 0x28e44d68a0a8133 0x1774377825b19f6 0x9ee00583d50136 0xec505826f204d)) (q (w 0x2c145fd8d6f027e 0x26c1ea86ef0016 0x351c4ba403b8716 0x86c132824f120a) (w 0x1e5c46e88530076 0xfdc13d89530c2e 0x11bc04c8a730b46 0x1774005876f0ed6))) (q (q (w 0x289439c85191cda 0xee28c8f190016 0x4fe51590211239 0x33ac13b8e9300bd) (w 0x23743b887e3004e 0xfec30b87971512 0x1bbc005825b12b2 0x1dbc53c809b0bba)) (q (w 0xf54381846f2042 0xadc01c84ce80bf 0x1bbc005826f0496 0xf5404d8bfb160a) (w 0x14642ee805f1512 0x404a01cd02100b6 0x4fc01c89332002 0x39b42ee8f190076))))) (q (q (q (q (w 0x2c50540398a32 0x10045c5915a8077 0x2c512405b8c2e 0x4fe0058a9c80bf) (w 0x5a13dc00b1521 0x2c4e842b78c6a 0xf2e1b78e5e866b 0x2c421eac40f004d)) (q (w 0x55476d440f8c8e 0x9741c18f268973 0x18ec2e18b4a899f 0x836251820c89c3) (w 0x1192271c6d91e39 0x2762232c4692206 0x3a541854335866a 0x3b472f80a08617))) (q (q (w 0x147681790d889fb 0x4202290c137004d 0x15f432145298cba 0x4a609480268a7b) (w 0x76209bc13702d9 0x2d7a0b6c5d7025e 0xf1401341d98f5e 0x8c408582fe878b)) (q (w 0x2cc72a8bf48a7f 0x1f7c104915e8a87 0x13222b8cafd06ee 0x2cca284c5090ab2) (w 0x9a2acd1150556 0xa2401344198832 0x163e56580268513 0x9a1dac3b5004d)))) (q (q (q (w 0x4c4013440d881a 0xe6e1cd80268263 0x9a09ec38b0279 0x48c01341338266) (w 0x47e08f80268247 0x9a096c12d004d 0xf0c01345a98ef6 0xa3e14780268787)) (q (w 0x9a1d8c3b1004d 0x102401343b38766 0xf761c583dc8813 0xf5a1edc38b07b5) (w 0xe2c1ec43d78716 0xa5e1c5829687b3 0xa6214ec38b0539 0x106c01342998716))) (q (q (w 0x175e57c80268837 0x9a2eecc73004d 0xe2c21145df9a3a 0x178e6c780268847) (w 0x9a2f3cd85004d 0x234c01345f59b5e 0x190e5a880268c0f 0x9a335cf17004d)) (q (w 0x36940134685930a 0x1a366bf80268d13 0x9a348cf7f004d 0x2ef401346a79f32) (w 0x1ade85580268d53 0x3f12362c9a9004d 0x402401346d78716 0x1c064d280268dbb))))))))) (q (q (q (q (q (q (q (q (w 0x107a381d015004d 0x100c013441f8716 0x1c161c589768807 0x9a38fcfa9004d) (w 0xe2c21047239616 0x1d061c589f88843 0x9a3a8d121004d 0x1c1c0134753a2ae)) (q (w 0x1d5664f80268e0f 0x9a1c5c38b0df1 0x1ccc01342938526 0x9d613a80268df3) (w 0x9a09bc137004d 0x842ce40278ab2 0x15662c080ee8043 0x29ec399c00b14e5))) (q (q (w 0x1d9e6a48cee8eb7 0xb0e1618cff098d 0xe623b8c1271f7d 0x1d4117477784f2) (w 0x18a431d8012845f 0x1dee0058a828c53 0x1c3c3b485130d61 0x1df642989ea8a27)) (q (w 0x130a3bfc9c51af5 0x23407344c38ad6 0x1e06130895a8ad7 0x400c67c902b0d39) (w 0x3762229c4530b92 0x19123c2ca690366 0x113a322c4a71e36 0x5e205fc0dd017e)))) (q (q (q (w 0x1e6e07f85211b8a 0x264a208c4111459 0x3a345c945158a2a 0x3b3486b47a78c26) (w 0x1f361d983a68f57 0x129c3eac76f155d 0x17542e48c3d1017 0x3bcc66884c290c7)) (q (w 0x3bcc2c188678b92 0x17243fb8a531016 0x218c26c480b8ede 0x24d200ac80b002a) (w 0x232226cc97d02de 0x4a405ce6d1d72 0x282a22bc4570e72 0xc4422b80151d2a))) (q (q (w 0x136c028889a802b 0x372c253886701ee 0x122c2ea87d51e9a 0x562e480150aee) (w 0x4a028c88f1455 0xc4431040f78622 0x37ca00ac0150ede 0x266a22bc6230c66)) (q (w 0x122e2e485830f72 0x187a2bbc2491c9d 0x1a9c4ad45d58676 0x1f562fe86170c47) (w 0x218e03c847d1889 0x2a6413087890c0d 0x17f45a18ac30c16 0x218c4ad83d50fae))))) (q (q (q (q (w 0xae423e83af0ffe 0x1e6c3034789954a 0x256c54c83d504c2 0x181e2fe86170c16) (w 0x3fcc7f189e5157d 0x1e40b889b702f2 0x127c65785ac8f37 0x1f5c4308893113e)) (q (w 0x1e6c54c85eb044e 0xebc25d85910c0e 0x1e415c817108fa 0x2b0a303c789154a) (w 0x2aba303c6071686 0xebc4db85df004e 0x1ade35b8aae804f 0x2d140138a5302c2))) (q (q (w 0x27644db86a9075e 0x16a45098a8b0c0e 0x87430b8d6c804f 0x50c35b89d88c0f) (w 0x36f2354ca13004e 0x1b1c03c86b79c2a 0x294c091839b04ee 0x1aa420683a9053e)) (q (w 0x3e742c785a9154a 0x284c1d780270286 0x1e6e6998aae8f13 0xebc01381430f12) (w 0x194415040279426 0x2b0c01a8a990f13 0x9c4ad8ff30c0e 0x284c0b886a900f2)))) (q (q (q (w 0x9e2d48aa508fa 0x2b0c2668f651531 0x181e30b8f60806b 0x181c54c82670e01) (w 0x2d8c46d8ad5157e 0x26dc01a86170b32 0x18c35b4035954a 0x4a4381818f04ee)) (q (w 0x11f401a895b04b2 0xea414f89b70d22 0x1b1c49a815b075e 0x3443ef4035954a) (w 0x173426482f50a96 0x3e8c0318053013e 0x12ec12c86a7031e 0x56c7ce83a90d22))) (q (q (w 0x377217acb43075e 0x17347d144c98442 0x256c2648a9904ce 0x1f5c430889305ea) (w 0x1b142eb8d970faa 0xae4363803501fe 0x2a9423e81e90b22 0xebc7ce82930b52)) (q (w 0x56c4db86910b16 0x284c01389351516 0x294c08f86c4806b 0xd44ec8b450512) (w 0x1a447ce858b0526 0x26dc013893502b6 0x9e50983af1516 0x1a247b48d0914a5)))))) (q (q (q (q (q (w 0x2a6449a826702b6 0x9c2db85b91b8a 0x2a2c5098591075e 0x15fc05a90d4804f) (w 0x264c1768035813e 0xabc7ce80d11e0e 0x294c6048ee91d0a 0x65c7b48d0920ee)) (q (w 0x24d413383b902b6 0x16dc2dc8dc51532 0x2d64db84bb0b22 0x34478380351325) (w 0x173483b81971dd2 0xbb417589b704ce 0xd60ad83b91f3a 0x3fc7b88f6312b5))) (q (q (w 0xd454c86511f46 0x302a149c15b03d2 0x14543ef42f58ca2 0x1f7a28ac2eb01a2) (w 0x12b42da85370a8a 0x69c05881e70a2a 0x294c0ad818b013e 0x14547b8818e8a2b)) (q (w 0x2a6417a895b0826 0xad414981e9006a 0x294c7ce82eb1812 0x41a2149c15b0772) (w 0xddc04f818f1ee2 0xee47ce80b50526 0x7a401a8a990ca2 0x2aba149c15b0976)))) (q (q (q (w 0x56c1dc82931462 0x96474b895a8527 0x2a6432882930436 0x7a405a84bb006a) (w 0xa4e1dc8f72806b 0xd414982b1155d 0x104c0dc81e6806b 0x63c0158f9d05da)) (q (w 0x241dc81e91ee2 0xbd44ad402b800e 0x34242e68a990056 0x56c1dc81e9016a) (w 0x3aec086402b806a 0x19ec5618893161e 0x45c10d86511756 0x158412c895b0c1a))) (q (q (w 0x99c54c82631216 0xae0f480b50056 0xd62d886870b69 0x2a2a05ac58909f9) (w 0x1a72015ca130056 0xa8a0dcccf5209e 0x224c2278e570c96 0x8b42dc884b10c2)) (q (w 0xa8e70f8ee48527 0x232a17ac77b1515 0xdde3d784650de6 0xae43da86eb15e9) (w 0x2fa471844658886 0x100a27ec60b1892 0xee4509440384aa 0x14de8188a128a2b))))) (q (q (q (q (w 0x181e32986550c35 0x2c1a30dc63b1ca5 0x42b231dc23f0abe 0x4cc0f3464b8226) (w 0x1734749467b815a 0x1f40ac818e8d0f 0x334435784b680fb 0x1eb476546a78b96)) (q (w 0x2c27a86a68d53 0x1abe0b085b48d4f 0x341a35bc55f20b5 0x39f466446c58232) (w 0x18ce3198b568de7 0x3ed23eac661217d 0x264a431c9930016 0x6cc49a48678cb2))) (q (q (w 0x242c5aa8fcc90e3 0x21ce1ae8361066a 0x21d603787d11101 0xb92442c5c91579) (w 0x44ca172c6d90b0e 0xaac19a888b80ee 0xf3c5b3488f853e 0x24ec31f895c879f)) (q (w 0x3424a8e868c7f 0x125603c8a86801b 0x3c8c40d877d118d 0x134262477d86ba) (w 0x45c379404d80d6 0x1bce326892e898b 0xcd240dd11109b5 0x9ec54c42df85be)))) (q (q (q (w 0x22962d18a12913f 0x227c13385cd05f2 0x294a453c2f5025a 0x99c2e686898d12) (w 0x2a62457c3c50b46 0x229c45788b38b46 0xdb423548a785ea 0x3da4452436d8f72)) (q (w 0x229c44f82670b9a 0xf5438f446b85ea 0x93427d471f8252 0x17d67ee85f489f7) (w 0x16a41478b491c89 0x26c3768b6b079e 0xf1425d86f90ba2 0x9643218684879f))) (q (q (w 0x1eec31f812907aa 0x190e2fe866d078a 0x194456a8add0659 0x175c321895b1216) (w 0x9d4131897d154a 0xf242d48b4300a2 0x17442d187070136 0xae41e284430976)) (q (w 0x1464534432d838e 0x2a740fc8a728793 0x2792342c00b038e 0x1a1453d8aa50b72) (w 0x11ac19681c70792 0x168c55f432d85ea 0xcb62eb85a9065a 0x190c31f85d304e9))))))) (q (q (q (q (q (q (w 0xbd41e2832d1686 0x25f213ac46b038e 0x9c2f1432d804e 0x168c53481c714f6) (w 0x71c17a8275079e 0x11f43eb8e2e84eb 0x1a221e7c5b90ac2 0x242a31fc5d10496)) (q (w 0x16a455246438d1a 0x1a260ad8a128d0b 0x1a362e88091032a 0x284c37cc15b0d21) (w 0x29a2383c9b70b16 0x13ec4be80270d1a 0x1c1c0e385df14f6 0x9e09682f5078a))) (q (q (w 0x29a45ae8b490b61 0x294c0ac89b70d1b 0x11f42b08b288e0f 0x8dc38388a58b72) (w 0x256c07f811f0c1a 0x11ac1e2871f0736 0x1c1e17a81c714f6 0x8dc0ac88a50d19)) (q (w 0x47c4ad8a530c1a 0x26dc23580ff0252 0x242c17a81c714f6 0x294a11bc685004e) (w 0xf3a346c14f02b2 0x9645ae895b0c1a 0x1944115818f032a 0xf1411b84fb12fa)))) (q (q (q (w 0x1a340e38a7b08d6 0x1a14013890b05ea 0x17f430686228457 0x16e423e81fc846f) (w 0x6d42d741fd8d8e 0x2b920dac3c50972 0x294c33581b5049a 0x2d7431f808504b2)) (q (w 0xbb411581fd14d2 0xcd41e287070536 0x71c53d82370d1a 0x1a1434f82f5004e) (w 0x216485846b04ea 0x21420685f51425 0xbd4013868d136e 0xbd40f485e2810b))) (q (q (w 0x98c31f8a69065a 0x9c0e38a7b010a 0x9e2d182f5078a 0x282a041c0830669) (w 0x145c39c800b04de 0x52a042c3d305ea 0x56c7b489991a12 0xf4c00580851402)) (q (w 0x21628b82f50ba6 0x24120a5c6510f4d 0x254c54887a70aca 0x2c01389950c8e) (w 0x99c12c82630a2e 0x282c17a80850436 0x15f47a940858016 0x339450541b58c6a))))) (q (q (q (q (w 0x2c1e984650457 0x8aa11bc2f50ba6 0x174c1e9800b0572 0x53c4cc422b85ea) (w 0x1f920a7c5d30016 0x430c73f426f82b2 0x9bc44d8bcf12a6 0xf4c005802704ce)) (q (w 0x12ec0a782370ba6 0x8ac19a847d05ea 0x7e454880850d86 0x2c55680850016) (w 0x2c7c14085846e 0x2ac2042c08503f3 0x2c042822b8ed6 0xcd2042c76f0eb6))) (q (q (w 0x211a01cc03913fe 0x3ae211bc27f172e 0x16c2137c8b519e6 0x9bc00881590a6e) (w 0xcd2008c455010a 0x1f4529426f85b6 0x55475381290bce 0x10a41a8883284eb)) (q (w 0x44242ed844b08a2 0x854061902885b7 0xde418e432d8432 0xf3e3218a52878b) (w 0xf4e46682390031 0x47c00c821f12c1 0x87c4b74455825a 0x11962f085cd12b6)))) (q (q (q (w 0x258411a808911dd 0x224476446b9272 0x11ac10f82290032 0x64c7518199029a) (w 0xb2c1d440198436 0x6409884550272 0x661d9821b08ca 0x54c098c0530751)) (q (w 0x2a2a09cc3b30032 0x646b481392126 0x4b408f8a528273 0x54c1d9818f2126) (w 0x62c40587548597 0x11560b8812d023e 0x3fa422dc5e108b5 0x6409c82cb08aa))) (q (q (w 0x424200cc3b30436 0x32f40988a530b1e 0xecc0a98ff70e46 0x6409481711cda) (w 0x311c16389828263 0xe9c1d485a90e06 0x5c473683b30d22 0x4c400c84430273)) (q (w 0x25f411483ce82a7 0x5340c385a30436 0x4c41d9815302ae 0x4c422d81988263) (w 0xecc10d80190252 0x4c60ad82f48033 0x44644808235129d 0x22401786910e06)))))) (q (q (q (q (q (w 0xecc10d812d031e 0x4c400c81711cda 0x54e00c88b2825b 0x47c1e98d3312a5) (w 0x4c400c83b30252 0x256a08fc239025a 0x4b60a985a30472 0x25f448582750bc9)) (q (w 0x47c2d1812d038e 0xecc10d81530482 0x63a08fc1310032 0x8b44a781290272) (w 0x4c408f81e9043e 0x86c22183b30032 0x177c10281dc8033 0x14c87a411f815a))) (q (q (w 0x8fc2d1893480a7 0x11b2096c0191166 0x15cc2bf85850636 0x4cc0568e5f1c6a) (w 0x355c05a4131818e 0xcbc0988fed1136 0x31c0ae8163054a 0x47a05ac43f074a)) (q (w 0x59c2ee88a90266 0x2d47f5815d02c6 0x25f41128934816b 0x2c1128974823f) (w 0x86c09680b5023e 0x26408f41318032 0x6409680b50262 0x26449a40b58436)))) (q (q (q (w 0x23fa098c019025b 0x4c411d8d3502ce 0x2cc87a40b5816a 0x3f6c69b88cf2016) (w 0x16244db80c301c2 0x163c36e8a528273 0x1e6c1d389b71fb6 0x4c411285a312fa)) (q (w 0x8c449a40b5816a 0x8c44a9415392b6 0x2d404c815282af 0x54c00581570032) (w 0x54a05ac019016a 0x55e05a83b50032 0x4cc5e180b103bd 0x18940d184f91cde))) (q (q (w 0x57632f85e702ce 0xcb469b84190cf5 0x19ec0298a5282c7 0x402c0598e550bba) (w 0xeb486e900302c6 0x400c0f140538b12 0xdec0708ded0412 0x10fc7ed85dd0162)) (q (w 0x3fb402941638b12 0x402a029c1630cf6 0x19040638e350166 0xf2a0c3c5890bba) (w 0x43740648fed223a 0x162431a90032016 0x67c09181e0831f 0x58c0c3818f00a6))))) (q (q (q (q (w 0xe7c10940539216 0x2ec09b4163842e 0x14a0c3c43f1fb6 0x55c05a83b50436) (w 0xed44db81310476 0xcbc1d64053816a 0x4dc100820b01d6 0x4c0598989030e)) (q (w 0x14844d98699217a 0x55c10d86310faa 0xed42218b430f7a 0x58a09bc053016a) (w 0x226c0d1865b0186 0x4dc2bf846d0026 0x14843e78d270faa 0x1ef40ab821b0c62))) (q (q (w 0x2d0c05a83b500a6 0x30c0ae41378886 0x68c32d8cc702c6 0xc5c2f4415d876a) (w 0x57400980170afe 0x5e4d983b50636 0x1a6c2f48c070889 0x86c00b86610ae6)) (q (w 0x14c3de81570032 0x2d41da84431686 0x2342794017826e 0x67c0e880e70102) (w 0x198406487d502c6 0x15ac27640818b0a 0x1d440ef819f0416 0x4c34c80b30662)))) (q (q (q (w 0x161485e80810636 0x26cc0ab821b002e 0x2d41da80530f7a 0xed448584431686) (w 0x2a64098823b016a 0x2d41da8131047e 0x6405a83b5023e 0x663d68632802f)) (q (w 0x26aa029c4ef05e1 0x2c46140818016 0x2044db408d936e 0x2d67fc905e8103) (w 0x13b427984f910c5 0x1bb419a408d811a 0x4de2c184c28263 0x8320abc76b1eb1))) (q (q (w 0xbdc0d4415d8ba2 0x61e12b820682c7 0xfe20c7c2571d4d 0x91419841a984a2) (w 0x17609a805c83a3 0x133a0f0c635078d 0x2243b842018b02 0x2f636380bc8113)) (q (w 0x18b2102c25d0905 0x17443224207849a 0x82e00a870c8413 0x2782106c6f51be9) (w 0x91c0724213848a 0x7fe2e381fe81cb 0x125a10bc5bd0c95 0x9448a742258e52)))))))) (q (q (q (q (q (q (w 0x93630591708463 0x1452128c5bf13cd 0x8fc4ef4275810a 0xb2e3648c28858f) (w 0x1312010c1110041 0x16ec0fd42f18802 0xbde375833483f7 0xcd218bc3710669)) (q (w 0xdd419a431b86e6 0xa2e1458334865b 0xcd2144c2890669 0xdf419a432f86ce) (w 0xd9e1bf83348663 0xcd21b8c6ef0669 0x1b5419a43738dca 0xdf636d833486eb))) (q (q (w 0xcd21bfc6e10669 0xf4419a43b5877e 0xede1db8334877f 0xcd21e1c3c30669) (w 0xb4c19a43818702 0xda61b4833485a7 0xcd2164c2c90669 0x26c19a4095812a)) (q (w 0x23e04783348137 0xcd2045c08b0669 0x21c19a407f80fe 0xa3e1478334810f) (w 0xcd21dec3bd0669 0xb3c19a43b18762 0xa961528334859f 0xcd2156c2ad0669)))) (q (q (q (w 0xa3419a42ab8556 0xa461488334851b 0xcd2049c0930669 0xb4419a42cd859a) (w 0xaa6154833485a3 0xcd216bc2d70669 0xb7419a42d585aa 0xb6616c833485bb)) (q (w 0xa6a15ac2b90569 0xae414b429b8572 0xa6615c8298852f 0xe1a051c2b90145) (w 0xae437843358572 0x27e15c809e870f 0xf72050c2b90141 0xae41ed43c78572))) (q (q (w 0xf3e15c83d68797 0x1a9215cc2b907b1 0xd9c16e43d18b7a 0xf5e15586ba87a7) (w 0x27521eccfdd1dd9 0x178480843db80d6 0x1bea1eecbad05ee 0x2f442383530096)) (q (w 0xfe603c827f1856 0xb14160830121f9 0x11841528cda8583 0x59c21c89690756) (w 0x97c6a642c5876e 0x106605683810603 0xb66155837d05b1 0xb4422acc090119))))) (q (q (q (q (w 0x23c22a42d1805e 0xedc1e94455877a 0xe941458fdc87a7 0x3dca1d2c3b704de) (w 0x22c077445b877a 0x1562057c0af0636 0x3d542cd44658702 0xfac56c841a88d7)) (q (w 0x14346b3441b8fc6 0xfac30481c50a0e 0x74002446d8b76 0x20440e180f5038a) (w 0x10c4ad860d07d6 0x106c7f9817702fa 0x120e2dd880702e2 0x3546aa84471459))) (q (q (w 0xfac41880a9063e 0x35600e89b7156e 0xc2422383990821 0x66c23680d50606) (w 0x1f443f4848303e6 0x70c00e80f50f8a 0x5dc021860d038a 0x106c4ad8ff302fa)) (q (w 0x214c40387e31022 0x3562dd83eb02e2 0x1ffc0be80430009 0x7ce07a811318b6) (w 0x7600f801d1601 0x70c4068b2317f9 0x1ffc0be801d03e6 0x31d200ec11318b6)))) (q (q (q (w 0x7e34186810c9a 0x16ca052c27f0149 0x166a0f9c15516ba 0x2145124303a0c6) (w 0xbea184c00b125a 0xb2a1b4c32d06d2 0x459c4c842cb86ba 0x2b5c60644119ff6)) (q (w 0xcac6e1441b88fa 0xb2c6418a6300d6 0x22f440f827f06ba 0x10aa165c3f307da) (w 0x1b1c23e82930c9e 0xd0c4be822d1126 0x2fe2149cab7136e 0xd0e3638c5f07b6))) (q (q (w 0x17fc1658293157d 0x256c07f847d0bfa 0x9fc875890b022e 0x284c1fb8ac30d8e) (w 0xfb41f9881f155e 0xa4a1edc6ab156e 0x21bc55f85271c1e 0x256c07f847d0596)) (q (w 0x9fc875890b022e 0x284c1fb8ac30d8e 0xfb41f9881f155e 0x24f2149c6ab156e) (w 0x21fc2af88a30e16 0xa4c2738597008e 0x2184363847d07b6 0x3a0c45683f307ee)))))) (q (q (q (q (w 0xa4e35581d310be 0xa4c2728557008d 0x1b1c23e81d310be 0xd0c02686ab10c2) (w 0x1b1c23e8ab707da 0x207c3558119020e 0x1b1c186404d90c2 0x1360b886ad009a)) (q (w 0x2d742db81198836 0x2a640b88dab14f6 0x2cea0e9c2f50b9a 0x12a474c4293a22e) (w 0x17440ad81951ee2 0x1362165c3bd0136 0x219a186cac307ee 0x51419243438cba))) (q (q (w 0x1b146cc8a75028e 0x2f643ba8a7b19c6 0x201c40a87e31132 0x2adc47488e710a6) (w 0x1d5c561842f14a2 0x1e7c0ce83f307da 0xf6e2e58528864b 0x3c2220dc0c30569)) (q (w 0x13c075442b98ae 0xb4050404f81de 0x5340908fa288db 0xa9405883d88907) (w 0xb5619882d501de 0x2321ecc0b11fb9 0xabc15882fb034a 0x125e14882d68563)))) (q (q (q (w 0x3da4254c11d0119 0xee412c82f91a12 0x494046425982b6 0x131637f86de8987) (w 0x133e15481690755 0x12a2273c7b120f5 0x56c0cb8193149a 0x232276cd090953)) (q (w 0xcec29c82a71c96 0xa9e253861f0da6 0x170c3fb84c30b49 0xe5608083948987) (w 0x3f2279d02f1d99 0xaac22d40fd834a 0x13e61b48762834b 0x2aa074c47d01d1))) (q (w 0x42055c37f094e 0x461dc8007149a 0xa7227dca27052d 0xb741378317074a) (w 0x137c37f0556 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,2435105338364073656324),(5,2040039),(6,72846340952475784269037701),(8,65289927318514506325500039),(9,131956026753228),(10,123709488275657),(11,100609676443681),(12,1139543211977056444),(14,1081711380662994249595642880470312823399063575),(15,8276094660117651725185482112909344),(16,12544182333620625678341),(17,1207024627612819469),(18,10773348923201055662093),(19,12953264180),(20,128450877253388956818538501),(21,74960521948416937849954335),(25,517249969057418876661654349337364661649452),(26,1157548813722370198),(27,544758907139040309621623595156),(28,5050877102110045638707539054338072),(29,2039990),(30,1135037413527748797),(34,1030000268751005144916731174944),(35,812187197062827180696059584580),(36,86441664369572614550798343),(38,566271067727769698161454721922625295523881),(39,7674638256168252833927),(40,131948912115776),(41,626459623230327427493937692812),(43,8486484173537817460935),(45,562996686222499865),(46,8043753310768690602117),(47,16711680064),(48,517249969199440316075822910370519823327278),(55,84628054238694337497210885),(62,64986551926765506207555719),(63,79723788034088),(64,163),(65,84121834545192),(66,16711688345),(67,110510113611816),(68,7231862353554964619397),(69,79723788017704),(70,9798992004),(71,84121834528808),(73,110510113595432),(74,84122371432488),(75,4612140917726900461600),(76,16711352344),(77,110511187370024),(78,18777597050398434003827652823878156341),(79,7379346223155702169641),(80,7379382251952721133609),(81,900803498022608937),(82,3984965149811403989012),(85,4685771473528129174796431166341160),(87,7674624745369370665000),(90,250093207633638140581907693585),(94,89464237222577361268318233),(95,3568489495869432145972232978303389259463270408),(101,6862963503626974257287),(103,69823398966405338145874054),(106,8782909831001425818251027334561817),(112,72845455256526777952116878),(113,309515538592887611175352148021),(114,549703714644382320567417708686),(116,37782658488106155097006109),(121,8523409190181364228249),(123,8855450585157940641993),(126,842259452048605331),(132,153824247064411083608796539857914082598937),(134,2072676),(140,41209171328094958399375156162991661097),(141,20771337599837721755763337266649415684),(143,1116979579207557153),(145,86321663205428),(148,86321931657268),(150,1245208),(152,132506789158952),(153,86321663090740),(155,123709689569481),(156,337600155542941754416681624720833709744263),(157,99135643833552435346219033),(158,7822104116319625445429),(159,16711975012),(160,15385147562958430838861),(165,37782510891624570758094877),(167,1121514518138265747),(168,6789117975588439728263),(169,1116978479695929377),(171,136904298168360),(174,968387732828315801),(177,8080543201829485658269),(182,1013427027905290373),(183,2398346974699022655508),(191,1121512867729973332),(192,8707908163810150654085),(193,51346624230808135353636740391286349877),(194,1032479775865289179032518729781),(195,7969700589106730508421),(199,6789108968389319204997),(206,436884902009806879),(210,1040449723704746024),(211,986374640124461203),(212,8892235973166648926343),(213,968376734893375635),(214,9445746396616157946057),(215,7932969247590541787283),(217,1117002664724045849),(218,633898146196749701958205677721),(219,4503234731599910820776388678795406),(220,5192923331156999191128809966010528),(223,72544072545535533589348484),(227,1744948),(228,4706091021635264680043671928979588),(229,9445872500154771898583),(232,7564070381167729320071),(233,74961407392141271464583209),(236,1139543211641413805),(237,1040450275608043655),(240,8302034751047588880529),(242,67405731857672160349945996),(249,8191322751509248286792),(252,2039908),(253,7140101458947501073167453675315225),(254,30528956027997586175893521),(255,571993285771832244615628660849),(256,8892253987565024190600),(257,9187482952040380096665),(258,77378373727311666691154065),(259,8892199941622461620377),(260,72544072541028086879649945),(261,626470506219336878835113705648),(262,277331515718263861816842534956),(263,76473450412173454421926028),(265,544757999522153730336105742449),(267,84627943648315083336130577),(274,37783101327077308130410554),(277,16711991420),(279,84628054328772926913060881),(280,4462645154196358469107155039518856),(283,250085953045702788528489005064),(293,7933005276386017091719),(294,2535578531065224425210870703341584),(296,34155881083305463101202437),(300,7969961819877565243545),(311,38386083265389311663699432132508557352),(312,9335137996365679403184),(313,8892375605649576943782),(314,12953526425),(317,16711942240),(320,1071984270166909129),(321,11363649248705133256724),(323,10773348923201055662084),(324,95118829191208),(325,95118829854760),(326,125905692565544),(327,90718635196456),(328,125905155432488),(329,9335137994716076277824),(330,8707908163811694452869),(331,774709854475821097),(332,1026915284113858601),(333,1026915284114505769),(336,436900846605934617),(337,36998185296252219205728696454960531839544530927648),(338,100617059360808),(339,72544072604082880648913042),(340,100616522227752),(341,127005875298344),(342,127004801294376),(344,571983612852525207852974039172),(345,633893309312739995191453434013),(346,1035923583015108649),(347,9445746394416463192209),(348,9150449853405432553513),(351,1040449724912951449),(352,34713964567058121642165622660210844466789243551752),(353,446499651663900751353810629663596476702728),(354,532372554315810976548017905704),(355,240186966387751274321369284628),(356,101716705206312),(357,74961333821382844891734056),(358,101716033871912),(359,128105521143848),(360,64986515060305552884154408),(361,101716704960552),(362,283147000636035615395183354857407562973224),(363,8560118009300832780328),(364,72846303851798961427906600),(365,123624471449220305413021728),(366,8560118009300832550952),(367,8560118009300698333224),(368,122113314206249757130006560),(369,16644874324),(370,72846562322402519974977681),(371,152464114477142015958780081212701322723377),(372,1806001728584532012),(375,65289927187904618030112904),(376,4612100396326914007069),(378,214),(379,136905372803112),(380,65289927228437014676447380),(381,102266259734690),(383,96725429056282854917668884),(384,72846082459334432886194312),(385,30528771542542449228718100),(386,64078898173705923850674229),(387,10773348932546904498180),(388,16710631448),(389,574474001996506921287833665669),(390,76171476932434506314850324),(391,7121303503895436451997),(392,123709488226505),(395,106114751766568),(397,97318390079528),(400,2072806),(402,63641820585877760884588021188730806297),(406,132503030833192),(407,106114751782952),(408,106114751537192),(410,8855301943827497320489),(412,67102172214685994126139542),(413,8855513641600037798089),(414,927846537203146886),(416,131402243891334),(417,1117016417613045964),(420,14610298719827592028177),(425,1387177408666705956),(427,34155880939179279103795225),(434,277330607695589446404865884176),(435,132504104607784),(436,1085469776657268776),(438,72846082535912671599255712),(439,1085469776657268881),(440,136904835670056),(441,132506789388328),(442,128108608659496),(443,76473450290564717329252511),(446,132506789404712),(447,128108608430120),(448,132503030603816),(450,58035486781451014327402643),(451,8855486620552901754921),(452,633897843965317322347839201425),(453,41210449345230767934855319467030880309),(455,160950945671151468505186172948),(458,1387137824704372755),(461,846777896022474804),(462,3726625148993387438105),(465,76473708576452513513152537),(471,106115288719412),(472,101717106917416),(473,101717107744820),(474,136901614297128),(475,106115288719400),(478,101717107744808),(479,136902151184424),(481,106115287646248),(482,72846488364282292471103628),(483,9150449853403419287593),(484,1638472),(485,9150418326556760252457),(486,626470504780333200254396809376),(487,7084382990301290471465),(488,15384967403578830790681),(489,72846340790326953545629736),(490,106115556941876),(491,1044962120432017448),(492,58337718276889817516220557),(493,9187564039927376830671),(494,1121528813467148328),(496,1878035133500973082),(497,4612122896730717134873),(499,5132063715993442374446538249543705),(508,284377895766299539827196684444626906325016880376594436),(513,72846082535910471099473972),(515,136902150586440),(516,103916399468596),(518,106115557072948),(519,67401193526245426077499412),(520,567617575768745835715437975636895372582953),(522,4612172457768235859988),(524,72846082373759442292351016),(525,69519654846967387146805289),(527,7084410015748688412725),(528,5111711971772292256281481385705525),(529,1135011021691519029),(531,126457260597391),(533,36557989103176568615828316027817656455),(536,32038895686787773401235486),(538,1139516821147476115),(539,1040437629144195247),(541,240188176162224716726678061085),(546,999917328065290399),(548,1030000268824805644656580304964),(550,178283314408939000453610389508),(553,77380403053824954267336861),(554,64986515060298955814387752),(555,76472860120872193237770402),(556,77380587521266242058182813),(557,968374536339922984),(559,139104865755329),(562,72845344517507293060857896),(565,1002834193910422539211580317702),(566,7379382258549992243241),(567,138555177050236),(568,99136086640987943949901891),(569,279803768798005843495060226080),(570,1121515617112555584),(572,262470492295739760873408970758),(573,9150584978438899556484),(575,15089819494548301324294),(577,65289853441460719838240915),(578,11953868506667541897220),(579,348491019297543399616420413118836977008841),(580,11953940565911115702276),(581,8892344071655152689311),(583,71334740861516989435453573),(586,2292152473388800928558128658849812),(587,70126146975193350708174888),(588,6510933288656715076720604962226208),(589,309514329519480530407497400349),(590,15975317252734615683097),(592,179225630400518),(594,240188780625107498595814596640),(596,534855083523314630902953484420),(597,37783101282028116576018457),(599,999917328668999815),(602,2398355985198288732180),(603,1035941177416278150),(604,65289927228437564365152404),(609,544758604907589913963547304068),(610,126035128889807458126962729),(612,12986944727638819987485),(613,2150158270771006118226982751887364),(614,16980385985),(615,7932955736791659372584),(616,279803768724218845756121055249),(617,20771479621279251839931340023090495532),(618,1026944425064693790),(619,4612122914324513988633),(620,74959230671817182565277716),(623,210469453936931386624741416977),(624,7933059331129169125523),(625,8892402627247341117606),(627,72544109506560632988942486),(628,15053020595190753755202),(630,534855083523314630902953484438),(632,66195809913877550859452556),(633,7969952819826344042629),(635,1441187618107940889),(636,596759038729728515203424075816),(637,4888635188179079686844482884902953),(638,126035128817741066922369077),(642,517493092560658185006933549073),(644,7708127775836507266100854308544520),(645,13429734148748914237484),(648,1139543210634780829),(649,77380144830940816575168676),(652,16711745608),(654,64382900799802073301524613),(655,972895730502197383),(657,16712073328),(658,1013431426018943109),(664,564561109960881122918252380185),(669,7637744768020833730696),(670,9335137992517187469517),(671,96725429056282854917644313),(673,42041723942457465297727444645611544721),(675,14647043593583743614985),(691,569517707998534876020811677844),(692,2271892347914856037619194541916176),(696,4462645154197428393775879282729105),(699,77380144799411770892738717),(709,869298643609600052),(710,1720435537305149471),(711,828757449729155124),(720,68010194889103605864071327),(721,2039860),(724,1876020),(725,9445746396066402181280),(738,1026874044844417049),(746,8855477612803018834121),(747,1015860),(748,123709756268701),(749,15089914069593136472110),(750,851275997957562420),(751,846777894210412596),(753,1117010918040305694),(755,968361341596360756),(761,1860038329325281306),(769,12986944727089064181789),(771,2150173131190039546540496714457116),(776,106389051190796770332639261),(781,64382863906313925882445969),(783,1071983720276877513),(784,1117016417478811854),(787,1139547059999383758),(788,1080985420899664029),(789,72543740499637508886487197),(791,106691098178264085825789957),(796,2398346974699089813524),(797,2292184661341201051464035830579225),(807,106389051190797869844267039),(811,262472306053458110236139733022),(819,3726535069304258691113),(827,11806479192864883712025),(829,66497856775238581174181940),(835,1013431976378949785),(836,136353871503511),(838,1117010915356762244),(839,7933005262641651941521),(849,2292184663456931848695686485114912),(851,1121520016971981000),(852,76473450434700800018800841),(853,3726625148993387438100),(855,999917328065290387),(859,2515298597341651348065471051612188),(866,1387164216272003077),(872,84627943648308485461057558),(875,8855121764102300934165),(883,1013428127148531847),(889,12986944727638820380689),(891,107),(892,968374536943902772),(896,72846082535909921343668276),(898,64987142326133364151984153),(900,13429734148748914294828),(910,8302025743298309906577),(912,968374535534575763),(918,1648379043718479921),(921,16711843924),(922,131957436039342),(923,131407076245678),(926,16711991380),(928,9297843628468399939605),(935,29319845722927818644643860),(936,1080950232232017972),(937,7121267465752837111860),(939,563003284097769503),(940,11400542749499083792404),(941,1736788),(942,123160269267102),(944,71334740861516989099909253),(947,5192774760820757443078421294063766),(955,11363464594522804396052),(957,2040022),(958,10323081998932426550121054192829180245422276681760),(959,34154552751087973879250964),(960,1117016415599337500),(961,8486502191785355886792),(962,693321382779709518946624544788),(963,11806353092076257017881),(964,436895895179730969),(965,1711436585126027349),(970,8707709976289488240677),(974,14020088505352482988085),(975,436884901539864605),(980,37783101282031963524595732),(981,614084758375580238029186572422),(995,250090486259217874363265220616),(996,6003850754157854623380473691291652),(997,66196547783641049131622548),(998,855784544783220788),(999,959367336615452819),(1000,1823994134176776196),(1001,3318039),(1003,1878051628054650948),(1004,229252201357332),(1005,66498779238544706425299091),(1006,1769972931565568044),(1007,62870636653085369849487502),(1008,2109588500407897883215809248149512),(1009,3547445),(1011,3318025),(1014,3350797),(1015,3481873),(1016,3547409),(1017,626464157218677831915835392145),(1018,1040450275608289415),(1019,972895730502393991),(1020,3514653),(1021,3350807),(1024,3449113),(1026,3514649),(1027,3547417),(1028,8892344074404938391697),(1031,16980574292),(1032,3547421),(1033,3383583),(1034,3547423),(1035,3252517),(1037,596752993362621062023832731781),(1038,3252519),(1040,7637807818416556556438),(1041,3481897),(1043,3547433),(1044,64987179116064012466552977),(1045,2292179710789637652135441617723417),(1046,1783483730447679532),(1047,2515281263158786803703400460992540),(1049,1842030525603495980),(1050,1040453574143418569),(1052,169335864131637),(1053,68725181423645),(1056,209460522156052),(1057,14942340130748496445506),(1058,2292152473388800982618916373340180),(1059,89464237222577361335427080),(1065,3547457),(1066,3252549),(1067,309517654397557393561750044704),(1068,3252551),(1070,3252585),(1073,14631420108),(1074,3481929),(1077,3318109),(1078,100616455241791),(1079,14610298737421724516418),(1080,1117002668951937109),(1081,614086269532584511198001111089),(1082,3568500365629907113347782751935283330753380358),(1083,999917329072070806),(1085,89464347903039054343864345),(1086,1711436585461260333),(1088,122113314174702018944639008),(1090,68010268698601747129802897),(1091,1080982120351064196),(1093,257513593465923039463133675537),(1094,69521167687169556727668870),(1095,4685689754974404537589038844215313),(1096,1080981019094589574),(1100,3514721),(1101,131951194325124),(1103,1835104),(1104,3449189),(1112,12581116358017209851929),(1116,871547570167862407739535269919),(1117,34156213156235533949059120),(1120,3481969),(1135,131407076188334),(1136,34156139297190099395354641),(1144,1531272257522393141),(1145,1589826197356093460),(1146,77380144799410672321093833),(1155,8782540869556344792471200375939080),(1162,77379554476576516424859807),(1164,15827743314990090936345),(1167,8302025743298712903840),(1168,1387164214124421140),(1176,1040453574142976135),(1187,574473095154568256077478568134),(1188,3579064711051689197599),(1190,55011733165667320592867381),(1194,37782510954694208404062237),(1195,4612194980714175078429),(1202,11363577191111498047513),(1212,4612122914324849532953),(1222,67103315957858958371430554),(1224,1878056573977665577),(1225,136354073264332),(1230,12986944728737324933137),(1232,1441187618040832017),(1239,1387199398966370324),(1240,563003284097843229),(1242,495449289687171103),(1246,138555176222816),(1257,33249039131141550371225632),(1266,37783101282031965873807433),(1269,53171412006154455839760145351451254816),(1271,2048763558749443847342714987479060),(1279,4612194980714644938793),(1287,1878047777884643353),(1291,26598766387497142648471569),(1292,77380144857964065217847501),(1300,152458630924802334858062705820768063848457),(1303,2048741269480584687254327867416598),(1307,1117003217700716560),(1313,77380144799411771899838671),(1315,1030000268677159626225790165009),(1319,279807093712985176152765308945),(1321,136349240836228),(1322,77380144655278989489971345),(1329,111225344864155832655675433),(1338,84628386424209449414762518),(1339,1121516718168203417),(1346,968378385771577497),(1354,56494056020445599575089881925162156036),(1359,111225787599531549271654441),(1360,13577312602189103489072),(1364,4612172442924828844057),(1365,77379554463061318959358109),(1370,279801047940044865693445947409),(1372,12839492374438441771036),(1373,103914654621847),(1374,68010268698602296885616785),(1380,240188780772654411993527296020),(1382,6383316631413488566420),(1383,2398355985748044578848),(1384,4612194975767178092576),(1386,1711436585461653596),(1389,3416445),(1391,11806425149670295044137),(1392,37782916796577930048897056),(1393,131401304367238),(1395,544759509646406076895413289100),(1396,3383679),(1398,1013428127551529110),(1400,4612100385329381629981),(1401,1387141674135953433),(1406,869299742987010207),(1409,176475173322772),(1411,33249039131139350811099168),(1412,3449141),(1415,3416405),(1419,240188176162170665285282242577),(1424,15347983837391013412896),(1426,3247009800328159985684),(1428,240188176162224716727684694036),(1435,1085494519158989007),(1438,2072660),(1440,262470492037476332793191841836),(1441,2072628),(1444,7933005284632488460420),(1447,8560262140434176327816),(1449,3416373),(1452,9445872508949925167261),(1453,2793781),(1454,14563876936),(1457,3514709),(1462,1153060607593250925),(1463,1013428126947205273),(1465,72846562326919316090921136),(1470,11806353092076122742801),(1472,3121461),(1473,209460992057364),(1474,563000534983155732),(1475,563003283292266521),(1478,4612100382582011887636),(1481,1711436584387518493),(1484,7969952819276588228756),(1486,9445818464106941358256),(1489,1711436585125765173),(1491,279803768798005822050959261713),(1494,136901614051368),(1496,2292130184724220264900957787332628),(1504,1387164214594281513),(1505,549710363957796167558068674705),(1507,3121473),(1508,4612100385331395133472),(1509,12986944727638820380745),(1517,3449161),(1519,2109610787560398836092710112460808),(1522,3449129),(1525,37782510954694210551939132),(1526,37782510945687010961489952),(1529,1139531116677685405),(1530,1139514621251829917),(1532,89464348029142593159110694),(1533,7969822190145161552008),(1535,136899399024664),(1538,1117012568047149199),(1540,968375087236694163),(1544,89464679944432381115809817),(1546,9150490364358582894632),(1547,2398355985748044546068),(1548,106389641527147772021833753),(1549,37782510954696409776357408),(1552,96718677692073663508422681),(1553,4612172442925433061408),(1554,4612172442924828983328),(1557,89464237222577360865640473),(1558,12544240884268300673097),(1559,15975276702193544232968),(1560,4503148070659668846165739286274198),(1564,77380144655275689210273949),(1565,812122821172569331841160781832),(1571,105565935476894),(1572,563000535318700052),(1574,4612100396326712680473),(1577,999917878961954963),(1579,544751954487240799467821211788),(1581,1878051628054650900),(1582,12544200349672429494297),(1584,99136086609449551411879961),(1585,1117025213370474697),(1586,2109610786955935926285395390889992),(1587,15385039467768931754009),(1594,123314344747336099095494722),(1595,2292184664666116030829683314130976),(1596,62870636594536924620898437),(1598,10330793722806957973524),(1600,2109610787560398804565860903165960),(1601,89464680070542517336350758),(1602,229251731456020),(1603,1040455223477985487),(1606,1387199400644091929),(1607,2695449),(1608,153824413136773489157576177274299103756308),(1609,26598766387497142648487953),(1611,240188176162202172338382995464),(1614,163281033789460),(1616,227807566732794247322431307784),(1617,2629913),(1620,2535581005434293326926520235851801),(1621,1265562078732263444),(1624,217897094246408121622296969236),(1628,11843489787245924392968),(1629,84628386370159656816549910),(1631,1157562006184059030),(1636,235299515310100),(1640,1013430327178879174),(1641,972895730301067411),(1642,12544240882069075992596),(1643,1117010917370028164),(1644,5192923328738667914020240177209492),(1645,869298643609600157),(1647,96718677764131257546350633),(1649,1117009262330716185),(1651,61147003104702867452716371966354128924),(1652,11363757328497979400217),(1654,633883637574137181230851162269),(1656,77379554463065167451390111),(1658,77380144799408473029337248),(1660,77379554476576516559077533),(1661,65289410679057909577621637),(1662,1711436585461653564),(1667,1387164214124249093),(1668,7969822190145161576581),(1672,77378373745326614956466321),(1675,6973432271944817221673),(1676,855787295844065437),(1677,1013431976379195542),(1679,127558852092039),(1685,4612100385331260686367),(1686,1085494519158849702),(1691,549700692145365843257385468049),(1694,8892402629996791210129),(1695,101167352111254),(1696,111527244178577625526616072),(1701,106389641527147772022104089),(1705,633893309312767021187264168093),(1706,1139516821281816738),(1707,1121528813467541688),(1709,1121514518205350023),(1711,1878069771674361916),(1713,102762421323924269040902169),(1716,123709487833241),(1717,10367484548974702526484),(1718,227807566732794247322431291400),(1720,11806208974137992618001),(1721,869296994543485073),(1723,123314603042287727034376258),(1725,11806425149670160670752),(1726,9445854494551147217049),(1729,968361341596369043),(1731,1116998822943662096),(1732,1445706063827083332),(1733,1121514517668749471),(1734,968380035106267295),(1736,1134993975838253151),(1737,1117010915759415428),(1738,1117018059497611305),(1740,12986944727089064615968),(1741,84628054382804577703632915),(1742,1589821251902939156),(1743,29319919527920164816551956),(1744,13577880060690558484528),(1745,136353871896775),(1747,1117015317564457119),(1748,1013428127954034847),(1749,14564368408),(1750,62871559003799854209179781),(1752,106389641527145573804253216),(1753,8052809885671217246535492279984153),(1759,519970067997303138912428745599190470869036),(1760,1819512527936544812),(1761,3910970977696532979718),(1762,1117009261793714201),(1765,1040449725718405270),(1766,8117540287059971874949),(1767,84628054382809525573066757),(1769,812120101089506725772310945817),(1770,1441220604597854240),(1771,108312969494662),(1773,12544200349672429264915),(1776,2109588490735310581551822616559624),(1777,257518126937652015980712460305),(1778,968378385771577503),(1780,972895723387936791),(1782,72845418376549429549342860),(1783,8892371093253319286929),(1785,8043748802220925706402),(1787,13023797650400015990792),(1788,14905446628855839596585),(1789,1044962119425319062),(1790,1085495069048758447),(1791,1878047778220187677),(1792,77378373745326616365891759),(1794,614081131044552415654418989201),(1795,227056533880894),(1797,257511175503540295367743766536),(1798,4058707070319363227680),(1799,1139547059999326365),(1800,1117010917370028062),(1801,2109588500407897874208609993408520),(1804,77380144655278989489987729),(1805,37782510945687009619083295),(1807,14942340134597927993410),(1808,14610298741271156064322),(1811,106390084249006641368006681),(1812,1085473625552068770),(1813,240188780625111979652970348552),(1823,8523395679382079217814),(1824,972895730905194655),(1830,574473094970082798742581878982),(1831,77380144799411770892746909),(1832,8191327264457543311495),(1833,66498484090639526938181777),(1834,72845455265533977341075596),(1836,12986944727638819987481),(1837,1117002665260949529),(1840,11806208974138261053457),(1841,11806425149670160539665),(1843,122608969900183),(1851,76473450290564718738555040),(1852,68010268680581851062206621),(1853,72845344585069535083765900),(1857,14647097636781151133702),(1859,8892375604549394137252),(1860,77380144830940816776732848),(1863,1035942826683719814),(1864,309519165813126863475016474677),(1865,999917878961954969),(1866,1040455223679312073),(1869,111225344855152483302383633),(1871,557140118928181498678174949518),(1872,2292184663456931934276724996833312),(1876,77378373727300121617735825),(1880,477902286077402023408285507729),(1881,812122821762932697843544301585),(1883,8191327264454925869188),(1885,102762421346446116274118676),(1886,4612194980714980483113),(1887,262472608284849956900842233900),(1888,227807566732794247322431307796),(1891,12987016787981636984849),(1894,8117540287063193264261),(1896,4612068860134003310621),(1897,8301958157964865118341),(1898,563009331411771440),(1899,309519165960628743625435750425),(1900,10330613570575056158737),(1904,187470759501844),(1905,77379554463065167250063519),(1908,118761685901462),(1911,77380144848956864352092305),(1914,11806208975237504294929),(1916,72846082666534654589804701),(1917,122060287959175),(1918,84628054139606348796665864),(1920,17614238560735380151424580822902341649),(1928,1441187618913247257),(1929,1878056573507633157),(1930,1121520016703283359),(1936,68010268680583500598075549),(1939,62871706577752443885592712),(1940,72845344589573134576918664),(1941,13023838213587014688797),(1942,11806353092076257116189),(1944,29319919527918511992283156),(1945,1950105372258115613),(1947,72846340934460285912645768),(1948,84628054292737532555853841),(1949,10367525081371348901908),(1951,68010047175511386971357332),(1952,968380035039019167),(1953,1711436584052072501),(1954,131957436039345),(1955,9445746397711977652305),(1957,1008928926910234782),(1959,37782916796577929780437024),(1965,8302034750497363517593),(1966,69823399142073764716929186),(1967,11806208975238309601309),(1971,1121520017173307590),(1973,106389051208817216156344337),(1974,42540427899124553931712959405897261206),(1976,1116979029519540358),(1978,1080991469421576390),(1979,8744747577974843482260),(1981,16644743268),(1982,25692072022796618007052313),(1984,106390084249003342296588320),(1986,15385039469420346941460),(1987,11363649245956354154516),(1988,477898356109135971996419629198),(1989,89471357805394803795492870),(1990,986407080079646870),(1993,93091014645392451370721300),(1995,72846304000435343800713412),(1997,1044962121572868231),(1998,869295895434592406),(2000,59847953106111429574983815),(2002,14610330271413866733609),(2003,119688268305299409180672066),(2016,14905446628856040955950),(2020,8412399899736201928725),(2025,107599010140684363212816420),(2029,860288145685758111),(2030,869299743725289634),(2033,72846082535910472508784797),(2034,13577312604388730609711),(2039,2150098845719631791801134525636612),(2040,76473450434700800018342033),(2041,1116978479696093205),(2044,1265567024185417748),(2045,15385039471619571621961),(2047,68010047270111171421732997),(2049,1117016417478754461),(2050,1117016417277452433),(2054,871584748436930410112016973849),(2055,58337681405931764137042065),(2059,84628054328765230532993031),(2062,13577312604388730724400),(2065,1085493418036633764),(2074,2535563671855448907461402672087084),(2075,106389641527147773028409361),(2076,14647012049144898576388),(2077,5030394142592329814526847285927956),(2078,1040432130981879958),(2079,77380144799408472895103136),(2080,77380144848956864352297136),(2081,217897094246462164817825398792),(2084,5756068766866458976280),(2087,1139547060267884750),(2089,6752283041383941660822),(2090,633883637721715641269385265314),(2091,477901681466873220910678278303),(2095,84628386437713650757304337),(2101,2292187139941215097370564656316460),(2103,1117024664284897353),(2104,1117003218775326857),(2105,101167352037439),(2106,11806479192864413949969),(2107,1013430327178879126),(2108,9150648037628500541540),(2109,1080991469421314214),(2110,1117018055470555173),(2111,16980574308),(2113,28412671639275495575904288),(2114,5030582337589516297595698359279764),(2115,89466672481051857104838697),(2117,549700692145365843807275499662),(2118,62569327476838052316414088),(2122,1873533183275270192),(2123,30527775301255134706008105),(2127,77380587431177754084917405),(2128,1000352269977598010409617891360),(2129,9335083938325132976273),(2130,1004404982089474194),(2131,2398355985748044677140),(2132,999917329071923353),(2134,84628054328779523714351121),(2136,84628054292730935486103572),(2137,67103463518287554891948182),(2138,614083548268930287712825688198),(2140,8560226109437931724809),(2146,1000289707808124493122297569312),(2147,56825417196149820615712908),(2148,15089945617330784911409),(2149,1040449723772100743),(2151,1878056573507805204),(2152,240188780329932554224498057238),(2153,828762948294140054),(2156,66498779238544706290983045),(2157,67103020796430335752716433),(2158,8301967182756440096913),(2159,67405252188283597323616392),(2160,515045321926098099812703469702),(2162,102762421305909870531616793),(2164,9335137992517186986129),(2166,1000352269719303060980098236441),(2168,8191345273908451582099),(2169,119687567112829833253822501),(2171,7121271975400181088406),(2172,15089733919008555704326),(2173,1117002668414541833),(2176,67102725648525156399890567),(2179,1035913686403522593),(2180,1441187618040913952),(2181,1387190602873348132),(2182,77380144799411771899355281),(2183,1040435979809448071),(2185,72846562295392469364818062),(2187,141304224686144),(2195,1013431976379195590),(2207,633883637795466583818462560413),(2211,999917878961954975),(2213,72846340893921841952358536),(2214,77379554463065167384551569),(2218,7121271975400181121186),(2221,1387177408263856153),(2225,68010194893611054184792209),(2226,2398346974700163555348),(2231,101167351906367)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2687977 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa7624686e32295 0x23219bc3370569 0x8640cf81a10196 0x27c0ca40cb842a) (w 0x234241814d04c6 0xdf416e414d8772 0xcac5fc42638556 0xe4a16ec34b153e)) (q (w 0x215424443a587e2 0x122615583a88907 0x10342c582a50ea5 0x4c415483d2881b) (w 0x4c48204087810e 0x123632e8a4287a7 0x197425685cd0b59 0x14363678a188a0f))) (q (q (w 0x393a28ac31705f5 0x98489f451784c2 0x14a681f88628a43 0x3b8c48a8cf510c5) (w 0x106a12ac5c104aa 0x16ac294441b818e 0x218a294c5c119ea 0x99c67a8cf9036a)) (q (w 0x2c418d831c836b 0x23c046428d851a 0x1f44850408f8106 0xaa40b483a88a6f) (w 0x432427441698762 0x2b404580e68a73 0xbbe1de82ee81cf 0x3b405980c50025)))) (q (q (q (w 0x15cc00940c5809e 0x3fba062c0c50afe 0x218a2acc35900e2 0x1b143e8456b8192) (w 0x268441645739f82 0x366c0a39039089a 0xbfc4b288f10042 0x4dc2d0444d8226)) (q (w 0xa3638d828c8aff 0x1e2c80e80330e99 0x1616198900e8067 0x984234832f1aa5) (w 0x165e23e83d088d3 0x3ba2d2c94d140d 0xc6e12280b10636 0xab403f81651f41))) (q (q (w 0x95c72941658966 0x104407f86aa855b 0x82623b82088823 0x10822d6c15b0f99) (w 0x1ac23c45e181fe 0x13f41fb909480d7 0x179603a8a2888f3 0x17a603f808b1135)) (q (w 0xfe2232c0b308c9 0x95c79445f5872a 0x189660481be8c47 0x3a22316c4a71f2d) (w 0xc547ee437386e6 0xcc416a858501de 0x151c183839485ab 0x8471090e5102e))))) (q (q (q (q (w 0x3ca42b580ec860f 0x105c52a4315848a 0xe0418a45478f5e 0xc542ba88628ad7) (w 0xe9a319c3811e52 0x59c4884635877a 0x190619882c48c7f 0x2f0a321c2a51aa9)) (q (w 0x1c6c5f980130cca 0x3db2009c0810e32 0x39ec43146458102 0x2f0c1088665039e) (w 0x2fd420e843f018e 0x2045f9824502ce 0x384332908a839f 0x9140b385750192))) (q (q (w 0xb6c63a45758102 0x13a2325c64d0ce6 0x19242ab867505b6 0x12fc03584c685b7) (w 0x1ac24f85b480d7 0x56c323864905b6 0x218c0d08820897f 0x105c5f98511079a)) (q (w 0x298a1e6c081048e 0x24d2288c7290696 0x7ea1dec3b5077a 0x214440081fb9132) (w 0x1c9c31d465b909a 0x1c9c63b463b8c9a 0x1a8c17e906a8cd7 0x12d431d853921a6)))) (q (q (q (w 0x25f40b3916f047e 0x1bdc089876b14a2 0x193423946758b72 0x18fe0ad863e88e7) (w 0x369c4c984af1ee1 0x2fd43b9909f19b2 0x90c31a843f087a 0x24d44be87c317e6)) (q (w 0x17f433a863f0ed6 0x18242ff866d0886 0x4c48544af8102 0x2abc55290ad0c8a) (w 0x212c42685971002 0x1bdc31d884305c2 0x110c3e18a510b72 0x59c11f81130cda))) (q (q (w 0x18ee1558de48c6b 0x25f431a8425155e 0x17f425783b5077a 0x11c2257c6090bfe) (w 0xfb444a853917b6 0x2524116868108e6 0x12bc328842f033a 0x1bdc30485ff0abe)) (q (w 0x148c55f44718b72 0x41aa238c471095f 0x29d2239cb0708e6 0x201c3f18b0f089a) (w 0x38ac44e889310a6 0x8fc08985bb0d02 0x38342a98538889b 0x12d460b809d160e)))))) (q (q (q (q (q (w 0x1bf43228aae813b 0x14e442788c10e9a 0x274326867113d6 0x29443e1897d02ce) (w 0x110c2fe84b50ed6 0x1bdc30485ff0cda 0x18d611f81130b76 0x19aa31fc76b14d1)) (q (w 0xb843d088430dfa 0x1a0444e885301aa 0x356528823f0b76 0x369c14190a31549) (w 0xbf44258bc316a6 0x210c5a0890b05c2 0x294437b85530aca 0x14e424c42838102))) (q (q (w 0xa0c06a864d13d6 0x1dac52887c312fa 0x18d4214842d0c7e 0x17fc33684430bfa) (w 0x16ec23886f70c12 0x294217ec23f0226 0x1944217809d0ed6 0x16ec089823f05fa)) (q (w 0xbf637b86090bfe 0xb2e3b582cb1269 0xbf623882fd0792 0xbf617e876b157d) (w 0xbf41e4c03b1425 0x214c3f182fe85fb 0x18c122863288e3 0x129632684a48933)))) (q (q (q (w 0x25f404a8bf30c65 0x86c120822d1216 0x18fe3b58a128c6b 0x42b40be84991215) (w 0x20cc2a6801e8933 0x214444e82ff1682 0x1ffc402880716a6 0x10bc4be8bf30932)) (q (w 0x16e45288ab70852 0x283c425401f8226 0x22741b1849c8cd7 0x20dc715868100ea) (w 0x2d043ee8e1f0a9a 0x12d47be83f31f82 0x294455b8739003e 0x131a00fc1130b72))) (q (q (w 0x2d4c5878865060e 0x16cc3ff8803093e 0x19c44be81670932 0x2adc30486470ca2) (w 0x1d608985b914a2 0x2ec5a98c8d0639 0x126482987ff065a 0x9cc4c9811302ce)) (q (w 0xc1e040837d0556 0x23a4473880703f5 0x196c227872d0f4a 0x1c4c183897d03f7) (w 0xdf415582731326 0x2fd439c8075155e 0x7c2168f7d063e 0x210c45b85b90c7e))))) (q (q (q (q (w 0xbf43b58ab714a2 0x1d604085ff0c12 0x2fcc4be865103f5 0x1ce442188b700ea) (w 0x7c2168a51156e 0x17fc30482fd0ed6 0x17ac00f842d094a 0x16e42c8866d02e2)) (q (w 0x182417e876b14d2 0x69455740758bfe 0x24d43b5863f03f7 0x24d203ac76b00ea) (w 0x242a183c23f0c6a 0xd1418aca37062a 0x1f6442584511cc2 0x17fc63a8b410bb6))) (q (q (w 0x44c5288ab70c12 0xc6c829449d98c6 0x15541558a371216 0x193444e8681155e) (w 0x3c404644a58102 0x1f4c0a486358552 0x29d46e080431bca 0x1294403847102fa)) (q (w 0x149c4c98713091e 0x59c5f98c63093a 0x10a4217842d12fa 0x44c2dd8ab7084a) (w 0x1dac18380750596 0x19d631f82fd0bfa 0x1a1663a85db182d 0x1d8c2aa8725160d)))) (q (q (q (w 0x214c227834506c6 0x318c4c984a50e26 0xc1c39c816717e6 0x129632685270262) (w 0x14b42aa83631369 0x20dc252897d089a 0x193460b83f30fba 0x294455b87390d0a)) (q (w 0x19d425a85bb0976 0xc1c03a82cb0226 0xd8e31f82fd0ed6 0x318c1a2834d0629) (w 0x2d24389848e862b 0x167423b84dd1be6 0x18c021814901e2 0x2134587880102fa))) (q (q (w 0xc543c382c71096 0xc1c0f48bf318c6 0x20408985bb0262 0xaac39284e281e3) (w 0x11341738aaf136a 0x1fec078897d0ca2 0x18242ff85fd18ea 0x12ec5288ab70e72)) (q (w 0xb2c0898307096a 0x25f45f9831481e3 0x1e94706810d064a 0x3c6078864d0e56) (w 0x1d4165867506c6 0xbf43b5863f060e 0x7ee0fd893480eb 0xc1c30485ff003e))))))) (q (q (q (q (q (q (w 0x7ec509401f9426 0x2ec3ca8c84858f 0x264c19687150ffe 0x59c5f990530932) (w 0x20408982ab04e6 0x23a425e8c2e8177 0x13dc193858d160e 0x2ec4be86510cb6)) (q (w 0x294455b82c70226 0x284c21685b9060e 0x7c18f8aaf17ea 0x7e04080750d82) (w 0x318c51b856b1215 0x1431a8de48177 0x194036880714ea 0x15543408e2b113a))) (q (q (w 0x264c389848f0176 0x318c24e85270c9a 0x10a4217897d17e6 0x17f41838a51084a) (w 0x284c16581130b76 0x22aa139c01f14d2 0x9cc3668c170bb6 0x1d41838739156e)) (q (w 0x29a450982cb0226 0x10b40784273803e 0x29a450982cb04e6 0x41ba00fc307003e) (w 0x7c03a8a690ee6 0x2fd45b68748803f 0x213c18f87291182 0x19c44f586850a72)))) (q (q (q (w 0x17f404e84b50c9a 0x3c604086090bfe 0x284c55784a707ad 0x1dac00f80750d82) (w 0x7d40a287d0803f 0x2cf203ad0a10092 0x1dbc3ad401f803e 0x2340ed8aae83eb)) (q (w 0x11ec50942738242 0x4840ed808c858f 0x256c3068b3c8243 0x159a00fc76b003e) (w 0x36ac09581550486 0x1cdc5ce42cb926a 0xe9c15282cf0592 0x360c04642c9875a))) (q (q (w 0x76c7748f8d00ba 0x24d46d5812b02aa 0x152c4368b0683b7 0x1c5c5ce87690e4a) (w 0x59c72d86471b4e 0x130435084c6859f 0x3084611884d17b6 0x242c2b08de5084a)) (q (w 0xa2c16c80630116 0x16d4498849f011a 0x1de41968aa5059e 0xaac3e7816720a6) (w 0x76c11f8e5b1426 0xfdc5348aaf06fa 0xb3e040875712fa 0xb663fb87cf0119))))) (q (q (q (q (w 0xb3c2e18ecd1426 0x17f43ab87bf12fa 0x184c4ad866d0886 0x7c561860b14f6) (w 0xc1e1778a1285fb 0x3a6c485809504ae 0x41bc37f8d5f117a 0x24d46d58779154a)) (q (w 0x3dea18acabf07ee 0x1094611831f8dfe 0x25f45098aaf0c76 0x29a418a823f0eae) (w 0xc5655f8a7b07ee 0x25f46c98dcb155d 0xc962e18ecd033a 0x29ec4ad82fd062a))) (q (q (w 0x2b0c305861307ee 0x1e3217ec01f0bfa 0xcb65018315876a 0xbf43b7860b0eb5) (w 0xbf4005801f1562 0x1c5c46f84f8803f 0x10fc21e8fdb0af2 0x3ba47c683a710c6)) (q (w 0x2c1da81670b62 0xbf604085cf05ee 0x1480b8c2b1ef5 0x1bc65d817d0202) (w 0x1e45288be51002 0x44241a882a280df 0x22546ea84511102 0x396c3ab806f109a)))) (q (q (q (w 0x294455b83f7047e 0x421c0c842a394d2 0x1094509815b150a 0x8b61fb822d0896) (w 0x8b44be81db0595 0x207c5be890b04ae 0x1de455289911096 0xa8c49a8dab0256)) (q (w 0x256c19283f714d2 0x183c0fa83f714f6 0x17f400f860b0c26 0x8b6483889c8257) (w 0x2522151c6c71ef5 0x2b0a165c35d0abe 0xd3609583258eea 0xd46429880710e9))) (q (q (w 0x10b4509828312f9 0x27406a8429085e 0x19b422185fd0f86 0x4ac5618a51156e) (w 0x18242ff8ce3047e 0x29ec306895b0226 0x29ec1d18abf069a 0x7c0958ac3069a)) (q (w 0x3c43d1877c813b 0x2adc33684430f86 0x18344ad860914a2 0x8fc04e8671157e) (w 0xd3453d8ce30226 0x27600f812b1586 0x2afc04e87731b29 0x27600f812b1586)))))) (q (q (q (q (q (w 0x9fc59290b90f8d 0x23206ac113047e 0x74424781e3033e 0x9144c987130166) (w 0x352078c58717e6 0x9fc6f1890b0b0e 0x1b642538113021a 0x35408641d18746)) (q (w 0x10bc50b890b0b0e 0x35636c84a70226 0xfcc715842d1e01 0x137c0398a170cce) (w 0x9fc089823f06b6 0x9142a188628507 0x2fcc6318def01e2 0x217443743638102))) (q (q (w 0xa0c71586cb0aaa 0x25f41b1890b00e6 0x8fc5288ab701aa 0xe8c39c84bb0226) (w 0x242a06acaaf03a2 0x25f440083631e72 0x3543258651109a 0x17fc5288ab7013a)) (q (w 0x18344ad81130c12 0x29ec6718aaf0746 0x7c0958ac3069a 0x2cf4561409d8bfa) (w 0x2a920e8c12b01ab 0x4645344283854e 0x284a08ccac3021a 0x164c08c82bf857e)))) (q (q (q (w 0x27449a812b003e 0x1aac086411983a2 0x4ac561801f14d2 0x24d415f811903a2) (w 0x20a200fcaaf013a 0xf04276409d84ae 0x4ac11541198ba6 0x46200fc01f0016)) (q (w 0x746121812b82b6 0x24aa190c00b0641 0x1a9a1a6c4d502de 0x45921b1c7b311ea) (w 0xfdc1a6442987ee 0x10b665184f6869b 0x35c2146c41d0519 0x10f610b841d9946))) (q (q (w 0x9ea20ec41d1e71 0x3f241a6427b803e 0x244426f88ee869b 0x10fc2178ace887f) (w 0x86c1fb834d04fe 0xadc3498aab0d3a 0x1ecc1b188630afa 0x172c2fe876d07b6)) (q (w 0x7e475e8aac869b 0x44c0b7443f8016 0x123e4968975089b 0xc844de834d087d) (w 0xd3613d81f5003e 0xd3412d812b0075 0x197c8a3412b84f6 0x2c78a8a0a869b))))) (q (q (q (q (w 0x12662178f7c887f 0xfdc005843f091d 0x92c5fd808c887f 0x232125c09b19f6) (w 0x65c0cc8159024e 0x2eb4125814f011e 0x172c095843f04b6 0x7d419089bd04f6)) (q (w 0x1dac4de4127803e 0x1ba40c18f868257 0x1db43d9853112a2 0x254a0acc3f70b96) (w 0x7d409581978c2e 0x49e093800b003e 0x26447bd412b901e 0x36a44be8f111096))) (q (q (w 0x2a6453d89351426 0x2b0c1fb8127003e 0x1e920ccc1270256 0x2ba435c87250c0e) (w 0x2aa4788850f1092 0x36a4155897d085e 0xfdc49a8a51156e 0x7c0938a9914f6)) (q (w 0x6ec557837d1426 0x49c0958ac30332 0xd8418f8c248333 0x1ef41c4890b0476) (w 0x110c2fe8199157e 0x2a6453d85c1126a 0x49c0958ac3003e 0xd6c33584468257)))) (q (q (q (w 0x2d6415b83eb1216 0x25f408f8993085e 0x24d422c81cb091a 0x283c3ff41998f5a) (w 0x24d41f381988497 0x165c3ff82168333 0xdcc1e98aa514d2 0xadc205890b06d2)) (q (w 0x264c5ac87130afa 0x2043d681cb091a 0x3ca408f8c7c84f7 0x97c1c0865f0686) (w 0x44c10b890b21d2 0xf443ff431f926a 0x1dcc552847d063e 0x9ec2db85c914d2))) (q (q (w 0x284a0ccc9350332 0x2ec4212829f1bca 0x21c4485823b142e 0x1a5409b900514d2) (w 0x24d432f824917e6 0x2484141432186ba 0x284c55784a719a6 0x21345a988010f0a)) (q (w 0x25f408f84f71096 0x24d408982838642 0x4ac0cc8abf06ba 0x49c2fe801f1532) (w 0x113c65187848643 0xe8e1d1893486e7 0x2a6409583210b92 0x284a190c127003e)))))))) (q (q (q (q (q (q (q (w 0x1fbc42880bf02ce 0x85c05fc803100a 0x242c87d823b06c2 0x152c09b900514d2) (w 0x197c1248bf30d2a 0x3dd47338dfa87a3 0xf4e155837520f6 0xa14429881500e9)) (q (w 0x11f466a8b251106 0x18742f883d3154a 0x305c27f90c510d6 0x2a64323865d0686) (w 0x44c5288ab7003e 0x29a42178abf0f1e 0x324203ac1271426 0x334483b849f0286))) (q (q (w 0x78434a88630a96 0x323c75941e184be 0x458c0f04285842e 0x11f4142890b04be) (w 0x1d43b98aa520de 0x6ec5348871155e 0x25f408f83210226 0x4ac0cc8abf07a2)) (q (w 0x17f400f8a99126a 0x97c79341e1824e 0xd141b08a371216 0x19641a18e0d026e) (w 0x143c3a442858c8e 0x1954460882f0a06 0x13dc706884f0bde 0xa14442890b06c2)))) (q (q (q (w 0x294455b8a990bfa 0xa021e9c42f0376 0xf4c3928aaf06fe 0xf444be811f03c2) (w 0x66455f878f126a 0x17f400f8a990256 0x2320f0c321024e 0x39e0738d931d3e)) (q (w 0x14ec06280ad0119 0x230467340c584be 0x10bc27b8e0d109e 0x3162f480c487a7) (w 0x39a1f3c127155d 0xbea073c2490cbe 0x67c0d085e90636 0x2fd443180b303c6))) (q (q (w 0x401407380c70192 0x2045f9824902ca 0x85c2b180be81cf 0x242c87d823b06c2) (w 0x2afc32f824901ce 0x50c01a40bf94d2 0x1abc06283451962 0x401434c8993095a)) (q (w 0x1c09e403584be 0x13ac2f4805321c2 0xcf407540c58166 0x302487083ad05a6) (w 0x2cc062800f02c2 0x24d4802803509d6 0x3e12f82ab023e 0x3c4c403903902ed))))) (q (q (q (q (w 0x2ae4023886910c2 0x1f74416888910b6 0x1adc1ac834f05d2 0x2d4c2b98a0e806b) (w 0x212c3948147028a 0xd427b83d31962 0x1dcc552906f08fa 0x1e3c5288ab70bda)) (q (w 0x10bc25a81bb14d2 0x16dc4be8abf0226 0x17241f380bf023e 0x24d40cc832103c2) (w 0x4ac2fe801f1532 0x10b410b4035824e 0xd4007890b06c2 0x47c21780751426))) (q (q (w 0x29a41f380bf12fa 0xc840f085b70b92 0x2a642fe8199157e 0x44c2c881bb003e) (w 0x3e09389350256 0x4e42ba84b70889 0x92432f81670e3a 0x1d62c185a0806b)) (q (w 0xc0436781810141 0x2c401a87110186 0x16245e180e106f6 0x10f4552890b1426) (w 0x92403a8a69073a 0x7c54c85fd0cbe 0x2b0c1fb812b126a 0x49c22183c7001e)))) (q (q (q (w 0x24d408984d90102 0x3c561812b07ee 0x17648024035824e 0x29a421e80c59216) (w 0x197c124869908a6 0x1752070cac307ee 0x47c2178373035a 0x2a94070897d155e)) (q (w 0x2afc3de835d1d7a 0x2a6422185fd006a 0x24d40958113003e 0xd6093800f1586) (w 0xfdc485824b042d 0x14ac12640e194d2 0x218447184c10f4a 0x41e2073c3f7141e))) (q (q (w 0x1c94073847708fa 0x78c21283190ec6 0x23424f819f1bca 0x2c42da82d100c6) (w 0x2f0c155831b015e 0x197c5288ab702ce 0xe042c480d314d2 0x3841f3816506fa)) (q (w 0x2a64124807510e2 0x2b0c39c85fd003e 0x49c49a812b001e 0x49c5098081006a) (w 0xfdc49a811309b2 0x49c0078ac30256 0x21c455a80c4806b 0x924229869914d2)))))) (q (q (q (q (q (w 0x7c54c85fd0cbe 0xfdc49a812b0226 0xd43de8abf1586 0xd62218127001e) (w 0xd44be811f0931 0x4ac0078ac307ee 0x5f2007c127126a 0x112c22881770ab2)) (q (w 0x284a01ac84b0ffe 0x15f41a140afa152 0x3163d681b90d2e 0x62406882eb0841) (w 0x2cc794804f01d6 0xdec2f0842881a3 0x42d2070c443068a 0x2cc070804f01a2))) (q (q (w 0x346561897d0886 0x187c3678d1f013d 0x6445e08aaf154a 0x212c07f872516a6) (w 0x3bd41ad8c171c1a 0x1a34068890b0452 0xd0c769857d085e 0x35a44be86470cba)) (q (w 0x96c0628ac307ee 0x1a1c50940d18b9a 0x1192068c0d101c3 0xb3422a40e7812a) (w 0x6440c98a130106 0x242c1148c1701fe 0x3b4c217868d01ce 0x25f412d85cd0686)))) (q (q (q (w 0x2b0c06880e107ee 0x35a412d85cd018a 0x17f400f8a99001e 0x127c61d4083824e) (w 0xe2c669806314d2 0x2f6c0298191013a 0x213407f85930b2a 0x10bc12d8adf214e)) (q (w 0x35a4769868d12fa 0x1dd453d83430166 0x17342fe83890f7a 0x3c00f8a990886) (w 0x49c0418abf06ba 0xbcc19a804e80a7 0x3e48528f7105da 0x14c1f581e303ce))) (q (q (w 0x3c6b4825b0886 0x196480280830bfa 0x7c54c83430166 0x2541834053824e) (w 0x2a6412d85cd00a6 0x14e093800f003e 0xe441f08e8321e5 0x43204acb53214e)) (q (w 0xfcc1f68dc31906 0x29ec2f88049012a 0x2adc3c78775105e 0xd0c27f81bb14a2) (w 0x204c39387291096 0xd84706884d17ca 0x242c77a88490452 0x35a44be842f00a6))))) (q (q (q (q (w 0x191c0418abf001e 0x256093801f1532 0x64435f8055013d 0x3fc5098a69111e) (w 0x309421484530e76 0x2abc04a8ac30f7a 0x17342218e0d0e4a 0x1a34217864704b6)) (q (w 0x25f411483431da6 0x7c54c800f1ad2 0x2afc029890b06c2 0x12a2029c1270106) (w 0x284c02ac171077a 0x17341a18ed300a6 0x2a640078d6904b6 0x3c0708127003e))) (q (q (w 0x3e00f81271532 0xef40ad8d0900a9 0x107a029ca1302e2 0x5bc4be4055988e) (w 0x42c1fa865f0107 0x284a04ac95b126a 0x185c53d809d9b52 0x3c4ad801f1532)) (q (w 0x1234431409f824e 0x3863d6853d0396 0x384561809f0619 0x2544ad89350216) (w 0x49c00f8a99001e 0xfd4226409f8bfa 0x85c4858ff112fa 0x185c5618a0f0ffe)))) (q (q (q (w 0x17042e48a7b14d2 0x256c49a83f5013e 0x7c54c800f012a 0x40ea04fc5fd024e) (w 0x15fc8028a690366 0x368c53440e78d2a 0x398c4268801042e 0x41dc07382531216)) (q (w 0x29ec50981670b66 0x24d408583f5013a 0x20c04ec09512b6 0x256c49a810b07ea) (w 0x17f400f8a99001e 0x20e093809f157e 0xe4a04fc63912f9 0x41fc08583f50eb2))) (q (q (w 0x29ec53486171586 0x20c2db85c10b92 0x2a64007895b126a 0x41fa041c127003e) (w 0x242c1ad838f04fe 0x3e61648a1281cf 0x1d7c35a845b1425 0x1c4c2d880f906fa)) (q (w 0x3e408b80e681f3 0x10bc02a8b3d0d12 0x994345897d0032 0x197432f83430436) (w 0x110c07080c50f5a 0x662e6895b07ea 0x10bc10f83f5182d 0x203a02ac65f12fa))))))) (q (q (q (q (q (q (w 0x2bc53d40c5822e 0x3864ad80c500aa 0x27e1fa8d69013d 0x1a5448590772009) (w 0x1a2404f821b046a 0x256c2fe80c500aa 0x2a6404185cd001e 0x46a04fc01f024e)) (q (w 0x7dc02487a50a66 0x6f4424881315d2 0x305c7af8105022a 0x197c4be821f085e) (w 0x2adc00f8a990c8e 0x1864041817107ea 0x3c4ad809f1586 0x29ec04180af024e))) (q (q (w 0x256c04f8ac30c2e 0x2c82007c127001e 0x4845528d5f10e6 0x87c2178aaf0ef2) (w 0x197c1a1897d02da 0x7e55f85cd07ea 0x1ed417b83bf0f19 0x1f8c56d83f88093)) (q (w 0x224c0878101104e 0x267471590d1113a 0x182c55840838ac2 0x1dac3ad8a910016) (w 0x1d9a04fc00b0ede 0x20421c8167048e 0x39e1ff8776818b 0x1e3207cc76d070d)))) (q (q (q (w 0x3802082c5cf06e2 0x32a08ac32f076e 0x2aba08dcafd1b4e 0x2c408d41278556) (w 0x346419c85148237 0x91c21c8167058a 0x105c323865112fa 0x27ba095c081076e)) (q (w 0x2aba09cc1130abe 0x338c715806304de 0x2041db8a7b0226 0x28dc12e82d482cb) (w 0x5942a585651216 0x338c53d813914d2 0x2041db8aa5157e 0x25f4320890a8273))) (q (q (w 0x4e410d8227047a 0x256c20b8a130256 0x28b454c8a7b0c1a 0x24c60a412b801e) (w 0x204155826f1812 0x29a40b2caaf0273 0x24d43b9812a82db 0x4f2095c09f0eea)) (q (w 0x10d462b87f3015a 0x105c758846105e6 0x31820b7c081048e 0x16cc401849f10ca) (w 0x2a6453485eb0f0a 0x11120c0ca7b126a 0x59c0c08aaf094e 0x191c339865112fa))))) (q (q (q (q (w 0x284c53d89350226 0x2a643ba8abf0256 0x436c4c94181813e 0x2fcc21c81671b4e) (w 0x23cc340418984ba 0x78c0cf8e04835b 0x62468c80b31b0e 0x242c12e84170872)) (q (w 0x25f47fc8db2837b 0x152c2a9886f037a 0x3c51685fd035a 0x18242ff8a51156e) (w 0x2afc5d3860d12b6 0x44c55286ab14d2 0x6242bd81bc835b 0x29a40d6822712fa))) (q (q (w 0x242c3b98aa50d56 0x4ac5098181174e 0x3c51685fd157e 0x256c49a811319c6) (w 0x2a643ba8a7b0c1a 0xedc82a412b813e 0x76420b83671426 0x2d448541818102)) (q (w 0x284c7ee8547016b 0x7641498aa50302 0x338c2fe812b222e 0x256c20b89350226) (w 0x2a643ba8a7b0c1a 0x204007809f145a 0x1f6c18782148257 0xedc0624181833e)))) (q (q (q (w 0x28b4328897d1426 0x6b6309895b001e 0x1bfc5d1907308e5 0xaac43e8779154a) (w 0x3b1c4498aaf15b6 0x25f448582270aca 0x284c1db80c5040a 0x2adc0078a2d035a)) (q (w 0x29ec300860f14a2 0x2afc309895b0c16 0xedc0b240c58102 0x396c3bc8a1302cb) (w 0x29ec0078a2d018a 0x602062cac30c16 0x606040824702be 0x1de403086ff1549))) (q (q (w 0x1bc46b88bf0a22 0x19444be862b14d2 0x2adc32386730c9a 0x256c300860f14a2) (w 0x2b0c3058a7b0c26 0x4ac3dd80c5157e 0x6b604f8a99126a 0x3e220f0c60b05c5)) (q (w 0x242c23382130186 0x9fc4ff8a4f07d6 0x7845528d950dfe 0x17f4123843902ce) (w 0x182c53d800f145a 0x20455f861312b6 0x40e4393886e83c3 0x157c12890d118ee)))))) (q (q (q (q (q (w 0x43644438dcb14d2 0x293c1f5890b04ba 0x1bfc13f89ff155e 0x89c3bc8aa51b2a) (w 0x6b450981e112fa 0x2adc0078a2d0bfa 0x29ec300860f14a2 0x2b0c309895b0c16)) (q (w 0x4ac3dd80c5157e 0x31604f8a99126a 0x2abc5098f5d0985 0x6b62db8e5b1d9a) (w 0x256c49a85fd018a 0x2b0c3058a7b0c26 0x20404f8a990256 0x6045a485b2818b))) (q (q (w 0x78604085c31d9a 0x32020f1c2470589 0x7de534890b21f6 0x3a3c0fb825d18f1) (w 0x816003849f084e 0xaac131802f05ad 0xedc1b38aaf06fa 0x23415483a88427)) (q (w 0xedc109821799ae 0x49c60442139426 0x284c109c3b70426 0x17d211ac00f145a) (w 0x23441387e30036 0x374c3f0805910d2 0x59c46b849f0432 0x284c03784450872)))) (q (q (q (w 0x294455b80790d8e 0x78200dc27f12fa 0x29a42e18ecd1b26 0x6043bc8aa50036) (w 0x19cc328897d048e 0x17f4323866f0ce2 0x182c53d800f145a 0x111200dc61312b6)) (q (w 0x2cc2154059a202 0x60604082470b02 0x2e40f3903d19b5 0x68c21385411326) (w 0x59c222898d0432 0x91c25d8a130872 0x3b320f0c081026a 0x78411dca690b86))) (q (q (w 0x2344988aae83c3 0x29ec309895b03c2 0x17f40078a2d0c16 0xfc73d80a283c3) (w 0x170c66d84130532 0x2e4249805d03ca 0x198c3328247026a 0x8f4041403f8102)) (q (w 0x170c28f408380e6 0x604485808314d2 0x7846d3803f011a 0x1de45528a51156e) (w 0x256c06282350036 0x2b0c3058a7b0c26 0x3c51689350256 0xfe04f85fd1532))))) (q (q (q (q (w 0x256c01f81251b05 0x2b0c3058a7b0c26 0xfe04f8a990256 0x1d92051c4b3155d) (w 0x1cc487b854b08ba 0x16d424f820517be 0x2042098cdb0976 0x208c1a982c08173)) (q (w 0x1ffc4018b5315b6 0xf405c81431976 0x43640568ae709de 0x20c485825d0706) (w 0x28b42fe80790d8e 0x1ce45288ab7001e 0x2a9413f897d044e 0x182c53d81350012))) (q (q (w 0x8ec561861312b6 0x256c3058a7b0bfa 0x3b201ecac30c26 0x4940d38201180a) (w 0x28412e83830a96 0x1b1c0fb8bdf011a 0x29a424f80a300f2 0xf466b88770b6a)) (q (w 0x3c5168779154a 0x182c53d861312b6 0x89c06282350036 0x24d401f897d1426) (w 0x27c0958ac31532 0x101485281de807b 0x2412e90d9015a 0x20c11d40a3826a)))) (q (q (q (w 0x294455b80a31216 0x209444c864e8147 0x40487c87c909d2 0x2adc02087c7021e) (w 0x1e413f822714a2 0x151486f40b98d8e 0x28409281a70cd2 0x9741c180b9011a)) (q (w 0x2adc25d80831216 0x25f45098cd714a2 0x37ca041ca99126a 0x1eac5a480b9834e) (w 0x29a42e185b10fee 0x2a940518cd70106 0x284c01e875d0ef2 0x3c51685fd007e))) (q (q (w 0x184c4ad86010c1e 0x8d400d860b14f6 0x24d40958ac3018a 0x6b4040809f1532) (w 0x184c4ad89350bfa 0x4ac561860b14f6 0x6e040809f1532 0xf646e87e322b5)) (q (w 0x24d43bc8aa519fa 0x256c30b8a7b0802 0x3c516845f1586 0x336a01fcabf0036) (w 0x4d47478037086e 0xedc23d91271df6 0x9842e08695002a 0x17f450980838102))))))))) (q (q (q (q (q (q (q (q (w 0x189204fc00f145a 0x284c1db8aaf0556 0x27c32e865900ba 0x27e0078a2d0b82) (w 0x1ae416b84ad1e89 0x2abc1ba82ab07ae 0x28b450983b70522 0xaac27340a3801e)) (q (w 0x28c66b8aaf06ea 0x3c5168a13076e 0x133c1ec804e8147 0x3160408331076e) (w 0x12b40468f45092d 0xf5c7cd8c090d72 0x152c023412b8556 0x606056808b01de))) (q (q (w 0x152c60480c50119 0x60455780470556 0x3e9c48588590662 0x61443084491d66) (w 0x1bfc6e2906f08fa 0x29ec50983b7154a 0x28b455b8a51157e 0x284c1db816d001e)) (q (w 0xfc04f82610146 0x28b422f8ac3126a 0x4aa023c01b001e 0x4f4842409f86ea) (w 0x2a82051c413019a 0x31632b852f1a82 0x9e45a983a51681 0x44c3688de10ffe)))) (q (q (q (w 0x2194161412b80f2 0x1ca4269413d9046 0x209c1948c1082db 0x1d2c45d88c70862) (w 0x20f443e83a502da 0x158c062813d11b2 0x2adc4858ae306be 0x1854302811314a2)) (q (w 0x8c2062c6c900f2 0x40142099085005a 0x3145e180ad21ba 0x2b0c33685fd000e) (w 0x59c21c821908be 0x28b44c681a304c2 0x2044be8a13001e 0x32c051808c800f))) (q (q (w 0x263410c819f000e 0x17f44be843902ce 0xfc1308047157e 0x284c00d800f145a) (w 0x20453d89351b8a 0x2b6c5d1816c800f 0x4ac3ff83550e7e 0x1c9c7d390390da2)) (q (w 0x1b2430a86050e52 0x79c22e83a68147 0x32747c5402d805a 0x413e881d015b) (w 0x44c39380a31f4e 0xe4a000c6c900f2 0x23043a280a38f22 0x1ffc4018b53018b))))) (q (q (q (q (w 0x312065c6c90226 0x1e9447488e50fc6 0x1b443c281ef03da 0x1b2425d81130196) (w 0x1845c083a4818b 0xd2c1aa87431682 0x2304051874680c3 0x44c3ff880316a6)) (q (w 0x9f405640a38d92 0x28c36881472072 0x153c7d3881d00c2 0x1c000c001018a) (w 0x2adc03c86c91b8a 0x44c55f804714a2 0x29ec30a8605126a 0x3c516845f1586))) (q (q (w 0x247c2ea40078036 0x2abc3bc800714d2 0x28b401f82610bfa 0x2003c01b001e) (w 0x2adc03c86c91b8a 0x29ec302811314a2 0xcec30f8aae8003 0x13fc0008a6900c3)) (q (w 0x197c1a1877912fa 0x11c49a80070cba 0x28b422f8ac3157e 0xb1a003c01b001e) (w 0x29ec2e08037026a 0x9842fe84bb073a 0x2b0c55f89ff07d6 0x28e0078a2d08be)))) (q (q (q (w 0x2af434a85051215 0x17f40518a690b92 0x117c56186ff04c2 0x9fc55f800f145a) (w 0x1fd444880368147 0x17f425d80010b82 0x2b0c55f8a1304c2 0x60078a2d08be)) (q (w 0x5453d81130149 0x13fc557800114d2 0x28c32f834312fa 0x365437f89ff07d6) (w 0x24d401f8007154a 0x3c516845f1586 0x60238abf0036 0x5ac21983b708c5))) (q (q (w 0x17ec07d81b11576 0x15f44c98d1b1df6 0x9542948693091a 0x256c30b8a7b0b82) (w 0x1ee422f8ac30bfa 0x3c51683670036 0xedc7f140078002 0x1c509803f8102)) (q (w 0x40078a2d0036 0xedc1559154800f 0x1da438b8a130102 0xd9c3dc8aaf06fa) (w 0xd0c2be800f145a 0x1e00d8001000e 0x29ec34e86170f01 0x17f400a85c90b06)))))) (q (q (q (q (q (w 0x11e3dc845f1586 0x1f2405384810051 0x20f40b98145028e 0x264467487ff103e) (w 0x1de41518aa504fe 0x20244be821b1216 0x29ec2e082550a52 0x256c30b810b0802)) (q (w 0x117c5618a510bfa 0x29a400380790f72 0x3c5168001008e 0xf2a014c9350036) (w 0x20461c81a3131a 0x23423b82948147 0x16d424f90f10982 0xbec2908711073e))) (q (q (w 0x200c0b188651c52 0x1e147f18f9b1bfa 0x28c4be82231426 0x44344c9854b1216) (w 0x371403c85171df2 0x2a9459b86cf0226 0x9842948a7b073a 0x20453489350f72)) (q (w 0xfa400682b0814b 0x200c41182bd04ee 0x242c14f82230f0a 0x38a41c18d2d1fba) (w 0x169c66d834506f2 0x1a7439887691426 0x25f42be850d0e1e 0x29432c865f0686)))) (q (q (q (w 0x2a945578b370d9e 0x14a453d8113073a 0x1c03c802904c2 0x43dc804714d2) (w 0x3c2fe8a2d126a 0x1e0a000c0810036 0x2c7b386930a6a 0x65c3ad40078b96)) (q (w 0x3e1423e8a46801b 0x2c55681f9120a 0xc5c7ee40298b7a 0xa2023c08119da) (w 0x11c4968a010226 0xadc13084690eb6 0x1c32e8863001a 0x1e3423786a70d82))) (q (q (w 0xefc3b5876f020a 0x42e5800b0f6e 0x289404085fd0036 0x1e000800b001e) (w 0x32014d0491249 0x1dac237800b0ede 0x1e32006c01b0002 0x282c00583bb01f2)) (q (w 0x98434e8cf9026e 0x172c00587b7001a 0x6c00385fd0002 0x4005800f144a) (w 0x360fa8000800f 0xa400686170a61 0x12ec3b7876b08de 0x1ce4024840704c2))))) (q (q (q (q (w 0x218c2be869d0eda 0x172c2fe83db06c6 0x6c00080070f66 0x3c000800b144a) (w 0x1e015897c8003 0x3632006c2591425 0x6e5168a130772 0x2d740038001001e)) (q (w 0x354000800f145a 0x11e006895a8053 0x3c51680010c1a 0xa606a80291532) (w 0x3ba42d785f91325 0x256c6d5800c814b 0xa4305861314f6 0x28b400081711532))) (q (q (w 0x4bc1394029801e 0x2b0c30b8a7b0b9a 0x3c5168001099a 0xbe450940ad8052) (w 0x413385cd015a 0x2b6014800f145a 0x3162e687b90369 0xa42e680ad008d)) (q (w 0xc24000800f145a 0x6007800102e2 0x224c5878d631679 0x4e45348c19154a) (w 0x8cc00083b70ee6 0x284c55f893512b6 0x335c1d4400f9532 0x4e444c900c8053)))) (q (q (q (w 0x45c9809f11b6 0x2b0c55f83b70466 0x256c54c8a13001e 0x434a007caaf126a) (w 0xedc0f18167062e 0x44c000874e808f 0x284c023897d044e 0x24d43ba8a7b19c6)) (q (w 0x2b82056c00f1532 0x27c3288aa50dfe 0x89c1db8001157e 0x396c15381388197) (w 0xaac60480cb0b6e 0xedc023897d155e 0x3c0568ac31426 0x118a007ca99126a))) (q (q (w 0x59c21c83ab0c86 0xd9c5098081076e 0x2b60078443222e 0xb5c136807f05a1) (w 0xedc15582631cee 0x284c040837d06ce 0x1fe0078aaf015a 0xedc15589af05ad)) (q (w 0x2e4c46e87e31426 0xdf403f8ac30802 0x24d44ad810b155e 0x1fe00783671532) (w 0xc74390828b042d 0x1c540ea81d7039a 0x39dc2318fdd03b2 0x105c88b8a13076e))))))) (q (q (q (q (q (q (w 0x1fc00783670886 0x158464b40ad8102 0x32e534890b21f6 0x3561f883ff1059) (w 0x50c07cc489155d 0x1a0444e880702ea 0x25f411383b70ca2 0x242c87d8561008e)) (q (w 0xaac01440fb94d2 0x2c418e8aaf0516 0xedc1b385851fba 0x367c53d40298102) (w 0xa407d81650ef2 0xfac3288ae10dfa 0x11c4be82271c36 0x30406d40fb8002))) (q (q (w 0x40e43f580d50046 0x29a487d85611db2 0x242c1138a51156e 0x1de40b24023821e) (w 0x3ec0898a7b0046 0x1bf440387f10052 0x396457083eb113a 0x194411380011c36)) (q (w 0x11ea011c04712fa 0xa6275875d09e6 0x124427a84a31035 0x1c82060c4f30126) (w 0x335c04680a5024a 0x338c04380290182 0x11c01185b71cb6 0x1fc0568ac31426)))) (q (q (q (w 0x3e54c8935001e 0x2b6c3ba8f431585 0x2afc5348d4b1126 0x8e0008a2d1532) (w 0x2c3c0118c5d14f5 0x45348d4b1126 0x8e54c8a2d157e 0x214c44c89eb0cf9)) (q (w 0x215c46e88db0ab6 0x2a941fb86ff0f3a 0x43ba87791586 0x2afc11f8a51156e) (w 0x19f203fca99145a 0x22741708db11c3e 0x21e402880710a2 0x1ec5878893206d))) (q (q (w 0x1f4c0a480031bb6 0x2a52001c0430fce 0xb844258b0f0042 0x5f453a80430006) (w 0x1d3c089823f010e 0x2a52001c113047e 0x86449862f161e 0x12ec03f800314f5)) (q (w 0x2adc0008abf0046 0x24d40078a2d14a2 0x184475f40239532 0x227429f8f2d0cfa) (w 0x20144038b5310a2 0x1ee1fa823f0ffe 0x70c4068b090725 0x10c038800501ea))))) (q (q (q (q (w 0x1e7c03d90b102fa 0x408583f5047e 0x28b44ad8a51156e 0x29a454c8935001e) (w 0xc9c0a285e48087 0x201c227817702fa 0xfcc4e9889d10a6 0x67421786511cb2)) (q (w 0x1efc167407b847e 0x2a6451687751586 0x35b423b820e80ff 0x383c4c980630166) (w 0x3e3412285750c66 0x2b0c03d897d02ce 0x17ac08989790196 0x2944000807f14f6))) (q (q (w 0x1ce454c8a2d047e 0x8c0218a1314d2 0x2552021c935001e 0x1dd443b8ac30c8e) (w 0x8fc3cf897d02ce 0x166a03dca13145a 0x403d8a7b1dc2 0x1ee0858a2d07ea)) (q (w 0x16c409284e10171 0x284c3fb8cd7011a 0x1ec4ad85c30182 0xb9c876407f8102) (w 0x366437985011c3e 0x25942cc867d0d06 0x2c3c428889d05fe 0x1ffc402880716a6)))) (q (q (q (w 0x43b2056c113047e 0x36442984711c3e 0x19f434188830aba 0x1b400280211bb6) (w 0x2b453a817d00ca 0x40f48bf30176 0x1ce411f8a51156e 0x25e456181130976)) (q (w 0x1963a7897c8043 0x1fc53d81130042 0x256c516823f0002 0x24d4011804300f6) (w 0x2aba010c00f1532 0x214c7318a370156 0xfdc37f879d11ba 0x2afc3ba8ac31426))) (q (q (w 0x16dc0078a2d0002 0x396c6718779154a 0x20449a8a990042 0x1dd45c38ac28047) (w 0x24d454c802119c6 0x284c16c897c8087 0x1dd456183f71a56 0x8c021895b0182)) (q (w 0x3c516823f0002 0x8472d8ce30b6e 0x1252007c9351532 0xc92010ca691cb6) (w 0x256c3bc8aa512ae 0x3e92011cabf001e 0x32a443d85090906 0xe344138adb17b6)))))) (q (q (q (q (q (w 0x2274449889507e2 0x30646328bed021e 0x1e472d8ab70042 0x10e53486c90abe) (w 0x37c064862918ad 0x3dea036c0811f12 0x1b423383eb13fe 0x3aa41e581670872)) (q (w 0x89c11e897d1216 0x2b0c3dd80430436 0x2afc00780010eea 0x24d454c80230b22) (w 0x89c33f40438102 0x191c6d3848512fa 0x43c41a8fd31732 0x210455788a101fe))) (q (q (w 0x16440008ad511ae 0x1de455285c30976 0x22f416e80d510aa 0x13144ff881f1126) (w 0x365413f87751586 0x8c0218779154a 0x3c54c8935156e 0x1ffc53a4023957e)) (q (w 0x8cc0898c5b003a 0x44c6718c5a803b 0x20440e0404394f6 0x1fb407a88830152) (w 0x19c6bb80050b36 0x5f46d886030d06 0x1ffc4498dcf14ea 0x134400e83fd0086)))) (q (q (q (w 0x29ec67182330226 0x10e0008ab714a2 0x40218f2b0991 0x2a6455f8ce314f6) (w 0x3943ef90568087 0x369c1e580c90ade 0x105c12e81891326 0x5ba033c08117e6)) (q (w 0x15ec2b881bd0796 0x242c12e80670c7a 0x8403280678102 0x338c53d811309a2) (w 0x256c54c8abf0002 0x3c51680230086 0x37a433c406d926a 0x218444986d118c2))) (q (q (w 0x17ac62d855f0ffe 0x25f4033807f94d2 0x44c268806d044e 0x2afc0008ce314f6) (w 0x8c021895b1532 0x19e49a800f145a 0x4671811300fd 0x2a6449a8a7b001e)) (q (w 0x1fe1818aa480db 0x1cd47a0861f0569 0x3e241b580c90186 0xf2c0b3843908ce) (w 0x2a6040825d1d52 0x2a44be82270e9d 0x135c1f5806d00fe 0x242c0338ac30f76))))) (q (q (q (q (w 0x338c53d811309a2 0x256c54c8abf0002 0x3c51680230086 0x3af45614023926a) (w 0x2afc3bc8775154a 0x352c364822c8087 0x8fc534802100f2 0x10c011402186ba)) (q (w 0xd5c0844043801e 0xcfc19a406787ea 0x423410c80ed0162 0x37cc064856f0a92) (w 0x20412289931b4e 0x1fe851807e80db 0x1fc0328bf300d9 0x29d40be814300c6))) (q (q (w 0x110c5288ab7010e 0x242c4bc8ac30042 0x19c4ad811309a2 0x455f8a99047e) (w 0x10c53d800f19c6 0x8654c8023126a 0x9fc3ba83e31585 0x24d44ad8779154a)) (q (w 0x832011c00f1532 0x1e4c7c08b41017a 0x208c44e80e7074a 0x200c4038b5315b6) (w 0x5f4324864d0ffe 0xf2a021c0791592 0x2046888e190872 0x2a9414f8c2a80cf)))) (q (q (q (w 0x1b650987791e82 0x29a449a88031046 0x1de483e839880ff 0x43cb88dd0fc6) (w 0x10428e808c810f 0x9fc1ca8d07000a 0x1f3c2ba8779154a 0x7a45288b531426)) (q (w 0x24d404383eb048e 0x21c40f806c810f 0x8f4485807f02f2 0x1ce45288ab70086) (w 0x1dd456180791cb6 0x3c010802314d2 0x1b600089351532 0x1b44be82270085))) (q (q (w 0x29a472d87751586 0x24d45288ab70002 0x8439c800f1532 0x3904279808c8087) (w 0x284c2e187cf0fee 0x1eac390808c80db 0x3ba40528f4b09e6 0x170c3fb802910ee)) (q (w 0x18c7fc81728053 0x1244251856d09b6 0xa40a18cd709e6 0x1b44be82271426) (w 0x10c3bc85c3154a 0x3c54c8935145a 0xb6a021c0230042 0x227403fc6830a9a)))))))) (q (w 0x21e402880710a2 0x396c03c8ac902fa 0x294455b800114d2 0x1d5c19240a5847e) (w 0x2ae036897d0153 0x2a6449a8043014a 0x21c023001e 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14429167669),(1,1260136399559310333884056710398006427302297625),(2,2435105338364073656324),(3,74960521970972320187621429),(5,2040039),(6,9150557956289902911641),(7,9150593985084169560104),(8,65289927318514506325500039),(9,5132043912580033989117679601164433),(10,123709488275657),(11,100609676443681),(12,42041866001034779225290404716402450485),(13,1117010915759431744),(14,16118755648478779935771865851600543769),(15,337599989389538850298623656156044261236765),(16,9150666047630238482485),(17,74961665925843059054149685),(18,10773348923201055662093),(19,12953264180),(20,5030592243830836138087932555927702),(21,74960521948416937849954335),(22,349846830879584351660814700080782661197957),(25,34714767393885434938667962935482419152891448508460),(26,4638708826538273854579366919042293930108592148),(27,544758907139040309621623595156),(28,5050877102110045638707539054338072),(29,2039990),(30,1715940181061902361),(31,8892344059559316529192),(33,74961665925843058784903188),(34,1030000268751005144916731174944),(35,7932969247039175237672),(36,1121528812863496232),(38,566271067727769698161454721922625295523881),(39,7674638256168252833927),(40,131948912115776),(41,74961370777908742710304808),(42,614086269791118105773072424980),(43,8486484173537817460935),(44,549710364216100123086391787655),(45,562996686222499865),(46,8043753310768690602117),(47,16711680064),(48,9150666050379017994441),(50,614066015634506124051953745940),(51,42540326499444450090228590834505654313),(53,3657466509564386253091740805359641346506563602),(54,9150553451591300800669),(55,573076716283123137408871515877987137601561),(58,72846082657524706085961887),(61,5030569956678113400914091362721817),(62,64986551926765506207555719),(63,32156604284807471491167232561310396057433934209056),(64,163),(65,41210631961205089981710378190941429800),(66,16711688345),(67,3133398996235943534906295045852981954051645472),(68,7231862353554964619397),(69,79723788017704),(70,9798992004),(71,84122438541352),(73,110510113595432),(74,614086269791118155807495561269),(75,4612140917726900461600),(76,16711352344),(77,110511187370024),(78,337597496985617374400561379239906270257205),(79,72544072604082328812576808),(80,7379382251952721133609),(81,2854832985567401943307653039531084406021595177),(84,9150544380611243974687),(85,614083247107571187911649402933),(87,1117014767808716953),(90,5030394138965884464623682599460884),(94,89464237222577361268318233),(95,1551071084913281855712251442531542907738888807661592444953),(98,8892344071654615523481),(103,69823398966405338145874054),(104,41210956487186388643897219419071750185),(106,14610384314609596538926),(112,5132063715993368321795250872393781),(113,309515538592887611175352148021),(116,37782658488106155097006109),(120,344406966280464530501697028403637637062801),(121,8523409190181364228249),(123,8855450585157940641993),(124,1116993874939789352),(126,842259452048605331),(130,9445854480257496055848),(134,2072676),(138,9445602263833748299816),(140,75263565195209064509022358),(141,2765585081352578075338802727429247292593512580),(143,1116979579207557153),(144,69823436044575705507471492),(145,86321663205428),(147,136351724134440),(148,86321931657268),(150,1245208),(152,132506789158952),(153,86321663090740),(156,41210753670516480689284055882552221736),(157,99135643833552435346219033),(158,70620065061519058313718601963603828744),(159,16711975012),(160,15385147562958430838861),(165,37782510891624570758094877),(166,35893476534672659511349070302960189481),(167,1121514518138265747),(168,6789117975588439728263),(169,1116978479695929377),(171,136904298168360),(172,22747306777048456000230145865874358582563649560596),(174,968387732828315801),(180,968374534258720808),(191,1121512867729973332),(193,51346624230808135353636740391286349877),(195,7969700589106730508421),(199,6789108968389319204997),(204,344406966280476911413578999939820088205365),(210,1040449723704746024),(212,8892235973166648926343),(213,968376734893375635),(215,7932969247590541787283),(217,1117002664724045849),(219,4503234731599910820776388678795406),(220,5192923331156999191128809966010528),(223,72544072545535533589348484),(227,1744948),(228,4706091021635264680043671928979588),(229,9445872500154771898583),(231,626470505591985433147398660241),(232,9187446923243226898585),(233,74961407392141271464583209),(236,1139543211641413805),(237,74961924180260091189239832),(249,8191322751509248286792),(250,2039892),(253,1117010917369118744),(254,30528956027997586175893521),(255,571993285771832244615628660849),(256,8892253987565024190600),(257,9187482952040380096665),(259,8892199941622461620377),(260,72544072541028086879297605),(261,626470506219336878835113705648),(262,277331515718263861816842534956),(265,9150670546280587386920),(274,37783101327077308130410554),(277,16711991420),(279,84628054328772926913060881),(283,250085953045702788528489005064),(294,2535578531065224425210870703341584),(298,77380144799407923139190943),(312,9335137996365679403184),(314,12953526425),(317,23112760260769110903196414269904817097251771187225),(320,1071984270166909129),(321,104090618491773393658867361493439441237723078586999451649747132436),(322,2765598695804617712436211469892192942686535712),(323,10773348923201055662084),(324,95118829191208),(326,9335083920729994043432),(327,90718635196456),(331,774709854475821097),(333,1026915284114505769),(334,8892362086603686486152),(336,436900846605934617),(338,100617059360808),(339,72544072604082880648913042),(341,127005875298344),(342,66498484090637877402304657),(345,633893309312739995191453434013),(346,1035923583015108649),(347,9445746394416463192209),(348,9150449853405432553513),(351,1117019715610943641),(357,34155733468820477583892511),(365,435579043897374348013737594402126755700777),(367,8560118009300698333224),(368,122113314206249757130006560),(370,72846562322402519974977681),(375,65289927183388373549121576),(376,4612100396326914007069),(378,214),(379,136905372803112),(380,65289927228437014676447380),(381,102266259734690),(382,75264524570038627214811176),(384,72846082459334432886194312),(386,64078898173705923850674229),(388,16710631448),(389,574474001996506921287833665669),(391,7121303503895436451997),(392,123709488226505),(394,9445854489604351516712),(399,209543987488019011464481895888490217178371384211316776),(402,16644743292),(406,77380439978838849571422248),(411,1035932928863944745),(416,131402243891334),(417,1117016417613045964),(420,14610298719827592028177),(422,1013428677844066463),(424,589386673563025041707413571293731941924870),(434,277330607695589446404865884176),(435,132504104607784),(436,1085469776657268776),(438,72846082535912671599255712),(439,1085469776657268881),(443,76473450290564717329252511),(446,132506789404712),(447,128108608430120),(448,132503030603816),(450,58035486781451014327402643),(452,633897843965317322347839201425),(461,846777896022474804),(462,3726625148993387438105),(465,76473708576489349300265001),(471,106115288719412),(472,101717106917416),(473,101717107744820),(474,136901614297128),(475,106115288719400),(479,136902151184424),(481,106115287646248),(482,72846488364282292471103628),(484,182),(485,9150418326556760252457),(486,626470505592003451394198839446),(487,7084382990301290471465),(488,23112760238990208571626855816181676392844169224217),(490,106115556941876),(494,1121528813467148328),(513,72846082535910471099473972),(515,136902150586440),(516,103916399468596),(518,7121294493397645951016),(519,67401193526245426077499412),(520,69289254854580812608313359307440037929),(522,4612172457768235859988),(524,72846082373759442292351016),(525,8486254462465070981161),(526,26598766378489943393730577),(528,5111711971772292256281481385705525),(529,1135011021691519029),(531,126457260597391),(539,1040437629144195247),(541,240188176162224716726678061085),(546,999917328065290399),(550,3136239259495308714009),(553,77380403053824954267336861),(555,76472860120872193237770402),(559,139104865755329),(565,1002834193910422539211580317702),(566,7379382258549992243241),(567,138555177050236),(570,1121515617112555584),(572,309514329519480522161764343856),(575,15089819494548301324294),(579,348491019297543399616420413118836977008841),(581,8892344071655152689311),(589,309514329519480530407497400349),(592,179225630400518),(597,37783101282028116576018457),(599,1966192),(604,65289927228437564365152404),(607,1105489464515498814163600630616009464162776217953269216856845670752274),(613,2150158270771006118226982751887364),(619,4612122914324513988633),(628,15053020595190753755202),(632,66195809913877550859452556),(633,7969952819826344042629),(635,1441187618107940889),(637,4888635188179079686844482884902953),(638,126035128817741066922369077),(643,1040455223410811033),(645,13429734148748914237484),(649,77380144830940816575168676),(652,16711745608),(654,64382900799802073301524613),(657,16712073328),(658,1013431426018943109),(660,9445818456958974992544),(667,435580207154340540889419202633322809311236),(692,2271892347914856037619194541916176),(698,72845713664078841734471825),(699,77380144799411770892738717),(709,869298643609600052),(711,828757449729155124),(721,2039860),(722,67706561197877932602171445),(724,1876020),(725,9445746396066402181280),(726,968378385771470900),(738,1026874044844417049),(747,1015860),(750,851275997957562420),(751,846777894210412596),(753,1117010918040305694),(755,968361341596360756),(761,1860038329325281306),(781,64382863906313925882445969),(784,1117016417478811854),(785,72845344589571485041041544),(787,1139547059999383758),(790,72846304000439192561197252),(802,5192923327529852774867304413634710),(811,262472306053458110236139733022),(827,11806479192864883712025),(829,66497856775238581174181940),(835,1013431976378949785),(839,7933005262641651941521),(852,76473450434700800018800841),(872,84627943648308485461057558),(875,8855121764102300934165),(883,1013428127148531847),(891,107),(892,968374536943902772),(896,72846082535909921343668276),(898,64987142326133364151984153),(900,13429734148748914294828),(921,16711843924),(923,131407076245678),(926,16711991380),(928,9297843628468399939605),(936,1080950232232017972),(939,563003284097769503),(941,1736788),(944,71334740861516989099909253),(957,2040022),(959,34154552751087973879250964),(962,693321382779709518946624544788),(964,436895895179730969),(974,14020088505352482988085),(975,436884901539864605),(980,37783101282031963524595732),(997,66196547783641049131622548),(999,959367336615452819),(1000,1823994134176776196),(1003,1878051628054650948),(1004,229252201357332),(1007,62870636653085369849487502),(1009,3547445),(1015,3481873),(1020,3514653),(1026,3514649),(1027,3547417),(1031,16980574292),(1035,3252517),(1041,3481897),(1043,3547433),(1045,2292179710789637652135441617723417),(1046,1783483730447679532),(1052,169335864131637),(1053,68725181423645),(1058,2292152473388800982618916373340180),(1059,89464237222577361335427080),(1065,3547457),(1073,14631420108),(1080,1117002668951937109),(1093,257513593465923039463133675537),(1094,69521167687169556727668870),(1100,3514721),(1103,1835104),(1112,12581116358017209851929),(1116,871547570167862407739535269919),(1120,3481969),(1136,34156139297190099395354641),(1164,15827743314990090936345),(1176,1040453574142976135),(1187,574473095154568256077478568134),(1212,4612122914324849532953),(1222,67103315957858958371430554),(1224,1878056573977665577),(1225,136354073264332),(1240,563003284097843229),(1246,138555176222816),(1257,33249039131141550371225632),(1266,37783101282031965873807433),(1291,26598766387497142648471569),(1303,2048741269480584687254327867416598),(1321,136349240836228),(1338,84628386424209449414762518),(1339,1121516718168203417),(1370,279801047940044865693445947409),(1380,240188780772654411993527296020),(1382,6383316631413488566420),(1384,4612194975767178092576),(1386,1711436585461653596),(1389,3416445),(1392,37782916796577930048897056),(1396,3383679),(1398,1013428127551529110),(1400,4612100385329381629981),(1401,1387141674135953433),(1406,869299742987010207),(1409,176475173322772),(1415,3416405),(1419,240188176162170665285282242577),(1428,240188176162224716727684694036),(1435,1085494519158989007),(1438,2072660),(1441,2072628),(1447,8560262140434176327816),(1453,2793781),(1454,14563876936),(1457,3514709),(1463,1013428126947205273),(1465,72846562326919316090921136),(1470,11806353092076122742801),(1473,209460992057364),(1474,563000534983155732),(1478,4612100382582011887636),(1481,1711436584387518493),(1494,136901614051368),(1504,1387164214594281513),(1505,549710363957796167558068674705),(1507,3121473),(1508,4612100385331395133472),(1509,12986944727638820380745),(1517,3449161),(1525,37782510954694210551939132),(1526,37782510945687010961489952),(1535,136899399024664),(1540,968375087236694163),(1549,37782510954696409776357408),(1553,4612172442925433061408),(1557,89464237222577360865640473),(1558,12544240884268300673097),(1560,4503148070659668846165739286274198),(1572,563000535318700052),(1574,4612100396326712680473),(1577,999917878961954963),(1581,1878051628054650900),(1587,15385039467768931754009),(1603,1040455223477985487),(1609,26598766387497142648487953),(1611,240188176162202172338382995464),(1616,227807566732794247322431307784),(1621,1265562078732263444),(1628,11843489787245924392968),(1629,84628386370159656816549910),(1631,1157562006184059030),(1636,235299515310100),(1641,972895730301067411),(1643,1117010917370028164),(1645,869298643609600157),(1647,96718677764131257546350633),(1649,1117009262330716185),(1652,11363757328497979400217),(1656,77379554463065167451390111),(1668,7969822190145161576581),(1675,6973432271944817221673),(1685,4612100385331260686367),(1691,549700692145365843257385468049),(1694,8892402629996791210129),(1695,101167352111254),(1707,1121528813467541688),(1709,1121514518205350023),(1713,102762421323924269040902169),(1716,123709487833241),(1717,10367484548974702526484),(1718,227807566732794247322431291400),(1720,11806208974137992618001),(1721,869296994543485073),(1725,11806425149670160670752),(1726,9445854494551147217049),(1732,1445706063827083332),(1733,1121514517668749471),(1734,968380035106267295),(1736,1134993975838253151),(1738,1117018059497611305),(1740,12986944727089064615968),(1741,84628054382804577703632915),(1742,1589821251902939156),(1744,13577880060690558484528),(1747,1117015317564457119),(1748,1013428127954034847),(1749,14564368408),(1750,62871559003799854209179781),(1759,519970067997303138912428745599190470869036),(1762,1117009261793714201),(1765,1040449725718405270),(1766,8117540287059971874949),(1770,1441220604597854240),(1771,108312969494662),(1778,968378385771577503),(1782,72845418376549429549342860),(1783,8892371093253319286929),(1785,8043748802220925706402),(1787,13023797650400015990792),(1788,14905446628855839596585),(1790,1085495069048758447),(1791,1878047778220187677),(1794,614081131044552415654418989201),(1795,227056533880894),(1797,257511175503540295367743766536),(1798,4058707070319363227680),(1799,1139547059999326365),(1800,1117010917370028062),(1801,2109588500407897874208609993408520),(1805,37782510945687009619083295),(1811,106390084249006641368006681),(1823,8523395679382079217814),(1830,574473094970082798742581878982),(1832,8191327264457543311495),(1834,72845455265533977341075596),(1836,12986944727638819987481),(1837,1117002665260949529),(1841,11806425149670160539665),(1852,68010268680581851062206621),(1859,8892375604549394137252),(1864,309519165813126863475016474677),(1865,999917878961954969),(1866,1040455223679312073),(1872,2292184663456931934276724996833312),(1883,8191327264454925869188),(1885,102762421346446116274118676),(1886,4612194980714980483113),(1888,227807566732794247322431307796),(1896,4612068860134003310621),(1897,8301958157964865118341),(1898,563009331411771440),(1899,309519165960628743625435750425),(1905,77379554463065167250063519),(1908,118761685901462),(1911,77380144848956864352092305),(1914,11806208975237504294929),(1918,84628054139606348796665864),(1928,1441187618913247257),(1930,1121520016703283359),(1936,68010268680583500598075549),(1941,13023838213587014688797),(1944,29319919527918511992283156),(1945,1950105372258115613),(1947,72846340934460285912645768),(1949,10367525081371348901908),(1951,68010047175511386971357332),(1952,968380035039019167),(1955,9445746397711977652305),(1957,1008928926910234782),(1959,37782916796577929780437024),(1965,8302034750497363517593),(1967,11806208975238309601309),(1973,106389051208817216156344337),(1976,1116979029519540358),(1979,8744747577974843482260),(1981,16644743268),(1990,986407080079646870),(1993,93091014645392451370721300),(1997,1044962121572868231),(1998,869295895434592406),(2003,119688268305299409180672066),(2029,860288145685758111),(2033,72846082535910472508784797),(2034,13577312604388730609711),(2041,1116978479696093205),(2045,15385039471619571621961),(2047,68010047270111171421732997),(2049,1117016417478754461),(2050,1117016417277452433),(2062,13577312604388730724400),(2065,1085493418036633764),(2074,2535563671855448907461402672087084),(2076,14647012049144898576388),(2078,1040432130981879958),(2081,217897094246462164817825398792),(2087,1139547060267884750),(2095,84628386437713650757304337),(2104,1117003218775326857),(2106,11806479192864413949969),(2107,1013430327178879126),(2111,16980574308),(2113,28412671639275495575904288),(2114,5030582337589516297595698359279764),(2123,30527775301255134706008105),(2132,999917329071923353),(2137,67103463518287554891948182),(2147,56825417196149820615712908),(2149,1040449723772100743),(2151,1878056573507805204),(2158,8301967182756440096913),(2172,15089733919008555704326),(2173,1117002668414541833),(2179,1035913686403522593),(2180,1441187618040913952),(2181,1387190602873348132),(2182,77380144799411771899355281),(2183,1040435979809448071),(2185,72846562295392469364818062),(2187,141304224686144),(2214,77379554463065167384551569)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2687977 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x4341806f1129 0x2960f48e5b14d2 0x264404683eb0a39 0x30ac002881f0082) (w 0x3d04552829f145e 0x158448585750ef2 0x294450987cf014a 0x396c5348101021e)) (q (w 0x106516824703d2 0xfac3e5861b1325 0xa7c615881f1322 0x15d43bc8f41154a) (w 0x10411e890b1426 0x29a451680ff048e 0x155c25084c08083 0x2f4285870909ca))) (q (q (w 0x43e445680d510be 0x2f6c65d81472072 0x22541ff8807104e 0x396470d8ae1113a) (w 0x89c03c810f0ca2 0x1044be87751586 0x2adc0008a691cb6 0x3962020c73914a2)) (q (w 0x2aba052c2271bee 0x13cc248856d0c5a 0x1b4509802919ae 0xa654c80410b86) (w 0x213444a807f0cf9 0x294455b800100de 0x7a472d8a69047e 0x153442982da8083)))) (q (q (q (w 0x1e5c5f68c1b11ba 0x51c1a8406d87ee 0x8fc72c80a5113a 0x396c03c804112fa) (w 0x294455b800114d2 0x10c08080290156 0x3c54c89350046 0x32ac3c240238042)) (q (w 0x10611980298226 0x1dcc03380b51549 0x29440f4801d07d6 0x445c51680010226) (w 0x2a64671883b1586 0x8c53d800f126a 0x1e244be401d8042 0x29ec49a8a99003a))) (q (q (w 0x110c03d401d8046 0x3c0008041003a 0x8c53d8a9919c6 0x105c033401d926a) (w 0xbea020ca2d222e 0x77401781a1078a 0x13c72a846d0142 0x8042c080b30e1e)) (q (w 0x218a017c0810706 0x1be2ba80439f1a 0x2bf40588ded0085 0xbc03783cb08c2) (w 0xfac65586d10286 0xe0c0208ac309ae 0x89c11e897d1216 0xe7455280290436))))) (q (q (q (q (w 0x3c0008a690bd6 0x44c54c8ce30042 0x256c49a802314f6 0xa60408a2d003a) (w 0xf2c21c81670799 0xbe040824706ee 0x3664280864d0419 0x16643c98e270d06)) (q (w 0x201c5878adb113a 0x36b408d40418ffe 0x161c1c1820101de 0x5f40a1890b00c6) (w 0x91c0898a7520be 0x433c02040438102 0x294400080430ffe 0x135c1ff81130e72))) (q (q (w 0x10e0898c5a8083 0x1c941b283230f49 0x9dc14b82e5057a 0x408c14f82b500c6) (w 0x369c7a080c70402 0x10e44c682110c8e 0x10c40f88e31426 0x24d455b8001154a)) (q (w 0x91c6d681a90e72 0xe0c702815f033e 0x1be4858587145a 0xd9419183270f49) (w 0x80414f8063057a 0x26343238da71e82 0x433c40f88e31426 0x38140cf806f04fe)))) (q (q (q (w 0x8f448585870706 0x135c1f883ff0082 0x3c55b802f1586 0x2a6467180210e72) (w 0x24d40118a7b0226 0xa4516801d12b6 0x396402188928053 0x338c000802912fa)) (q (w 0x24d40118a7b1532 0x1e140438ac88053 0x44c5288ab714d2 0x383c078402f847e) (w 0x242c0e785750083 0x316a021c41d1426 0x284a037c1130002 0x417c48580410aea))) (q (q (w 0xbc02183eb0ffe 0x44c4bc8ac30002 0xa411f806500de 0x338c089801d12b6) (w 0x4010802314f6 0x3e0078a99126a 0x40e40f8834901b9 0x66c03980a702e6)) (q (w 0xedc04f8aae803b 0xf43cc40219426 0x401434e40238802 0x17048a685ab0c42) (w 0x8c49a402984d2 0x117c5618abf0dfe 0x845528001001e 0x6fc557402392b6)))))) (q (q (q (q (q (w 0x1964093805d1812 0x17041db80830cba 0x8c0078a130c62 0x242c87d8efc8047) (w 0x27940108aa4805f 0x3c22f8ac30002 0x29ec5348dc5157e 0x8649a8a2d0046)) (q (w 0x8e552827f0f51 0x117c56180010ef2 0x2a9201ecabf001e 0x18c43bc80371a2e) (w 0x3fc085895b04c2 0x24d422f8ac3007a 0xde00785c1157e 0xf622286b31bc9))) (q (q (w 0x10600081131955 0x33a021c4270889 0xccc02cc21900b2 0x68421c82191ae6) (w 0x4f202ec081131a 0x166c43f88c11b42 0x196364835f0ac6 0x400c046802d01dd)) (q (w 0x2f0c05880c3200a 0x119c032890b21ba 0x67c0d1804300ba 0x197c21c898d0432) (w 0xb6040826114d2 0x1e943c985f30449 0x21e45b18ae911b6 0x7bc0f681eb0b36)))) (q (q (q (w 0x1b440a1802d12fa 0x294450980410f0a 0x20ec4ad8abf00f2 0x37145c283f107d6) (w 0x449a811314d2 0x117c561803714f6 0x865168021001e 0xb657690771325)) (q (w 0xedc557809f0271 0xde51680211426 0x218a016c5c90059 0x1062e48aed20ee) (w 0x2bf202ec08105f5 0x2042ee40658102 0x1ce040858a80df 0x37ca03dc08119b5))) (q (q (w 0x204159407f8102 0x21e0408fda8107 0x1c0204fc0811fc5 0x20461840a58102) (w 0x2ae0408d36814f 0x3ada056c0811785 0x2041b740b58102 0x2ee04081c88173)) (q (w 0x100a05ec081061d 0x20422b40c18102 0x31e04083688187 0x29ea040c0810819) (w 0xa9c55740cb9076 0x44c01185c918a6 0x2afc49a801514f6 0x284c000845f1586))))) (q (q (q (q (w 0x197403040cf801e 0x2b0c0008023019e 0x29ec0898abf08be 0xdc49a800f002a) (w 0x24d2010ca2d0042 0x1e5c46e87e315e6 0x2b0c011c4010002 0x256c0078a2d08be)) (q (w 0x84509803f006f 0x34f201fc00f145a 0x13e02780eb0682 0x24c16f8dd71e6d) (w 0x72030c131011a 0x1fe40e181c501ae 0x20f441f87ef100a 0x1e413f823719d2))) (q (q (w 0x256c7bd84010216 0x25f410d82611216 0x412a85290052 0x2b0c49a8a51156e) (w 0x28b401087b908be 0x76534803f001e 0x218c01e83130a25 0xf942fb804300ba)) (q (w 0x437410a82190846 0x197c21c80670d32 0x242c4be85890706 0x8bc0a1821b043a) (w 0x316c3ff86d10f0a 0x1ee422f80010376 0x284c0078a2d0042 0xe7455281131b8a)))) (q (q (q (w 0x24d4534801d14f6 0x2cdc0214029807e 0x28c2bb82191326 0x1ee432f843902ce) (w 0xe745528a130042 0x24d4534801d14f6 0xa44ad8261007e 0xba01ec00f145a)) (q (w 0x371400080d31956 0x29a400e8a7b0226 0xbe01e897d126a 0x13a02ecb37155d) (w 0x1624130870f0166 0x174801404f8706 0x242c0278343221a 0x28b401087b9005e))) (q (q (w 0x29ec1ce8aa5001e 0xfc49a8a69003a 0x7601e802912b6 0xdc014c26108a5) (w 0x28b401087b9003a 0x2d6c235401d801e 0x316c42582e10726 0x1ffc0be802180d2)) (q (w 0x1dd453d8dc518b6 0x29a45288ab70002 0x24d40858153157e 0xbe00e895b07ea) (w 0x20b440b80251719 0x19dc225834f07be 0x1fe442581c3038a 0x2b0c66487d915a2))))))) (q (q (q (q (q (q (w 0x2adc000869f005e 0x24d40858153157e 0x9600e895b07ea 0x21c423e80211ad9) (w 0x294455b8001167a 0x24d4085815314d2 0x2a9400e895b07ea 0x1bfc5c1879c8043)) (q (w 0x9455280211586 0x44ad810b07ea 0x8655f8935003a 0x25f4146865f0159) (w 0x316c55a80351216 0x3c5288ab70002 0x9649a8113003a 0x18dc49a80bf155d))) (q (q (w 0xbe00e800f0042 0x206417082871605 0x366c03480710fa2 0x32ac1f9811302fa) (w 0x284c012802f12fa 0x745288ab70002 0x24d4089869f157e 0x29a4010880f10e2)) (q (w 0x74407802f023e 0x5140388536804b 0x3b046b68853028e 0x25f408f8883085e) (w 0x44c23e802f0b32 0x43ba8a7b1b8a 0x24d400e8a51156e 0x945528abf14d2)))) (q (q (q (w 0xbe6268a7a804b 0x398c48587bd0711 0x1bfc3ce88dd10a6 0x17043188779154a) (w 0x9456183f7005e 0x3c0008abf0042 0x8649a801d0886 0x965098da912f9)) (q (w 0x54c00780011a56 0xd600e895b07ea 0x43b98ac3005e 0x220a01bc01d126a) (w 0x24d45348d631e66 0x2cf401a8ac2807b 0xdc552803d14f6 0xd600e800112b6))) (q (q (w 0x1dcc5618779005d 0xde49a801d0002 0x44c23e8d6b063d 0x43ba8a7b1b8a) (w 0xf600e800f126a 0x23744298f110049 0x24d400780010f2e 0x2b0c017801d07ee)) (q (w 0xdc552803d004b 0x740008021006a 0x203a010ca69126a 0x401280210746) (w 0x413a010c935003a 0x25f404e816715da 0x29ec2e48935089a 0xfd40078021002a))))) (q (q (q (q (w 0x284c55f801d12b6 0x9c403f820a804b 0xbe2e487ad0396 0x197c35480c3128d) (w 0x1dcc017838104d6 0x1eb42c181310372 0x5400e8443004a 0x9600780210b92)) (q (w 0x256c012805b1585 0x24d4007801514f6 0xdfc55740258042 0x129c185402f8042) (w 0x314c0468aaf006b 0x1af201bc5c91ca2 0x1c9455784a70556 0x284c0178037050a))) (q (q (w 0xf444be811f085e 0x172449a801d0c6e 0x3c010801514f6 0x114a017cabf004a) (w 0x242c12f80378f7a 0xfdc3ec884b1cc6 0x110c55f802f1586 0x5453d8113003a)) (q (w 0x9449a800f0042 0x24d431b827a805f 0x5453d85c9003a 0xbc012800f0042) (w 0x25f41248074807b 0x214c1888f112006 0x2b0c1fb879711ba 0x4012802f007a)))) (q (q (q (w 0x24d40078021003a 0x35ec6ff884a804b 0x54c55f83f5004a 0x8400a8a7b12b6) (w 0x1aa2017c01d001e 0x84188904f012a 0xbe017801d001e 0xbc561802312b5)) (q (w 0x1dfc10d80368047 0x742218ac307ee 0x8400a8a7b0226 0x8c0128935001e) (w 0x18dc141402f957e 0x7455f835d005e 0x5453d81130b92 0x9449a800f0042))) (q (q (w 0x18dc0cc40258046 0x9400a8a7b003a 0xbe00780210046 0x197c79081670059) (w 0x284c4298f1112fa 0x2b0c1fb879711ba 0x8c0128583005e 0x3c00e80210b92)) (q (w 0x862007c001126a 0x36344be401d8086 0x284c01583b90043 0x28b459e8a69001e) (w 0x2abc13a81fe8047 0x8840a54025801e 0xb4012897c805b 0x2a64534855f1586)))))) (q (q (q (q (q (w 0x2b0c4ad80cb12b6 0x8e5168abf0046 0x8c012c2bf155d 0x16e421d4023801e) (w 0x3c0d28a12805b 0x191c057402f955e 0x214453d88990cfe 0xbc1ae8451005a)) (q (w 0x3c0008a690abe 0x256c1fa8239157e 0x7ca01bca990046 0x2d3c3cf897d1b4e) (w 0x174425d809b06fe 0x82201ec4a7001e 0x45c33f859f0a96 0x372c71f8a7b0c8e))) (q (q (w 0x21440ad8b0f1132 0xf46bd8a131096 0x8e41fa8037155e 0x3c0008a990046) (w 0x29ea011cabf12b6 0x34244be81210056 0x56c1dc834d05f2 0x28b41338aaf1426)) (q (w 0xde534800f0b9a 0x41dc12781b70039 0x109c2e68c5302b6 0x7c192403d9eb6) (w 0x1a1a00fc00f2152 0x29ec08b800f00aa 0x256c01b8a13003e 0x7e00780250046)))) (q (q (q (w 0x5c46d580111119 0x29ec01580208047 0xee453480230043 0x189c0ec4023801e) (w 0x6547a58dcc806f 0xe5c07f814d0972 0x2a645c988dd0fc6 0x36ac77480110772)) (q (w 0x3c854815b02e2 0x9fc01b8ac30802 0x36ac3bc8ee9154a 0x7c0d2895b02e2) (w 0x56c1dc80231f3a 0x284c1dc8021001e 0x465168a69001e 0x3c2e6834d000d))) (q (q (w 0x1ee42948a7b1426 0x3c516801104ce 0x3a003ca69003e 0xb6a008c59101c2) (w 0xb433e8bcb1096 0x45c11c8f2b18b6 0x459e80218b72 0x1c5348ab714a2)) (q (w 0x8e0178a9912b6 0x1f8c3bc8bc11549 0x1e5c01088dd14f6 0x29a455b8a510002) (w 0x1c017895b07ea 0x860118ac31532 0x25f4561821f1a55 0xfd40008da90022))))) (q (q (q (q (w 0x46003802112b6 0x7c00c8507209d 0x2abc0078021000e 0x9dc3678e868033) (w 0xbc45c68aa508ee 0x29ec4c9811701d2 0x56c00880f320ee 0x29a400f80011426)) (q (w 0x842e6895b07ea 0x2abc003802f001e 0x13ea003c0191586 0x1b8c14e90230122) (w 0x3c01280068023 0x369c8598992800f 0x5440c78a528033 0x173412d8052803f))) (q (q (w 0x6e00d800e8043 0x25f2011c02b1459 0x171c53d80230036 0x76a00dca69001e) (w 0x6c006402382e2 0x6e003800f145a 0x3a8444b87250279 0x157c03b82411ed6)) (q (w 0x432012c35d0d92 0x12fa01bc00f03a6 0x235c326885317b6 0x284c3cb8beb11ba) (w 0x2b0c1fb8c49020e 0x157c55b8a51006e 0x3c2e38a7b0d92 0x454c8abf0b6e)))) (q (q (q (w 0x16bc07f840e806f 0x4c552403f8326 0x2cc44986450822 0x191c6d386790c7a) (w 0x2afc2af80010b5e 0x29ec2dc81550486 0x3c0038aaf0046 0x4c012890a8027)) (q (w 0x29ec2dc803f0572 0x157c12181550046 0x3c0038aaf157e 0x2d2009c4430002) (w 0x2fac4858647030e 0x4c56183f7162e 0x8c53d85b90f86 0x1c007800102aa))) (q (q (w 0x110c55f855f155e 0x29ea009c0371532 0x25f416585b90152 0x29a455f801b0026) (w 0x62009c02f1532 0x3dc4278401982aa 0x2f403289310162 0x966d389930032)) (q (w 0x395400f807b218d 0x1604059818b031a 0x37bc1c180250c46 0x1ea00fc1550486) (w 0x284c36782071bfa 0x7c48581fd154a 0x3c00085c714f6 0xbc54c8a69155e)))))))) (q (q (q (q (q (q (q (w 0x1c0068013000e 0x3fec026401f801e 0x16e4017800f0002 0x41fc012ca9914d2) (w 0x7c516877514f6 0x1ac15d84c0806f 0x1da424f84770a96 0x1c4456685b50d62)) (q (w 0x264c05585ed0346 0xfe1a28ab71b4e 0xd1401f870f1ddd 0x146c41c8088807f) (w 0xdec0d5842114a6 0x160405987690172 0x11e421280190e1e 0x1efc46e87e3007e))) (q (q (w 0x55412187971796 0x224c4308b37020e 0x242c5098f9b09fa 0x312407f83f7162e) (w 0x454c8a2d0b72 0x3c003802314f6 0x2a9455786cf1586 0xdc0118a7b004a)) (q (w 0x1c007801f145a 0x4c0178a69155e 0x1c2e3800c8027 0x3a006ca2d001e) (w 0x28b40068a7b0056 0x36534801312fa 0x4c4be80a91531 0x4345614019801a)))) (q (q (q (w 0x6453d80250eae 0x34009897d1532 0x1c0078021001b 0x666b4800e8027) (w 0x10bc3cb8bc719bd 0x141c007401f87ee 0x4740df4021955e 0x213c77a890a8047)) (q (w 0x211c1f58823055a 0x644031810d212e 0x41dc4c98ed30046 0x10bc0108a1302b6) (w 0x96c2e68a690c6e 0x25f40078aaf000e 0x4c1ae800d0032 0x2b0a010c01b157e))) (q (q (w 0x25f40098021003e 0x455f801b0032 0x321c8014019801a 0x314516801301a2) (w 0x3c00685cd0032 0x3a003caaf000e 0x1e5578007057e 0x8fc2af8d9d0d05)) (q (w 0x126c558400d8226 0x2c2af910712a6 0x1c0058a61000e 0x4e0898844801f) (w 0x89c4ba80471415 0x4e0058a250026 0x28944ba8d8b1415 0x59c00e40198016))))) (q (q (q (q (w 0x2ab4009800e8037 0x16fc3b584430016 0x24b4000800703ea 0x1cf2007c0070016) (w 0x2c5128aad001a 0x3c00380010b7e 0x36003800b125a 0x62007c6c31539)) (q (w 0x44c64b8227047e 0x157c03c85bf0e66 0x24b40058aad0ede 0x1c0058001001a) (w 0x3428c8006801b 0x4e3b58006801b 0x279200cc76f000d 0x1db454e8a730b7a))) (q (q (w 0x449689bd0016 0x1c00680130016 0x1c0058aad0032 0x25d2006c0070a32) (w 0x2a7200cca25003e 0x86c07f8b2908fa 0x5fc17781950b72 0x174c005803b02b6)) (q (w 0x53c0478bad0eda 0x34000801d8abe 0x2c3ba8aad000e 0x80c749401f800e) (w 0x1d5c508897b05de 0x1dbc00e8ac11456 0x2142e98001003e 0x1c006814f011e)))) (q (q (q (w 0x76003800b1522 0x3a4200fc17f1405 0x3c5398a9d08fa 0x2140058aad144a) (w 0x1dac33689bd0eda 0x1c000801d0ede 0x3e0038519001a 0xb200ec08500bd)) (q (w 0x7444ba40218472 0x2c50582cb12a6 0x1dbc00f85b90042 0x2c548855f003a) (w 0x33c47718056803f 0xf2010c24f16de 0x6432f824f0232 0x1dac505846f02b6))) (q (q (w 0x3c00f80850016 0x148c0008007001a 0x360038519000e 0x2b544ba891911b5) (w 0x29cc54e85bb1b16 0x2c1848a0b1562 0x3e3b5876f0eda 0x1f044fd83b50209)) (q (w 0x3c54840198ed6 0x412007c00b0032 0x3c51283bf0f6e 0x16ec001400f8016) (w 0x27f448d8a071406 0x1dbc3e08105076a 0x110c25d86f70026 0x4003800d001e)))))) (q (q (q (q (q (w 0x19b462689bc8007 0xe45ff40198ed6 0x64399401f8976 0x1dac4de83f7003e) (w 0x3c001866d002a 0xe00680070002 0xed43b587c10209 0x12ec00184071422)) (q (w 0x25ea007c007001a 0x212c5088f111e2a 0x29e41fb86d70fb2 0x19b400a876b137a) (w 0xc4998051001e 0xe00680070976 0x1bfc20a81130e79 0x2ac43b68a9d04fe))) (q (q (w 0x14400583090ed6 0x3400380010976 0x319c539400f8006 0x2a7411f80450ede) (w 0x1db437b800b125a 0x1c001800b155a 0x3af454e4019801e 0x2c3b68013137a)) (q (w 0x3c00c80070006 0x2a72001c0070a46 0x2ab41fb800b0072 0x2c3e081570612) (w 0x1db404281710976 0x3e5d6876b020a 0x8aa00cc76d000d 0x2c5568a9d1d7a)))) (q (q (q (w 0x34001800f003a 0x25d2001c019000e 0x44c6c68ebb1162 0x16fc1df876f14e6) (w 0x29845128a9d1416 0x1c3b6800b0612 0x172c548400d8002 0xc52007c00b0092)) (q (w 0x11d451089fb0f66 0xc17b800d001e 0xe74539400d800e 0x2c184800f953a) (w 0x101c006876f0eda 0x289400380030e72 0x8aa006c0070016 0x1dbc0058a7312f2))) (q (q (w 0x29140368ab08033 0x280c2d28a14803f 0x172c3d9832c8047 0x9662682f714de) (w 0x643b7876b137a 0x1c1400f402b8132 0x2c00085bf0076 0x4c5308007047e)) (q (w 0x1c001802b0016 0x25d200fc00d0002 0x3c445488a0b1b52 0xfdc3cb88dd10a6) (w 0x2c0008013137a 0x4e00f800d000e 0xac3b6800b001d 0xc009800b14c2))))) (q (q (q (q (w 0x24b40068001000e 0x17a006c0070016 0x1ce400684bb080e 0x3cc2007c0070006) (w 0x8fc53e87411b22 0x4c4bc83048027 0x19b43b7802305fa 0x1dbc01240138ed6)) (q (w 0x4e3b58013137a 0x56200fcc4d14dd 0x25cc15b81131f26 0x35c478888ef12da) (w 0x1e5c0c188dd10a6 0x1db41fb85cf0dd2 0x121c1e78f150f66 0x7c3b687b31aae))) (q (q (w 0x4c00c89bd0ede 0x1dac0058001001e 0x12ec20385cf0dd2 0x1c0018739001a) (w 0x36003800b125a 0x2ac454e85b901c5 0x1dac0bf800b14c2 0x743b7803b0eda)) (q (w 0x2c3d98020801f 0x2c5488a770ba6 0xf745484013801e 0x4644a940198016) (w 0x10bc6958f5f0436 0x2c505897502b6 0xfdc3cb88dd10a6 0x4c00e876b137a)))) (q (q (q (w 0xbf44ba400f801e 0x2c5058ab10eae 0x4e00e800f0ed6 0x356c65f83370751) (w 0x2c0ad83c11afa 0x7404289fa803b 0x442a00fc00f0026 0x23dc504868f04fe)) (q (w 0x1f8c4318b7d0022 0x23740ae8a7710a6 0x1d5c1fb879712ce 0x4c00e801f142a) (w 0x3c3b585d30016 0x7450540118032 0x34007800b0022 0x600080070006))) (q (q (w 0xe1d0841b0431 0x264a003c0011515 0x77c01881a30ec2 0x400c23680a11eee) (w 0x1f7c05880c90602 0x2e2c4824906f6 0x600380010ef5 0x2dca003c4cb0cad)) (q (w 0x39e4020400d86ce 0xa94220400f82ce 0x4660480fd074e 0x16a2009c0010b45) (w 0x40e340198002 0x7e000858e803b 0xe6a010c001075d 0x45a140238002))))))) (q (q (q (q (q (q (w 0xae0008408804b 0x1ba016c0010bad 0x4039402f8002 0xde00085de8063) (w 0x179a01cc0010bc5 0x42e2403b8002 0xfe00080a4807b 0xeca020c0010245)) (q (w 0x409440438002 0x11e00083d4808b 0x4ca024c0010ea1 0x4060404d8002) (w 0x146000867a809f 0xf0a013c001004d 0x414740538002 0x5e000801680ab))) (q (q (w 0xa2202bc0010761 0x437c405b8002 0x17e000816880bb 0x16b2031c0010101) (w 0x8a444540018002 0x334258911280cb 0x232033c6610e5e 0x14c027404d809a)) (q (w 0x1a60458418809f 0x13da035c013155d 0x16ec44f406d86ba 0xe9c2178e1080df) (w 0x94c0014071884a 0x1ce768895a8007 0x21a03bc01d14f5 0xec1d3808d003e)))) (q (q (q (w 0x7e02f805702ce 0x63c03e83850119 0x56c021804504ae 0x65203dc05d0002) (w 0x7f45348b5d20e2 0xb4485860b070a 0x10c552804500f6 0x24d402e800102b6)) (q (w 0xb202ec01903f6 0x109402e895b1362 0x651689350002 0x30b41be828114d1) (w 0x1bfc5878aaf157e 0x274c7a788930e4a 0x10bc32888b90c16 0x7c012897d1586))) (q (q (w 0x17600c8aa5002e 0x19444be816701f1 0x15c02e895b0542 0x2a64000806f007a) (w 0x6403b8a13145a 0x15401140019516 0x232024c049011a 0x14c02d8055035e)) (q (w 0x104026405b80be 0x24d400e8ce28083 0x13654c8001004e 0x3d3c37f8213157d) (w 0x74113865114f6 0x9c49a8a130072 0x6454c8ac3154a 0x2a2c54c804d007a))))) (q (q (q (q (w 0x640008027126a 0x410a000c013004a 0x40d427483ef08fe 0x1492012c6150c0a) (w 0x1d40468e4d0946 0x1724124803b1e42 0xf600c86e70b06 0x13600c813f1549)) (q (w 0x29ec03980451e7d 0x740ad804300e2 0x42e68a13002e 0xbd4096802d0026) (w 0x160c098800c8087 0x1160098a2c801b 0x176021812d004e 0x31c02a802b0045))) (q (q (w 0xae0208061011a 0x10401581610021 0x1b6401a80ba8057 0xaa01ac5830b92) (w 0x42e4805f00ae 0x11c1b680828057 0xd9c02987b904c2 0x14e23e8d6c808f)) (q (w 0x15c66b80110119 0x34fa008c05f0082 0xfac017844b1972 0x154034802321f6) (w 0x1c402088710022 0x15c02f8a2d0056 0x7453d8171008e 0xd4557402b8002)))) (q (q (q (w 0x4ea030c00100ab 0x362477a40698aa2 0x1a46df406f88fa 0x21341958ae917b6) (w 0x19477a8e0d1092 0x196217804d06b6 0x21c45348f3b0f09 0x1954003406982e2)) (q (w 0x324c50b80650222 0x10bc02e80010cda 0x1e94296813a80cb 0x21244268ae917b6) (w 0x40e4012882d1baa 0x10bc04b8079028e 0x9342968e06804b 0x11f40bd8e130ffa))) (q (q (w 0xd1c8414073809a 0x1cc81c80251f4e 0x962178079009a 0x195412680071c25) (w 0x1940348111004a 0x433686050c2a 0x1e40b8887114a2 0x25c534847d00ba)) (q (w 0xcac7064007809a 0x1f444168df91c16 0x328421781472072 0x966b681030222) (w 0x1f5c416884b2211 0x2f241f780972072 0x5042b44065885e 0x1940bd8e130ffe)))))) (q (q (q (q (q (w 0x44401286550ca6 0x2f246b6806f07de 0x19b404b842f000e 0x5c44388a510002) (w 0x29a423e805d00f2 0x8404f4007809a 0xac0308006804b 0x29ec0128a2d023e)) (q (w 0x1740b88001003a 0x25f450986f7005a 0x3408a8736800f 0x1ee401a831100c6) (w 0x185c03b400d8002 0x185c029402595e2 0x5c453d8dc51fe6 0x43ec00e805392b6))) (q (q (w 0x94516803f04d2 0x256c10e806114d2 0x4509897d000e 0x4c016805d009a) (w 0x197c2e4800e800f 0x2dc046400f8492 0x29c84281e700ce 0x3fc557903d005e)) (q (w 0x5c000824900d2 0x29ec0b3865f0bfa 0x3c00f803b1b52 0x12c002402f8002) (w 0x4212002c88b1926 0x242c2ba80ad2006 0x197c5e483eb000a 0xe4516801714a2)))) (q (q (q (w 0x29a400f824903d2 0x36a453d800f10e2 0x160b880011426 0xabc053800b00b1) (w 0x10946f2801b221e 0x3fc0888103000a 0x1e423e802f1ada 0x7c0078a6910e2)) (q (w 0x59c32f81710492 0x5c0008da914f6 0x284c0f48039145a 0x242c01a8002800b) (w 0x214c40390750f0a 0x1c446e8de500ae 0x185c5e48797084a 0x144ad8ff307f6))) (q (q (w 0x36a45168a7b002e 0x7a40b88a130072 0x1c00980010cbe 0xe026802d00ba) (w 0xa4002c6c714d1 0x29a2003c7b9008e 0xac005c6c700aa 0x1740b8811f1426)) (q (w 0x1340018007145a 0x7c50940078002 0x197c01e8a690d8e 0x134000801d000e) (w 0x14a003c0030d82 0x3400e8a6921f6 0x2c000803f04d2 0x8745098025145a))))) (q (q (q (q (w 0x2e4ad800112fa 0x162458005009d 0x15c40380550f09 0x2f243cb807111ba) (w 0x36a453d8ff30c2e 0x28b40a983fb1426 0x1c4ad800b000a 0xb402e81710002)) (q (w 0xbd40098003009a 0x240244003895e 0xfec4ad801f0022 0x17c0388c2307d6) (w 0x5c221873900ae 0x640018aa50dfe 0x3f9480e9034800b 0x213c56d88c115aa))) (q (q (w 0x3c4be806d1096 0x5453d8ed712b6 0x25c6ca8a510002 0x141ae8ed5002e) (w 0x640018aa50dfe 0x29ec7f28032800f 0x213c00e8adb1182 0x3654528806d1096)) (q (w 0xd7476a8017012e 0xc55286ff000a 0x9247a340098032 0x3714029882b13ca) (w 0x25f46d4865f14f6 0x1c53480790012 0x1ef455286ff000a 0x5c37b802d0f1e)))) (q (q (q (w 0x110c39c80011426 0x4c00c80430006 0x3ffc07b400585ea 0x129c66981bf006e) (w 0x1ce400085c91d2a 0x2c414d40078006 0x2601181e700a2 0x12ac5348007155d)) (q (w 0x1d6c011804112b6 0x4c00e805b00c6 0x17402f8057008a 0x2e0018005009a) (w 0x22002c0050089 0x17f448582610082 0x12ac4f288e112b6 0x1d6c53481b308fa))) (q (w 0x432c018801d000e 0x8449a806b086e 0x2c00280270026 0x41e4804d0dfe) (w 0xbd400c8003005a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h59 h63 h64 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R u63 (R u59 (R u57 Z3000 57) 59) 63)
  have u51 := (R u63 (R u59 (R u57 Z3010 57) 59) 63)
  have u43 := (R u63 (R u59 (R u57 Z3011 57) 59) 63)
  have u27 := (R u63 (R u59 (R u57 Z3012 57) 59) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2687977 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3434,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z757,(R Z4053 u27 27),Z757,Z757⟩,Z1519,Z2332⟩,⟨⟨Z174,Z3713,Z174,Z174⟩,⟨Z899,(R Z4125 u43 43),Z899,Z899⟩,Z1728,(R Z2460 u64 64)⟩,⟨⟨Z462,Z3909,Z462,Z462⟩,(R u21 Z1078 21),(R u37 Z1906 37),Z2767⟩,⟨⟨Z595,Z3981,Z595,Z595⟩,Z1227,Z2053,(R u122 Z3091 122)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3510,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z781,Z4070,Z781,Z781⟩,Z1548,Z2356⟩,⟨⟨Z191,Z3778,Z191,Z191⟩,⟨Z942,Z4143,Z942,Z942⟩,(R (R Z1791 u43 43) u51 51),Z2553⟩,⟨⟨Z489,Z3927,Z489,Z489⟩,(R u21 Z1130 21),(R u101 Z1939 101),Z2802⟩,⟨⟨Z647,Z3999,Z647,Z647⟩,Z1375,(R Z2143 u58 58),(R Z3208 u125 125)⟩⟩,⟨⟨⟨Z88,Z3570,Z88,Z88⟩,⟨Z797,Z4087,Z797,Z797⟩,(R Z1603 u127 127),Z2378⟩,⟨⟨Z308,Z3829,Z308,Z308⟩,⟨(R Z1013 u28 28),Z4163,(R Z1013 u28 28),(R Z1013 u28 28)⟩,Z1840,Z2647⟩,⟨⟨Z511,Z3944,Z511,Z511⟩,(R u85 Z1171 85),(R u101 Z1997 101),Z2865⟩,⟨⟨Z693,Z4019,Z693,Z693⟩,Z1430,Z2250,(R Z3314 u127 127)⟩⟩,⟨⟨⟨Z139,Z3653,Z139,Z139⟩,⟨Z819,(R Z4107 u51 51),Z819,Z819⟩,Z1653,Z2417⟩,⟨⟨Z386,Z3881,Z386,Z386⟩,(R u21 Z1044 21),Z1869,Z2683⟩,⟨⟨Z554,Z3962,Z554,Z554⟩,Z1202,Z2029,Z2907⟩,⟨⟨Z720,Z4036,Z720,Z720⟩,(R (R Z1470 u25 25) u61 61),Z2268,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3445,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z764,(R Z4057 u27 27),Z764,Z764⟩,Z1532,Z2340⟩,⟨⟨Z178,Z3746,Z178,Z178⟩,⟨Z920,(R Z4129 u43 43),Z920,Z920⟩,Z1737,Z2469⟩,⟨⟨Z470,Z3914,Z470,Z470⟩,(R u21 Z1082 21),(R u37 Z1910 37),Z2776⟩,⟨⟨Z605,(R Z3985 u27 27),Z605,Z605⟩,Z1231,Z2057,Z3097⟩⟩,⟨⟨⟨Z61,Z3517,Z61,Z61⟩,⟨Z785,Z4074,Z785,Z785⟩,(R u63 Z1557 63),Z2362⟩,⟨⟨(R Z270 u5 5),Z3795,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z970,(R Z4148 u51 51),Z970,Z970⟩,Z1800,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z497,Z3931,Z497,Z497⟩,(R u21 Z1140 21),(R u37 Z1959 37),(R u63 Z2815 63)⟩,⟨⟨Z654,(R Z4003 u51 51),Z654,Z654⟩,(R (R Z1391 u89 89) u123 123),Z2205,Z3302⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3614,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z807,Z4093,Z807,Z807⟩,(R (R Z1628 u28 28) u64 64),(R u63 Z2385 63)⟩,⟨⟨Z335,Z3854,Z335,Z335⟩,Z1020,Z1844,Z2666⟩,⟨⟨(R (R Z538 u27 27) u43 43),Z3949,(R (R Z538 u27 27) u43 43),(R (R Z538 u27 27) u43 43)⟩,Z1188,Z2009,(R Z2883 u64 64)⟩,⟨⟨Z699,Z4023,Z699,Z699⟩,Z1434,Z2254,Z3319⟩⟩,⟨⟨⟨Z150,Z3660,Z150,Z150⟩,⟨Z823,(R Z4111 u60 60),Z823,Z823⟩,Z1657,(R Z2432 u127 127)⟩,⟨⟨Z402,Z3886,Z402,Z402⟩,(R u21 (R Z1059 u5 5) 21),(R u37 (R Z1888 u5 5) 37),Z2690⟩,⟨⟨Z558,Z3968,Z558,Z558⟩,Z1215,Z2035,Z2911⟩,⟨⟨Z724,(R Z4040 u43 43),Z724,Z724⟩,(R (R Z1496 u89 89) u125 125),Z2273,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3458,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z771,(R Z4061 u27 27),Z771,Z771⟩,Z1539,Z2344⟩,⟨⟨Z182,Z3758,Z182,Z182⟩,⟨Z925,(R Z4134 u51 51),Z925,Z925⟩,Z1753,Z2474⟩,⟨⟨Z474,Z3919,Z474,Z474⟩,(R u85 Z1106 85),(R u37 Z1915 37),Z2792⟩,⟨⟨Z613,Z3991,Z613,Z613⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2117,Z3178⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3524,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z789,Z4079,Z789,Z789⟩,(R Z1574 u27 27),Z2368⟩,⟨⟨Z287,Z3817,Z287,Z287⟩,⟨Z982,(R Z4152 u51 51),Z982,Z982⟩,Z1810,(R Z2590 u113 113)⟩,⟨⟨Z501,Z3935,Z501,Z501⟩,(R u85 Z1157 85),(R u37 Z1970 37),Z2839⟩,⟨⟨(R Z665 u69 69),Z4009,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1422,(R (R Z2220 u105 105) u123 123),Z3306⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3618,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z811,(R Z4097 u60 60),Z811,Z811⟩,(R (R Z1632 u28 28) u64 64),(R u63 Z2392 63)⟩,⟨⟨(R Z352 u69 69),Z3873,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1029,Z1853,Z2675⟩,⟨⟨Z543,Z3953,Z543,Z543⟩,Z1193,Z2018,Z2889⟩,⟨⟨Z706,(R Z4027 u51 51),Z706,Z706⟩,Z1438,Z2258,Z3325⟩⟩,⟨⟨⟨Z156,Z3666,Z156,Z156⟩,⟨(R u21 (R u1 Z842 1) 21),Z4116,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u37 (R u1 Z1672 1) 37),Z2437⟩,⟨⟨Z406,Z3898,Z406,Z406⟩,(R u85 Z1065 85),(R u101 Z1892 101),Z2696⟩,⟨⟨Z565,Z3972,Z565,Z565⟩,Z1219,Z2045,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z735,Z4044,Z735,Z735⟩,Z1507,(R u37 Z2285 37),Z3399⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3495,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z775,Z4066,Z775,Z775⟩,Z1543,Z2349⟩,⟨⟨Z186,Z3762,Z186,Z186⟩,⟨Z931,(R Z4138 u60 60),Z931,Z931⟩,Z1761,Z2485⟩,⟨⟨Z479,Z3923,Z479,Z479⟩,(R u85 Z1111 85),(R u101 Z1935 101),Z2796⟩,⟨⟨Z617,Z3995,Z617,Z617⟩,(R (R Z1314 u28 28) u58 58),(R Z2139 u41 41),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3564,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z793,(R Z4083 u43 43),Z793,Z793⟩,Z1585,Z2372⟩,⟨⟨Z291,Z3825,Z291,Z291⟩,⟨Z989,(R Z4157 u60 60),Z989,Z989⟩,Z1817,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z507,Z3940,Z507,Z507⟩,(R u85 Z1167 85),(R u101 Z1987 101),Z2859⟩,⟨⟨(R Z670 u69 69),Z4013,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1426,Z2234,Z3310⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3635,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z815,Z4103,Z815,Z815⟩,Z1641,Z2409⟩,⟨⟨Z372,Z3877,Z372,Z372⟩,Z1038,Z1865,Z2679⟩,⟨⟨Z547,Z3957,Z547,Z547⟩,Z1197,Z2023,Z2901⟩,⟨⟨Z716,(R Z4031 u60 60),Z716,Z716⟩,Z1442,Z2263,Z3331⟩⟩,⟨⟨⟨Z161,Z3707,Z161,Z161⟩,⟨Z894,Z4120,Z894,Z894⟩,Z1723,(R Z2456 u64 64)⟩,⟨⟨(R u65 Z437 65),Z3903,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1073 85),(R u101 Z1898 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z589 u28 28),Z3976,(R Z589 u28 28),(R Z589 u28 28)⟩,Z1223,Z2049,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z749,Z4048,Z749,Z749⟩,Z1515,(R u101 Z2317 101),Z3428⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3436,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z760,(R Z4054 u27 27),Z760,Z760⟩,Z1527,Z2333⟩,⟨⟨Z175,Z3715,Z175,Z175⟩,⟨Z901,(R (R Z4126 u43 43) u51 51),Z901,Z901⟩,Z1729,(R Z2461 u64 64)⟩,⟨⟨Z463,Z3910,Z463,Z463⟩,(R u21 Z1079 21),(R u37 Z1907 37),Z2768⟩,⟨⟨Z597,Z3982,Z597,Z597⟩,Z1228,Z2054,(R u122 Z3092 122)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3512,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z782,Z4071,Z782,Z782⟩,Z1551,Z2358⟩,⟨⟨Z192,Z3780,Z192,Z192⟩,⟨(R (R Z962 u27 27) u51 51),Z4144,(R (R Z962 u27 27) u51 51),(R (R Z962 u27 27) u51 51)⟩,Z1796,Z2554⟩,⟨⟨Z491,Z3928,Z491,Z491⟩,(R u21 Z1131 21),(R u101 Z1941 101),Z2804⟩,⟨⟨Z648,Z4000,Z648,Z648⟩,Z1384,Z2161,(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3591,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z804,Z4088,Z804,Z804⟩,Z1606,Z2380⟩,⟨⟨Z331,Z3830,Z331,Z331⟩,⟨(R Z1014 u28 28),(R Z4165 u60 60),(R Z1014 u28 28),(R Z1014 u28 28)⟩,Z1841,Z2659⟩,⟨⟨Z512,(R Z3945 u27 27),Z512,Z512⟩,Z1180,(R u101 Z1998 101),Z2875⟩,⟨⟨Z694,Z4020,Z694,Z694⟩,Z1431,Z2251,(R Z3315 u127 127)⟩⟩,⟨⟨⟨Z141,Z3654,Z141,Z141⟩,⟨Z820,Z4108,Z820,Z820⟩,Z1654,Z2421⟩,⟨⟨Z396,Z3882,Z396,Z396⟩,(R u21 Z1046 21),Z1870,Z2685⟩,⟨⟨Z555,Z3963,Z555,Z555⟩,Z1205,Z2030,Z2908⟩,⟨⟨Z721,Z4037,Z721,Z721⟩,(R u85 Z1475 85),Z2269,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3449,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z765,(R (R Z4058 u27 27) u51 51),Z765,Z765⟩,Z1536,Z2341⟩,⟨⟨Z179,Z3747,Z179,Z179⟩,⟨Z921,(R (R Z4130 u43 43) u60 60),Z921,Z921⟩,Z1749,Z2470⟩,⟨⟨Z471,(R Z3915 u60 60),Z471,Z471⟩,(R u21 Z1085 21),(R u37 Z1911 37),Z2777⟩,⟨⟨Z606,(R Z3986 u27 27),Z606,Z606⟩,Z1288,Z2058,Z3098⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3519,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z786,Z4075,Z786,Z786⟩,Z1561,Z2365⟩,⟨⟨(R Z272 u5 5),Z3800,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z971,(R Z4149 u51 51),Z971,Z971⟩,Z1801,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨Z498,Z3932,Z498,Z498⟩,(R u21 Z1142 21),(R u37 Z1960 37),(R u63 Z2826 63)⟩,⟨⟨Z656,(R Z4004 u51 51),Z656,Z656⟩,(R Z1392 u123 123),Z2214,Z3303⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3615,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z808,Z4094,Z808,Z808⟩,(R (R Z1629 u28 28) u64 64),Z2386⟩,⟨⟨Z343,Z3861,Z343,Z343⟩,Z1022,Z1845,(R (R Z2668 u51 51) u60 60)⟩,⟨⟨Z539,Z3950,Z539,Z539⟩,Z1189,Z2011,(R Z2884 u64 64)⟩,⟨⟨Z700,(R Z4024 u43 43),Z700,Z700⟩,Z1435,Z2255,Z3321⟩⟩,⟨⟨⟨Z151,Z3661,Z151,Z151⟩,⟨Z824,Z4112,Z824,Z824⟩,Z1658,(R Z2434 u127 127)⟩,⟨⟨Z403,Z3895,Z403,Z403⟩,(R u85 Z1060 85),(R u101 Z1889 101),Z2691⟩,⟨⟨Z559,Z3969,Z559,Z559⟩,Z1216,Z2042,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z725,Z4041,Z725,Z725⟩,Z1500,Z2275,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3460,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z772,(R (R Z4062 u27 27) u60 60),Z772,Z772⟩,Z1540,Z2345⟩,⟨⟨Z183,Z3759,Z183,Z183⟩,⟨Z926,Z4135,Z926,Z926⟩,Z1756,Z2482⟩,⟨⟨Z475,Z3920,Z475,Z475⟩,(R u85 Z1107 85),(R u101 Z1932 101),Z2793⟩,⟨⟨Z614,Z3992,Z614,Z614⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),Z2130,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3525,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z790,Z4080,Z790,Z790⟩,Z1580,Z2369⟩,⟨⟨Z288,Z3820,Z288,Z288⟩,⟨Z983,Z4154,Z983,Z983⟩,Z1811,Z2630⟩,⟨⟨Z502,Z3936,Z502,Z502⟩,(R u85 Z1158 85),(R u37 Z1974 37),(R Z2853 u127 127)⟩,⟨⟨(R Z666 u69 69),Z4010,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1423,(R Z2221 u123 123),Z3307⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3619,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z812,(R Z4098 u60 60),Z812,Z812⟩,Z1635,(R u63 Z2398 63)⟩,⟨⟨Z353,Z3874,Z353,Z353⟩,Z1032,Z1854,Z2676⟩,⟨⟨Z544,(R Z3954 u51 51),Z544,Z544⟩,Z1194,Z2019,Z2893⟩,⟨⟨Z708,Z4028,Z708,Z708⟩,Z1439,Z2259,Z3326⟩⟩,⟨⟨⟨Z158,Z3668,Z158,Z158⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z4117 u51 51),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u101 (R u65 Z1692 65) 101),Z2439⟩,⟨⟨(R u1 Z408 1),Z3900,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1066 85),(R u101 Z1894 101),Z2699⟩,⟨⟨(R Z586 u28 28),Z3973,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1220,Z2046,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z736,Z4045,Z736,Z736⟩,Z1511,(R (R Z2299 u41 41) u61 61),Z3412⟩⟩⟩,⟨⟨⟨⟨Z35,Z3500,Z35,Z35⟩,⟨Z777,Z4067,Z777,Z777⟩,Z1545,Z2351⟩,⟨⟨Z187,Z3763,Z187,Z187⟩,⟨Z932,Z4139,Z932,Z932⟩,Z1762,Z2486⟩,⟨⟨Z481,(R Z3924 u27 27),Z481,Z481⟩,(R u85 Z1112 85),(R u101 Z1936 101),Z2797⟩,⟨⟨Z621,Z3996,Z621,Z621⟩,(R Z1335 u89 89),(R (R Z2140 u41 41) u58 58),(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3566,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z794,(R Z4084 u43 43),Z794,Z794⟩,Z1587,Z2373⟩,⟨⟨Z293,Z3826,Z293,Z293⟩,⟨Z1008,Z4158,Z1008,Z1008⟩,Z1818,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z508,Z3941,Z508,Z508⟩,(R u85 Z1168 85),(R u101 Z1988 101),Z2860⟩,⟨⟨Z671,Z4014,Z671,Z671⟩,Z1427,Z2236,(R Z3311 u127 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3644,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z816,(R Z4104 u43 43),Z816,Z816⟩,Z1642,Z2412⟩,⟨⟨Z375,Z3878,Z375,Z375⟩,Z1039,Z1866,Z2680⟩,⟨⟨Z548,(R Z3958 u60 60),Z548,Z548⟩,Z1199,Z2025,Z2902⟩,⟨⟨Z717,Z4032,Z717,Z717⟩,Z1444,Z2265,Z3333⟩⟩,⟨⟨⟨Z164,Z3708,Z164,Z164⟩,⟨Z896,(R Z4121 u60 60),Z896,Z896⟩,Z1724,Z2457⟩,⟨⟨(R u65 Z443 65),Z3906,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1901 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z590 u28 28),Z3977,(R Z590 u28 28),(R Z590 u28 28)⟩,Z1224,Z2050,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z751,(R Z4050 u27 27),Z751,Z751⟩,Z1516,(R (R Z2325 u105 105) u125 125),Z3430⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3437,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z761,(R (R Z4055 u27 27) u43 43),Z761,Z761⟩,Z1529,Z2335⟩,⟨⟨Z176,Z3733,Z176,Z176⟩,⟨Z903,(R Z4127 u43 43),Z903,Z903⟩,Z1734,Z2465⟩,⟨⟨Z465,(R Z3911 u51 51),Z465,Z465⟩,(R u21 Z1080 21),(R u37 Z1908 37),Z2770⟩,⟨⟨Z599,Z3983,Z599,Z599⟩,Z1229,Z2055,(R u122 Z3094 122)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3514,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z783,(R Z4072 u51 51),Z783,Z783⟩,Z1553,Z2359⟩,⟨⟨Z193,Z3782,Z193,Z193⟩,⟨Z967,(R Z4145 u60 60),Z967,Z967⟩,Z1797,Z2560⟩,⟨⟨Z492,Z3929,Z492,Z492⟩,(R u21 Z1132 21),Z1957,Z2806⟩,⟨⟨Z650,Z4001,Z650,Z650⟩,(R (R Z1389 u89 89) u123 123),(R Z2165 u105 105),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3608,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z805,(R Z4089 u51 51),Z805,Z805⟩,Z1608,Z2381⟩,⟨⟨Z333,Z3831,Z333,Z333⟩,(R Z1015 u28 28),Z1842,Z2660⟩,⟨⟨Z513,Z3946,Z513,Z513⟩,Z1182,(R u101 Z1999 101),(R Z2880 u64 64)⟩,⟨⟨Z697,Z4021,Z697,Z697⟩,Z1432,Z2252,Z3317⟩⟩,⟨⟨⟨Z146,Z3656,Z146,Z146⟩,⟨Z821,Z4109,Z821,Z821⟩,Z1655,Z2426⟩,⟨⟨Z400,Z3884,Z400,Z400⟩,(R u21 Z1050 21),(R u37 Z1873 37),Z2686⟩,⟨⟨Z556,Z3964,Z556,Z556⟩,Z1206,Z2031,Z2909⟩,⟨⟨Z722,Z4038,Z722,Z722⟩,(R u85 Z1481 85),Z2270,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3454,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z768,(R Z4059 u27 27),Z768,Z768⟩,Z1537,Z2342⟩,⟨⟨Z180,Z3752,Z180,Z180⟩,⟨Z922,(R Z4131 u43 43),Z922,Z922⟩,Z1750,Z2471⟩,⟨⟨Z472,Z3916,Z472,Z472⟩,(R u85 Z1103 85),(R u37 Z1912 37),Z2790⟩,⟨⟨Z611,Z3987,Z611,Z611⟩,Z1305,Z2059,(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3521,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z787,(R Z4076 u60 60),Z787,Z787⟩,(R u63 Z1562 63),Z2366⟩,⟨⟨Z284,Z3813,Z284,Z284⟩,⟨Z972,(R Z4150 u51 51),Z972,Z972⟩,Z1808,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨Z499,(R Z3933 u51 51),Z499,Z499⟩,(R u21 Z1145 21),(R u37 Z1961 37),(R Z2829 u51 51)⟩,⟨⟨Z660,Z4007,Z660,Z660⟩,(R (R Z1393 u89 89) u123 123),(R (R Z2217 u105 105) u123 123),Z3304⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3616,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z809,Z4095,Z809,Z809⟩,(R Z1630 u64 64),(R u63 Z2390 63)⟩,⟨⟨Z344,Z3866,Z344,Z344⟩,Z1023,Z1849,(R (R Z2672 u51 51) u60 60)⟩,⟨⟨Z541,(R Z3951 u43 43),Z541,Z541⟩,Z1190,Z2016,(R Z2885 u64 64)⟩,⟨⟨Z701,Z4025,Z701,Z701⟩,Z1436,Z2256,Z3322⟩⟩,⟨⟨⟨Z152,Z3663,Z152,Z152⟩,⟨Z825,(R Z4114 u43 43),Z825,Z825⟩,Z1659,Z2435⟩,⟨⟨Z404,Z3896,Z404,Z404⟩,(R u85 Z1062 85),(R u101 Z1890 101),Z2692⟩,⟨⟨Z560,Z3970,Z560,Z560⟩,Z1217,Z2043,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z730,Z4042,Z730,Z730⟩,Z1501,Z2276,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3467,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z773,(R Z4063 u27 27),Z773,Z773⟩,Z1541,Z2346⟩,⟨⟨Z184,Z3760,Z184,Z184⟩,⟨Z928,Z4136,Z928,Z928⟩,Z1757,Z2483⟩,⟨⟨Z476,Z3921,Z476,Z476⟩,(R u85 Z1108 85),(R u101 Z1933 101),Z2794⟩,⟨⟨Z615,Z3993,Z615,Z615⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2135,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3545,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z791,Z4081,Z791,Z791⟩,Z1582,Z2370⟩,⟨⟨Z289,Z3823,Z289,Z289⟩,⟨Z985,Z4155,Z985,Z985⟩,Z1813,Z2639⟩,⟨⟨Z503,(R Z3937 u60 60),Z503,Z503⟩,(R u85 Z1159 85),(R u101 Z1985 101),(R Z2856 u127 127)⟩,⟨⟨(R Z668 u69 69),(R Z4011 u60 60),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1424,(R (R Z2222 u105 105) u123 123),Z3308⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3620,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z813,Z4099,Z813,Z813⟩,Z1637,(R u63 Z2402 63)⟩,⟨⟨Z365,Z3875,Z365,Z365⟩,Z1036,Z1859,Z2677⟩,⟨⟨Z545,Z3955,Z545,Z545⟩,Z1195,Z2020,Z2894⟩,⟨⟨Z710,Z4029,Z710,Z710⟩,Z1440,Z2260,Z3327⟩⟩,⟨⟨⟨Z159,Z3670,Z159,Z159⟩,⟨(R u85 (R u65 Z868 65) 85),Z4118,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u101 (R u65 Z1698 65) 101),Z2444⟩,⟨⟨(R u1 Z417 1),Z3901,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1068 85),(R u101 Z1895 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z587,(R Z3974 u51 51),Z587,Z587⟩,Z1221,Z2047,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z747,Z4046,Z747,Z747⟩,Z1512,(R u101 Z2304 101),Z3425⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3501,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z778,Z4068,Z778,Z778⟩,Z1546,Z2353⟩,⟨⟨Z188,Z3764,Z188,Z188⟩,⟨Z934,(R Z4141 u51 51),Z934,Z934⟩,Z1763,Z2487⟩,⟨⟨Z486,Z3925,Z486,Z486⟩,Z1128,(R u101 Z1937 101),Z2799⟩,⟨⟨(R Z643 u5 5),(R Z3997 u43 43),(R Z643 u5 5),(R Z643 u5 5)⟩,Z1372,(R (R Z2141 u41 41) u58 58),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3568,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z795,Z4085,Z795,Z795⟩,Z1591,Z2375⟩,⟨⟨(R Z297 u69 69),Z3827,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1010 u28 28),Z4159,(R Z1010 u28 28),(R Z1010 u28 28)⟩,Z1837,(R Z2645 u123 123)⟩,⟨⟨Z509,Z3942,Z509,Z509⟩,(R u85 Z1169 85),(R u101 Z1995 101),Z2862⟩,⟨⟨Z678,Z4017,Z678,Z678⟩,Z1428,Z2238,(R Z3312 u127 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3645,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z817,Z4105,Z817,Z817⟩,Z1645,Z2413⟩,⟨⟨Z378,Z3879,Z378,Z378⟩,Z1040,Z1867,Z2681⟩,⟨⟨Z550,Z3959,Z550,Z550⟩,Z1200,Z2026,Z2905⟩,⟨⟨Z718,(R Z4034 u27 27),Z718,Z718⟩,Z1446,Z2266,Z3334⟩⟩,⟨⟨⟨Z172,Z3710,Z172,Z172⟩,⟨Z897,Z4122,Z897,Z897⟩,Z1726,(R Z2458 u64 64)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z3907,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1076,(R u101 (R Z1904 u69 69) 101),Z2753⟩,⟨⟨(R Z591 u28 28),(R Z3978 u60 60),(R Z591 u28 28),(R Z591 u28 28)⟩,Z1225,Z2051,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z753,(R Z4051 u27 27),Z753,Z753⟩,Z1517,Z2329,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3439,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z763,(R Z4056 u27 27),Z763,Z763⟩,Z1530,Z2339⟩,⟨⟨Z177,Z3742,Z177,Z177⟩,⟨Z906,(R Z4128 u43 43),Z906,Z906⟩,Z1735,Z2467⟩,⟨⟨Z469,Z3913,Z469,Z469⟩,(R u21 Z1081 21),(R u37 Z1909 37),Z2771⟩,⟨⟨Z600,Z3984,Z600,Z600⟩,Z1230,Z2056,Z3095⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3515,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z784,Z4073,Z784,Z784⟩,Z1556,Z2361⟩,⟨⟨Z258,Z3783,Z258,Z258⟩,⟨Z969,Z4146,Z969,Z969⟩,Z1799,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z496,(R Z3930 u43 43),Z496,Z496⟩,(R u21 Z1133 21),Z1958,(R u63 Z2814 63)⟩,⟨⟨Z651,Z4002,Z651,Z651⟩,(R (R Z1390 u89 89) u123 123),Z2201,Z3301⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3613,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z806,(R Z4090 u51 51),Z806,Z806⟩,(R Z1627 u28 28),Z2382⟩,⟨⟨Z334,Z3832,Z334,Z334⟩,Z1018,Z1843,Z2663⟩,⟨⟨Z517,Z3948,Z517,Z517⟩,Z1187,(R u101 Z2000 101),(R Z2881 u64 64)⟩,⟨⟨Z698,Z4022,Z698,Z698⟩,Z1433,Z2253,Z3318⟩⟩,⟨⟨⟨Z149,Z3658,Z149,Z149⟩,⟨Z822,Z4110,Z822,Z822⟩,Z1656,(R Z2429 u127 127)⟩,⟨⟨Z401,Z3885,Z401,Z401⟩,(R u21 Z1052 21),(R u37 Z1879 37),Z2688⟩,⟨⟨Z557,(R Z3965 u27 27),Z557,Z557⟩,Z1213,Z2034,Z2910⟩,⟨⟨Z723,Z4039,Z723,Z723⟩,(R u85 Z1487 85),Z2271,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3456,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z770,(R Z4060 u27 27),Z770,Z770⟩,Z1538,Z2343⟩,⟨⟨Z181,Z3756,Z181,Z181⟩,⟨Z923,Z4133,Z923,Z923⟩,Z1751,Z2472⟩,⟨⟨Z473,Z3918,Z473,Z473⟩,(R u85 Z1104 85),(R u37 Z1913 37),Z2791⟩,⟨⟨Z612,Z3988,Z612,Z612⟩,(R (R Z1309 u25 25) u28 28),Z2060,Z3158⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3522,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z788,Z4077,Z788,Z788⟩,(R u63 Z1563 63),Z2367⟩,⟨⟨Z285,Z3816,Z285,Z285⟩,⟨Z980,(R (R Z4151 u51 51) u60 60),Z980,Z980⟩,Z1809,(R Z2567 u58 58)⟩,⟨⟨Z500,Z3934,Z500,Z500⟩,(R u85 Z1156 85),(R u37 Z1969 37),Z2838⟩,⟨⟨Z663,Z4008,Z663,Z663⟩,Z1421,(R (R Z2219 u105 105) u123 123),Z3305⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3617,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z810,Z4096,Z810,Z810⟩,(R (R Z1631 u28 28) u64 64),Z2391⟩,⟨⟨(R Z349 u69 69),Z3868,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1024,Z1851,Z2674⟩,⟨⟨Z542,Z3952,Z542,Z542⟩,Z1191,Z2017,Z2888⟩,⟨⟨Z705,Z4026,Z705,Z705⟩,Z1437,Z2257,Z3323⟩⟩,⟨⟨⟨Z155,Z3665,Z155,Z155⟩,⟨(R u21 (R u1 Z836 1) 21),Z4115,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u37 (R u1 Z1666 1) 37),Z2436⟩,⟨⟨Z405,Z3897,Z405,Z405⟩,(R u85 Z1064 85),(R u101 Z1891 101),Z2693⟩,⟨⟨Z562,(R Z3971 u43 43),Z562,Z562⟩,Z1218,Z2044,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z731,(R Z4043 u51 51),Z731,Z731⟩,Z1504,(R u37 Z2278 37),Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3491,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z774,Z4065,Z774,Z774⟩,Z1542,Z2348⟩,⟨⟨Z185,Z3761,Z185,Z185⟩,⟨Z930,Z4137,Z930,Z930⟩,Z1759,Z2484⟩,⟨⟨Z478,Z3922,Z478,Z478⟩,(R u85 Z1109 85),(R u101 Z1934 101),Z2795⟩,⟨⟨Z616,Z3994,Z616,Z616⟩,(R (R Z1313 u25 25) u58 58),(R (R Z2138 u41 41) u58 58),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3546,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z792,Z4082,Z792,Z792⟩,Z1584,Z2371⟩,⟨⟨Z290,Z3824,Z290,Z290⟩,⟨Z988,(R Z4156 u60 60),Z988,Z988⟩,Z1814,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z504,Z3938,Z504,Z504⟩,(R u85 Z1166 85),(R u101 Z1986 101),(R Z2858 u127 127)⟩,⟨⟨(R Z669 u69 69),(R Z4012 u60 60),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1425,Z2223,Z3309⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3632,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z814,Z4100,Z814,Z814⟩,Z1640,(R Z2404 u43 43)⟩,⟨⟨Z369,Z3876,Z369,Z369⟩,Z1037,Z1862,Z2678⟩,⟨⟨Z546,Z3956,Z546,Z546⟩,Z1196,Z2022,Z2897⟩,⟨⟨Z712,Z4030,Z712,Z712⟩,Z1441,Z2262,Z3328⟩⟩,⟨⟨⟨Z160,Z3689,Z160,Z160⟩,⟨Z883,Z4119,Z883,Z883⟩,Z1712,Z2448⟩,⟨⟨(R u65 Z434 65),(R Z3902 u27 27),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1069 85),(R u101 Z1896 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z588 u28 28),Z3975,(R Z588 u28 28),(R Z588 u28 28)⟩,Z1222,Z2048,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z748,(R Z4047 u60 60),Z748,Z748⟩,Z1513,(R u101 Z2311 101),Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3509,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z780,(R Z4069 u43 43),Z780,Z780⟩,Z1547,Z2354⟩,⟨⟨Z190,Z3776,Z190,Z190⟩,⟨Z936,Z4142,Z936,Z936⟩,Z1765,Z2541⟩,⟨⟨Z488,Z3926,Z488,Z488⟩,Z1129,(R u101 Z1938 101),Z2801⟩,⟨⟨Z645,(R Z3998 u43 43),Z645,Z645⟩,Z1373,(R (R Z2142 u41 41) u58 58),(R u122 Z3201 122)⟩⟩,⟨⟨⟨Z87,Z3569,Z87,Z87⟩,⟨Z796,Z4086,Z796,Z796⟩,Z1596,Z2376⟩,⟨⟨Z300,Z3828,Z300,Z300⟩,⟨(R Z1011 u28 28),(R Z4162 u60 60),(R Z1011 u28 28),(R Z1011 u28 28)⟩,Z1839,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z510,Z3943,Z510,Z510⟩,(R u85 Z1170 85),(R u101 Z1996 101),Z2863⟩,⟨⟨Z688,(R Z4018 u27 27),Z688,Z688⟩,Z1429,Z2241,(R Z3313 u127 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3651,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z818,Z4106,Z818,Z818⟩,Z1646,Z2415⟩,⟨⟨Z382,Z3880,Z382,Z382⟩,Z1041,Z1868,Z2682⟩,⟨⟨Z551,Z3961,Z551,Z551⟩,Z1201,Z2028,Z2906⟩,⟨⟨Z719,Z4035,Z719,Z719⟩,(R u21 Z1461 21),Z2267,Z3335⟩⟩,⟨⟨⟨Z173,Z3712,Z173,Z173⟩,⟨Z898,(R Z4124 u43 43),Z898,Z898⟩,Z1727,(R Z2459 u64 64)⟩,⟨⟨Z459,(R Z3908 u43 43),Z459,Z459⟩,(R u21 Z1077 21),Z1905,Z2764⟩,⟨⟨Z593,Z3979,Z593,Z593⟩,Z1226,Z2052,(R u122 Z3090 122)⟩,⟨⟨Z754,(R Z4052 u27 27),Z754,Z754⟩,Z1518,Z2330,Z3433⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
