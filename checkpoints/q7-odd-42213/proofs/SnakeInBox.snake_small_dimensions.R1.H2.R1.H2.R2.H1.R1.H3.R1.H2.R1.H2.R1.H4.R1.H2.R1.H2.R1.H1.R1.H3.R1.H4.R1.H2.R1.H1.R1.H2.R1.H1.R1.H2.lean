import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2691860 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539327) (lf 57349) (lf 57349)) (lf 1044931881915957384) (lf 62128917192721) (lf 62129856897103)) (node (node (lf 9961593105863934074886) (lf 116560312827956) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1378133375302656018) (lf 48933972287513) (lf 8389615707)) (node (lf 118207768879239) (lf 11732417495893935505438) (lf 53332690034775) (lf 3522847)) (node (lf 18143888220177) (lf 99135754491495030974873608) (lf 130857454854342) (lf 3440987))) (node (node (node (lf 13221568645) (lf 98966247473176) (lf 13221568645) (lf 13221568645)) (lf 11611185293) (lf 8855446076609906933904) (lf 13577312605488510992432)) (node (node (lf 1543675923) (lf 109964048269376) (lf 1543675923) (lf 1543675923)) (lf 8120606761) (lf 123709622493337) (lf 7449862207)) (node (lf 972865490711134356) (lf 1153027620231151792) (lf 123710025162911) (lf 3424565)) (node (lf 123705863954585) (lf 1695949) (lf 62129454227529) (lf 3375461))) (node (node (node (lf 10134610055) (lf 109961632350236) (lf 10134610055) (lf 10134610055)) (lf 12819226791) (lf 12544200349672429617172) (lf 974947)) (node (node (lf 46731190509573) (lf 138551887888456) (lf 46731190509573) (lf 46731190509573)) (lf 68723570860061) (lf 122060556427418) (lf 1157563659344281824)) (node (lf 85837127663781805736280084) (lf 117111478853765) (lf 123710025179345) (lf 3342661)) (node (lf 10773348923201055662084) (lf 13758931085) (lf 136904835915977) (lf 3309935))) (node (node (node (lf 110512261111943) (lf 125354929586206) (lf 110512261111943) (lf 110512261111943)) (lf 97318524493969) (lf 122060220711062) (lf 2072757)) (node (node (lf 99516339626117) (lf 136354475212896) (lf 99516339626117) (lf 99516339626117)) (lf 106115557138605) (lf 68725718491165) (lf 3547567)) (node (lf 86441664369572614550798350) (lf 127007486189767) (lf 59930430971941) (lf 3178833)) (node (lf 95668787273862) (lf 14966972615) (lf 62129722662989) (lf 3539321)))) (node (node (node (node (lf 1106053) (lf 92368640737296) (lf 1106053) (lf 1106053)) (lf 1532077) (lf 132505178595529) (lf 7449927759)) (node (node (lf 113810124955783) (lf 131953475846196) (lf 113810124955783) (lf 113810124955783)) (lf 33538661834773) (lf 66526426767385) (lf 2072701)) (node (lf 963857191810515078) (lf 105015844126878) (lf 53332690001951) (lf 3211559)) (node (lf 53330676293661) (lf 114912455614661) (lf 130857387475110) (lf 3211615))) (node (node (node (lf 13221666949) (lf 116558433779736) (lf 13221666949) (lf 13221666949)) (lf 15906218125) (lf 5704933395) (lf 132507192107217)) (node (node (lf 10134659219) (lf 125357211287616) (lf 10134659219) (lf 10134659219)) (lf 8120508441) (lf 136904298930377) (lf 1720442135247568958)) (node (lf 1269787) (lf 1153027620096835744) (lf 1008928926708908190) (lf 3522875)) (node (lf 106113677893785) (lf 1679437) (lf 57731139051561) (lf 3506533))) (node (node (node (lf 13356032135) (lf 125354795368476) (lf 13356032135) (lf 13356032135)) (lf 16040583343) (lf 52232775721031) (lf 1007699)) (node (node (lf 86321931657363) (lf 126458065109076) (lf 86321931657363) (lf 86321931657363)) (lf 35738221912093) (lf 68725718605909) (lf 3195139)) (node (lf 103914386137229) (lf 1026937276964839556) (lf 8302034753247350751392) (lf 3375433)) (node (lf 125906229469349) (lf 1695823) (lf 132506789388489) (lf 3441009))) (node (node (node (lf 110512261111941) (lf 138549069316126) (lf 110512261111941) (lf 110512261111941)) (lf 132503030849681) (lf 66526426882133) (lf 991351)) (node (node (lf 7822230220957683957892) (lf 136354743648356) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 139101174472877) (lf 123709890978005) (lf 3522833)) (node (lf 7010483411371519295630) (lf 118211393151111) (lf 13134568226422339960868) (lf 3391829)) (node (lf 2751782921) (lf 16040714383) (lf 68726792429645) (lf 3391869)))) (node (node (node (node (lf 1089541) (lf 116557896908816) (lf 1089541) (lf 1089541)) (lf 7315267629) (lf 132506252353741) (lf 132507192058031)) (node (node (lf 82208726765350394861289480) (lf 1736788) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 3557072917) (lf 123709622509769) (lf 1711436586065690684)) (node (lf 84628054144109948558278664) (lf 35738356260897) (lf 6376087639) (lf 3522857)) (node (lf 53330676293649) (lf 128107668906121) (lf 57731273498697) (lf 3440993))) (node (node (node (lf 1543577607) (lf 126454038577176) (lf 1543577607) (lf 1543577607)) (lf 7449485359) (lf 48933972369477) (lf 141303419117745)) (node (node (lf 1220629) (lf 138551351017536) (lf 1220629) (lf 1220629)) (lf 12819341499) (lf 9150593986187843240136) (lf 141304224751809)) (node (lf 102815008792731) (lf 46734143692805) (lf 53332690051105) (lf 3309887)) (node (lf 123708011454621) (lf 6241755205) (lf 66527500509225) (lf 3424615))) (node (node (node (lf 40133852274697) (lf 138548935098396) (lf 40133852274697) (lf 40133852274697)) (lf 62126769446959) (lf 103367511405016791359471638) (lf 679987)) (node (node (lf 117108525670547) (lf 123159664394326) (lf 117108525670547) (lf 117108525670547)) (lf 68723570810909) (lf 68725987057749) (lf 3293443)) (node (lf 8117414157133615939732) (lf 56630687899719) (lf 9445746396616225063072) (lf 3490121)) (node (lf 125906229436549) (lf 6375989319) (lf 128108474212521) (lf 3391859))) (node (node (node (lf 110512261243017) (lf 109962437656616) (lf 110512261243017) (lf 110512261243017)) (lf 106114751766673) (lf 53332287348761) (lf 974935)) (node (node (lf 47830433718279) (lf 138554572243056) (lf 47830433718279) (lf 47830433718279)) (lf 139100905906333) (lf 123709890928845) (lf 3227927)) (node (lf 8191210140627843072142) (lf 1035941177416278150) (lf 61029808365639) (lf 3539285)) (node (lf 89464347790445215167578120) (lf 62127843434569) (lf 13429788191944442740780) (lf 3506557)))) (node (node (node (node (lf 4630683653) (lf 131951059927056) (lf 4630683653) (lf 4630683653)) (lf 11879686309) (lf 132505178546321) (lf 1974385)) (node (node (lf 7674638256168252850316) (lf 1884262) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4362510377) (lf 119311441666201) (lf 1153060608667254972)) (node (lf 119307280507017) (lf 141300197744829) (lf 105784551419033653416149022) (lf 3309867)) (node (lf 106113677910173) (lf 8560262138234951729288) (lf 66527500755017) (lf 3539297))) (node (node (node (lf 4765048839) (lf 86871887822876) (lf 4765048839) (lf 4765048839)) (lf 7449468943) (lf 12544200349672429731908) (lf 9445818464107209818288)) (node (node (lf 29139004497941) (lf 125357748158536) (lf 29139004497941) (lf 29139004497941)) (lf 1548349) (lf 6376104027) (lf 141303956250849)) (node (lf 837756402579759250) (lf 11953868503918762827780) (lf 12986944728738600517664) (lf 3522881)) (node (lf 8265006124671624773776) (lf 15906513101) (lf 128108608659625) (lf 3342701))) (node (node (node (lf 84122371432583) (lf 109961766567966) (lf 84122371432583) (lf 84122371432583)) (lf 62125695639569) (lf 122060287959238) (lf 2040021)) (node (node (lf 117108525703317) (lf 136353804124246) (lf 117108525703317) (lf 117108525703317)) (lf 106115557187741) (lf 68725987057693) (lf 3416479)) (node (lf 34636831121435) (lf 12027664488512367419398) (lf 59930162520133) (lf 3260747)) (node (lf 56628003266567) (lf 7449731087) (lf 136904835670185) (lf 3424633))) (node (node (node (lf 95118293049477) (lf 131952670539816) (lf 95118293049477) (lf 95118293049477)) (lf 132503030800529) (lf 53332287332425) (lf 17249018073)) (node (lf 87421443301523) (lf 4362592303) (lf 139103322218653) (lf 3522841)) (node (lf 53328528793629) (lf 48933166964805) (lf 108203214755541699262988326) (lf 3473751)) (node (lf 128104447385737) (lf 62128917192781) (lf 1135039063399170220) (lf 3408255))))) (node (node (node (node (node (lf 155653) (lf 83572547584016) (lf 155653) (lf 155653)) (lf 1044931881915941000) (lf 101553901283135817486237712) (lf 62129856897071)) (node (node (lf 87420906365063) (lf 117659824472116) (lf 87420906365063) (lf 87420906365063)) (lf 1482805) (lf 66526426865689) (lf 8389615675)) (node (lf 118208171532435) (lf 106115691405471) (lf 6510338139) (lf 3244321)) (node (lf 53328528777241) (lf 99135754527523827993837576) (lf 130857454854310) (lf 3178845))) (node (node (node (lf 11074117765) (lf 1245208) (lf 11074117765) (lf 11074117765)) (lf 15906218149) (lf 8855446076609772716176) (lf 13577312605488510795824)) (node (node (lf 3422724115) (lf 116561118134336) (lf 3422724115) (lf 3422724115)) (lf 8120606745) (lf 136903762026697) (lf 1720442135784570974)) (node (lf 972861642219094152) (lf 1153027620231151776) (lf 123710025097375) (lf 3473717)) (node (lf 106113677910161) (lf 1794253) (lf 62129454227497) (lf 3391845))) (node (node (node (lf 11208351879) (lf 116558702215196) (lf 11208351879) (lf 11208351879)) (lf 11745419407) (lf 121510330671253) (lf 974931)) (node (node (lf 46732801187861) (lf 117661971955796) (lf 46732801187861) (lf 46732801187861)) (lf 35738221977645) (lf 1810525) (lf 1157563658807279808)) (node (lf 88521223397525) (lf 125907571875973) (lf 123709890961617) (lf 3211591)) (node (lf 99517413531813) (lf 15906611405) (lf 136904835915945) (lf 3342703))) (node (node (node (lf 84122371432581) (lf 126454441230366) (lf 84122371432581) (lf 84122371432581)) (lf 132503030849705) (lf 1777753) (lf 1876181)) (node (node (lf 117108525670533) (lf 138553498501216) (lf 117108525670533) (lf 117108525670533)) (lf 106115557138589) (lf 105180088500219139439820828) (lf 3383707)) (node (lf 86441664369572614550765582) (lf 127008023060679) (lf 13134568226422340206660) (lf 3211601)) (node (lf 126455515504774) (lf 16040714439) (lf 62129722662957) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 1179664) (lf 1204357) (lf 1204357)) (lf 1532079) (lf 132506252353743) (lf 7449927727)) (node (node (lf 927837190414786694) (lf 136351522422836) (lf 927837190414786694) (lf 927837190414786694)) (lf 29140480991253) (lf 119311441764553) (lf 68727732019293)) (node (lf 1253401) (lf 1581121) (lf 6510338127) (lf 3227943)) (node (lf 35736342700049) (lf 114912455614601) (lf 1908841) (lf 3318163))) (node (node (node (lf 13221798021) (lf 117657945423896) (lf 13221798021) (lf 13221798021)) (lf 8707709976289488437388) (lf 6107619411) (lf 141303419363505)) (node (node (lf 10403094675) (lf 126456722931776) (lf 10403094675) (lf 10403094675)) (lf 4228358203) (lf 123709622395033) (lf 1720439936224313406)) (node (lf 10404368998033204142098) (lf 1613893) (lf 1004422578034032798) (lf 3178813)) (node (lf 123705863938201) (lf 5436448837) (lf 66528037642313) (lf 3539301))) (node (node (node (lf 1122313) (lf 126454307012636) (lf 1122313) (lf 1122313)) (lf 16040452239) (lf 103367511432038939215151174) (lf 1007667)) (node (node (lf 99516071190675) (lf 131955623329876) (lf 99516071190675) (lf 99516071190675)) (lf 68723839311917) (lf 51133398294557) (lf 3227907)) (node (lf 121508719730837) (lf 1630279) (lf 9445746397716005191840) (lf 3408201)) (node (lf 125905424130181) (lf 5436465223) (lf 132506789388457) (lf 3457393))) (node (node (node (lf 92919001391241) (lf 98967321215016) (lf 92919001391241) (lf 92919001391241)) (lf 106114751766697) (lf 48934106603545) (lf 8121147495)) (node (node (lf 1237015) (lf 138553766936676) (lf 1237015) (lf 1237015)) (lf 139101174472861) (lf 139103322218715) (lf 3178773)) (node (lf 8191075032088930599054) (lf 127007486173319) (lf 1062977070777794724) (lf 3424597)) (node (lf 3288670245) (lf 8781650092566125265038) (lf 68726792429613) (lf 3416479)))) (node (node (node (node (lf 1409359877) (lf 123154966773776) (lf 1409359877) (lf 1409359877)) (lf 4094009381) (lf 123709085556881) (lf 131957436235950)) (node (node (lf 82209907429028706310520840) (lf 1753174) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 33538661720085) (lf 136904298930391) (lf 1711436586065559612)) (node (lf 88520954929301) (lf 4362592305) (lf 6376054863) (lf 3162411)) (node (lf 87045020344130017658339344) (lf 8560262142083443769540) (lf 66528037642343) (lf 3473761))) (node (node (node (lf 4764803079) (lf 131951596797976) (lf 4764803079) (lf 4764803079)) (lf 4228243495) (lf 51132995625029) (lf 9445818464107210014928)) (node (node (lf 46730922074131) (lf 116561655005256) (lf 46730922074131) (lf 46730922074131)) (lf 12685107355) (lf 8265118743802991411352) (lf 141304224686305)) (node (lf 120407194837147) (lf 55530236715013) (lf 53332555735073) (lf 3350935)) (node (lf 106113677861009) (lf 7315497029) (lf 132506789404901) (lf 3457383))) (node (node (node (lf 40134926016521) (lf 98966650126366) (lf 40134926016521) (lf 40134926016521)) (lf 26941055115281) (lf 103367511432038939215052822) (lf 13651140118577370775602)) (node (node (lf 117110136283283) (lf 125358687682646) (lf 117110136283283) (lf 117110136283283)) (lf 68723570745373) (lf 53332555767837) (lf 3318163)) (node (lf 8117414157133615939724) (lf 47833655336967) (lf 6913040483) (lf 3162443)) (node (lf 1026915284316102788) (lf 7449731143) (lf 136905372803273) (lf 3252619))) (node (node (node (lf 86321394720901) (lf 117659019165736) (lf 86321394720901) (lf 86321394720901)) (lf 132504104607917) (lf 66526426882121) (lf 7986798679)) (node (node (lf 47830836371475) (lf 138555109113976) (lf 47830836371475) (lf 47830836371475)) (lf 9298010295745849426076) (lf 123709890928797) (lf 3277079)) (node (lf 1318945) (lf 1035945575865442438) (lf 61029808136231) (lf 3359063)) (node (lf 97318121824421) (lf 62128917192783) (lf 139104396091621) (lf 3539325)))) (node (node (node (node (lf 4630814725) (lf 138548129792016) (lf 4630814725) (lf 4630814725)) (lf 12685025453) (lf 132506252353681) (lf 62129856946257)) (node (node (lf 7674638256168252850312) (lf 1966192) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4362510361) (lf 136903762043033) (lf 8255299679)) (node (lf 119307817394313) (lf 141300197728433) (lf 123710025195735) (lf 3326251)) (node (lf 123705863954589) (lf 8560262142083443769480) (lf 66527500754985) (lf 3228003))) (node (node (node (lf 10134560903) (lf 98966515908636) (lf 10134560903) (lf 10134560903)) (lf 11879702695) (lf 12544200349672429731860) (lf 9445818464106941382832)) (node (node (lf 46731190542357) (lf 126457259802696) (lf 46731190542357) (lf 46731190542357)) (lf 35738222026805) (lf 104576584825608357357961242) (lf 141303956250817)) (node (lf 1286173) (lf 11953940561512800755716) (lf 12986944728738600452128) (lf 3547567)) (node (lf 1351717) (lf 14027432077) (lf 136905372803303) (lf 3211631))) (node (node (node (lf 92918464454791) (lf 116558836432926) (lf 92918464454791) (lf 92918464454791)) (lf 62126769446929) (lf 999917878962077846) (lf 2039989)) (node (node (lf 99516071190661) (lf 125359358771296) (lf 99516071190661) (lf 99516071190661)) (lf 139101174472891) (lf 68725718556749) (lf 3449251)) (node (lf 34636831121431) (lf 12027736546106405347334) (lf 59930162520101) (lf 3293515)) (node (lf 1324083581899038726) (lf 100949364644900102929432590) (lf 8855486620552901755048) (lf 3449251))) (node (node (node (lf 918828891648401540) (lf 1474612) (lf 918828891648401540) (lf 918828891648401540)) (lf 132504104607889) (lf 66526963769429) (lf 141303956185305)) (node (lf 118207768879251) (lf 4362592287) (lf 9298167940976811344076) (lf 3277083)) (node (lf 53328528793625) (lf 57729796874311) (lf 108203214782563847118569510) (lf 3490135)) (node (lf 792726454291169416) (lf 62128917192777) (lf 1135037413527748780) (lf 3441023))))) (node (node (node (node (node (lf 155655) (lf 85771570872336) (lf 155655) (lf 155655)) (lf 163831125229612) (lf 101553901350691461298487312) (lf 7584211023)) (node (node (lf 96217938927759) (lf 123157382692916) (lf 96217938927759) (lf 96217938927759)) (lf 4094074931) (lf 66526963769417) (lf 1007707)) (node (lf 118208171532423) (lf 106115691307167) (lf 53332690001999) (lf 3227941)) (node (lf 35736342732817) (lf 99135754527527676485877768) (lf 1071984270166769830) (lf 3277149))) (node (node (node (lf 13221601413) (lf 105563317338136) (lf 13221601413) (lf 13221601413)) (lf 12684992653) (lf 5839167571) (lf 13577312605488242360368)) (node (node (lf 1812127763) (lf 117660629778496) (lf 1812127763) (lf 1812127763)) (lf 8120705065) (lf 119311307448473) (lf 1720442135784570942)) (node (lf 972865490711134344) (lf 9445602264933595480224) (lf 122610245099679) (lf 3506485)) (node (lf 123708011454623) (lf 1794255) (lf 66527500738633) (lf 3424613))) (node (node (node (lf 11208417415) (lf 117658213859356) (lf 11208417415) (lf 11208417415)) (lf 16040452263) (lf 990910679573102740) (lf 974899)) (node (node (lf 46732801122309) (lf 123159530176596) (lf 46732801122309) (lf 46732801122309)) (lf 35738221977629) (lf 53332555817045) (lf 3162371)) (node (lf 103914654638235) (lf 954875284611965060) (lf 123709622460577) (lf 3227975)) (node (lf 125905692598437) (lf 14832738445) (lf 128108608430249) (lf 3375473))) (node (node (node (lf 92919001325701) (lf 131951999451166) (lf 92919001325701) (lf 92919001325701)) (lf 106114751783057) (lf 53332287348821) (lf 1876149)) (node (node (lf 117110136348821) (lf 126459138850916) (lf 117110136348821) (lf 117110136348821)) (lf 139101174472885) (lf 105181121531399715726917660) (lf 3211529)) (node (lf 88521357615255) (lf 118210990497927) (lf 13134568226422340206628) (lf 3293521)) (node (lf 1384489) (lf 13893165199) (lf 68727060930637) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 105562780467216) (lf 1204359) (lf 1204359)) (lf 12483674284) (lf 123709085556937) (lf 13503521126143398363182)) (node (node (lf 927837191354310790) (lf 1572928) (lf 927837191354310790) (lf 927837191354310790)) (lf 4094074917) (lf 136903762043093) (lf 68726792364093)) (node (lf 18143619768341) (lf 4362592317) (lf 53332689936415) (lf 3309863)) (node (lf 53328528744465) (lf 119310502125705) (lf 62129454243941) (lf 3375457))) (node (node (node (lf 7231862348606289805445) (lf 123155503644696) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288719399) (lf 5839151123) (lf 141303419347121)) (node (node (lf 10403111059) (lf 131954281152576) (lf 10403111059) (lf 10403111059)) (lf 4228341811) (lf 136904298930329) (lf 141304224751857)) (node (lf 10404369013426366930962) (lf 46734412161093) (lf 1843297) (lf 3211583)) (node (lf 106113677893777) (lf 6241787981) (lf 66528037642281) (lf 3359079))) (node (node (node (lf 13745036271623) (lf 131951865233436) (lf 13745036271623) (lf 13745036271623)) (lf 8781505959783715618958) (lf 103366625961301253300994070) (lf 811091)) (node (node (lf 117108257235091) (lf 136353669906516) (lf 117108257235091) (lf 117108257235091)) (lf 68723839311901) (lf 68725718605853) (lf 3252619)) (node (lf 6936696433977169445004) (lf 47834058006599) (lf 9445746397716005126304) (lf 3424585)) (node (lf 99517413499013) (lf 6376005711) (lf 136904835899593) (lf 3482023))) (node (node (node (lf 110511187435657) (lf 1376296) (lf 110511187435657) (lf 110511187435657)) (lf 97318390276241) (lf 53332287348809) (lf 8121147479)) (node (node (lf 47830433718291) (lf 131956831289446) (lf 47830433718291) (lf 47830433718291)) (lf 103915996946589) (lf 123709890977949) (lf 3326229)) (node (lf 8191210140627843104918) (lf 127008023044231) (lf 1892455) (lf 3473749)) (node (lf 2751766537) (lf 1712209) (lf 13429734148748914294828) (lf 3441021)))) (node (node (node (node (lf 1409392645) (lf 125353990062096) (lf 1409392645) (lf 1409392645)) (lf 7315234853) (lf 132506252353737) (lf 131957436039342)) (node (node (lf 6493974569610265067656) (lf 1835104) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11363464594523139899412) (lf 123709622509721) (lf 14020088513050138345532)) (node (lf 84122774184073) (lf 4362575921) (lf 52232641437727) (lf 3195179)) (node (lf 88521357631641) (lf 7969930299079227113608) (lf 62129454243913) (lf 3490145))) (node (node (node (lf 2617434119) (lf 136349643374616) (lf 2617434119) (lf 2617434119)) (lf 7449468967) (lf 51132995624981) (lf 9445818464107210014896)) (node (node (lf 46731190509587) (lf 117661166649416) (lf 46731190509587) (lf 46731190509587)) (lf 12819325083) (lf 9150562459341049888920) (lf 141304224686273)) (node (lf 102814874558611) (lf 55531042086981) (lf 12986944728738600517712) (lf 3375425)) (node (lf 123705863905425) (lf 7315628109) (lf 136904835916005) (lf 3178861))) (node (node (node (lf 40134926082057) (lf 1294366) (lf 40134926082057) (lf 40134926082057)) (lf 35737416605713) (lf 103367511432038389123694614) (lf 2072825)) (node (node (lf 86321931657349) (lf 126458199326806) (lf 86321931657349) (lf 86321931657349)) (lf 95507501207548606221221916) (lf 68725987057741) (lf 3326211)) (node (lf 8117414157133615890572) (lf 56630687948871) (lf 194620404039779) (lf 3195211)) (node (lf 1026919682631049348) (lf 5302181903) (lf 136905372803241) (lf 3375481))) (node (node (node (lf 95118293082253) (lf 125355600674856) (lf 95118293082253) (lf 95118293082253)) (lf 106114751733905) (lf 48934106505241) (lf 2039929)) (node (lf 47830836371463) (lf 1564735) (lf 139103322218701) (lf 3293463)) (node (lf 18144022470673) (lf 1646665) (lf 108203214782563847118798918) (lf 3408215)) (node (lf 97318121808009) (lf 53331750395977) (lf 132507057823917) (lf 3359103)))) (node (node (node (node (lf 10000343173) (lf 85772107743256) (lf 10000343173) (lf 10000343173)) (lf 15906250925) (lf 8855446076609906966728) (lf 62129856913489)) (node (node (lf 7674638256168252833928) (lf 2031736) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8120705077) (lf 123709622493385) (lf 8255299647)) (node (lf 720660063086346376) (lf 141300197728417) (lf 123710025195679) (lf 3178801)) (node (lf 88521357598865) (lf 8560262142083443753096) (lf 57731273269289) (lf 3309923))) (node (node (node (lf 11208302727) (lf 1277980) (lf 11208302727) (lf 11208302727)) (lf 12819243183) (lf 12544182333624451366932) (lf 9445818463007429755056)) (node (node (lf 46730922074117) (lf 131954818023496) (lf 46730922074117) (lf 46730922074117)) (lf 68723839311931) (lf 14967087323) (lf 141303956119745)) (node (lf 33537319477275) (lf 117111747322053) (lf 12986944728738332016672) (lf 3178821)) (node (lf 55528894308389) (lf 14832738501) (lf 132506789404873) (lf 3244399))) (node (node (node (lf 92919001325703) (lf 117658348077086) (lf 92919001325703) (lf 92919001325703)) (lf 91880723694654925561987088) (lf 122060287959190) (lf 2072805)) (node (node (lf 117108257235077) (lf 126458870415456) (lf 117108257235077) (lf 117108257235077)) (lf 103916399665309) (lf 51132995575837) (lf 3482023)) (node (lf 34636696870935) (lf 12027736550504854511622) (lf 55531981545509) (lf 3342667)) (node (lf 127005338443943) (lf 14027448519) (lf 1941613) (lf 3473785))) (node (node (node (lf 918828892453707908) (lf 105565196386356) (lf 918828892453707908) (lf 918828892453707908)) (lf 3959857203) (lf 53332287332377) (lf 140754200363224)) (node (lf 87421443301511) (lf 4228341791) (lf 9298154428528259072156) (lf 3326235)) (node (lf 53328528793617) (lf 57729796874309) (lf 128108608413863) (lf 3359067)) (node (lf 1044931881915957412) (lf 53331750363153) (lf 1957999) (lf 3473791))))) (node (node (node (node (node (lf 141838207991812) (lf 86871082516496) (lf 141838207991812) (lf 141838207991812)) (lf 1433773) (lf 123709085573321) (lf 7584210991)) (node (node (lf 113810124972175) (lf 125356405981236) (lf 113810124972175) (lf 113810124972175)) (lf 3557187621) (lf 53332287234073) (lf 1007675)) (node (lf 711652314142883974) (lf 105565935583406) (lf 6510338135) (lf 3326245)) (node (lf 53328528777233) (lf 99135754527527676485861384) (lf 127558852591782) (lf 3342685))) (node (node (node (lf 11074183301) (lf 109961363914776) (lf 11074183301) (lf 11074183301)) (lf 15906349229) (lf 6107603027) (lf 13577312604388730732592)) (node (node (lf 3422740499) (lf 123158187999296) (lf 3422740499) (lf 3422740499)) (lf 8120705049) (lf 136903762026649) (lf 1720442135784439870)) (node (lf 972865490711117960) (lf 1153027620231053472) (lf 122609976598687) (lf 3522869)) (node (lf 88521223381137) (lf 14631420108) (lf 66527500738601) (lf 3457381))) (node (node (node (lf 13355901063) (lf 123155772080156) (lf 13355901063) (lf 13355901063)) (lf 12819226767) (lf 1761367) (lf 1007715)) (node (node (lf 83417800140907063963435012) (lf 125358553464916) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 68723839311925) (lf 68725987057755) (lf 3187075)) (node (lf 86322065875085) (lf 1026932878649892996) (lf 9445746397716005191888) (lf 3342663)) (node (lf 99517145063557) (lf 15906480269) (lf 136905372803301) (lf 3408241))) (node (node (node (lf 110511187370117) (lf 136350046027806) (lf 110511187370117) (lf 110511187370117)) (lf 132504104607919) (lf 48934106603593) (lf 1745077)) (node (node (lf 117110136283269) (lf 131956697071716) (lf 117110136283269) (lf 117110136283269)) (lf 106115557073053) (lf 105181121517887267174711324) (lf 3326223)) (node (lf 105014032031887) (lf 127008023109831) (lf 13134550210374361710628) (lf 3375445)) (node (lf 2751782949) (lf 16040845519) (lf 68727060930605) (lf 3375485)))) (node (node (node (node (lf 9798992004) (lf 109960827043856) (lf 9798992004) (lf 9798992004)) (lf 4094042157) (lf 132505178579145) (lf 132507192058063)) (node (node (lf 44533509398543) (lf 1638472) (lf 44533509398543) (lf 44533509398543)) (lf 4094074901) (lf 119311441764505) (lf 1711436586065690716)) (node (lf 2214797333) (lf 35738356260913) (lf 6510338079) (lf 3326247)) (node (lf 53330676293657) (lf 119311039013001) (lf 66527500755045) (lf 3408225))) (node (node (node (lf 1105927) (lf 125354526933016) (lf 1105927) (lf 1105927)) (lf 4228259887) (lf 1744981) (lf 141303419314353)) (node (node (lf 84672462880915) (lf 136352327729216) (lf 84672462880915) (lf 84672462880915)) (lf 94905178124558541550665754) (lf 136903761928345) (lf 141304224751841)) (node (lf 87421711769747) (lf 55531042054213) (lf 53332690051153) (lf 3244351)) (node (lf 123705863938193) (lf 7315529805) (lf 62129453998121) (lf 3408231))) (node (node (node (lf 40133315338245) (lf 136349911810076) (lf 40133315338245) (lf 40133315338245)) (lf 1450033) (lf 103367511432038939215151126) (lf 811059)) (node (node (lf 99516339626131) (lf 138552693194836) (lf 99516339626131) (lf 99516339626131)) (lf 68723570810925) (lf 53332555767885) (lf 3260675)) (node (lf 8117288054694580748428) (lf 56630151028807) (lf 9445746397715736690848) (lf 3457353)) (node (lf 125905692565637) (lf 7449747535) (lf 136904835899561) (lf 3359091))) (node (node (node (lf 110512261177481) (lf 105564391079976) (lf 110512261177481) (lf 110512261177481)) (lf 132503030833321) (lf 66526963769431) (lf 974951)) (node (node (lf 47830836387863) (lf 138553901154406) (lf 47830836387863) (lf 47830836387863)) (lf 139100905971869) (lf 139103053766813) (lf 3211543)) (node (lf 8191210140627843104910) (lf 963883583378350214) (lf 61029942616135) (lf 3490133)) (node (lf 7046832169) (lf 53331750412361) (lf 13429788193594314162220) (lf 3473789)))) (node (node (node (node (lf 2483200005) (lf 126453501706256) (lf 2483200005) (lf 2483200005)) (lf 7315365933) (lf 123709085524113) (lf 131407076245678)) (node (node (lf 7674566190327676371080) (lf 1867876) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 103366241058964) (lf 136903762043081) (lf 1711436585126035516)) (node (lf 88520954929289) (lf 11806208975238779502624) (lf 6376054815) (lf 3244331)) (node (lf 88521357631633) (lf 8560226109437932765320) (lf 62129454243881) (lf 3514795))) (node (node (node (lf 4764917767) (lf 138548666662936) (lf 4764917767) (lf 4764917767)) (lf 7449600047) (lf 51132995510293) (lf 8892402629997261095088)) (node (node (lf 46732801122323) (lf 123158724870216) (lf 46732801122323) (lf 46732801122323)) (lf 104466222637210) (lf 1794139) (lf 141304224555201)) (node (lf 102815008776339) (lf 55531042021381) (lf 106389051217826615441096736) (lf 3408193)) (node (lf 123708011454617) (lf 14027432133) (lf 128108608659657) (lf 3309933))) (node (node (node (lf 79790579942186610048679940) (lf 105563719991326) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 62126769446957) (lf 122609976533143) (lf 2040037)) (node (node (lf 99516339658901) (lf 131955757547606) (lf 99516339658901) (lf 99516339658901)) (lf 106115557187765) (lf 53332555702301) (lf 3350935)) (node (lf 1302559) (lf 56630687883271) (lf 1876069) (lf 3244363)) (node (lf 1368103) (lf 7449862223) (lf 132506789159081) (lf 3408249))) (node (node (node (lf 112711552868493) (lf 126455112319016) (lf 112711552868493) (lf 112711552868493)) (lf 132504104607913) (lf 66526426882073) (lf 1693419988264484952)) (node (lf 10256524826167014998022) (lf 4362592315) (lf 123709890863261) (lf 3326231)) (node (lf 35736342749213) (lf 44535120453701) (lf 108203214782563847118798886) (lf 3424599)) (node (lf 128104984289445) (lf 62127843418185) (lf 1080994217999302828) (lf 3383707)))) (node (node (node (node (lf 11074084997) (lf 86871619387416) (lf 11074084997) (lf 11074084997)) (lf 12684992677) (lf 8855378520966094717072) (lf 13577312605488510992464)) (node (node (lf 1204243) (lf 2064508) (lf 1204243) (lf 1204243)) (lf 3557105689) (lf 136904298930389) (lf 7986864223)) (node (lf 7969714099905612644488) (lf 869299194305052832) (lf 123710025162959) (lf 3309875)) (node (lf 106113677910169) (lf 181425459019852) (lf 66528037642341) (lf 3342691))) (node (node (node (lf 13355786375) (lf 105563585773596) (lf 13355786375) (lf 13355786375)) (lf 16040468655) (lf 12544200348022960848916) (lf 1007735)) (node (node (lf 46732801155093) (lf 136352864600136) (lf 46732801155093) (lf 46732801155093)) (lf 68723570860085) (lf 14967070875) (lf 141303419248833)) (node (lf 33537319477269) (lf 112713432342661) (lf 12986944727638820388896) (lf 3227973)) (node (lf 55528894341157) (lf 15906480325) (lf 132506789404841) (lf 3285391))) (node (node (node (lf 110511187370119) (lf 123155906297886) (lf 110511187370119) (lf 110511187370119)) (lf 106114751783081) (lf 118761685827734) (lf 2072789)) (node (node (lf 117110136316053) (lf 131956428636256) (lf 117110136316053) (lf 117110136316053)) (lf 139100906021021) (lf 68725718556701) (lf 3514795)) (node (lf 34636696838159) (lf 118211393167559) (lf 59930430971973) (lf 3359055)) (node (lf 127004935774343) (lf 16040730831) (lf 68727060930661) (lf 3506553))) (node (node (node (lf 1171471) (lf 109963242962996) (lf 1171471) (lf 1171471)) (lf 3557187603) (lf 66526426865737) (lf 1024123)) (node (lf 118208171548823) (lf 4228243487) (lf 1826911) (lf 3522845)) (node (lf 53330676293663) (lf 99135754527527676485877828) (lf 131407143297191) (lf 3391835)) (node (lf 1044928033423917192) (lf 62127843385361) (lf 7584211047) (lf 3506559))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22ca47ac2a510d9 0x112a47bc48508f6 0x226a47cc35108da 0x231247dc8990b26) (w 0x234247ec8c308de 0x23f647e847b08d2 0x23fe02c8063001d 0x240607081c7052d)) (q (w 0x113a481c67f0d4d 0x192421c4905884a 0x1fb43b689078d1e 0x1e943d386db0dba) (w 0x177c19785a10ad2 0x190c32486a69213 0x17c033800e9217 0x243e3f587a2921b))) (q (q (w 0x190c22649118f8e 0x1fdc3b9444d88a6 0x244e3f587e888a7 0x245e34789158f1e) (w 0x17a426a89198a72 0x24762ff86a49237 0x2ae0a180ab0271 0x50e21284670875)) (q (w 0x247e06580db001d 0x1f9c490c7f70fe9 0x145c34986a71247 0x3a492c67f0ce2) (w 0x24a607c892781fa 0xd7c22d492b80e6 0x244c3e3492d8a3e 0x24c630f868f125f)))) (q (q (q (w 0x24ce37187f50d55 0x24d635886af114d 0x24d447186bd1161 0x238e0d081249163) (w 0x24d618183050419 0x15d249bc19f0249 0x12bc45949398aa6 0x1294466493b894e)) (q (w 0x20a249dc93b117e 0x24ec41a88270946 0x12bc25688b69277 0x238425588be927b) (w 0x12a4416493d927a 0x24f649e8835104e 0x24fe3fa87f70fa9 0x1d9a39ac9330e69))) (q (q (w 0x1cda499c7730fee 0x1f943aa47378fd6 0x6dc0cf885e9283 0x1e324a2c1251287) (w 0x25263fa89478fee 0x1f3c329494b8a7a 0x11bc29e47cf8dc6 0x25164a288a6929b)) (q (w 0x25140db81a110ad 0x1f343bc4945824a 0x176433e494f8f66 0x254e44e888f12a3) (w 0x21b24aac64d0acd 0x1fac3b4495792a6 0x1dca4adc78f12b3 0x25762258947928e))))) (q (q (q (q (w 0x1e524afc3630b0d 0x1ffc29d89618f2e 0x25961b1845e92c7 0x1daa4b3c67f0d45) (w 0x192435149698fb6 0x14da4b6c44b12d7 0x14de23d844112b6 0x20e24b7c36508b5)) (q (w 0x1bbc07b49718352 0x25ce2e9867c8ddf 0x222a4bac26b0419 0x1112445c87f095e) (w 0x9dc1944977867a 0x25ee0ca816a92f3 0x211a4bec4150aa1 0x21fa4bfc8410956))) (q (q (w 0x1f124c0c8b301be 0x26163d689838fee 0x261e43d80df1121 0x1bd24c4c5f30d31) (w 0x197c46646d38da6 0x9dc31a46f58caa 0x1c643c5875a9317 0x21fa4c6c205073e)) (q (w 0x3a4c7c8bf0cb6 0xf644b640d381a6 0xd94007496d87aa 0x264e0e182969323) (w 0x1c6e10286d70e35 0xe6a378c7d30de1 0x1bda1dbc399076e 0x86410646f78dae)))) (q (q (q (w 0x126425788d8932b 0x22fc24d88b4932f 0x1f343b64997932e 0xd9422f49998f4e) (w 0x20cc2cf882e9337 0x12fe25f8528933b 0x267e14a8651087d 0x20da4d0c7970edd)) (q (w 0x6dc45149a389a2 0x6dc45249a5918a 0x9dc10149a791a2 0x6ac0d488a69353) (w 0x6ac0ca885e9357 0x26be3ed87d8935b 0xe9a4d8c9590fad 0x1fdc3d649b389d2))) (q (q (w 0x26d634286a68f5b 0x18d24dbc64b0d4d 0x1c6410249b98be6 0x26ee26185508e33) (w 0xc223fac9830fe9 0x1a924c1c2b10482 0x77c10049bd8fea 0x1f724e0c5c5137f)) (q (w 0xef41d346dd8dba 0x153c2a883e1097a 0x27164d886769387 0x4044e3c0fb001d) (w 0x6a406b81269393 0x80c11186349397 0x9dc10049cd8bae 0xbac19449cf8bae)))))) (q (q (q (q (q (w 0xd8445a49d18352 0x1f6c3f649d386ce 0x34e07380d293ab 0x1a4a073c4d90d25) (w 0x61c29d49d78cfe 0x276e1b1889293b3 0x233a4eec67f0d21 0x1a4a4efc8c108f2)) (q (w 0x11e444849e18c7e 0x32400749e3911e 0x278a4f3c0d513cb 0x276e4ed89e98cb2) (w 0x224239bc7370fd1 0x35409349eb88ca 0x276e4f589da93db 0x276a0a3c1470129))) (q (q (w 0x141c22549db8cb2 0x27be3ed877693d7 0x27ce22589f18ff6 0x27d63c887db0e99) (w 0x1c5c4fbc7d30d95 0x88c10149f9800e 0x1d5a4fdc5f9043a 0x27de1cf800713ee)) (q (w 0x1a4a48bc9170a69 0x1a4a4fec6d90fd2 0x280629f89ff922a 0x27aa501c7d30ead) (w 0x1fac3a54a058ce2 0x13bc2604a078ed2 0xbc410644ef8266 0x252435342df85be)))) (q (q (q (w 0x5ac15a830685e3 0x1b5c36a430782e2 0x1b5e32685628dab 0x1b643b487a30872) (w 0x282e02481e09413 0x28363ff89610a69 0x1a8a507c4530fcd 0x1fec29a868f0c36)) (q (w 0x1b8c36d878d0fce 0x284622587730eee 0x240a3bdc7970ef5 0x1fec29c86930622) (w 0x1b8c36d878d0fce 0x19c422587730eee 0xc46268867f084a 0x10ea509c67f0d1d))) (q (q (w 0x159a50ac4d30186 0x14e250bc1bd0b52 0xcbc450495d92ba 0x256c29c4a199152) (w 0x225c2ef889a9437 0x287e212843a943b 0x18ca510c9ff0a71 0x14e2511c63b043a)) (q (w 0x288c2fd4a25928e 0x1e5c3a84a238c66 0x1be637086f8944f 0xca419382e71269) (w 0xb641914a298332 0x28ae135820d126a 0x2242516c4010a79 0xd8c4474a2f8cb2))))) (q (q (q (q (w 0x109419788931463 0x2872519c43b0882 0x1fb434785dd1316 0x19fc519876b0db6) (w 0x2fc14d8897111a 0xd8c4c7498b89a2 0x1104212832f1106 0x6645154a358876)) (q (w 0x195c4c5887a9457 0x276c2bf857d0cb6 0x28de19784389317 0x14fa51cc0bb1075) (w 0x25a43f64a3b87da 0x1a4c324843a947b 0x1b6c36f87ed0ede 0x225a36fc7210e4a))) (q (q (w 0x1b2c00347219466 0x1dac21d46cb8d9a 0x195c46946cd8db6 0x24cc4f54725837a) (w 0x1dbe21286710876 0x18ca519c29f1045 0x158443c837f07da 0x1fb434785dd0bbe)) (q (w 0x1dac36c86db0e96 0x21d419784410ed2 0x63429f45618cae 0x18cc13d83ed1012) (w 0xb1c2ee886f0c6a 0x1e3c3f686930d1e 0x1da43b586d90db6 0xcbc484844110f2)))) (q (q (q (w 0x21d2404c0bf09a2 0x21c42b088090cae 0x1dbc519887306c6 0x15f41a580bf0cfe) (w 0x262c26889db0afe 0xe0a2b0c823145e 0xcbc2d48a35140e 0x196c435888700aa)) (q (w 0x17ea404c34b0cea 0x21be31a863b0772 0x13444ed86571011 0x15844118a2f1316) (w 0x18cc0878a3a9013 0x1a3c2ee85df1112 0x1b6436d87e90f22 0xcbc1c1874b0e9a))) (q (q (w 0x221c02a85a90cfe 0x202432d865710d6 0x276c2bf857d0696 0x208c517898b09a2) (w 0x43c29c48098ac2 0x27ac3b986e30f1a 0x109433885070ede 0x263c1b18883021f)) (q (w 0x276c1a586750cb6 0x143c42e46e389a2 0x2024371485d8a0e 0x15864118a2f0ac2) (w 0x1b8e43f832f110d 0x223a3e1c71b0f85 0x1a3a404c897065e 0xfb431b48798766))))))) (q (q (q (q (q (q (w 0x1c4637087109317 0x196c4c7c29b10f5 0x28d60ee820c93d7 0x208a51dc65b10f5) (w 0x1aec4444a3f93d6 0x2906443887d0bbe 0x290e1fd85af0709 0x1a3a370c6e10e4d)) (q (w 0x1dac50e86db0fda 0x1b6e44687210d76 0x1c8619b83311171 0x1b6a393c9f90409) (w 0x134433f89db017e 0x1b643a5837e93f3 0x22243f485a107f6 0x290437186bb0d1e))) (q (q (w 0x21fc4438a4190fa 0x276c1a5865713f2 0x27e626883630cfe 0x21fe2688a4110fd) (w 0x28fc2b089f91045 0x27e635d888c8ac3 0x10ea38bc7170409 0x1a3a51fc68f147a)) (q (w 0x1d9c3f3843b0c92 0x291632385629483 0x8323abc757073d 0x6ec14b4a4785ae) (w 0x832525c5671493 0x158216ec2ed05ba 0x1cdc34b42ed8cb6 0x10e432486928ac3)))) (q (q (q (w 0x1cde36c87690fd2 0x1e4c526c7cd0f95 0x293e29f86270f27 0x294619785a106fd) (w 0x208c4c7c98f1119 0x1d3e3e6874e94a7 0x10f251cc0bf1471 0x10044074a55940e)) (q (w 0x1da42204a5787f6 0x133c21c46d98db2 0x1b1c362800694b3 0x1b1e32a889e8d8b) (w 0x109450242ed85da 0x2976269853894b7 0x224a188c5070621 0x227c268810f05da))) (q (q (w 0x43e41189db0696 0xbb62838a251409 0x20f2512ca5b11ad 0x3bc42a4a5f89a6) (w 0x43e32a810e94c3 0x8dc30682f70f85 0x2242531c6a30d4e 0xfec46b410f821e)) (q (w 0x299e097815094cb 0x274a04cc0750131 0x14f24e9c36714ca 0x29a62268a65928e) (w 0x2992087c659021d 0x223c44d8a5b07f6 0x296a532c5071122 0xeec20e4a6b8eea))))) (q (q (q (q (w 0x25a1ddc09b012a 0x202c183806b1256 0x6240c88855107a 0x224c532817302fe) (w 0xf941ee83e10696 0x25e185804906de 0x19f2183c29910d9 0x654090492b895e)) (q (w 0x5fc5104a6593ce 0xfec5184a6d858e 0x1e3c52d85351126 0x1a3c3f487eb0eea) (w 0x223435d8a1d1136 0x13441a5850f14da 0x1fac5354a6d8cfe 0x1a3c07f87e91126))) (q (q (w 0x67c0588a1d0242 0xd2c44686db0d76 0x224426886790cae 0x110236dc67f0cb2) (w 0x29943b5883d0186 0xd8c07f87db1012 0xc4434988930fda 0x29b442a86db058e)) (q (w 0xd2c44884d10cfe 0x1b1c08789db0092 0x19e633c86590cae 0x1b6e16881791441) (w 0x224a3b5c5df0d1d 0x1f0c3064a6b8936 0xafc1e782370f87 0x1a8c48182170c36)))) (q (q (q (w 0x1fec34786930a6a 0x1fdc3ed87e70f1a 0x19c452d87730eee 0x1dde28384d10cfe) (w 0x29b62f382cf0d21 0x472537c9470a69 0x290c05880eb0096 0x1dcc3a68143089a)) (q (w 0x1fac3fb87db0ed2 0x14d43c7878d0f22 0x27bc2254a4387f6 0xe7c4a0878894e3) (w 0x250603881268f13 0x3ac2284a73895e 0x29de12d831694eb 0x20ec16681891441))) (q (q (w 0x3fc22e8a6509fe 0x1da4485843894cb 0x1e3c3cb87eb0ffe 0xbec0bf85390f2a) (w 0x1b8c53288530a1e 0x19fc26880490cae 0x221a371c49b0cb6 0x19fc371865710fe)) (q (w 0x2202371c65b0696 0xd8c32d86e30cb2 0x19e4363810f13b6 0x1e563f8876a8dc7) (w 0x1b1c4ed834b0621 0x1b8c44186591102 0x19c4508487f8cf2 0x1aec444867f0a0e)))))) (q (q (q (q (q (w 0x1344212887f10fa 0x276c1a588831102 0x196437186790d8e 0x1b8e1708a468cf3) (w 0x234a33cc65b0cf1 0x21fe4cb88d71212 0x221e024809703c1 0x221c43e87771149)) (q (w 0x25c451487d8696 0x25e02481e110fa 0x1b6c0b9816f10b5 0x141c33f84d91442) (w 0x21f644088c31086 0x265c4e98a5111a5 0x1d2c3ba8a2514b6 0x19fc34987e90fd6))) (q (q (w 0x21f43f4c4d10696 0xf8416c82b10566 0x288243ec2b907ca 0x141c33f84d9030e) (w 0x1fa446188431022 0x87c10d820300d6 0xae443e820d05ce 0xad4515830890fb)) (q (w 0x6a40a883290646 0x136448b488193ce 0x141c1fd85df0cfe 0x22cc46388cb1086) (w 0x4fc17648879186 0xb4444184250ede 0x1ddc42248c389a2 0x221c3f488c31076)))) (q (q (q (w 0x288c04b887d1102 0xe841d283dd09f6 0x195c24d84af06de 0x78432d86590cfa) (w 0x1241a586750ada 0x276c296857f0afa 0x19e43638689021e 0x21ac0b98a42812f)) (q (w 0x1ddc176888b1112 0x1fa626884250a0e 0x220c43f872510e5 0xd2c33a856d0fd2) (w 0x1882392c4d10936 0x1c923f4c6a30fea 0xf7431d86570cb6 0x19f424d84af06de))) (q (q (w 0x8ec0ee8049145e 0x276c0878679012e 0x25e363857d0afe 0x29ca087c7f70f41) (w 0xbec353457d832a 0x28f4349457f8a2e 0x30c26f81430cf3 0x90c046472585a2)) (q (w 0x20ee10c81d28487 0x227c33f8a1d0d21 0x28ea435c2b905ca 0x26f43104873853e) (w 0xd4428b844c90fb 0x994371487f88ea 0x20f2440c3270646 0x137c0a148898176))))) (q (q (q (q (w 0x19e633c843a8287 0x26a445c67f09be 0x17fc35148c3810a 0x242626f843a91af) (w 0x265e15488731139 0x1e924dec7db0ff5 0x15a434889d393aa 0x284628f845893b7)) (q (w 0x1162511ca3b1139 0x191c3474a258a36 0x290e05d888a9457 0x291e48289330875) (w 0x832532c5171209 0xca253cc2d905ce 0xf8c30a4a7b8362 0x1824305898c87c7))) (q (q (w 0x29fe3ed87c894fb 0x177c2bb87b10c42 0x2a0e01e81249503 0x2a062a985ff1501) (w 0x1594542c9110c41 0x2a262568822950f 0x1ebc1c181e90af1 0x285c3d187eb0e96)) (q (w 0x1af4544867c83d3 0xcbc23381e89513 0x15d20f4c6730aa6 0x137c4cf4a8b8bfe) (w 0x15424cfc0c305a2 0x1a52546c4f5081a 0x2a4621f8a8f947a 0x1e92549c3350bd2)))) (q (q (q (w 0x26642b14a958fb6 0x177c0f38a869333 0x79e2ff85531502 0x24d24dec9bd0f61) (w 0x2a1e191832904e6 0x7a23d9c7cd0f65 0x147c2a741e986a2 0x2a661d38a978816)) (q (w 0x2a6e20884f70aa1 0x13b628d84ed0a95 0x20f44498a9b1532 0x1db4391899f03d2) (w 0x6f450b87a70f9a 0x26ea0f4c1b7065e 0x7a444b472387da 0x7941ba85db0b16))) (q (q (w 0x7a42a9889683d3 0x195c32a8a3b113e 0x22440f4c4ad0d7a 0x223441186591512) (w 0x174c447499f932e 0x115c1b949bb9136 0xe8419f8009072a 0x2a40a584fd01d2)) (q (w 0x15440928127097a 0x52e20b806d0a9e 0x225a19fc06713d9 0x195c363866f03ce) (w 0x2a242c5899f1376 0x1a420f3c88d132e 0x79c44c44578bbe 0x1a3c391862683cf)))))))) (q (q (q (q (q (q (q (w 0x1f6c3e387ed0cfe 0x15a43d187a50fd6 0x224444d8809143a 0x1b1c43d8897037a) (w 0x16d42dd858b036e 0x196c32c867d0b82 0x276a391c4ad0d7a 0x1a9a3d2c32f0bbe)) (q (w 0x1f343d3499f8c8e 0x49400e81208f4f 0x26ee2dd867c8f9b 0x35c14b49db8d72) (w 0x48406588fe942f 0x223254cc1b5024a 0x1d320f3c1e70e46 0x7b41c3472394fe))) (q (q (w 0x1f6c3d1874d0ad2 0x189c3e387c90fd6 0x1d3611d832683db 0x1f2617086e3126a) (w 0xc8c19482711269 0x994042824c94ff 0xb8437187c9126a 0x79c41147c994fe)) (q (w 0x27543ec4997932e 0x19fc4eac6770d26 0x2a7622987d49537 0x11cc1a88677089a) (w 0x11a426f8a9a953f 0x24fc33b4aa18cd2 0x19dc54e844e927f 0xada54ec469084a)))) (q (q (q (w 0x24fc48142b78262 0x7c14b4aa38cd2 0x2c45244aa5803a 0x26c64d8843a954f) (w 0x16b42348aa98cee 0x2aae26f84250cd2 0x2ab62d8859b1175 0x128454d84df1121)) (q (w 0x223a557c66908c6 0x2a6c4e4847f00ce 0x19a455084df1126 0x227c555889a9563) (w 0x2322555c6b70d7e 0x2a8a559c8cb0bfe 0x43c3b94ab58a2e 0xd4419784510ace))) (q (q (w 0x8f44ca410f8aa6 0x35c555883c8ee7 0x2abc41e49958162 0xb94171889f1557) (w 0x2abe0db831f0572 0x19da55bc2e5113d 0x1d463a887970fbe 0x189a3cbc66d1539)) (q (w 0x227254ec68f125e 0x224a4cbc30b132e 0x36c4c389951392 0x6dc1418125024e) (w 0x21ac52485689573 0x1f6c3f587ed0f46 0x265444b8a1d1012 0x224c33287d90fae))))) (q (q (q (q (w 0x125425586771122 0x226c2d684630942 0x1e8e4cb86690d7e 0x2ac43ecc6671121) (w 0x21ae15c82e3107a 0x215444885170f2d 0x272449486671126 0x265643580eb154a)) (q (w 0xffc54e86651439 0x20f448684df111e 0x35c06589871016 0x2ae44ca81211532) (w 0x226c2d6867f0f46 0x6dc14186bf132e 0x1fac3ba8a648f47 0x20ec14b4a658ed2))) (q (q (w 0x2ac61ff8386953b 0x2a7255dc3c30bf5 0x154254ec329154a 0x1b5400343b98772) (w 0x2a9628d845a8dab 0x99c19382490c71 0x2afe0298386957b 0x29962128a651211)) (q (w 0x224c42a866d08d2 0x36c4c389c91252 0x49c075883d0162 0x6dc14181251396) (w 0x4844358a9c9583 0xbd4551486b836e 0xf0c55e86e30646 0x226c27f84bd09fa)))) (q (q (q (w 0xfb41ff854f0aa2 0x1da43f5874b070e 0x2024405847f0882 0x243447f84df111e) (w 0x2c406b80cb107a 0x1a240db842f10d6 0x225c2d387d90096 0xf0e3328ac103ca)) (q (w 0x12f615c82f50645 0x13f615c82e31555 0xbd449a8ab510a9 0x202c1ff81ec8ed3) (w 0x9cc138889b143a 0x13f419183290ed2 0x19942d888971012 0x12ac4488893111e))) (q (q (w 0xf0c23184a1092a 0x7b60db87a3132e 0x7b427ec661113d 0x1e8e32d889c83db) (w 0x22723ecc4df1079 0xf0c55b486b8d7a 0x202a1e1c1b70652 0x226c4ca82591532)) (q (w 0x1adc35f8ab9113e 0x15a21e1c24f0786 0x19dc50e87dd0f4e 0x1da417083290d7e) (w 0x199444f88971012 0x2244449866d0cc2 0x128424a84ab155e 0x7bc3d183c308c6)))))) (q (q (q (q (q (w 0x6dc0f6824f03d6 0xf0e338857e83db 0x1a4a47fc2fb1249 0x1cd418b490d89be) (w 0x1c8c1c247358bfe 0x1c8e1ff85ff0c4a 0x2422492c5530aed 0x26562128469138a)) (q (w 0x1b763e586dd0ced 0xa9644e82a51119 0x2408441ed83da 0x29541c1400b8016) (w 0x7b632d81ec8213 0x26523e5c2b91491 0x137c47f49958cda 0x265e41e88ff859a))) (q (q (w 0x189a39cc73b0e71 0x2a8440e43ff87fe 0x208a524c2b905c6 0x22fa0f6c1ed0552) (w 0x24d41934a5588ea 0x7b43d14a99834a 0x1e8e3ed87b083db 0x1ec623484251211)) (q (w 0x1f6e17482db0419 0xbca54ec0c31211 0x291a179c2070416 0xd442254a47884a) (w 0x2abe33f87249557 0x29c63fd851714e1 0x15862ef8561062d 0x1c0255ac67f0f49)))) (q (q (q (w 0xa8444e47018e76 0x91c3ed4ab790f6 0x105c0a5809b1573 0xca419385c100da) (w 0x52e25686bd0cfa 0x28ba55ec1ed10f5 0x174c44c888f03d2 0x223435e867d13b6)) (q (w 0x7b455b84ad0532 0x195c55a889683d3 0x223c15c8ab70d8e 0x7bc0f5842f0296) (w 0x6dc35e824f0652 0x226c12c880b111a 0x2adc14c81e703d2 0x2adc5178abd03da))) (q (q (w 0x12a44b9414b83da 0x52c5198abc83cf 0x7a633f857e8297 0x7ae44f82cd1079) (w 0xcec1cf8a030e7d 0xb84139832883db 0x96628b890283df 0x74e011822103a5)) (q (w 0x24b2021c0430485 0x1ae40f342218922 0x90e03089c083cf 0x23e22bfc46514b5) (w 0x19bc48e473f8ce6 0x24b633486a691f3 0x7a243fc0ef10fd 0x19a454d41e98ce2))))) (q (q (q (q (w 0x96633882589383 0x1dba4e6c26f1399 0x1194188476f88ca 0x280e0d18a7e8623) (w 0x2ad252dc58d1501 0x136c5494a7f8b42 0x25b6289896c9503 0x1b6a3bbc4650eed)) (q (w 0x19cc54f46db89b2 0x1e962d087a49527 0x1f2239ac66f0e69 0x165439147c98346) (w 0x43e339810e8e47 0x1a368c6d1000d 0x1b3c00346c98d92 0x1b3e3898204800f))) (q (q (w 0xa02102c7150409 0x1ca415742818e3e 0x1c4e3a9839e855f 0xe7a38ac755073d) (w 0x1d6c1cf471f8eb2 0xe7e3ae839e8e53 0x12ea1edc75f07b5 0x1dfc25d47538efa)) (q (w 0x12ee3c084ba8eab 0x15523acc79b0aa9 0x1e742aa475b8f3e 0x194e3e886528aab) (w 0x1d4a1edc7f707b5 0x1fac3aa47538fee 0x194e3f586528eab 0x1ba237fc73b0dfd)))) (q (q (q (w 0x1cec15746e98e76 0x1b3e3f186ce855f 0x1b22389c7e30e25 0x1f9410246c98fca) (w 0x1c563f28714840b 0x1c2a382c7d30e09 0x1f4c3a2470b8fa6 0x1d163e987588e77)) (q (w 0x1c7a003c7bf000d 0x1e2c3b2471f8f7e 0x1b463c586d08eb3 0x1b9a394c78b0e51) (w 0x1ccc38346e78e66 0x1bf639986fc8e0f 0x1bb2387c7330e1d 0x19bc52d46ed8e66))) (q (q (w 0x1d76338896c8e67 0x43a3afc5991525 0xd04007410f8b22 0xb1416388508ecb) (w 0x16c42d388b88efb 0x7fc10c81d48eff 0x1e060ef85c50486 0x3343c5c0dd001d)) (q (w 0x96c2ef83fe8f37 0x10542eb839a87ff 0x1e7e14e887a8f3b 0x113421683530d95) (w 0x167c44d442d889e 0x169442c47bf912e 0x16ac45c47d190c2 0x169444747d38b3e))))))) (q (q (q (q (q (q (w 0x169445947e3912e 0x11a448247e5918e 0x167c47647eb8cda 0x91c04a47f78b1e) (w 0x1cf419c4095847a 0x244c51585648673 0x109c4fb496d921e 0x19345254a2b8852)) (q (w 0x243c22084390162 0x13fc2304a4b92b2 0x9c4132820c94b7 0x2a4e17a831e84cb) (w 0x187a54dc5031369 0x149427745e18bc2 0x2a7e08180ae89df 0x17c255ac0cf025e))) (q (q (w 0x14e22f8c7290f6e 0x140c54d8abd9292 0x131421c4a9b898a 0x131428185389583) (w 0x2b162ac87ce9587 0x1a9a545c5531515 0x4144b74ac785fa 0x2b262ef856292df)) (q (w 0xb52565c67f08ad 0x13444b642d58e56 0x941a3472b8bbe 0x4144cd43478782) (w 0x2b36293845a9337 0xb04567c6830d25 0x2b4e1a0839c95a3 0x1a9256ac5df1425)))) (q (q (q (w 0x1aaa56bc22f0462 0x18e2117c22f0462 0x1ed42f74ad98bfa 0x1c4c3b045ef8e26) (w 0x116256dc4030ec3 0xcd45044add86c6 0xaf45674adf8bd2 0x2b8601b8578857b)) (q (w 0x8c6118822d1249 0x10ec22083351455 0xd601a8ae095c7 0x226a570c5530ac5) (w 0x2b9644f888d0d6a 0x2b9e17b86871259 0xe5a574c3b50ac5 0x291434843978832))) (q (q (w 0x2bb6287853895d7 0x2492245c48b12c9 0xebc5044aef8cd6 0x9ec40543ab8756) (w 0x1a1c3524af19136 0x1ca43db85ec95e7 0x2bde165872695eb 0x27d629e89f5070d)) (q (w 0x1aa6355863f0d51 0x1f0430646ab9242 0x2b662ee8ad88f83 0x1a8a57cc9d30ac5) (w 0xbd41904afb8bfa 0xd8c1cd4afd8572 0xe9a580c5bd15ff 0x240a581c409081e))))) (q (q (q (q (w 0x19fc5104abd957a 0x1ca2583c50f160b 0x1d5a584c50b0a06 0x2b02585c50b0a06) (w 0x1aac3c64ac1884e 0x220412486e28d57 0x68e0d18a030f92 0x8323e4c4d10a71)) (q (w 0x2042586c27304ce 0x6b41944b0f87fa 0x2c4e268889e9623 0x2c5652582b90e6d) (w 0x2c5e26885df1411 0x1a3a58cc35f074d 0xd241cc4b1b8d02 0x9140f04b1d876e))) (q (q (w 0xe4a0f0c5870b02 0xe4a010c39b0042 0x256c21d4b1f8692 0xec1ca4b218a72) (w 0x14e44a486a29647 0xd6601c83589293 0x25642f48335120d 0x1cc00749079226)) (q (w 0x20e04d809d0106 0x1102286c50d0a79 0x2752592c337017a 0x1f7a4eac6430c92) (w 0x1aec33e4b2792c2 0x128c4b94b298ba6 0x297623d8a5c92e7 0x24c2595c4070a9d)))) (q (q (q (w 0x177c596c5ff0cfe 0x5ac123808a965f 0x19fc3f4408b82da 0xe9a3f4c66f0bfe) (w 0x19fc43e4b3189d6 0x1094554487d8bbe 0x17c0074aa988d2 0x48409280cb1667)) (q (w 0x19c06d8126966b 0x19da59acb35166f 0x1fc44f04b398b32 0x25643eb89a10cee) (w 0x191c3268a9093c3 0x10fc32486949523 0x1ea43d389a10fde 0x11fc33b443f8ac6))) (q (q (w 0x12b435e867c8d2b 0x147c01f83708f53 0x263259dc45d08be 0x245429d4b3d8bce) (w 0x177c57c8696922b 0x251c2274b3f858e 0x19a433b4b418a72 0x19dc593853c9687)) (q (w 0x143c33f86da968b 0x27f64fe87f88db7 0x28825a3cb270ced 0x256454e82d10c92) (w 0x2d2626885390f1e 0x2d125a5c5ab0ced 0x49a5a2c5ab07f6 0x10045274b4d80c6)))))) (q (q (q (q (q (w 0xf841b84a4f84b6 0x4925a7c45f08ba 0x1640ce8b5181fa 0x18041a7857496a7) (w 0x2d562ff86a8869f 0x14fa5abc2fb0a1e 0x27223c9c6250f26 0x297259acb35166e)) (q (w 0x166443b4b59968e 0xec093487190e2 0x1cf419d4b5b8242 0x25c2c1473d8d8a) (w 0x24cc51b4b5d8b02 0x19c44814b5f8e7e 0x1f2623e87c896c3 0x18e62ee83ed0c71))) (q (q (w 0x2d8e16c82651451 0x2d725b2c2f10a71 0x8542f745b58b6a 0x3b407886d4842b) (w 0xd343ae83da8bdf 0xf6e49084530c0a 0x1d7633e86590965 0x235a4a7c94f0ae9)) (q (w 0x154c56448d78cde 0x1fd63fa861e9593 0x291a5b3c5ff11ae 0x2d8c5014b698ce2) (w 0x2d8e0288ab09407 0x18f25b5c7490709 0x266421e4b6d882a 0x11e4197844096df)))) (q (q (q (w 0x154c2c6856496e3 0xc8c15a877296e7 0x1944f64b758652 0x134c0c4853896ef) (w 0x28b25bcc4650a0e 0x72414b4a2d82fa 0x2df633f87ce96f7 0x27425bfc2eb0d31)) (q (w 0x67c0904b8184ee 0x2e1603881229707 0x2c7a5bacb75052d 0x6dc0904b1f8042) (w 0x1ac08e4b87895a 0x5fc29c4b89833a 0x1164023845c9717 0x2e3e0b98160971b))) (q (q (w 0x2e46022849708bd 0x117a5c9c10508c1 0x244430f4b95808a 0x17410049118ac6) (w 0x2e6649a831e972f 0x14e25cdc3ed0a69 0xee434c4b9d82f6 0x1adc0db854a8773)) (q (w 0x25be290896e973f 0x2e860d882e302a1 0x2e8e07d80cb015d 0x2e960fe8241064d) (w 0x153a5d3c51b0981 0x16345454ba9836e 0x2eae2ea867c9517 0x2e442c34bad8d72))))) (q (q (q (q (w 0x2e462e0836303c2 0x11625d7c94b0d51 0x35c0a84bb186e2 0x271421c4bb38352) (w 0x2ed62d28676938b 0x4925dbc4150739 0xa2c3294bb980be 0x2eee33486948517)) (q (w 0x12ac5dec0710249 0x2f060b98124977f 0xe4c01083bf0691 0x2f0e06a800e877f) (w 0x25d211fc23f0c29 0x98c31a497584be 0x2f1634c82df0c22 0x2f1e0ee82630401))) (q (q (w 0xd2601484430691 0x134c50a81791435 0x134433f89188887 0x15e411a81da9437) (w 0x19fc4a445798aea 0xd3a5e5c4d11793 0xa6c411434f8b2a 0xbac35a8698979b)) (q (w 0x2dc06286d4979f 0x1cde268873697a3 0xe9a5d3c4eb174d 0x23b25e9c407081a) (w 0x8325eac5990b56 0x11bc29c4bd78562 0x9c00e81fa97b3 0x19fc16880e6803b)))) (q (q (q (w 0x2f6e167869281cf 0x14f25eec4a5024d 0x12c25efc3fd02fa 0x2f8608e812100da) (w 0x18325f1c3cb06b5 0x109408747bb8f76 0x13641668a20821f 0x1ef639d87bc859b)) (q (w 0xc8a4b5c96b089d 0xecc1bf4be5833e 0x2fa606d829697cf 0x235a5f5c1b7064d) (w 0x1a8a5f6c67f0a0e 0x287a5f7c67f0a0e 0x1f5c34a4a1f89a2 0x2c5619785a5162a))) (q (q (w 0x11825f8c3fd0a7d 0x67c5cc4bf381d6 0x25f6255897c97eb 0x12c24a0c4ab1281) (w 0x2fde090811d00e2 0x19f25fcc5070a69 0x1c408f4bfb893e 0x2ffe032812697fb)) (q (w 0xee2600c0fb12c9 0x198c1a343b989ea 0xca21a3c155088a 0xae41a34c038572) (w 0x262e2fe898a868f 0xd224dec9bd11ad 0x12444b74349877a 0x25be24c8c00877b))))))))) (q (q (q (q (q (q (q (q (w 0x2f1a577c58f15dd 0xb8c5d94bc78b7e 0xffe2d083fe9767 0x2d3a483c4db120d) (w 0x119c0874b4f801a 0x1e060048780821f 0x2e92554c66d1551 0x12145a24ba584be)) (q (w 0x20e0cb8082968b 0x25aa1edc51307b5 0x16fc5e2496b8ce2 0x2c5623f8b14978b) (w 0x108621183a10841 0x2fba211c66f1515 0x1843c04a8b8ce2 0x2b7e26d8ade8f03))) (q (q (w 0xf6a1d5c3ad0755 0xa458e43db87e2 0x169c4724bef8732 0x133c1cf4c018b36) (w 0x6f42b34c05898a 0x2ab44384c078aa6 0xa2e145843c90e3 0x15d2556c14b114d)) (q (w 0x302e2a98c0986a2 0x303620a849d0a8d 0x190423f89b10d29 0xf8425f46958c9a) (w 0x14fa1f0c45f08ba 0x3a225fc677164e 0x11424d8c00d0012 0x10e2593c67306a2)))) (q (q (q (w 0x1b5439e839f0992 0x136c43c84388e7b 0x2bda607c91312b2 0x10ec21c86930032) (w 0x31a57bc91312b2 0x2d32362c6c50dd6 0x32c09046eb81b6 0x6dc0934b4d81f6)) (q (w 0xff425f4c118942 0x30564ba83269827 0x1f4c47385a51179 0x306626c883c982f) (w 0x14e260dc66d1125 0x306c44e4c1d968e 0x308607c800e983f 0x20e2611c9290239))) (q (q (w 0x2012612c807030e 0x3096612817902fa 0x309e20083fd1179 0x119429a89471209) (w 0x8d4312494789a2 0x8442f84c29845a 0x235a108c61f0c4a 0xb2c34945f19296)) (q (w 0x91c1128bd69297 0x5b44bd814f02a2 0xecc2f1898c829f 0x2892112c5670aca) (w 0x1d1c1ad424786c6 0x52c5de886c8767 0x144c4c647478956 0xeb429c497b8a22))))) (q (q (q (q (w 0xfb431e4bd78a7a 0x191632289b69857 0x208a4dbc65f113d 0x163c44c4c2d894e) (w 0x1c7c3c24c2f912e 0x30ce14e889c9863 0x143c61989030d8d 0x9544c64c3385f6)) (q (w 0x30d629e8bd715b6 0x17f444c85c316b9 0x143c619866f0d52 0x19a444e830705f6) (w 0x1c41014c339866 0x93c4f48c378bb2 0x226c2ea82029873 0x14f440583fb00d6))) (q (q (w 0x30dc4478c3917be 0x30e6127817f0a1e 0x196444884d10d8d 0x81c32b81d49877) (w 0xac04b804903c6 0x143c61d8538812f 0xe7404b839a987b 0x14ea04bc07108c6)) (q (w 0x80404b83ed1876 0x25e4f4828300e2 0x154c21183790acd 0x226c44c8897111e) (w 0x17542e185cf0bb2 0x6ec61e80970b16 0x243c2878bcd1872 0x25843fd87a30ff2)))) (q (q (q (w 0xc1c18b824f0ffe 0xbec61988010e72 0x25e14e889d02fe 0x86611182190c6d) (w 0xc1e38b870b03b5 0x4921bcc3fb0c49 0xa24362480180ba 0x156405080370ca6)) (q (w 0x112c4828019027e 0x10ec21c86930d1e 0x1fec4ac891313de 0x19fc5e58a8b0ff2) (w 0x27a63388507084a 0x2a4253dca7914f5 0x156e32782950ab6 0x7f2192c1ad0649))) (q (q (w 0x112a00fc201003e 0x2e44214c3388e6 0x12542a840b9817e 0x89c0aa4c39836e) (w 0x28d42c24c3b8452 0x30fe2358904987b 0x187a0e7c1cf0ad5 0x248430286a3079a)) (q (w 0x31063ee8a4d0faa 0xd4c0ec860b0af5 0xe7c3ab8bd10e8a 0xd3461941d9931a) (w 0x1d6a3a2c6690a26 0x1d6e1a8835317a2 0x1b12377c6c90ddd 0x14043ab4c338142)))))) (q (q (q (q (q (w 0xcb44fb4c438a0a 0x3742528444988b 0x3bc2274c478682 0xdba624c6710a2e) (w 0x1242c0403f807e 0x1cec1ad436f8b06 0xdb45c94c4b8eae 0x49405481269727)) (q (w 0x137c2ef843e989b 0x100425f443f85a2 0x247633f891c989f 0x48243ec5ff10f9) (w 0x3042628c0cd01f6 0xd441bf40dd81ba 0xece36a83b298a7 0x21b262ac0d50239))) (q (q (w 0x1145414c578296 0x3ec0668122808b 0x84c10b85649507 0x159607f811c8427) (w 0xe6a43ec58d10f9 0x2e345d84c5980da 0x316624c8c589763 0x1a3a603c32f180d)) (q (w 0x2e5262dc6810992 0x180c4c64b958092 0x134423285388c07 0x317e0dd820298bb) (w 0x2472630c4c714f9 0x19346044c638cde 0x1fec4f787a30e7e 0x319633785071516)))) (q (q (q (w 0x319e1fd846d17f1 0x115c310830f11f1 0x1ecc48987c50ffa 0x17fc2ef87af0f5a) (w 0x364090430f8cfe 0x31ae51e8a3698d3 0x27cc46b4c6d8d1e 0x3fc22e49f38cde)) (q (w 0x31c61fb862698df 0x1fec32687a31811 0x17fc33788d713e6 0x1640924c7386a2) (w 0x31de2688b1498eb 0xe1c2b3804b18bd 0x142c30486a298bf 0x1ed636787b498f3))) (q (q (w 0x2bca202c7610809 0x1814312476185ee 0x1541c343cd879a 0x1a0c15f869080ab) (w 0x31f633f88d698f7 0x189a63fc4cf0a7d 0xeb430f4c81875a 0x1f5c48985e50d1e)) (q (w 0x1c62641c7dd149a 0x303a642c2f905ee 0x13e45bf4c87884a 0x1c3c0ed44f98d6e) (w 0x322606b8bf696ff 0x235c645c6470aed 0x8dc2bb4c8d8bfe 0x12645c24c8f8466))))) (q (q (q (q (w 0x31a60d48c68970b 0x1b2a4aac32f12a9 0x132c38a4c91818a 0x325601b8c329927) (w 0x2ba619a8ae90871 0x144c22583d312cd 0x1c7c3c284e4992f 0xf2c262875689cb)) (q (w 0x25342258bd717b2 0x1e1623484250cda 0x1f3a64cc5eb0d21 0xab41404c9b8d0a) (w 0x327e154886c993b 0x217a341c6830d21 0x5a2650c1990362 0x8dc18041698262))) (q (q (w 0x27044b38aa30556 0x19fc643839e9947 0x3262652c5110a26 0xd344fb4c998596) (w 0xc07b4ca78662 0xec460281ed0dee 0x6cc4024003898a 0x134427e4ca98352)) (q (w 0x19d455b814b112a 0x13744fb4ab79552 0x187a26ec0c10996 0x2252655c3cb07a6) (w 0x1a1c5634cad8296 0xf4c342839e958f 0x1392657c6a90d4e 0x24b4354868507a6)))) (q (q (q (w 0x329c3ad8c9a925b 0x2dc212832f065a 0x10542e483928eb7 0x5e43774c9b8956) (w 0x32c60508a5d0182 0x1a8c64e83d30e51 0x14f2322c64b0c8a 0x327665783cb02b6)) (q (w 0x32ce34382ab0d4d 0x32762678c9d1809 0x3dc1e986f71809 0xdc3438ac70d46) (w 0x64c11780928d0f 0x1bc439887030602 0xf5407b853d0da6 0x301464e8caf0796))) (q (q (w 0x24e34384cf006e 0x64e4118be11015 0x8be117823503e1 0x2060408b8f0325) (w 0x94c1ad857303e1 0x8bc38c808117be 0x64a040c52d0d52 0x2420c9c8231952)) (q (w 0x56c0af871904a6 0x1c543a1808105fe 0x20601b80eb0e52 0x2040be83cb0a79) (w 0x1bdc09680f70326 0x1a1c04986e70dfa 0x10e456084cf111a 0x4c00c8015002e))))))) (q (q (q (q (q (q (w 0x32c405880a10d8a 0xdc47a82a1156e 0x114c49089610896 0x1c4438086e912b2) (w 0x1f5c3ea87df01d6 0x14b433b87970fc2 0x111c2178675195a 0x327c23484250cda)) (q (w 0xd4439485548027 0x15543e74015869a 0x20f4175888c8103 0x136c26487568123) (w 0x22a464d88a08127 0x57e4538825115a 0x10e422580191929 0x1f5c3ea895908a6))) (q (q (w 0x109433686770f2e 0xd4c653419388d2 0x68441c41f1865a 0x13941da8c80845f) (w 0x114211ac3cd0972 0x1bcc1e8851501ee 0x10945e88007073e 0x4a003c0b7018a)) (q (w 0x17fc04040138a0e 0x1acc44d40818d36 0x2d426e4253912a 0x4e0f28012816b) (w 0x2df21e6c0a10ddd 0x28c1e88c4b002a 0x114c1e686c508a2 0x4e0098cac87ab)))) (q (q (q (w 0x250c41681a5103d 0x6a40db884689bb 0x15ce2688aa88a2b 0x2632343c24f063d) (w 0xaf4234894b190e 0x1f2c34b469b9226 0x1a2c56246d392da 0xb5636782d48dcf)) (q (w 0x1b4a05ac0b50879 0x6c44bc46d39226 0x75c49246e985c6 0x19dc36987d68de7) (w 0x7bc54c46d38bbe 0x2c9a381c6bf04ee 0x175c5db47119266 0xd2c53a47cb80e2))) (q (q (w 0x12ac038879d0246 0x211c0d2883891eb 0x17d42b549339942 0x80a4b6c5cb038a) (w 0xc7a4bcc34500ca 0x2ade49a8a7592ea 0x208a4b8c19f12e1 0x214a562c87b017e)) (q (w 0x15e2429c81f017e 0x1cc0164035806a 0x1a5e163869696fb 0x226a5c7c665112d) (w 0x155c369880911ea 0x4c4368895171e 0x1f542298aa90162 0x19dc3eb89590872))))) (q (q (q (q (w 0x23d623484250cda 0x2ff25c7c06b101d 0x6ac4a04be18956 0x20b405f888497fb) (w 0x12ac038879c910b 0x172c2f9856a8f3b 0x1f2e25587ca9903 0x28e440e80c31041)) (q (w 0x83403c800e9043 0x5540a88131025e 0x26b4117884680f3 0x6540ce8804845f) (w 0x20e40d38806935b 0x1ac09349ad935a 0x32562eb8b6c9473 0x15a264dc2a71045))) (q (q (w 0x12ac0914c9d8bbe 0xb7c03c4c9f80e2 0x25c40ca885680f3 0x328612d823485bf) (w 0xf3253ac13114e9 0x6240c943cd818a 0x11a4212843b17b2 0x329e0b98bf68327)) (q (w 0x1f7c05889610a72 0x111c21786771552 0x14b4234866d0cea 0x64a654c79701d6) (w 0x25843eb8959053a 0x19b423486770fbe 0x32c6200880a8327 0xf34365817f0f09)))) (q (q (q (w 0x112c01b80a1018a 0x32d6212866d08d2 0x53a444c8891045 0x3840074cb7825e) (w 0x1a043aa4cb9819e 0x1ac33288148d03 0x174097800e8eab 0x32ee08e814f00ca)) (q (w 0x2022471c4ab11c5 0x175c31d4cbd8cca 0x7c405a4cbf882a 0x132c2348425069a) (w 0x6ac0da8804816b 0x330e5df88c09983 0x21b23d8c0bb0f61 0xf2c1cf4cc58026))) (q (q (w 0x14f45618bd70bde 0x208c283810d017a 0x1f7c4b085070f2e 0x19dc3ea8453140a) (w 0x17be23484250cda 0x21ec2f7857309f9 0x1dac2618ba08ae7 0x3c44d8897025e)) (q (w 0xb8c480870316f6 0x2c4444889510aa 0x14443ab86cb005e 0x2f40598c870a26) (w 0x244c41187b11266 0x1f5c4ac8cc50cfe 0x15cc33684690cee 0x3272059c88d0a2e)))))) (q (q (q (q (q (w 0x20bc0dd876b086e 0x29240588b7b052e 0x207c26e87031066 0x244c487867f105a) (w 0x19b423486770fae 0x21543b48a7489bb 0xa5c0a881c30bdf 0x130c662883d05c6)) (q (w 0x1f5c4ac84250876 0x24cc234866d0cee 0x5b23d8c9950a2e 0x17bc3b4816f0082) (w 0xfc0fd404190aa 0x77c2c4836b0486 0x247435288990bfa 0x70c135831f05ea))) (q (q (w 0x3c381889b0082 0x19b4223889510aa 0xb8c33f851709fe 0x248466280cf01c2) (w 0x11a433686770faa 0x1ec441e85171266 0x10605989950ae6 0x70c059c131156d)) (q (w 0x33e1718ba1052e 0x542020c0411119 0x10443d40e18166 0xf1413a807a8083) (w 0x24d4070814d063e 0x10427e40b38166 0x24c651404190f6 0x137405e86cb0e5e)))) (q (q (q (w 0xf4c3cb80370142 0x112c33f89210d46 0x11a433b87d508a6 0x208a05ec4250cda) (w 0x13f43cb80bd01de 0x2f666280410ae6 0x1b9c3e785710aa9 0x1a8c6598683055a)) (q (w 0x312a070c67f1242 0x19140f887cf0ae2 0x8dc01b830101e6 0x1a8c1e987290e62) (w 0x11a4229844b1242 0x1ca407084250cda 0x10f422586a307a6 0x256448984531242))) (q (q (w 0x1f5c3ea84db0992 0x2a8c33b8aa90f2e 0x11a433684250cfe 0x2f40b7c4fd0263) (w 0x10643d888d0082 0x130c26f80cf1079 0x250c47a889510aa 0x33e35f86e8817b)) (q (w 0x2f628385170179 0x1f3a156c0b109fa 0x35c41e4015802a 0x13f41568995017a) (w 0x47205ec041198a 0x32da156c05d01fa 0x2f4446436b81f2 0x9ac49a40bd90f6))))) (q (q (q (q (w 0x15c65f2832909bb 0xba416d89751531 0x32a22b9c6b70ae2 0x6dc44a81a914be) (w 0x162605e8041198a 0x134c0758c891079 0x10bc2968ca90f2e 0xc7a2f7c675088e)) (q (w 0x1f020fac29703ea 0x10dc1a887291562 0x27044bf88050992 0x7d415c82e31542) (w 0x12c03583d3046e 0x474090844b12ce 0x321c2298921144e 0x1f5c3ea87df01d6))) (q (q (w 0x4c433b879705ea 0x19b4212867f1546 0x2f42c485ef08d2 0x10627e8cc50082) (w 0x2f402080b102dd 0x752020c87b111a 0x2f60fd82010b96 0x102098c3311889)) (q (w 0x28c140416f9936 0xaf450985590f9e 0x19fc00c843703da 0x181c35240a38e52) (w 0xcbc64285ed03db 0x28c4a5869b1426 0x244c3368425086e 0x321c39487b71242)))) (q (q (q (w 0x223a051c67f08d2 0x28720fac8951282 0xb742ab8691178e 0x19448083d50572) (w 0xab41b5800f0022 0x13fc42a883d1132 0x2c9c1a9822f0216 0x114c489845103ea)) (q (w 0x145c11785110cfe 0x406340118a0e 0x137c00880a101ee 0x109405184390986) (w 0x145c66289590faa 0x19fc64385130a22 0x42c65286f70dda 0x10433b87d702de))) (q (q (w 0x32f2000c4690cda 0x265411781f506ea 0x25642128001087a 0x19b423486770fae) (w 0x5bc66285170a0e 0x114401883828003 0x289c3ea845306a6 0x427e40118fbe)) (q (w 0x28e4ca883c8003 0x31e0ef85b903fd 0x15ec47c82f903b5 0xd442bc85ff0c8e) (w 0x320444d80c71132 0x3c0e4802f00ba 0x4c1ba8809113e 0x32c3ea89210f5a)))))))) (q (q (q (q (q (q (q (w 0x2c421e832b01b6 0x19dc3eb8959084a 0x238a063c4690cda 0x12ac5a8428180e2) (w 0x223c00781a100e2 0x28c063889510aa 0x10f41d887290e1a 0x35c06580db1552)) (q (w 0x256421280010162 0x11a402086770fae 0x144428b85070cda 0x60b78cc50a26) (w 0x8bc420897f1779 0x1bc40498af686a7 0x19fc55180f705f2 0x248457387d703d2))) (q (q (w 0x114c212844b006e 0x19b423486770faa 0x1e5c05084fd0f2e 0x1f5422984250e8a) (w 0x42c33684690cee 0x521c1c0410002 0x19b4212867f0992 0xab4032800e802b)) (q (w 0x27c42a81a1023a 0xf5608580eb0dde 0xbec07980b51259 0xdc44a83d503d2) (w 0x14b4653894c816b 0xec41988377016a 0x10bc1c18aa9087a 0x1f5c4ac8675088e)))) (q (q (q (w 0x112c3ef89611242 0x19dc3ea8453084a 0x1e5c075866d08d2 0x2d666280410002) (w 0x31c41e8c930e11 0x1f5422987450146 0x10f455483b101ae 0x1f5c4ac84250162)) (q (w 0x28e234866d0cee 0x2d2063cb791079 0x28e66280410146 0x223a05ac22f03e9) (w 0x33141c1c895193e 0x43cb80a301d6 0xae45bd889687ab 0x159c04784fd862e))) (q (q (w 0x4b4201864702c2 0x1d8c5ab83c305f6 0x1c5462580f70dfa 0x1e141e586f1180a) (w 0x10dc0b98017129a 0x133c2628bf71866 0xf542968b790326 0x19d4223842f0142)) (q (w 0x243c3f087010e72 0x2b9c3ef89610fae 0x112c01b80eb1242 0x19dc3ea8453084a) (w 0x43cb866d08d2 0x28c662810b0082 0x23e0758382802f 0x29f461a8213062d))))) (q (q (q (q (w 0x64e2a986a90c16 0x1a741c1c1db1249 0x2d540c943d585f2 0x29c2a9865307aa) (w 0xec448780f70006 0x30d427e4003898a 0xbec35481930c16 0x1c2c625800316ae)) (q (w 0x25343c283cb0de2 0x14b42628bf702e6 0x2aa421e83b1011e 0x19d4223842f002e) (w 0x25643f087390026 0x25843d687d7121e 0x3ac4908ae70fbe 0x114c212844b006e))) (q (q (w 0x19b423486770faa 0x42c02080010f2e 0x223a001c0a3198a 0x21540d08017977e) (w 0x1984661408f912a 0x203c3ce8818814f 0x22541a580a7036a 0x29f4164831704aa)) (q (w 0xf4c0bb8c4b16aa 0xbec34286a9125a 0x1ce404781e90786 0x3ac4908ae70fc2) (w 0x114c212844b006e 0x19b423486770faa 0x10f406383b10f2e 0xc05880d71552)))) (q (q (q (w 0x25843eb89590146 0x10940008cc50fbe 0x19b423480410cee 0x1a14272400182de) (w 0x21ea001c35511ae 0x148c1d340018002 0x209465088328083 0xe1c02b86b70d66)) (q (w 0xeb4372854b106e 0x1c364819b09b6 0x314410888510a6 0x10f405f80b70186) (w 0x25642298a27149a 0x1f543ef87dd0022 0x19b421286770fae 0x4141801308d2))) (q (q (w 0x144428b850709fe 0x19d422384b50986 0x1e2047c42f06ea 0x161203cc1dd03be) (w 0x15342df8bc50c52 0x28e44a82531136 0x96c053c5731119 0x15c03c80a3046a)) (q (w 0xe1c372834b1132 0x1b242288b27113e 0xf3426d83ad107a 0x2c405b80c3018a) (w 0x289c526843d000e 0x1f74008895908a6 0x19dc3eb87d50fbe 0x4c234866d084a)))))) (q (q (q (q (q (w 0x130c28884ff0002 0x141c44a81a10216 0x271428b808f10aa 0x1e234866d084a) (w 0x7d2008c29d0001 0x1f5c4ac843d0162 0x15e44a81a10cee 0x15c03cc2a31045)) (q (w 0x19b4212800710aa 0x145c283800108d2 0x762003c01310da 0x9fc00a40578ab2) (w 0x28a200ac32f03e2 0x25ea047c6bf04ee 0x1a34310857b045a 0xa540408555057e))) (q (q (w 0xbc098827f0f9e 0x32ec06a80c9001e 0x23c44d8a6d0382 0x223400a845101d6) (w 0x4c198832f053a 0x145c42a81a109fe 0x1f843708507112a 0x1f543d684531226)) (q (w 0x321c39487dd149a 0x1c1c28885130cfe 0x256454e883d194a 0x11a433686770fae) (w 0x10dc26184250002 0x354493408f800e 0x7d45df80a38152 0x21540d0808f111e)))) (q (q (q (w 0x20f428388950a2e 0x19dc3eb8959153a 0x109400084690cda 0x1f3c02b81f4811f) (w 0x2f6c14482bf0162 0x23c4e08aa91426 0x1f544898c870f5a 0x109433f86770fae)) (q (w 0x144400084690cda 0x21540d080070a26 0x1e28388950a2e 0x227c00881a1014d) (w 0x141c42a8895000e 0x181c31040078a2e 0x400380788023 0x24a003c01310da))) (q (q (w 0x10e405b80c50d96 0x5c44a4057887a 0x17ac0af88230a2a 0x31f416780ef0d22) (w 0xd6c14e87190602 0x5439d872d01c2 0x24c26887150e52 0x321c48980eb0992)) (q (w 0x8dc1a58a9d0cfe 0x259c1e980570656 0x114c22580371242 0x1094234866d12b2) (w 0x2dc0628726802b 0x270421d8bdb1966 0x259c01b8237002a 0x244c22989210896))))) (q (q (q (q (w 0x1e5c3eb87d512b2 0x109433f8aa30cee 0x1c00084690cda 0x211c14e89aa802b) (w 0xf1c61d807a802f 0x223404884f902aa 0x47414e806500d6 0x30c41e81ab0986)) (q (w 0x3ac4ac843d0162 0x109433b87970fae 0x1c00084690cda 0x2fda02bc015113e) (w 0x32d4058888d0352 0x25642298961087a 0x1f5c3ea87df01d6 0x134c33b8797107a))) (q (q (w 0x10bc0858057112a 0x19b433a8425088e 0x1e4003800108d2 0x197440440578002) (w 0x227c02b8375011f 0x1c2c3ab4093802a 0x154c2658c8f03b6 0xd540018b55191a)) (q (w 0x17142e88899112e 0x112c1a580370732 0x1f5422987ad1242 0x1f2c44d86770f2e) (w 0x19b4212852d0956 0x54003801308d2 0x1c402b83b10656 0x226a001c093111e)))) (q (q (q (w 0x223444f8ae51702 0xf2411f8584814f 0x312c2e2824303be 0x31e1a5888f1132) (w 0x3234602823316fd 0x1864063835516aa 0x354064800f014e 0xa7444681a917ee)) (q (w 0x1eb4490844b006e 0x20f43ea80eb08a6 0x131426986770f2e 0x10bc0498003112a) (w 0x19b433a8425088e 0x1c000801308d2 0x1e402b83b1002a 0x5743a940038002))) (q (q (w 0x1d6c0988caf0c96 0x2dc21c832d0e8a 0x112c01b8bd11242 0x11a421d866d08a6) (w 0x5c5fb4015884a 0x32a407580b10186 0x111c21787971552 0x2f8200bc0010cea)) (q (w 0x5444780170356 0x20f42258037079a 0x2c4061895908a6 0x2aa43eb87d501d6) (w 0x208c00386770f2e 0x11a400080030546 0x1a1a000c4250cda 0x21b2001c62505ea))))))) (q (q (q (q (q (q (w 0xdfa000c0130002 0x35c5fe4007875a 0x5612f8a788027 0x2a7426f82d1151d) (w 0x15e1f18582802f 0x24e42780bb1069 0x2c1a053c4a912a1 0x85c16a40c782f2)) (q (w 0x7a207bc23701c3 0x24bc22b415f94e2 0x5de63589d682df 0xb8c48089930165) (w 0x64e30885828167 0x24a20cdc19117e1 0x1c4451b41d9966e 0xd345b541db884a))) (q (q (w 0xbbc50b41f187b6 0x8b6000889c83eb 0x14aa11ac25b0ac1 0x5cc5a0423f8746) (w 0x6b418f425381d6 0x95635c867c835b 0xa5a144ca450ed5 0x28da164c0d705ba)) (q (w 0x141c57d42d592b6 0xbbe32d822c85bb 0x9860ee826103f9 0x226c44c85ff18c9) (w 0xc5e44f888f112a 0x2d02008cad70021 0x179459e434d82f6 0xeb635780a686b7)))) (q (q (q (w 0x69454c821f0651 0xf564cc84388797 0xf544d086470f29 0xd321f1c5df0872) (w 0x191c112434d8a12 0xbbe177887a844b 0x226c21bc4ad1759 0xf5619783d4896b)) (q (w 0x64a265c4af12a1 0xa2a272c20d146a 0x2c9c087877512b2 0x154c1978467084a) (w 0x26843f88696821f 0x2d2145ca9d09be 0xa443d283c30a5a 0x10942ef828b0162))) (q (q (w 0xb1c22b87e71242 0xabc002812a816b 0x17fc4bd8c4b04fa 0x187c12b82510626) (w 0x152437d83ed0c4e 0x241465584ff0e3e 0x2792002c42508a2 0x1f34090835300ba)) (q (w 0x8bc00280eb024a 0xa2c163852d03d2 0x1324197842505de 0x2a0451f843d0986) (w 0x10942ef84ad016a 0x1f9c49084530fe6 0x1fbc52687ed12d2 0x226c17782c708ae))))) (q (q (q (q (w 0x2f3417740058cfe 0x2d633886b9000a 0xe641ce83dd06e5 0x8b405a889e8257) (w 0x112446b40b5912e 0x8be33885ff1272 0x30dc1f6824f0c4d 0x3c0148027073a)) (q (w 0x1c40d08a73189a 0x22643c088230bb2 0x29340f4822f10aa 0x1f9c3f787ad1242) (w 0x223c44d8a1d08ae 0x11ac23182830cfe 0x8be35c82c708ce 0x227a13ec047001d))) (q (q (w 0x8b405a8897045e 0xd0c2b540b585de 0x2152117c5d10396 0x195c44e428b932e) (w 0x100a05ac001016a 0x283c48242918322 0x5dc44b42af93ae 0x5de26882c7084a)) (q (w 0xabe2688507055d 0xd4e2e185d91175 0xdce447857d1079 0xdc3f683cd0d99) (w 0x1094188809713ae 0x2e2a1e1c4d1058e 0x1d2c52843cd8a12 0x11460c88a4e8807)))) (q (q (q (w 0xabe16383c3055d 0x22521e1c42516bd 0x8ec0f144f9816a 0x142610181ff09fb) (w 0xbbc157c29b055d 0x13e644f84f90ce2 0x2d427c84651129 0x225435e888c816b)) (q (w 0x148e05a84f9845a 0x2b1c17f86051319 0x1ffc53682590d46 0x1dec26d84c91226) (w 0x145c61f8a470eea 0x263a295c67f017e 0x153641285498506 0x14aa2aac2d11485))) (q (q (w 0xae4549452b81de 0x158634989030ab3 0x1dd43bd89130ffe 0x2d04482827702e6) (w 0x19c433f85070d82 0x1344457852d084a 0xcbc1f1456791e6 0x2d4075856687c7)) (q (w 0x15822b3c5230002 0x1d9c4d089210fe2 0x10bc5fb80b10876 0x158633f8425088e) (w 0x5cc0d48b49109d 0x1b0428382770ac2 0x20d447984d10a5a 0x2d4457852305de)))))) (q (q (q (q (q (w 0xc7a2b0c5670002 0x1f2417a82b902e6 0x141c48182770d26 0x22bc29686c10cfe) (w 0x25643c787671242 0x2fc21d89a10fe2 0x158421288f309a2 0x148c00080b505de)) (q (w 0x1ed42f645618ce2 0x15ce05a888c8acf 0x15e61fd8a6f0e7d 0x19fc545861b0d1d) (w 0x1dd43bd89130ffe 0x2e3a2bec905128e 0xeca2c4c11d14e6 0xbb45e585f10c0a))) (q (q (w 0x2164613817d01ea 0x13442128a730b12 0x186c51f45ef8cfe 0x1344212867f1516) (w 0x2564490878f0a6a 0x15f22f8c43b0ece 0x226c07584d10a0e 0x148c2b085730d76)) (q (w 0xfec20085888afb 0x2d044a380b102e6 0x16262688425148e 0x2484314c5fd1515) (w 0xc5c44b878d0b6a 0x10941ba83e318ce 0x17c218bc4d10a5a 0xdca2dac4d1084a)))) (q (q (q (w 0x20f21b9c0c30162 0x3141b985ef0352 0x16d405880b70186 0xbbc2838589062e) (w 0x148c2b085730d76 0x1aec44d857d1046 0xc5e44f85610ae6 0x16d21b9c647129d)) (q (w 0x2fc44d857d8a0e 0x1aec18b889f0b13 0x158429182ef0ae6 0x119427c43178ce2) (w 0x158a05ac0b5062e 0xcbc08781db0d16 0x2c9c3ba890f0aa6 0x270c3e5410f884a))) (q (q (w 0x15420edc4150f3a 0x17f431c43178822 0x141c545868f0a6a 0x10dc52944f98cfe) (w 0x148e1778283045a 0x19f21dfc3bf16d9 0x1444b45618b86 0x2d4256867d0b9e)) (q (w 0x164118671045a 0x22322b9c6731131 0x152444f8523000a 0x132c411400585de) (w 0x155c0bb82ee8a47 0x2d42918895111e 0x195c44b4177845a 0xa6c11681770a47))))) (q (q (q (w 0x227c446800505de 0x5de2e18a88800b 0x10fa2dac24910dd 0x10fe26f82d11522) (w 0x5de44c81771129 0x494058804b0211 0x208c25681b7170e 0x3ac1a8832f084a)) (q (w 0x22540bb8673021e 0x43e0df898c8213 0x4084893d12a5 0x8b400280b505de) (w 0x5de26883e28213 0xca21f1c27709f1 0x30aa27cc1a914f2 0xf8a2f7cc5f0bba))) (q (w 0x25643c789a10fe2 0x134451b87671242 0x1405a889b084a 0x5de212810902ee) (w 0x17f42f8c4d113d1 0x22ec322cb5d0c73 0x329c3530996 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(1,7464404635824395861757095815282751),(2,76169410946611460010860629),(3,812120101274010197505650245700),(5,117658348609669),(8,945897415690972116777819766831),(9,8301940156211544694937),(10,869298643810984093),(11,309521886043736398337828888605),(14,792726454291046533),(15,1044931881915957381),(16,8560262142083443769477),(26,7261830582517546880698291272876055),(31,963883583378350217),(32,1013432526336262303),(33,113260906135695),(34,972869339471618183),(42,812120101089506725772176728089),(43,8855482117501083828390),(60,10201538613),(64,8377635457527363615099092881522738),(65,62870636590033325060661384),(69,549707643026093256057979797638),(71,139101643382853),(72,139100905013276),(73,9150287705672744869909),(74,7047444454062500708488),(75,436884902009806879),(76,62870636653085369849487502),(81,716158662683582613),(83,1153058408905646249),(85,837758051981418645),(89,58337349278956849164689556),(90,9482761453908519477333),(92,954848886466486293),(94,596741507091464576815783280772),(99,37782510945687009619075101),(103,8892344059559182409885),(105,117110136283270),(110,8301994206003068993669),(112,32945590042491546430193692),(115,1711436584387518493),(123,274855634311405921422960656412),(132,41874109903964312748101315405529391128),(135,250091091644622525645818544165),(149,574473699433001609407595872390),(152,27203967239142594794635270),(161,102763306745121808962527252),(163,435803256654214220941869826184),(165,1843241),(167,4503239673990855957787666187206804),(175,309520676380042515510572097567),(180,57430876234641815261855886),(183,13614260143428863828028),(187,41874109903964312748065286058620297240),(201,1085495069048692902),(205,106389051208817216156344337),(209,1153027619626934417),(214,7121298999746992775313),(231,8707908163811694452869),(233,125355601207437),(236,65289410665547110829727895),(237,633898146196754203357199204505),(240,1044962120431894662),(243,136905372737737),(244,1720443782971269151),(245,138548934615101),(246,14093861976347406483503),(247,9445818439364506919072),(248,279805884196824736611974062088),(250,1139510222534189209),(258,216057927548972),(264,61147003104704681136616215439278194764),(265,13134550210374361653293),(266,37480832969667857997201445),(268,8892402627796626940069),(272,1013428127551529110),(274,59153140828615890176135151920766894116),(278,136346421878869),(279,1062975419631083653),(280,108203214755541699464142895),(282,2535581005434108737882547497992209),(287,1004420378473898142),(289,1040442026653720711),(291,8523409192380991725769),(297,3265841839746673893469335713407058),(298,1121528813937500376),(300,1720443782971244575),(304,8560329677933764706449),(306,106115355779217),(318,109411541598340),(320,8301940149613803806870),(324,7708197100478707265419444872773700),(325,5829873757559404011585),(328,6815166954715201037145109479039009),(338,16644571177),(342,6235720160275651002503),(343,309520676712088415186757099573),(347,855787295844065437),(350,1711436584052072507),(356,815247201072816281),(358,309521885637935051962109394973),(362,106691430237673463931879497),(366,14094388899703167918167),(367,5940558740992907526172),(374,29319845722928921512034336),(375,57180443811892),(376,1589837746590695486),(377,1135011022027219100),(387,2140029502325107515398),(391,108505704505395335228334145),(392,4612122915425703477313),(395,77380144799410672119685280),(402,77378373754336014173970577),(412,14315051745353585434628),(415,7969898751339095335045),(419,544758907139040294228259405885),(420,125359158239381),(422,2393564521407059343750799619727382),(423,108203214796074095909396553),(425,1121524411662123080),(428,12027664488512367419431),(429,37783101318059662709833774),(437,549711874266461908909560070291),(439,130857454854279),(441,103669927462481820430164038),(444,111225344864159682557190192),(449,59488916131985557472325847239551680518),(459,72846340826363998915141768),(463,224306412503116),(469,126034354072504369630814285),(470,1139547610023534761),(473,30830486416546749686530052),(475,8560262140434176327816),(476,77380587521266241387331744),(477,4868332964281059952614886513688712),(478,1013428127148531847),(479,348489191426497603892315798599155198771376),(481,2089338282383977228402261456756809),(485,9445746381770133381279),(486,106389051208817217095868447),(490,2190757759251544686370865824809033),(493,15237519560026333241417),(496,8265114240749495607446),(497,4259959620608293554638055596787373042783944791),(511,111225787599526599590420497),(513,1030000268566479168381408321606),(514,33853465129440271045066768),(528,1080987069898621072),(529,1612350795918647366),(534,8052963399303364421297108674592772),(539,1121528813467279513),(543,20771479613851007436457157337637167124),(545,240188780625134525140777033757),(550,12617996333166656798742),(552,279807093712985204193801805841),(553,3383639),(555,14020088513050473963580),(581,1040449725718405270),(602,1121520013616029808),(605,126941712488478997090025498),(606,1153027618216861757),(607,299617156656100325165124681760),(613,1153058407294771353),(622,869299743322611871),(626,8892375605647630500009),(630,77379554476576516559077533),(631,1139531116677685405),(636,9445602257236074406041),(638,126455716831366),(644,8560325171035266678918),(646,106389051190798420002734111),(650,869283249036984348),(657,2039908),(661,2535593388461131575668430053040153),(667,2454411750822624829774249354067988),(676,12885336089),(678,105563317338165),(682,37782178872765186450890777),(684,869291495843684413),(685,51177813389013529809865595747207389204),(688,1153058409308422313),(690,7932820615056929751176),(691,33853944789819433645621292),(696,77378373745318368485040281),(697,15436013655),(700,2292167330180651074162833566089289),(702,37783101264015368273960980),(703,1540284404713824326),(708,594249001367910204014611308569),(730,5192920853160968408146384709345452),(752,111225344864159682825683021),(759,266420790077967076381458764472767007006919381609947204),(760,309518259008063671464620630040),(769,279808000370424894123485380652),(788,1720506457684451415),(796,591773121436953929001026101272),(802,41376927459799634540057195116164194328),(809,23386802870127967813367637091125023523179403477016),(828,309521885453440587979123294228),(832,126035128804232467466305562),(842,36573843412016810471006228),(843,14020088505352482988085),(852,210014103650366),(853,194071185047614),(866,15717068780756244143063044),(867,2039932),(869,218254266122244),(871,213858904293420),(872,222652312633348),(873,30076785510776646253000355524079485016),(874,224851335888900),(875,13134568226422340083780),(876,15384998937023700566036),(877,4612122915973311488029),(878,1661894790872891480),(879,93394131665628081068408852),(880,3547445),(881,106115557138606),(885,7969808679346279424133),(889,108205022599515166275854437),(890,16979525716),(892,3547417),(894,3350811),(895,3547421),(896,3547423),(897,72846082535908822301802655),(898,3252517),(901,3252519),(903,3350823),(905,213861052039244),(906,216060075294796),(907,217707194990636),(908,222105241501740),(909,224854020571180),(912,1026930671908069381),(913,279805581965306777060258226184),(914,37783433260371048564957213),(915,2140029502323630850052),(916,222657145061452),(917,1032479775865302696979031826468),(921,4612194981816907989030),(922,279805582186631672750512930848),(923,126035128817741066922393660),(924,3547457),(925,3252551),(926,3791296841550801413123966087799968236669288452),(927,103366958043230825345597513),(931,1013420427815624854),(934,9445602264932722991264),(935,3481929),(936,1481750805778071640),(938,6678482547141717557264),(939,217709342736460),(940,3318097),(942,77380439978843247753101464),(943,4464575988282216226838),(944,1720439936224075835),(946,959377234770149510),(949,14020088513050473963612),(951,3579082729299831734292),(953,105015844151461),(955,37782695435645196773670965),(957,3514711),(958,1134992872366907445),(959,1026930674324283433),(964,192970331111500),(965,959350843269857414),(969,2292184663456931934276724996833312),(973,117108257235078),(975,12080586817),(977,3449191),(979,3481957),(980,1121523865665151129),(982,3383655),(985,3481959),(989,14462751817976295047214),(990,3006791),(991,131956697145449),(993,33854018585804027250196524),(999,15237560108916392214578),(1000,8412616104406569263134),(1001,1026930674324349033),(1004,85770296336469),(1005,139101174472878),(1009,125357748330601),(1010,8412670170691841892436),(1012,37783101313563761341874224),(1013,12618117933655130808342),(1018,14130714927699797540944),(1019,1080990362527146085),(1024,7969754636150751019143),(1028,125357748035653),(1040,810733705034899477),(1053,1026918033095172228),(1070,117658348167263),(1077,141302345244792),(1079,633901471333153050184327233708),(1080,1035937876733272169),(1081,16710443033),(1084,14020088513049064480837),(1086,37783285803521946683949104),(1087,12618036865012607475737),(1088,9445602264933125587089),(1091,39881464792839526029953464536465604692),(1092,85772108210197),(1093,37782178872765186920652820),(1112,1157562001754161216),(1121,62870636662092569238446216),(1131,1720442135448969310),(1147,954873080286290009),(1149,131956831363177),(1150,1008923978503233625),(1151,4612077878328575647773),(1153,1720443785051881534),(1154,103367511432038939215175702),(1155,15385147562958430838861),(1156,102763306749625409193877524),(1157,210013029818430),(1158,14020088513048594579485),(1159,3416421),(1160,279807698323500494243930701892),(1161,3416445),(1162,14056855885013754445856),(1163,309521886043776935682948923472),(1164,309521886043776935682948923424),(1165,309521885785522518650746675232),(1167,99516071190662),(1168,3383679),(1169,3137917),(1170,108203214782563847118823462),(1172,87421443301508),(1173,1153058409375408281),(1176,309521886228302930912586989648),(1178,106115691282591),(1179,7969862721992052097160),(1180,108203214782563847118823494),(1181,977347095474798616),(1182,977347096280104984),(1183,1724945185656078424),(1184,8301940149613870915732),(1185,869283249036984350),(1186,65287639638491247896166430),(1188,302093036956032015699217678368),(1189,14020088513049064382509),(1192,1153058408301666473),(1194,107598235323379625314820132),(1195,1153040259916300328),(1196,3416405),(1198,2393564522011669832017055712854048),(1199,1044962121573015718),(1200,3514721),(1201,14130642861308592652320),(1202,1040450275608436886),(1203,1720443785052012638),(1204,3449173),(1205,115465033841591145481297942),(1206,1085493417432424617),(1207,1040449724912705683),(1208,869283249036443676),(1209,1153058409979486409),(1210,106115355779241),(1211,8117540287063462060180),(1212,4706043976286440924873786215661721),(1213,3505273228957730586668),(1214,77380144799410671112683673),(1216,7379386762146062336052),(1217,105016045396126),(1218,3023207),(1219,84122639433780),(1220,9445872508951536042172),(1221,8892393620595224207441),(1222,3320765255823988736044),(1223,12886376473),(1224,968384434159108228),(1229,972895730502197383),(1230,8855464059666629992472),(1231,1720439935486115902),(1232,3514709),(1233,9297843613625530097688),(1234,7822144650911939199040),(1235,7895931627206777421888),(1236,8892375584755768656008),(1238,725163654659670032),(1239,3449209),(1240,954862087519248519),(1241,1013431426489106636),(1242,1720439935150547006),(1243,1745020),(1244,77380587593335931865440432),(1245,1153058409979633880),(1246,1616859344019447902),(1247,8560329678483520290951),(1248,4612231011163079114812),(1249,77379554463061318557016224),(1251,968358042658717828),(1252,118207768879236),(1253,7969862734086948462728),(1254,77380144857947019029061768),(1255,8892235973167320187016),(1256,9445872482559699689625),(1257,3121509),(1258,37783396443447944108728380),(1259,208915598639164),(1260,106389051217826614903808017),(1261,1121528813870391512),(1262,208915598770236),(1263,9298113886230101631065),(1264,103065538353158300222816316),(1265,116561655111769),(1267,86321931657350),(1269,16710639641),(1270,7969714102104837128325),(1271,3449175),(1272,3137879),(1273,302091525540489566283062984774),(1274,2109610787560398836092709978243080),(1275,3320765255821304053764),(1276,141303956250688),(1277,76171182140357687318487176),(1278,1724947384947671100),(1279,1589839396126556220),(1280,309521885637926044763861516320),(1281,1153027618150523025),(1282,12618009843965539008582),(1283,2793801),(1284,1032474637598514425730978979908),(1285,109413085282471),(1286,14130642861308592717904),(1288,1013428677844263110),(1289,208915598770268),(1290,102762273731957281459183645),(1292,8412616123095850721344),(1293,37782916796577929780437024),(1294,131956697178221),(1295,102763306790159455443656724),(1296,309521885637935054162676383776),(1297,983092),(1298,1013430327178879174),(1299,3514697),(1300,1153027619291390109),(1301,3136320334185749331972),(1302,106389641527148872540086289),(1303,2039892),(1304,127008023044168),(1305,10200981545),(1306,1040433780048076967),(1307,102762421323925919114084425),(1308,7969754636150751002769),(1309,2039860),(1310,3121493),(1311,309521886043754414385807376404),(1312,124523971592764575579807764),(1315,292182262422707962826025254932),(1317,8458230324885248585012813404741700),(1318,3481969),(1320,812122821652252239999162458182),(1322,9150485846462082768921),(1323,900799097895395409),(1324,102762273731957281459380292),(1325,118210788769887),(1326,106389936675054051691593757),(1327,85768417288277),(1328,86867257270295),(1329,7748182561631967943457841244282924),(1330,2535593380905308300551962612645908),(1331,66497856775239681491239059),(1332,240188780625143531241661005846),(1333,136903761535062),(1334,14020088513050473570349),(1337,9187383865151929393300),(1339,96718234826099057001496593),(1340,106115557081245),(1341,9445746381770133455005),(1342,4095641104608263618604),(1343,37783101282028116576272420),(1345,7969961830870668173448),(1346,13171484235866900856880),(1347,9445818439364976574623),(1349,1720443784515035223),(1350,77380587521266241387438240),(1352,309517654471344368206515503124),(1354,3449189),(1355,77380144799408473029337248),(1356,9445746381770133438623),(1357,35666890756857810613944352),(1359,968361341395042451),(1361,4612231011163213332542),(1362,8302021240249378193558),(1363,103366240018453),(1365,846786653983331405525146026057),(1366,105559559241769),(1367,4612077878329112698909),(1369,1080990368634101844),(1370,968373436358566035),(1372,1139516821416157327),(1373,1135037413527888044),(1374,309520676712115439533501693984),(1375,812120101089506725772176728081),(1376,12544222869320035377220),(1377,12986944727089064615968),(1378,98966247743509),(1379,1720439935150284831),(1380,107599010140684363347304516),(1381,1711436585461653564),(1382,7969961827575153287318),(1383,1711436584052031547),(1384,1711436584052023325),(1385,70125667490469417988456581),(1386,1711436585461653596),(1387,1720442135784071215),(1388,9445818447610508075117),(1389,33853243727977340482420752),(1390,1040453574210543817),(1391,126035128849273411341033549),(1392,13134568226422474448964),(1393,6896269356938044451899889581867012),(1394,141295566585920),(1396,7221379649562506723196548432937037),(1397,940942028867007175288410374204),(1398,12986944727638819995679),(1399,13208413752811003355174),(1400,106114751266832),(1401,1720439936224051259),(1402,33853944789827131569438764),(1404,14056905430107817787460),(1406,1153027619290603581),(1407,70126220906306276918108296),(1408,72846304000439192561197192),(1409,132505782591689),(1410,37782510954696409776357408),(1411,37782510945687009619083295),(1412,222657614962764),(1413,217709812637772),(1414,132504104681649),(1415,7822068058931142991945),(1416,9445602263833278390417),(1417,138544975421525),(1418,448172077617814162800445661257),(1419,8458074323888559693652228924153924),(1420,981902929958609095),(1421,1711436585126035547),(1422,574473094970082794893887996036),(1423,574473094970082798742581878982),(1424,240188780772721990180549165076),(1425,65289669010057028514799751),(1426,102762421323925919113617413),(1427,103366958002694580072947734),(1428,1121528812863561921),(1429,77379554490087314904653984),(1430,37783101313563761341857872),(1431,37783101295548812942344272),(1432,1139534415615606988),(1433,905307647540011140),(1434,7969961824275477561497),(1435,7969898762884168753285),(1436,13872496543862593617993),(1437,69521536635570077278847113),(1439,2535581006341135292622127065735221),(1440,2393564522011669832017055712542742),(1441,206716307046488),(1442,36574359983904018504687648),(1443,1589837196834963544),(1445,13872496543863264706633),(1446,7969961813278951940243),(1447,8486475169636828758163),(1448,7969714103204348756103),(1449,972864940955279495),(1450,1720437186975481918),(1452,2454463747326773872759900983263261),(1453,972865490711117959),(1454,1121527164670107745),(1456,1720443783441211454),(1457,812122821762932697843544301585),(1458,302093036476403157884106948640),(1459,36876406948852789460844624),(1460,28413151358217949831938068),(1463,2190757759251544668354817846444052),(1464,102762421346446116274118676),(1465,13134590746619634556964),(1466,77378373745324965554774164),(1467,7969754636151019479173),(1469,1031427680908943508),(1470,59243416400319521383055493),(1473,7969862721992052097172),(1474,7933005268139210096788),(1476,6235715653377287422097),(1478,122060287959175),(1480,1121523315238314152),(1481,1040453574142976135),(1482,118761685573767),(1483,8560081976655523029127),(1484,7121289985950399856799),(1485,12987449133546267705432),(1486,106389051217826615440695321),(1487,76472860125378542650794137),(1489,968373436022988947),(1490,77379812613877415105822880),(1491,1139534415481462938),(1492,77379554490087314971697305),(1493,1153058409979510953),(1494,1121528813467664553),(1495,33249039131139350811099168),(1496,8486502191785355886792),(1497,8117436686676624883865),(1498,13872496543862459400265),(1499,72846340934460285912645768),(1500,7969898751338826875015),(1501,1693419987324805193),(1504,972861642218995745),(1505,707149264137109638),(1507,1085494515534733448),(1508,309520677191744297348612423712),(1509,309520677191744297348343963680),(1510,10201079861),(1511,9335137998564367016093),(1512,1842018980395655174),(1513,123709689569481),(1514,1080990362527146057),(1516,106389936675054052161806368),(1517,14020088513049064284205),(1518,7859218286896569548936),(1519,106389051217824415410806801),(1521,12027736547755672788998),(1523,812121612837113087063264665670),(1524,846776246755074181),(1525,9445746381771072995481),(1526,14093875484396838723671),(1527,574473094970082794893888102536),(1529,122060220710935),(1530,7121289985950399848601),(1531,5030592243528567645568295047970964),(1532,12986944727638820446288),(1533,1153058409375604949),(1535,7969754636150751002757),(1536,1035953266741813289),(1537,1153027619291398205),(1538,1837521980522930254),(1539,881444743842984925567394422825),(1540,886400735498763035597200875593),(1541,886400735498763035597402202185),(1542,77380144799411771899814089),(1543,126035128930331057606770765),(1544,8301994206003069091976),(1545,2454463747326773863752700923215889),(1546,9445602264933461205152),(1547,1080989268317249641),(1548,85770296369245),(1549,14362288247),(1550,299617156656100326264904810528),(1551,16644751479),(1552,716156463525970052),(1553,5903674260050381176964),(1554,711654512695975969),(1555,1080973868241920017),(1556,13577312602188096593959),(1558,136903762026520),(1559,126459139006569),(1560,191870819483724),(1563,9187383869000824160409),(1564,77379554481079565961142425),(1566,71939646596761015184359593),(1568,113945760035719670531948623),(1569,1783478785128718412),(1571,990909029500002437),(1572,12617969311018800898073),(1573,30830929165428868883472390),(1574,972865490711109768),(1575,2454463750047115234822846666768401),(1576,7969961830871137984659),(1577,812120101642945084477869203524),(1578,5903665252851260653701),(1579,1843368),(1580,70125630574459423940616337),(1581,1711436585126027349),(1582,106390084249006641502658592),(1584,309518561313305554164793163820),(1585,1720443784716410942),(1586,37782990615084370416558153),(1588,7969952812676565639318),(1590,2535603290470768222057908778188873),(1591,999917878961758361),(1592,111225344855152481960271920),(1593,302091525577423590125730455625),(1594,7969714099905612619911),(1595,448172077617814162800781205577),(1596,14093861976346735681615),(1597,1711436585125765173),(1598,1720443784716410974),(1599,106389051190801168849281056),(1601,113945870734198511432958029),(1602,222105711403052),(1605,108203399286036679835312166),(1606,945894393228826604668931784742),(1607,108203214755541699262930991),(1608,14647097629632178044934),(1610,77380144848953015792959657),(1611,945889557783825072385136672847),(1612,14020088513049668362285),(1613,10201538625),(1614,107599010140684363212816420),(1621,13577312604388730724423),(1622,786473),(1624,79172421296209),(1625,1720439935150301243),(1628,99516339626118),(1631,77380144857960215047700649),(1632,1013398437112283152)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2691860,get4 s2691860 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2691860 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd4c32986451061 0x1916265888e86a7 0x27322f8c5ff0be1 0x18e431d886f071e) (w 0x25442ec855704ee 0x5dc0848645104e 0x18e611680b5000a 0x191431c85f11065)) (q (w 0x2d4084817706a6 0x156c2f74109845a 0x1b8426f82d1002e 0x1db43d3874f0ee2) (w 0x16d20bbc32f087a 0x6c453d8327040e 0x19fc0bb883c86a7 0x175413b80bf084a))) (q (q (w 0x9dc33e84b306a6 0x155c223842f0baa 0x22620bbc3750216 0x2dba1a9c22d0b86) (w 0xcbc2ab8553143a 0x226a2adc0bf084a 0xc8c18188550a56 0x75216cc67105b2)) (q (w 0x9045d2852b803e 0x25d453d8327040e 0xb6614181b105b2 0x109416c85551079) (w 0x156c1a9867d0966 0x111c217837502ee 0x155c1168005016a 0x5de17781090216)))) (q (q (q (w 0xb6644780a71129 0x5dc1a9c22d016a 0x1405a83e282ef 0x25643c787671242) (w 0x134421d89a10fe2 0x109408480bf02ee 0x16240bb400585de 0x1600282ef0212)) (q (w 0x227c00285230459 0x119c2328352800b 0x10043124005800a 0xb6c49a8c14816b) (w 0x4260cf857105d2 0x1cd20bbc2fb16a9 0x1954116435384b6 0x112a002c00507c7))) (q (q (w 0x17fc1a889f306e6 0x137419143738ce2 0x14d226ec1991452 0xff455f42d585aa) (w 0x19f4257888e8aab 0x225c2e3889a8ab7 0x223c2e688968b13 0x171e656886c8b6b)) (q (w 0x19f22f7c2e510f5 0x21b22e6c4af0b9a 0x19cc60445f1853e 0x2254254888e8c73) (w 0x194e0f285f08c8b 0x3152341c6551139 0x1814112468780ce 0x2b1c35486a70c0e))))) (q (q (q (q (w 0x1a2e02f811c844b 0x1ffc29a861d0d45 0x1a36229877b0f1a 0x1a6e34182a110d9) (w 0x141c41e844310a9 0xca40db8895084a 0x42613b810913a2 0x7c31a85f303a9)) (q (w 0x1f6c51a861103fa 0x9dc08482e905b6 0x19743df41098506 0x208c34d810905b7) (w 0x4261f1858b0d06 0x2262221c9750401 0x167c46d41098212 0x198443d469b91be))) (q (q (w 0xb6a084c1090d3b 0x28d422142db8d6a 0x42416d86828d47 0x1e3c29a410987c6) (w 0xf8e03886a285b7 0x1a8e3d689211919 0x163c357c65d112d 0x42608486830002)) (q (w 0x161a359c5990001 0xa8c43d405780ae 0x42608486830cc2 0x1b26473859311c9) (w 0x230a084c1091119 0x2a145b9426984d2 0x1b963398aaa8d9b 0x482300c6010c05)))) (q (q (q (w 0x124412346038962 0xb7e09d82de848f 0x259a373c48f1505 0x19cc60546e98cd2) (w 0x1bbe337887c8ddb 0x301a187c58d061d 0x19bc63c46f18b52 0x76e25581da8def)) (q (w 0x28b21f1c5c507c5 0x148463746fb8a1e 0x15c60cf85708a43 0x1a8a1e1c4650785) (w 0x6540a746a38cde 0x1c1e2ca8c72829f 0xdca2bcc46d0af1 0xfc40f843738b2a))) (q (q (w 0xd36238834c83e3 0x202366c58d0d99 0x306c60e40818d3e 0x1c36515873c8d3f) (w 0x1482376c5910dd9 0x6943814521892a 0xdae064836a8e07 0xd32059c1990165)) (q (w 0x167c369434d81de 0x1c46197843c8da7 0x23b238fc5d31255 0x1ea22cec5af0b3a) (w 0x18322d7c88d0b6a 0x5b22dacbe30f7a 0xd241ca416d8266 0x119c45b4349824e)))))) (q (q (q (q (q (w 0x30c41e439588ca 0x1cb6061884a8c1b 0x300443a858f10ed 0x21b42d388968e5f) (w 0x11a43cf81088e6b 0x15bc22541098d06 0x42633081088e7b 0x1d162d2858f1175)) (q (w 0x1d1445c859911c9 0x2f1c01f8c3c8e8b 0x1b223a7c20b0c22 0x1efc00046c98fee) (w 0x22f42c988ba8ea7 0xece1e983b28eb7 0x38e03980e302a9 0x7f400f822303a9))) (q (q (w 0x8f611e820c803f 0x228a3b1c40d0739 0x87c1064769853a 0x10ac34284ba8edb) (w 0x34453344bb8a22 0x1e062d5861e81a3 0x295211fc3a1047d 0x10ac227478588ee)) (q (w 0x3d421647958a22 0xa7444640f58d96 0xca412087da8f2f 0x334007479d864e) (w 0x1ec603889ce8f4b 0x28d431a85f3003d 0xccc4fb401f8b7e 0x81c10483088667)))) (q (q (q (w 0x2234162883c8be7 0x1ed625189508c6b 0x209a3dbc473116d 0x1d6a3dec47708e6) (w 0x165c45d475b97aa 0x22aa2cec59d117a 0x1f0645688a10b2a 0x1f6a3e4c2790401)) (q (w 0x6dc0ed47cb84ce 0x1ede23787b683b7 0x14fa3e6c1831079 0xbc226bc3f509ae) (w 0xbc6190853905ea 0xdce383864906e5 0x3ce21680f301e9 0x21ea07acc3109cd))) (q (q (w 0x16408e442d81be 0x113c01b8c4a80b3 0x2ae419344e78896 0x1ac0d9809b0652) (w 0x394059470784ea 0x1fde153888c81cb 0x214e44d85ab111d 0x1b4638c83570da1)) (q (w 0x22fa43ac5170ebd 0xdca43bc8e108da 0x26d4112487d8a0e 0x18e0318c20844b) (w 0x22162d0832f162d 0x1602307c60f0b01 0xb4451048bd8b82 0x238e0c188c389b2))))) (q (q (q (q (w 0xe8420786170431 0x149c1b84219840e 0x1602207c45d08be 0x2c32293c5831416) (w 0x2a1c54c861785ae 0x9043a648e783de 0xacc0a281388e9b 0xb209cc165015a)) (q (w 0x82411482230156 0x17dc1c4838b001e 0x1a6432e8459171a 0x117405681650272) (w 0x10542a583a3174e 0x1172016c4eb0a8e 0x42446c8ba702ca 0x1954275854b0dea))) (q (q (w 0x20a415388a28157 0x20aa09cc1090cbe 0x59422e88a5054e 0x68405581390982) (w 0x2ae275854b034a 0x424330829d1105 0xb44d34139805a 0x516275854b0a5a)) (q (w 0x21ea0b2c2a31105 0x514330822380f2 0xdfa09cc1090272 0x289c3cf88a11432) (w 0x19a43f186770fbe 0xd2c330888f08fe 0x19745cf83ed08b2 0x224c09c84eb0a8e)))) (q (q (q (w 0x2b408341398212 0x5165d3845d171a 0x4e408480ab1056 0x2ae05581448453) (w 0x424330822902ca 0x2ac44941398272 0xb446c40ab8212 0xb609c81090caa)) (q (w 0x23640a2c43718ad 0x2ec44ed889c82cb 0x6d4016841f02ca 0xe9408481390156) (w 0x13ac2a3854b0746 0x2ae32f8890805b 0xa8c414402d805a 0x5961af84588273))) (q (q (w 0x2b82114c90f15c1 0x12440b242b3865e 0x147c59541658a3e 0x7403e43898922) (w 0x1c1c3ce80950826 0x274409382e90fb6 0x9d40358329064e 0xe9a03ec1b70d6e)) (q (w 0x4541b88095954a 0x197c05e801f1362 0x82c1038661092a 0xc9c12489d10e9a) (w 0x6dc62b86b704be 0x107c5988c38803f 0x315c24a807d003e 0x1d441c0401f8d6e))))))) (q (q (q (q (q (q (w 0x2244404866908fe 0x160c2c5889d111e 0x117c59d834b0cba 0x3a407d8c4d0096) (w 0x13d461c83ed0cbe 0x12543308655003e 0xc9c12489d10e9a 0x6dc62b86b704be)) (q (w 0x4845ad89c6803f 0x7e0db8495003e 0x1d3400f801d17fd 0x12540db86b704be) (w 0x146c016401d98ae 0x12543ed83b8803f 0x741d381b70d6e 0x7624a86b7003e))) (q (q (w 0x6dc2a783dd08b1 0x1adc24a801d0a3e 0xb6334889c803b 0x125400f8a8d074d) (w 0x1adc0db801d0712 0x11ac26f8a46803b 0x142c30286a8803f 0x1f62ca8c528097)) (q (w 0x1b40338c21100d 0x2164031880e817b 0x49c0908b5b017a 0x2f6174893480c7) (w 0x224c08ac1091121 0xe061fc85e085d3 0x25a162c2c5012d 0x11b443e4389858e)))) (q (q (q (w 0x6c453c83228717 0x107e14d88288773 0x10ae21585110dc9 0x2312275c4931759) (w 0x26a227ac1090cbe 0xec4003454f8baa 0x14663c48518800f 0x32421e8c3d11319)) (q (w 0x1aec38f45e1816e 0x19864ea843a8bef 0xb6a34cc93f0dd1 0x1bd61fd84d1110a) (w 0xd662bb83590ae9 0x29a2bac4c71635 0x1c1e62b80a78d7a 0x17fc33f816f0c41))) (q (q (w 0x152a0b7c5df0b1a 0x124c22c471f89d2 0x1bd623c86f48ea3 0x18521bbc3770ac5) (w 0x9162c38581048a 0x1e261fd8595165d 0x1dce19187730651 0x100e1fd88850805)) (q (w 0x1c442b4829315d5 0xcbc4ac890f1226 0xb4c008898c8ad3 0x1e7627084cd0582) (w 0x2e323cfc51f1719 0x281c03e487d8a36 0x1f621284670872 0x1c6c1ad82d30d21))))) (q (q (q (q (w 0x192432383d49107 0x31043ce845687ab 0x244c2ef867f1426 0x29343ea89210fae) (w 0xf54347479d8fba 0x23ce26f8b14910b 0xd862e08361163d 0xa5432586510cf1)) (q (w 0x11941e646518dbe 0x243c4aa8438879b 0x16c4df467992b2 0xfd426a853e80b7) (w 0x183e1b3860e8dbf 0x137247ac52508b9 0x115a00aca29002a 0xf9c22c464b8c96))) (q (q (w 0x13c418b43e78b02 0x160626c8c12862f 0x2ffa1b5c19506d5 0x61c2c048f9804e) (w 0x240628d845c8b03 0x1b843f7864b0529 0x177c5b987ab0f4e 0x7fc5ca85088c97)) (q (w 0xe7420689fa8a13 0x315a117c343045e 0x1c623d5c12500ba 0x141c58247199612) (w 0xe841ef8360923b 0x1bba1efc8bd048a 0x318a25ec16f097a 0xae417a86911246)))) (q (q (q (w 0x12f41278329064e 0x47a25ec67f0bbe 0x92c046469181aa 0x92e1588308811b) (w 0x108a184c3d518d9 0x92410643d5861e 0x2c2c34288d6917b 0x1a163a1873b0e2a)) (q (w 0x3a3a1c0ff0249 0x13ac62b49278206 0x18ec11388bc9257 0x24e2113c2b10c7a) (w 0x1fb43d68a9506ee 0x2d721bbc5530fce 0x163457048bd8b76 0x13442128b20925b))) (q (q (w 0x13444ff8534925f 0x24fe24b89509267 0x24841acc68506b1 0x1aec5d546858f5a) (w 0xb9c308886e928f 0x99c53c494d94f2 0x28a40cc894f950e 0x25563268af892a7)) (q (w 0x2322c0c4850b01 0xd6c3dd408d87d2 0xaf4347894b040a 0x1aa433783d90472) (w 0x244c49081631206 0x1e643c7878d0e02 0x19fc28782fb0a76 0x8e624d8c6e840b)))))) (q (q (q (q (q (w 0x276215ec9e10cc1 0x3fc49b43d98802 0xc9613d832487d3 0x183a29dc32d14b1) (w 0xcc1ae45b38b66 0x14d2019c37f070e 0x1ba21aec50b07de 0x244c490868f01ee)) (q (w 0x27043eb87d50556 0x19a433f86771546 0x183e30a858481ef 0xd3230ac36d08bd) (w 0x1f1a1a6c4d1084a 0x9ec04e42298452 0x261430f46618366 0x4de09b8a9e8c3f))) (q (q (w 0xc023ccc50f1739 0x8dc659898d0596 0x1cc433f86a712ce 0x2fcc08842cb8e52) (w 0xc061f7850c8223 0x2baa286c67f1185 0x1882394c90f1226 0x8a62ff858d0452)) (q (w 0xd12398c19f17ed 0x1c42012c0250782 0x256419785df0dae 0x171458e4345921e) (w 0x8f21e0c07106c6 0x5a210dc2b10436 0x5a60cb82650606 0x1f2211ec1890599)))) (q (q (q (w 0x193401a426580d6 0x1eb4229844d0896 0x1ef424488b4859b 0x20aa181c78511b2) (w 0x1a02225c8290212 0x382340c4270992 0x3f402c40e18556 0x284c1d78be680b3)) (q (w 0x289c3eb8913000e 0x1e33486770fbe 0x1b5e5b0823712cd 0x8e23c2c7b710ed) (w 0x42c18142398a4a 0xab60cf82ac8607 0x9920edc6bf03b5 0x167c33b42658baa))) (q (q (w 0xf9e1b383e68f6f 0x89a201c4790805 0x11e429d421b8436 0x14ee35f88e6844f) (w 0x24ba1b0c3a106c1 0xcbc33c47bb88ca 0x1d3e103874e8cf3 0x8ba1bbc59106ed)) (q (w 0x167c3ce422f80d2 0x8160bf82048b23 0x1e7603884ab0735 0x1ef643d81c90fc5) (w 0x315c0d081d90501 0x19943f141d98956 0xa2a3e4c29d10f6 0x227c43d801303b2))))) (q (q (q (q (w 0x42462b87c9053a 0x163c43040138002 0x4c64d41d990c6 0x284c49186e88027) (w 0x325465f85dd0bfa 0x207c41384df0a2e 0x9dc38185a5103a 0x267441780cf0d7e)) (q (w 0x199408488370002 0xa2e0098c57104a 0x21545308517003d 0x33c381883d1112) (w 0x227c000866d0f7e 0xa2c3328c570212 0x7e111828b0fee 0x1efa009c0131119))) (q (q (w 0x33e3f18c5703b6 0x88e0e2897912d9 0xa2e44785991131 0x1044111820d0e9e) (w 0xca410d82b10816 0x6dc35f8277064e 0x214c0678c570b16 0x82c203860e8447)) (q (w 0x11c221879d11f6 0x8bc626800f008a 0x76c03884ab0e8e 0x4c0db80cf0446) (w 0x10bc2238c57003e 0x4e000858b0212 0x18dc2c1823b0a4d 0x11639e8966803f)))) (q (q (q (w 0xd6c44184e31425 0x1c4c3c1839f0cfe 0x4344f7844e808f 0x17fc46b89490ff6) (w 0x33e23885070ce2 0x22920edc3f518fd 0x82e45788a30026 0x1f0a111c0db17fd)) (q (w 0x29f411b861b079e 0x8be55186e90a6a 0x3a11dc187101d 0x16dc4af43cf8202) (w 0x29e403a815287eb 0x184a0a9c305126a 0xda40b883eb0492 0x37c5ee4105820a))) (q (q (w 0x8dc2bd40df80da 0x6540b641718466 0x8ce28e871e82db 0xc1621284670e21) (w 0x1a421b4c1b51471 0x270c5db43eb80ce 0x110e1b18c58880f 0x4c202cc19d00b1)) (q (w 0x110421d84270852 0x40424c8bb88263 0x132426d84048853 0xd262e48348880b) (w 0x49a19dc76b0675 0x84c4ee444f81b2 0x84e489890f0bd6 0x14e44e0813d01ed)))))))) (q (q (q (q (q (q (q (w 0x25844d784c70976 0x3de283846f0fbe 0x14fa09ec5070dad 0x18e225dc40102fa) (w 0x1c4c19c451d8c02 0x149e3388c968673 0x49419f8c4d04f9 0x15ee51e8ad484fb)) (q (w 0xbec0bf850f16c9 0x22144e982b28b33 0x13fc1a584588567 0x13ea2dbc6f50806) (w 0x48a27dc3a1074a 0x316a129ca7304a6 0x17263dc839f0bda 0x2ce22f5cc9914c5))) (q (q (w 0x1a3a2f6c66b08fe 0xebe26a8535075e 0x11822e4c71b0b91 0x1f7c5138a510696) (w 0xf601e81e28c03 0xc9a0f1cc4d001d 0x183e35d83230c2e 0x21ea309c6e310f5)) (q (w 0xec443c46178cca 0x21f43cf83a68c73 0x1a4626988ce8ccb 0xf5c4c681ed15e9) (w 0x4c20f6c9030d4a 0x186c16d43d786ba 0x134421d8a3f12b2 0x19b4239867685b7)))) (q (q (q (w 0x185608086148c37 0x2802273cc9709cd 0x25641688a150c92 0x1b8e268853f0f1e) (w 0x2d42374c94f1451 0x1c46610870380be 0x1c4e44785f71135 0x1db238fc4d10875)) (q (w 0xe3c4e7854f0482 0xc9c19482b10436 0x174c35d827712a2 0xac6314863a8483) (w 0x226c51d82410be1 0x9063898823111e 0xe3e05f846b16d1 0x224428380bf0f75))) (q (q (w 0xb660b9889305b2 0xb622a7c5070f75 0xb6635d893f0f6a 0x1aec3da893f05d1) (w 0x17c412082d9113e 0xdc39342d9911e 0x2d9416782bf046e 0x2f2c5a080b7018a)) (q (w 0x19c4176867f123a 0x134421285070a9e 0x20ac225889f059f 0x20a42318497127a) (w 0x1aec33a89731652 0x5cc38982d9104e 0x226c120ca3b0482 0xfac599811e85b3))))) (q (q (q (q (w 0xfae2788976823f 0x71c39882ad1841 0x126459a444b852e 0x32c07d8b848be3) (w 0x1c9e23d8b588c53 0x862de83630041 0x1cf6336866b11a9 0x1d1e42280131085)) (q (w 0xaf21f5c49d07d5 0x143c481449d85a2 0x1e0e51e80e68edb 0x564340479f942a) (w 0x32cc29c83af045e 0x248433f850f1546 0x85c3ef89610faa 0x19dc3eb89131426))) (q (q (w 0x566268847b0cd2 0x2632063c4d9018d 0xebc11747b598f6 0x244c49089611426) (w 0x1f5c3ea87df01ee 0x270433b82d30582 0x136433f866908de 0x7360e68be881ef)) (q (w 0x8be55185591381 0x156626884d91085 0x318227ac4f511a1 0x248454547b989aa) (w 0x20ae28788548f93 0x2116251849705d1 0x287a431c7f91515 0x14e243bc471017e)))) (q (q (q (w 0x1a3448246ab8d56 0x19c433f800509a2 0x344007468d8a0e 0x14ac13040d181c6) (w 0x3441738a7903ba 0x170c361827500b6 0x1964346889080b7 0x227c44a84631136)) (q (w 0x13442bd8b7081a3 0x126c448888f158a 0x344449848d092e 0x225444d8657112e) (w 0xc22068c65b113e 0x224a071c5df0b42 0x196424d8891000a 0x9842d0888e84c3))) (q (q (w 0x196c4c78823095e 0x98632b88971136 0xb9e268842501c5 0x126c448888f1126) (w 0xc262318659095e 0x6340f8833313e9 0x66402d880b00a2 0x131c26a883d01ca)) (q (w 0x141c48b84c309b2 0x3c4259875d0cfe 0x118c22380ed14c2 0x208c13080d10bbe) (w 0xdd42e1889f0612 0xfec32b88970b42 0x296a028c8951136 0x224420186f50696)))))) (q (q (q (q (q (w 0x225c0288893091a 0x226c44a889f0cae 0x28fa028c0d101d6 0x134433f8a1b021a) (w 0x224444984250a0e 0x14444784a3092e 0x177c06883091046 0x226c32b8897113e)) (q (w 0x14632a889508c6 0x5e00b8a7b1079 0x224444985a10009 0x14b424f84930c8a) (w 0x226c32b889700a2 0x16dc518824480a3 0x2484545889307ce 0x13442fe8ad50fce))) (q (q (w 0x196444a8b5d1122 0x19542b0889f0d7a 0x226c32b88970b86 0x1b0c265405b80a2) (w 0x196c43d829b1046 0x34632a805b111a 0x39632a85b7113d 0x223c2d080051126)) (q (w 0x226c32b889701a2 0x346517889500a2 0x2b1440484810879 0x27ac446410d911e) (w 0x8d20f8c05b031b 0x188c40586a1030a 0x137c12783ed082e 0xa441e8c37073a)))) (q (q (q (w 0x250413e8455004e 0xa040d080eb1252 0x248452681e910aa 0x10943f387ef08a6) (w 0xb1c4498acb0ce2 0xf7c43d834b06c6 0x196432d80711122 0x227c2ef81f11046)) (q (w 0x195c44b85c30caa 0x16c44680511136 0x2ddc41e402981a2 0x2a440ef800f09be) (w 0x6d405881ff189a 0x208a0f8c36900d6 0x193440581f1021a 0x2a54526856307fe))) (q (q (w 0x6ec3f687ef12d2 0xb1c53f88091596 0x227c43d88910bbe 0x170c32a865b0cb2) (w 0x195c44b888f0b42 0x16c44680d10052 0x1542014c89b00a2 0x1d2c5b140518826)) (q (w 0xa4439886c80b7 0x6f4395886281a3 0x196c5ae887b0bfa 0x1194071888f0b82) (w 0x227c21285a309a2 0x171c32b88970212 0x43644d802910da 0x2f0a0f8c02918ad))))) (q (q (q (q (w 0x8d609381250202 0x223c0f880e51129 0x4344498b910936 0x226c01480d11046) (w 0xa65178657112e 0x227a068c7f51515 0x39615c82e5160e 0x1432086c47905a9)) (q (w 0xb6c3e441f1830e 0x119443b80bf0ece 0x98633f8507084a 0xa2140c415080d) (w 0x202a16ac89503ce 0x86c41e841b0302 0x5cc1938329129a 0x4a426f81408303))) (q (q (w 0xe9c53d84c1107a 0x10442a185410e9e 0x5a094c2770816 0x18ec31e86110bba) (w 0x15146018128802f 0x263c13b8181002e 0x109418287710dfe 0x13ac44f88930cfe)) (q (w 0x194c436865513b6 0x195c44b887b158a 0xb5444784810216 0x16ec35c86591122) (w 0x5e32d88950052 0x225400b81451045 0x26ec01440178052 0x248416e86328253)))) (q (q (q (w 0x10e463687670bba 0xdd44f184250ce2 0x19fc448832f09a2 0x126c43988228283) (w 0xfb408641819126 0x60421285070282 0x225c01485bb0252 0x5c44884d10cae)) (q (w 0x196c14c887a821b 0xa408686bb111a 0x29ac093410d8cb2 0x1ac0ce84250162) (w 0x25a44058a370882 0x21543c787ed0336 0xb1c1c487370d26 0x28ec19784d10cfe))) (q (q (w 0x1964448837513c6 0x13e4392883c8253 0x126c43d86111126 0x158413b865b117a) (w 0x19fc094888d0d76 0xa441186591122 0x21b432b8897002e 0xae426e4129821a)) (q (w 0x39c3498855107a 0x26843c787f10f32 0xcbc05f844112b2 0x21ec448867f09a2) (w 0xa435d865b0cb2 0x4344368657112e 0x43600b8129090e 0x43444689eb0251))))))) (q (q (q (q (q (q (w 0x4a611e883c821b 0x21541f680eb0409 0xe8c2928b1f12ca 0x22442688363096e) (w 0x117c01d89268283 0x2c0401083610a52 0x16ec32b81411606 0xb6444680170a5a)) (q (w 0x224c24b83630c32 0x1964014810d111e 0x224c24b836308b2 0x17aa010c10d111e) (w 0x114c49087f1192e 0x119421c87671342 0x141c33f84d1084a 0xcac517803b8ce2))) (q (q (w 0x195c44b856d0726 0xb6444680211606 0x5c086888f0c32 0x28ba0a0c0290b76) (w 0x22340a0834b0622 0x5c010861905b2 0xeca0a0c029021a 0xcdc5e580ed01e2)) (q (w 0xc4401d818f1682 0x224441184d1084a 0x223c23184a3095e 0x19c428382d9111a) (w 0x114c49084e681db 0x2c7c1f68bf90f1a 0x119401d834b066a 0x224426884250622)))) (q (q (q (w 0x19c4283888f112e 0x50425b83a30cb2 0x225c2dd856d01da 0x43416c888d0cae) (w 0x8400b80290c32 0x9f45f740178d8e 0x1094232871e8043 0xa22014c109113e)) (q (w 0xee2ef890f1226 0x1ed2076cc210241 0x157454840f194da 0x1f9c37087cf052a) (w 0x30c16886930fe6 0x10d42b4410d89be 0x16842ef803b068a 0x5064e98ad48077))) (q (q (w 0x6062ef832f0e51 0x21ea0cdc3cf08b9 0x3ec22e42058cce 0x19e43a5419b8336) (w 0x3fc566421b8aaa 0x2d4c37580ec8513 0xae439b40ed833a 0x247214ac4d11496)) (q (w 0x6bc02842d588e2 0x2b544aa80e280a3 0x32ac1bf40e38bbe 0x6be3e3874b07e2) (w 0xd1464e82b9154d 0x1684197890f0302 0x229c24988a485b7 0xcbc2d080e285bb))))) (q (q (q (q (w 0xb96613881881c7 0xc160cc86bb0dd1 0xce2184c2751621 0x248c565401b8036) (w 0x223219acc7d0667 0x12f219bc88f014e 0x244219cc6bd036e 0x1e741cc83ed0656)) (q (w 0x16341ea834b00e2 0x148c2ff85530bbe 0x223c44f84a90bb2 0xda600b889886c3) (w 0xcdc32a882306c2 0x12d45d68832866f 0xcde44784a9066e 0xd862a9858d167d))) (q (q (w 0x244c5b9828d08ad 0xd2c21187af121e 0x229432d887b08b2 0x19fc2ef858d000a) (w 0x29c45680171156 0xeb444f84a9175a 0x29c0c68336851b 0x248402240a7911e)) (q (w 0x1a12022c66f08a6 0x1dac49887e707f2 0x19bc2ff85df0b1a 0x1bdc0c6c67f0aa6) (w 0x984520892106d2 0xb6433f84d10bbe 0x1ac444f847d017e 0x22344a880a7112a)))) (q (q (q (w 0x187c1ac437f9476 0x1bdc0c684d50a5e 0x16342a9866f18fa 0x3c20c6c5df0cfe) (w 0xe043108cab0462 0x1e8c52685750846 0x1fe43fd87fd1226 0x231432d887b031a)) (q (w 0x23242c6866f014e 0xd662ef867f002e 0x24b45b985750035 0xfe41f9890f1226) (w 0xd6454580d10ff2 0x2314467858d0bbe 0x5c1bf88c91566 0x1ac459482d9014e))) (q (q (w 0x15f200dc88d12a2 0x134423e8425019e 0x6c44b40cf8cfe 0x9f458e401b8cae) (w 0x2124284817311f2 0x218428786db1796 0x176432d83e910f6 0x254435888eb00e2)) (q (w 0x34600b88e50cde 0x141c2be80b104a5 0x1c406888d3084a 0x254435888eb09a2) (w 0x5c47285ff0cde 0x6a40108a7281a3 0x1fe448980e71092 0x21ec430850f18fa)))))) (q (q (q (q (q (w 0x1194469865b07d2 0x23ac472807101a2 0x1ac42ec8017105e 0x2dcc44c402192a2) (w 0x5c03885090376 0x177c34787ed152a 0x632068c5d90cfe 0x94e418818d8bfe)) (q (w 0x94c068818d11a9 0x1a3c3f38921002e 0x34633f82d90bbe 0x2a2c5fc861d0009) (w 0x24844b080d108ca 0x134434787e70fe2 0x227c16c867f0bbe 0x1ac416c86570042))) (q (q (w 0x1600d888d12a2 0x243c1ce832b1259 0x31f45b387f907da 0x862ef867f0b1a) (w 0x7fc12781d70e65 0x34603885d9186e 0x93c3d686f30401 0x6ec5b986cd0f42)) (q (w 0x16342ef807101a2 0x236c416866f0bfe 0x176400b88dd1162 0xd64283802081a3) (w 0x231c467882900e2 0x34400288c91566 0x2ca44a886b10036 0x5c32b888d05b2)))) (q (q (q (w 0x1b32002c5d9014e 0x6e12b85e3037e 0x109423284d10871 0x19f432b85da8043) (w 0x50c44f40a7802e 0x13dc02840d18212 0x4ae1a0812a80a3 0x21ea0a1c21d039d)) (q (w 0x283463e41bf85c6 0x8762c68ac8839f 0x6360c6892315a9 0x2e0a129c6491291) (w 0x5644e0425781fe 0xa220acc47b09a2 0x1a044c6427d86be 0xc9c3e583228513))) (q (q (w 0x35e06b887a85c7 0x39a113c959044d 0x18921accc7d1246 0x54a1bfc60715ae) (w 0x24d4138809902ce 0x18e41fb83868133 0x59e080848a82a7 0x21ea0e1c1c310f5)) (q (w 0xb8443d427185ae 0xa5e14b887a85af 0x21ea074c28301d1 0x36c43d40cb8196) (w 0x71e0e3887a81b7 0x21ea0e4c1c910f5 0xa0c0ea41d183a2 0xb864e5887a83ab))))) (q (q (q (q (w 0x21ea0f7c1ef10f5 0xa0c17943819102 0xe1e55a887a85e7 0x21ea0d1c1a310f5) (w 0x2dec43d4393966e 0xe8e5ba887a873b 0x21ea1d6cba310f5 0x2ecc43d43b3923e)) (q (w 0xf7e5a6887a87ab 0x21ea1f3c6eb10f5 0x34c43d43f1962a 0xfce14189b081a7) (w 0x21ea201cc7710f5 0xa0c41044078da6 0x104e3aa887a8507 0x21ea059c0b310f5))) (q (q (w 0x7d443d42c98592 0x105e29d887a83eb 0x21ea20dccb910f5 0x88c43d40df81be) (w 0x10d65f4887a8447 0x21ea21cc8f310f5 0x17c443d443d8896 0x1156307887a8897)) (q (w 0x21ea0e6c1cd10f5 0x39443d44578c52 0x3b6076887a81cb 0x21ea14ac29510f5) (w 0x5c46442db85b6 0xd241cd4459919a 0x6dc20a86bf12fa 0x894574810e8693)))) (q (q (q (w 0x1f5c48789590b3e 0x181435386471216 0x1f5449086a90c0e 0x316c00880f0821f) (w 0x244c33f85df1882 0x29343ea89210fae 0x137c24e40118fba 0x167c4838010844b)) (q (w 0xaf626f82bc8023 0x2bfa23ec6690d31 0x18fc64544878922 0x123628386a28917) (w 0x127626c891501cd 0x117a251c6490479 0x227225ac3651646 0x311c3d244c780f2))) (q (q (w 0x132c03c82048997 0x1244206833d096a 0xcf632c889d07d6 0xfae4808b1908bd) (w 0x41e2488665020e 0xd9424882210129 0x41e19e8106812b 0xcf424880a907d5)) (q (w 0x34e1de80d28153 0x41c0698659098d 0x40404a40a98152 0xcf462380cd001e) (w 0x1d9422240958152 0x124419e80950cca 0x117405684c0812b 0x59404a83a70a36))))))))) (q (q (q (q (q (q (q (q (w 0x87204ac491067a 0x225c44d889f0282 0xe9c58c8a108153 0x25427884e90922) (w 0x1c441d98120812b 0x2b60cf83930e06 0x112c4d285590319 0x111c18583751196)) (q (w 0x231c24c807105c2 0x3c1b28b1c81a7 0x175c1018107838e 0x1c422b80d304ee) (w 0x197c17440d38932 0x59644f84470283 0xf9a10ec109113d 0x119c1b941b5836a))) (q (q (w 0xb86168890c8443 0x24ca19ec747109d 0x5e45764373851e 0xf9e35a82e2877b) (w 0x1ad417180bd150d 0xb8e1998c62817b 0xace2ca85df0565 0x634199c4d10f11)) (q (w 0x35c09343eb89a2 0x6960d28416881b 0x105e41e82d1113d 0x25aa222ca611125) (w 0x2f2222ec4531242 0x25aa25ac5070bfe 0x130649084530a0e 0x2b1a07bc50701ed)))) (q (q (q (w 0x258c0bb44c78a1e 0xe601c830682ef 0xdc2265c3fb0f01 0xdc62498a2510fa) (w 0x19bc1bf8c290915 0x1f5449087ad0bfe 0x8721bfc7dd149a 0xe941b8448b91fe)) (q (w 0x17840984371802e 0x13762f9832089ab 0x2e605c82831051 0xa5a141c6170fc9) (w 0x26f421144e7838e 0x13ae2398bb489d3 0x13c628784851545 0x207448984df15a9))) (q (q (w 0x12f463181b10ff2 0x1426589889089f3 0x146e2ac869110a1 0x227a292ca5f1121) (w 0x61c37145299426 0x10040c3853e8a57 0x224400988928803 0x6dc5ff453b912a)) (q (w 0x94c5904541892a 0x150e101886c84a7 0x315a2a2cb0d064d 0x224c06d88950a82) (w 0x6dc1ef800e8a83 0x6fc14b4551892a 0x15042a888948aab 0x99c19445419126))))) (q (q (q (q (w 0x12543d542678d7e 0x15040808895036e 0x35c2aa45419126 0x155630b877e8aa3) (w 0x1cba2aec96f001d 0x19c02f855d0c2e 0x223a2aac86d0aaa 0x185c44b45618b62)) (q (w 0x224433484030ad3 0x3a2bdc88f040a 0x56442a45a38196 0x15542d182570b77) (w 0x19c10284991122 0x1504449857b00be 0x19e16b81cc80bf 0x185c448873502b1))) (q (q (w 0x12641f48855040a 0x73602f85411126 0x190c335871f1191 0x1e444ac89af0cee) (w 0x158433b45558f1e 0x25644d7843b0c86 0xf5a2bdc78f0f22 0xbc5a187d712b2)) (q (w 0x35c21685590162 0x15841d9888f0a82 0x23dc06b85590af6 0x22442a080b1085a) (w 0xece0e6886d085a 0x22421ebc2f509e1 0x2c3c25f457b840a 0xb922d1c1730366)))) (q (q (q (w 0xfec44d42e594ae 0x67c2b245c1911e 0x170e0ac88588acb 0x15ec2b085650b75) (w 0x224c02f81cd0766 0xef202fc86d0a82 0x11ec424886109a6 0x21641de8840839b)) (q (w 0x7460e884348767 0x17c21ac69d113d 0x15562aa853880bf 0x34e23d80d31191) (w 0x116c36484ff0aaa 0x8144c886170782 0x36c08981230162 0x1c424c845702e6))) (q (q (w 0x26a430b81068227 0x115c24c80710bae 0x162c2ac89c0820f 0x139c4d485510572) (w 0x81447b80db038e 0x2b441698a7c8783 0x2394213832d0aee 0x10ec22086951092)) (q (w 0x1f5c489895907e2 0x109e33b87d50f5a 0x17a43058719045d 0x284c56882d315de) (w 0x210c46388c90b46 0x244c3ea87ad084e 0x109e2ac86770fae 0x1bdc01787211455)))))) (q (q (q (q (q (w 0x10ec220867f15be 0x260445c88bb001e 0xa5c05880cb084e 0x256449089c10572) (w 0x19a433b87d70faa 0x7ec2df85cb03ae 0xf0447b82771352 0x8142ac8893020e)) (q (w 0x7320ebc54100be 0x2fd41d9889107e2 0x1f7c4b089c10572 0x7362ac88f70cee) (w 0x75c0e181c90cd2 0x224c102810704ee 0x80a0ebc54100be 0x9dc0eb858b0f7a))) (q (q (w 0x17c1028893020e 0x6a44e4811c83af 0x41c1e081d701ae 0x224c02f8541040a) (w 0x143c17841d7886a 0x160440341fb81ca 0x7ec3e888591072 0xeb20fdc6690cfe)) (q (w 0x45c08d800f07c2 0x19402e852d033e 0x7342728744822f 0xc7c0e181f9056a) (w 0x8140838277052e 0x46e0658617075a 0xb5c0e680e50fa1 0x41c47b82770236)))) (q (q (q (w 0x19a430b8117040a 0x17ec1e3815481cb 0x12fc1f686371576 0x139412487450cd2) (w 0xc7c0e181f9041a 0x3940df8551026a 0x3c06583ad0c2e 0x81408388f704ee)) (q (w 0x75c08b806500ba 0x227c2a0889300be 0x2ce06b80b281cb 0x46c16b87e30399) (w 0x81408382770c2e 0x2cc334889f022e 0x224c2a080e5001e 0x17c0eb806500ba))) (q (q (w 0x21240c3841281cb 0xfc411d884082ab 0xb5c0e687e502aa 0x19a400786170236) (w 0x81408382770166 0x45c035806500ba 0x5562e188b28237 0x5542dd84f110b5)) (q (w 0x7e427282f50e8a 0x154409a831f0386 0x30941d68617037e 0x227c072811b001e) (w 0x174102810704ee 0x75c08b806b00ca 0x1a74449854100be 0x216c1eb831e81cb))))) (q (q (q (q (w 0x6a405982831166 0x227c28d84d1037e 0x9dc08380e50d3a 0x150402f82051126) (w 0x6a41d183d48167 0x1b0428d80d7037e 0x2102072c4c30a5a 0x392083c8b309a6)) (q (w 0x39633a82050d3a 0x45e27383cf1709 0x46e4658ab306f1 0x46c1f8815910c1) (w 0x7dc02b41358cd2 0x12fc612855103e6 0x97c13a80e50cd2 0x1b044ba82710ae2))) (q (q (w 0x15e33a852d0d3a 0x15c33486dd0269 0xb942b88c1702aa 0x25d413a82710c2e) (w 0x19d436080e5049e 0x81447b869d113e 0x6cc0fd40578a5a 0x15c419481730352)) (q (w 0x23dc60b89c10572 0x39402b8617040a 0x227c33a852d0d82 0x34c4e040578d3a) (w 0xb5c13883e30d92 0x185c08981170572 0x227c02b84570896 0x81405980e50d3a)))) (q (q (q (w 0x15e2a0889300be 0x288a02fc683113d 0xcbc10d405780ae 0x31d2059c5a908f2) (w 0x8410e40d38366 0x44e075890481cb 0x5741e982370511 0x219c3c7821705fa)) (q (w 0x2d044ae891d1236 0x317450d8b651292 0x10942688173033e 0x141c33f867108ca) (w 0x8dc36887c2822f 0x177c10b82ab07a6 0x2d944a4895d123a 0x119421284d11436))) (q (q (w 0x3a09ac5070cfe 0x119448e41558726 0x3f607e868a82bb 0x111c0078b5b0962) (w 0x11bc2838aa2839b 0x67c10281cc83af 0x81421e41cd80ae 0x180a0f9c057088e)) (q (w 0x23120fbc20501f2 0xbd4397800103ae 0xe341c8831f03c2 0x185c08e81211076) (w 0x1a7407c81f7113e 0x67c0e6800d040a 0x7cc14b8057088e 0x231407b8842801b))))))) (q (q (q (q (q (q (w 0x7c15b872f0002 0x18c4317862b0c5a 0x1a7444f86c1161a 0x67c19180570616) (w 0x74449a8bf5040a 0x22740f9800d00ce 0x7e0608134801b 0x231c465851b080d)) (q (w 0x23f43368753118a 0x12ec4054067888e 0x2aa07bc89510aa 0x4d644f8057043a) (w 0x19a0e6c3691139 0x4d43448a23040a 0x1ea033c61700ae 0x8c0e983c50612))) (q (q (w 0xe8c10483d5029a 0x6a414b86170ee6 0x8c51d86c08047 0x14ea011c69d00ce) (w 0x15c44e852d088e 0x8c033ca3b040a 0x3f425781548047 0x22443f1800080f7)) (q (w 0x15c1028617113a 0x45c47440fd9476 0x2fda08bc8e1119a 0x1fec0b989ef0226) (w 0x19fc22386a7157a 0x7c4b8411389a2 0x764121800f013e 0x153c4338861045a)))) (q (q (q (w 0x1f0a00fc05702e6 0x85c15583d30ade 0x7c17f81170d3e 0x286c5e5815d05da) (w 0x44c17a831f02e6 0x814448842509a2 0x18641ce84e704ee 0x15c223885d0ce2)) (q (w 0x3f42fb800d112a 0x1143e1401f8046 0x1e3415583d30002 0xbb444e8217046e) (w 0x286c5e58c5d02ba 0x13442128173157a 0x1c5c06086ca813f 0x8dc15580e1006e))) (q (q (w 0xbb45a080a1042e 0x153c50d8bcb02ba 0x3062688425157a 0x185c41d800b0d0d) (w 0x15c223827b184a 0x4fc01b86c48017 0x24142bf80a10032 0x27bc01480210d26)) (q (w 0x1fe43fd89591226 0x2c18f82f50d4e 0xc2c268809f0182 0x17dc30c80570216) (w 0xa5c00f857b0cfe 0x3444a885d0ce2 0x111c01180fd0bee 0x11bc44e400b80ae))))) (q (q (q (q (w 0x22542fb8057001b 0x10d401180fd0016 0x5d4409400b80ce 0x66612885f108e) (w 0x19fc28389ff07b1 0x7e42188110ab2 0x6fc15c8057040a 0x8e44a85ef113e)) (q (w 0x225204fc5ad0001 0x32c449940a180ce 0x284232867f0a0e 0x227c15c80570046) (w 0x8e00580670bde 0x217433f89fd16c1 0x3f644a844709a2 0x1b43c286591165))) (q (q (w 0x44e231846d024e 0x15ea08bcaa31139 0x68c1c082f501fa 0xae402b80230366) (w 0x19c00585ef113e 0x99425881268047 0x111c3d8820500d6 0x227209ac1b300ae)) (q (w 0x37c44781170b62 0x4d443688910cb2 0x225417a885d0226 0x68c1c0874d1136) (w 0x227c02b84470c26 0x8c033800b0bde 0xbd407e40df8366 0xae444d827b064e)))) (q (q (q (w 0x19c00585ef113e 0x15c06f81b30046 0x24d42a240df8346 0x115444d40fd9136) (w 0xb5c07e4113926a 0x67c011800b04e2 0xae460c891c81fb 0x11bc2f7889f037e)) (q (w 0x3f400c889500ae 0x2c0df806701be 0x3044484117913a 0x2254236844710ba) (w 0x5c12085730cb2 0x3f444d8019022e 0x15c185802301be 0x2c2f7889f037e))) (q (q (w 0x1964360401980ce 0x17bc00c80670c32 0x235c44c40238016 0x19fc34987e71242) (w 0x1b0400b80230ab2 0x227c0df82b90c32 0x2c00c80670bde 0x15c22380a110ba)) (q (w 0x226c35d889c8047 0x2152011c0190046 0x8c237883d018e 0x6fc15c80570142) (w 0x8e00585ef113e 0xd2c2b78c3d1191 0x13043f5844d0bfa 0x1a4c2c587e708a6)))))) (q (q (q (q (q (w 0x1cc42ac80eb1382 0x6fc15c8447040a 0x8c033827105ae 0x227c33a85070cfe) (w 0x15c237800b0bde 0x27042d385688143 0x21b460c846f0572 0x17bc44f81bf0142)) (q (w 0x232a050c0570016 0x1ec1728933003e 0x7e076812101f2 0x2acc22c8c651165) (w 0x24cc1fd888e80f7 0x12bc2ce807b0226 0xc7416b82b9003e 0x5c02b85070cfe))) (q (q (w 0x227c43680190d76 0x227410281bf0bde 0x7e00580230142 0x11b423280ad1165) (w 0x15c102801f08c6 0x88c610401f8046 0x2c00c831d1706 0x80a03dc023055a)) (q (w 0x3e408c800f038e 0x24cc30b8886815b 0x19ec0568b8905ca 0xab4539807b08c6) (w 0x227435d801f040a 0x111c33f85070142 0x227c0df82b900ae 0x6418e831b0bde)))) (q (q (q (w 0x19c44a80230016 0x6628b83348017 0x20f44c381790a9d 0x7e06b80b1112a) (w 0x216c011c4650af9 0x67c381407b90be 0x2c400f807a8143 0x195444f80a1085a)) (q (w 0x3c0338057095e 0x7e00580db0196 0x238203dc9870015 0x1ec10e80010046) (w 0x2c0588597003e 0x7e436806700ae 0x8e1ba87131139 0x15c011859b0001))) (q (q (w 0x10b4448801f10da 0x30bc177401f8016 0x15b402b807b0046 0x164c00040238c2e) (w 0x162578004815b 0x23a2060c2ef00ad 0x2b4060858d000a 0x2c21680570616)) (q (w 0x8c00f861706ea 0x16005842d1122 0x100200fc5910f6d 0x5c40f640238f1e) (w 0x17944bd87ad1242 0xb4c16087670a22 0x8842ca82b3147e 0x137c44580d106a2))))) (q (q (q (q (w 0x19fc2be8847116e 0xe5410e84250ce6 0x19c00580d70162 0x2b602b807b000a) (w 0x874060c5590edd 0x11540f78934818f 0x1b9428b885f1286 0x237c068876708a6)) (q (w 0x35c05880c7108e 0xe54212800b085a 0xd44033800500f6 0x34602b80ad0e26) (w 0x34435d80c111bd 0x2c4056871306a2 0x19c005842d01ae 0x2b602b807b043a))) (q (q (w 0xd440228001117d 0x109410e80c70a0e 0x26a2060c0290ece 0x1d14438805d0392) (w 0x3c000858b0eb6 0x32c06d8057117e 0x1ec002856d0016 0x2c406040c7815a)) (q (w 0xe54005842d01ae 0x19c02b800500f6 0x1acc4704005815a 0x1ec05680c7000a) (w 0x2052002c05700ce 0x242413a89590046 0x212446d8b9709a6 0x35c058861703be)))) (q (q (q (w 0x11a400984250016 0x15c04f886d043a 0x8c30b88e48047 0x36c007889b0b3e) (w 0x162c002800b0196 0x1774578898a8047 0x153c0c38a8b17f2 0x1e3c3f8883d0a52)) (q (w 0x1d9c4ac89a11242 0x87408480290ab2 0x225430c84690b16 0x2c21680d70162) (w 0x8e01180570026 0x227202ec05d10d9 0x224402b822d0046 0x141b4800b085a))) (q (q (w 0x10dc378886c800b 0x1ffc63e889b0b12 0x1b943ba877b121e 0x226428b84670017) (w 0x145148855111e 0x8e3d48425002e 0x226421285170015 0x1c8a005c467002e)) (q (w 0x21b4405889b00a6 0x215400a8a03060a 0x22641a884670016 0x1ea400b8005111e) (w 0x2e41e8023049e 0x8e42584bd1091 0x1c4c44c84bd0b5d 0x5c185800b06ea)))))))) (q (q (q (q (q (q (q (w 0x15f2005c515112a 0x1433f850706e6 0x2262029c3fb08ca 0x4f42b340578716) (w 0x1ffc263868f17b6 0x1dec42a8913181e 0xf0c39f89530eea 0x119421288991136)) (q (w 0x141c33f867109a2 0x2c00b800500a6 0x3da029c83d111e 0x1b448284530f1a) (w 0x48409380eb1252 0x19c4283857d0162 0x14b400b8023067e 0x173425784d108ca))) (q (q (w 0x2c02983750e26 0x212c33984b480cf 0x1c4c03381730352 0x1194268805306ea) (w 0x82005c0170016 0x256448987410676 0xd5c3fc83f917a2 0xe2c4f988d7039e)) (q (w 0x141c33f84d1084a 0x2264232857d018a 0x1722010c005002e 0x2f6c1ae813d1966) (w 0x303c3c687ff0d26 0x1dd4229877b1226 0x19fc2838a050786 0x1c4c47683510ce2)))) (q (q (q (w 0x5c23284d10042 0x2c35d8425000a 0x2e00586bd112a 0x112421185af1129) (w 0x222c233830b18fa 0x1eb4061842505a2 0x19fc17087e71242 0x22ea010c00b000a)) (q (w 0x119c01088dd0e0e 0xb4421280171116 0x86002800b0186 0x140108aaf0e25) (w 0x11943cf40218016 0x1094002800b0042 0x861f588948017 0x195c44c88970672))) (q (q (w 0x14e0058713002e 0x30e2033c50f0939 0x171a036c4f70822 0x2c449849b128e) (w 0xae43f7869280f7 0x1bc40d983290f4e 0x2cc44c880b15e2 0x1ec2688897037a)) (q (w 0x1aec4a3865710da 0x126c00280170c32 0x19fc029800b1126 0x226c010889880f7) (w 0x5c0f280a70d7a 0xdd400588930936 0x2d3a010c07b00a6 0x27e24d801701f6))))) (q (q (q (q (w 0x10fa053c1011001 0x3c5bb80230e5a 0x6dc35e8339014e 0x27c24d8017000a) (w 0x155c005889306ea 0x177c010886d065e 0x16dc44a80530b42 0x14c00588930936)) (q (w 0x2392005c07b1136 0x8e00b80218cae 0x2244363800b0a45 0x198c44b400b8cb2) (w 0x1ee19b8c5680a7 0x29e42a86db1079 0x223c2428b4717bd 0x215440586690516))) (q (q (w 0x13fc4c8889d112a 0x34c0db8b8d08be 0x3c0808615024a 0x2b61f486e70016) (w 0x21b2059c1ff10d9 0xaac57940c1939e 0x346139822a818f 0x204a05dc0bb0579)) (q (w 0x20b2069c803031e 0x222a06fc18b0322 0x227c212883d082e 0x5443640ed817e) (w 0x1af442a829f002b 0x1dec3ff825881ef 0x3b407b80ef164e 0x109400b889905ea)))) (q (q (q (w 0x224c1748891113e 0x124c322849f1046 0x3b62968463095a 0x227429d84a100f1) (w 0x21b2076c52d01da 0x126413e40ef8bae 0x34e06f80d281ef 0x13aa06fc3110439)) (q (w 0x1c9410e40fd8cda 0x44e3bb821c8203 0x1b5a08bc7bb0439 0x11e40ed41198ce2) (w 0x4fe1a6821c826b 0x87209ec6710279 0x119c173414d84c2 0x5762d0818082ab))) (q (q (w 0x10120b8c6690b21 0xb3c10e417589a2 0x61e33982cc8303 0x315a082c0890209) (w 0x1754436418b851a 0x68e135886c831f 0x21b20dec26d10d9 0x70c43641c984de)) (q (w 0x74612f886c8387 0x21b20e9c27510d9 0x173c43641d784ee 0x76e2ec886c83b3) (w 0x21b20f0c5b910d9 0x16fc43641e58ba2 0x7be2e2886c83db 0x21b20f9c27910d9)))))) (q (q (q (q (q (w 0x1ac43641f784c6 0x1be037886c80d7 0x21b2038c07110d9 0x184436406580ca) (w 0x71e0e3886c80c3 0x21b20eec1dd10d9 0x71443641df83be 0x72e0e5886c838b)) (q (w 0x21b2034c06910d9 0x80443641f983fa 0x1264038839883f7 0x3bc037839683fb) (w 0x1cdc1498b7083ff 0xcbc26889590cf2 0x63c25682548403 0x8261a880de8407))) (q (q (w 0x121a10bc18f0cf9 0x2c455421b882a 0x1a5a110c0171062 0x1294095422389a2) (w 0x3bc1cd412b8012 0x14ec44e422b80e2 0x8ee35e852d045b 0x138c12e85e518e1)) (q (w 0x1c6c36787870e3a 0x1545b1820f0483 0x13841fb83b10c4e 0xd6c0238a1313ba) (w 0x293430382fd0f2a 0x244c22983db144e 0x1f7c3ee845d1546 0x2d2c28b87d70faa)))) (q (q (q (w 0x227c44d885510a6 0x1afc296830b111e 0x307c449842f0d6e 0x1af4181823b088a) (w 0xd1a02ac6bd113a 0x83e06c84f30942 0x83c4ee86631439 0x186c3eb8913036e)) (q (w 0x1adc44f888f10a6 0x13341ad420f8d7e 0x20f420b89dd0d26 0xbf43028913041e) (w 0x2a8c23e87d705fe 0x19fc00285170c36 0x226c42a885308e6 0x223c44f88230a76))) (q (q (w 0x14b402a886b1126 0x11a02ac6b70d7e 0x138417e86051226 0x2a8c23e87d7099a) (w 0x11cc2d58b4b1382 0x19406e40478a2e 0xae4023883c81bb 0x6dc250832318d2)) (q (w 0x56c5a2889500aa 0x224403c866901d6 0xbd428b81190002 0x111c0a0889f04b2) (w 0x16ac30d87d51242 0xb440278240808f 0x277434783af02a6 0xa8414e835b131a))))) (q (q (q (q (w 0x13e33f8a6d0b56 0x13c44680470f29 0x464536871701e6 0x2b1c0a0889f0cfe) (w 0xf6c5138961149a 0x1f7448984531242 0x43eb87d50fbe 0x19a423985ab0c36)) (q (w 0x11e28b829d088e 0x223a027c05d001d 0x3a023c855008e 0x6dc06e861518a2) (w 0x22344488823112a 0x1224231829d0542 0x2b202ac47f090a 0xa1432540f380ba))) (q (q (w 0x1744a24153850e 0x83e168833482b7 0x752004c00901e5 0x3ce0fd80b30346) (w 0x19f20d1c6ad042d 0x13f4059423b8d86 0x7242a142418a86 0x259c64783d08393)) (q (w 0x154c53e86a51272 0x2742121c67f0cde 0x87c0ea424983ae 0x7b40ee8192843f) (w 0x9660db83288327 0x26ca12ec4a11751 0x97418b854b0816 0x10212ec4a1036e)))) (q (q (q (w 0x1b41d340418466 0x1b60db8a9709da 0x9640fc898317d5 0xc5c02081ed03ae) (w 0x1060db84a104ba 0x3a119c189097d 0x224a02ec05d00ca 0x89212ec8910002)) (q (w 0x6a44f640c38186 0x2d612d80b4844b 0x72212dc28f0051 0x64462741c98386) (w 0x97e0d5840c8323 0x902130c4ab00e2 0x6b2024c0b30092 0x1bc2a140b383a6))) (q (q (w 0x7441dc406f83a6 0xd220d6c1b1064e 0x1c425581b70502 0xdb404641d181de) (w 0x10e02185830b0e 0x1572046c05d0249 0xd8c0f781fd0686 0xea131c3f503be)) (q (w 0x3e402e403b865e 0x6f404e40f9824e 0x7ea03ac19700ea 0x65e0f681f703ba) (w 0x66a0dec7e304b9 0x208a0cdc495036a 0x20ba0dac88d000a 0xafc56741f7800a))))))) (q (q (q (q (w 0x7de0fb88a883f7 0x150a132c4190885 0x9ae03481e50396 0x1ac373878b024d) (w 0x9b62478173184a 0x2d1444f84ef1055 0x216a137c89b0cd2 0x46c287824f1452)) (q (w 0xfec5a2853f09a2 0x1f7452687df12c2 0x1a2436086690cee 0x2bd208dc52d0cea) (w 0xd74127ca1317b6 0x232c10084d10cfe 0x258413786df0236 0x19dc3eb87df1226))) (q (q (w 0x1e5c25b88f70cd2 0x5b404c808a84df 0x20ac07f81331726 0x2d1425f84ff0986) (w 0x6a41d283fb0cd2 0x584052812c8133 0xeec17a807f02c6 0x1bf403581d30166)) (q (w 0x4d429e839f05ca 0x258428784c70602 0x1f7c43287011242 0x13bc33487e10faa) (w 0x232c4788bbb05d6 0xe9447b852d0132 0x1e5c0d4813b096e 0x279c0a7407f84de)))) (q (q (w 0x216c07f81331726 0x13fc28784c309a2 0xfec3348b45097e 0x12fc50182e48133) (w 0x13440ac866910ca 0x1a2436080991196 0x19d43cb826f00fe 0x212203fc8f70a5a)) (q (w 0x23dc2698a510cba 0xd2c448851b07f6 0x289c41580ff08c2 0x2d1425f87df09fe) (w 0x23dc1fd86690cee 0x3fc07f1136 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,7464404635824395861757095815282751),(2,12953264180),(3,37783396443445744347193414),(4,65289927318514504312086568),(5,16711688345),(6,136345952133207),(8,69293656058230900736189746072754233397),(9,123703179010133),(10,1153027618150522920),(11,2040039),(12,37783101291044112863559711),(13,34156213151735781605679149),(14,1139534415212847257),(15,37783396506509884636463133),(16,136904633532516),(17,16710942820),(18,116561655931021),(20,1531277205459083284),(22,2031735),(25,54504960150234700260387877024921362500),(26,7261830582517546880698291272876055),(28,2619698892536864374823),(29,1032479775865289179032518729781),(30,126455515504777),(31,963883583378350217),(32,5192893615457531258773836353708072),(33,8560329699926480240783),(34,1022576255255867242151963975762),(35,7379409264752982679605),(36,8560325187527941095464),(37,1720437186572705854),(39,689131016531509288),(40,9445746394416463192209),(41,1744996),(42,8523364102500124270645),(43,1035890043212456009),(44,716156463324733575),(45,1030000268677159626225790165009),(46,84122438541352),(47,1015928),(48,110510113611816),(49,65287897906425674170875920),(50,84121834528808),(51,37782510891624570758094877),(52,110510113595432),(53,84122371432488),(54,633898146196754211055391187097),(55,8560194579840212541480),(56,110511187370024),(58,62870525909568882736169000),(60,10201538613),(61,136904297742360),(62,279805582112943788293202976836),(63,179609327896501020175737399887200211869089833180004384),(64,1022660578126969299812276125746),(65,62870636590033325060661384),(69,549707643026093256057979797638),(70,7969714099905612628008),(71,139101643382853),(72,139100905013276),(73,9150287705672744869909),(74,123709488275657),(75,436884902009806879),(79,1121514518138265747),(80,7969898769481171411079),(81,716158662683582613),(83,5829873757560075124789),(84,9298240002411421466692),(85,2072660),(86,65289927318514504312094852),(89,7121298999745717608488),(90,111225344864159682557124625),(92,954848893110493205),(93,309521583664707542089382207513),(94,1139543209829204127),(96,8892235973167118614568),(97,37783396443445744883900445),(99,1720439936224043067),(101,84122639949876),(103,37783101291041913840508953),(104,72846488364282292471103628),(105,1008889889078911009),(107,86321931657268),(109,84122639835188),(110,8301994206003068969000),(111,436896998315573313),(112,32945590051500394952376348),(113,37783101282031965873807433),(114,1531277205459083332),(115,1711436584387518493),(116,7822122130718134927413),(118,8302012231949135372341),(119,132506789158952),(120,63140865403075486146672815893079564334),(121,574473094121325366181831811112),(122,37480131907821365579317276),(123,968387732828315801),(124,65287897933450026016735272),(126,1693419987123494985),(128,4501397413886855389213),(130,4868347824397788202099940894433415),(131,7822320292946741272648),(132,16979255381),(134,20771662180297450013018200686637498397),(135,34437981685325965693753933373532810295574884950047),(136,5679624399386978538821153766670344),(137,3763572688035064102965),(138,16980279383),(139,3579091736499086163988),(140,1720443783441211439),(141,21925089434252892753718506568030148863208475664416),(143,534850851397385166723711402130),(148,47152719200481452363546689),(149,574473699359210129510244614277),(152,841827035254919529229482885126),(154,12986944723789791436832),(155,968376734893375635),(156,954846692007116853),(158,1720443783642538031),(159,4353868498393769435161),(160,2072790),(161,8560320682279919001733),(162,136905372737689),(163,435803256654214220941869826184),(165,1843241),(166,4169401057656674099225),(169,37783101291044110581784596),(170,37783101282034714585768009),(172,4612231011163414634527),(173,534836343918515799165768106014),(174,126035128889805807785943100),(175,309520676380042515510572097567),(178,1015895),(179,8523364153085175996551),(180,58337201659966613343051918),(183,4612194981816908087344),(184,13909408048058460839965),(186,37783064352511172675223568),(187,2292167330180651074158434042773535),(192,3579064714901322113056),(195,8377363106487111451338147499655208),(197,75263934305753460397219904),(198,309519165776233378077987225672),(199,136905372803112),(200,2454463750047115234822846667038737),(201,132506654728232),(203,1085494515534463016),(205,8302034750494343307316),(209,1139547611097399336),(210,1085491218207727668),(214,9445746381771072839720),(215,1030000268824805644656580304964),(218,4295393304),(222,1026938377013362809),(223,106115556941876),(225,95118829191208),(226,125905692565544),(227,90718635196456),(228,8892375573758436868136),(229,125905155432488),(230,983142),(231,309519165776215362030210318416),(232,77380144799400225215291432),(233,106114751537192),(234,1026915284114505781),(235,132504104607784),(236,136904835899432),(237,136904835670056),(238,127005338427432),(239,127004801294376),(240,128108608659496),(241,7969714099904673005700),(242,128108474212392),(243,136905372737737),(244,1720443782971269151),(245,138548934615101),(246,132506789404712),(247,128108608430120),(248,37782510954694208404037649),(249,132503030603816),(250,1139500876215558196),(251,1026875694917255192),(252,1044931881714614312),(253,1711436584052023349),(254,70125630542932577147363368),(255,8892235975917911023656),(256,8458074321168365901035524510523445),(257,1121528813467148328),(258,1744948),(260,3800466176182483230785),(261,9150598488138068787264),(263,37783101291044113333264413),(264,61147003104704681136616215439278194764),(265,15385147564608570802221),(266,37480832969667857997201445),(267,1153058409979510824),(268,72846340956972236735357093),(269,72846340961486832418758792),(270,8322211925),(271,1026924629963341877),(272,136896043286552),(273,114852565035850290759737397),(274,7969862720892540354693),(275,15385021453372368724041),(276,4169450606049742061616),(277,72845750562080487002808360),(278,136353804877920),(279,3914940856760245861274914191540312),(280,108203214755541699464142895),(281,2454463747326773863752701393248285),(282,65289927079803932852240520),(284,1121516718168203417),(285,76171514195261814315090112),(286,37783433305411993647718429),(287,122609909473438),(288,8560325168284608544808),(289,63477898210884285922307801557326315564),(290,1080991469421576390),(291,1040455223679312073),(292,77380587593311187820027944),(293,105016045453470),(295,63140865403075183620079020852891975733),(297,2393596709359459421606418275631124),(298,1121528813937500376),(299,7969961819875954598036),(300,9445746381770938777753),(301,12544222867120810598453),(302,117661972242536),(303,8302007697010741805108),(304,8301940143016330559528),(305,8523427204579470811176),(306,72846340961481333920702609),(307,8892344059559652221088),(308,72845455265533977341075592),(309,1031434827398684712),(310,4361245475000170661199032611045409),(325,126457259958377),(328,6815166954715201037145109479039009),(330,8458074321168365901035524510482484),(331,103365100077108),(338,16644571177),(343,309520676712088415186757099573),(344,7748514366741393074525695256567895),(354,436884901539864605),(356,783716505653289012),(357,7748189989271539518900845339451422),(362,37782510945686459863269401),(363,106115557072948),(364,136902150586440),(365,1032479775865289179032518729780),(366,9187455935386055524416),(367,725165861937610782),(368,14020088513048594522141),(369,4612194981816908103740),(370,1080973871396167761),(372,16980295892),(377,1135011021691519029),(386,1121528811319713949),(387,2140029502325107515398),(391,13245325257006199382081),(402,77380144655278989489971345),(409,37783101291044113534853193),(410,4612194981816908365884),(414,9150598488138068492316),(415,7969898751339095335045),(418,8458074323888559693647280920403988),(419,544758907139040294228259405885),(423,108203214796074095909396553),(425,279805582186631672750512799761),(428,37783101291041914310008861),(430,12986944727638820380745),(432,309519165776233375327597371445),(436,2039910),(437,8191345248066774179987),(439,130857454854279),(440,1121520016971981000),(443,943345977305908542641271349321),(447,13909353995516412297263),(449,59488916131985557472325847239551680518),(451,968361341596360756),(452,563003284097769503),(453,508963389251969097),(455,28413151353713248545480726),(457,7969898751338826735668),(463,224306412503116),(469,126034354072504369630814285),(471,940940819941250607205258559565),(475,8560262140434176327816),(477,4868332964281059952614886513688712),(478,12986944727638819987485),(479,348489191426497603892315798599155198771376),(481,255046177048825345263880806473),(485,9445746381770133381279),(486,106389051208816667205836831),(495,7969961801733610037300),(499,1139543209829449888),(500,7969961819875954598024),(505,954848892909838389),(511,111225787599526599590420497),(513,309521584181274929547153317940),(515,3002106142924628551719135365234740),(519,69521204589664901790875782),(523,138548934582325),(525,86321663098932),(527,954846689523933237),(528,1080987069898621072),(529,1612350795918647366),(532,968384431541919879),(533,12618036867212637823049),(534,117108257234996),(540,309521584181274922949278072861),(549,968384431541919796),(551,7969952794534623781000),(552,279807093712985204193801805841),(553,3383639),(556,116556286443604),(574,4612231014462419353688),(579,70126220946838673564442760),(581,391859901187743773),(582,124825760307802113252712486),(593,37782510954694210417598493),(606,77378373619193386508279909),(607,299617156656100325165124681760),(611,1720439935351611423),(613,111225640025578960065405001),(618,8052958439684968077836288243703814),(619,106389051190796770332639261),(622,9445602263833278521502),(628,4501514517374651056198),(631,1139531116677685405),(634,139103255052384),(636,348486532179303862405237456053202594545688),(637,1135030266232471759),(644,138552692973661),(646,37782510954694208404062237),(652,29017724957496355706208286),(653,1135023664799686749),(654,487303126885849985666127102890798314111020),(656,123709487833241),(657,2039908),(658,116558702321757),(659,115465033909141841289822287),(661,309514329519480530407497375761),(667,2454411750822624829774249354067988),(669,117661972242528),(673,1044931881580167208),(676,12885336089),(678,105563317338165),(685,1153058409375014984),(686,8523364146484884848772),(690,7932969233844632977544),(691,33853944789819433645621292),(698,1711436585126076507),(700,279805582297442758076450619465),(702,37783101264015368273960980),(703,1540284404713824326),(716,36876591366747332578648095),(729,1085494519158989007),(730,2271904729128305565936462770585606),(736,131954817900625),(758,1693419987257696329),(768,62644372528655726961794163411111247945),(774,85767611654165),(779,1876020),(794,105563585749045),(808,309512818362206001125912772628),(816,72845455346594921403482248),(828,1032473428561973812063675949092),(833,2072696),(845,8855464099249048592480),(846,2072628),(853,33249039131141550371225632),(855,2072676),(867,2039932),(874,224851335888900),(876,15384998937023700566036),(877,4612122915973311488029),(886,13208364209366677250121),(887,4612194981816908103728),(892,3547417),(893,12987016787981636984849),(897,7969898751339229552775),(898,3252517),(901,3252519),(902,462804790228369313125336558615152981753860),(903,3350823),(906,216060075294796),(915,299617156656100326264434589725),(924,3547457),(925,3252551),(926,126458199482487),(929,7969961801734012739720),(936,1121520017173307590),(939,217709342736460),(940,3318097),(943,4464575988282216226838),(944,1720439936224075835),(945,70125999545371894375547016),(948,954868682239672373),(950,14093875487145214853151),(957,3514711),(958,1134992872366907445),(961,1535796198920069149),(969,2292184663456931934276724996833312),(971,12885893173),(973,117108257235078),(977,3449191),(978,959350843269759108),(982,3383655),(985,3481959),(987,13872496543863264813144),(988,37783027504065619404734508),(991,131956697145449),(992,8855473093258928529472),(998,85768416796697),(1001,1026930674324349033),(1004,85770296336469),(1005,139101174472878),(1009,125357748330601),(1012,37783101313563761341874224),(1013,12618117933655130808342),(1019,12885893145),(1028,125357748035653),(1045,10603995231),(1058,139104932798665),(1065,131954818097257),(1079,633901471333153050184327233708),(1082,4464575984432985661462),(1087,12618036865012607475737),(1092,85772108210197),(1137,309521885637935051961304064025),(1146,986407080079646870),(1147,954873080286290009),(1149,131956831363177),(1150,1008923978503233625),(1153,1720443785051881534),(1159,3416421),(1160,279807698323500494243930701892),(1161,3416445),(1164,309521886043776935682948923424),(1168,3383679),(1170,108203214782563847118823462),(1172,87421443301508),(1173,136905372737751),(1179,7969862721992052097160),(1181,977347095474798616),(1182,977347096280104984),(1195,1153040259916300328),(1196,3416405),(1198,2393564522011669832017055712854048),(1200,3514721),(1204,3449173),(1209,1153058409979486409),(1220,9445872508951536042172),(1222,3320765255823988736044),(1224,968384434159108228),(1229,972895730502197383),(1231,1720439935486115902),(1232,3514709),(1233,9297843613625530097688),(1238,725163654659670032),(1239,3449209),(1243,1745020),(1244,77380587593335931865440432),(1248,4612231011163079114812),(1251,968358042658717828),(1252,118207768879236),(1259,208915598639164),(1263,9298113886230101631065),(1265,116561655111769),(1267,86321931657350),(1272,3137879),(1273,302091525540489566283062984774),(1276,141303956250688),(1284,1032474637598514425730978979908),(1292,8412616123095850721344),(1294,131956697178221),(1299,3514697),(1300,1153027619291390109),(1303,2039892),(1305,10200981545),(1309,2039860),(1318,3481969),(1326,106389936675054051691593757),(1327,85768417288277),(1328,86867257270295),(1330,2535593380905308300551962612645908),(1332,240188780625143531241661005846),(1334,14020088513050473570349),(1339,96718234826099057001496593),(1340,106115557081245),(1341,9445746381770133455005),(1342,4095641104608263618604),(1349,1720443784515035223),(1352,309517654471344368206515503124),(1354,3449189),(1356,9445746381770133438623),(1357,35666890756857810613944352),(1361,4612231011163213332542),(1366,105559559241769),(1369,1080990368634101844),(1372,1139516821416157327),(1373,1135037413527888044),(1374,309520676712115439533501693984),(1376,12544222869320035377220),(1377,12986944727089064615968),(1381,1711436585461653564),(1385,70125667490469417988456581),(1386,1711436585461653596),(1388,9445818447610508075117),(1389,33853243727977340482420752),(1390,1040453574210543817),(1393,6896269356938044451899889581867012),(1394,141295566585920),(1406,1153027619290603581),(1411,37782510945687009619083295),(1412,222657614962764),(1413,217709812637772),(1419,8458074323888559693652228924153924),(1422,574473094970082794893887996036),(1426,102762421323925919113617413),(1427,103366958002694580072947734),(1430,37783101313563761341857872),(1439,2535581006341135292622127065735221),(1442,36574359983904018504687648),(1445,13872496543863264706633),(1458,302093036476403157884106948640),(1464,102762421346446116274118676),(1465,13134590746619634556964),(1470,59243416400319521383055493),(1484,7121289985950399856799),(1485,12987449133546267705432),(1495,33249039131139350811099168),(1496,8486502191785355886792),(1501,1693419987324805193),(1504,972861642218995745),(1510,10201079861),(1511,9335137998564367016093),(1512,1842018980395655174),(1513,123709689569481),(1516,106389936675054052161806368),(1517,14020088513049064284205),(1525,9445746381771072995481),(1526,14093875484396838723671),(1527,574473094970082794893888102536),(1530,7121289985950399848601),(1532,12986944727638820446288),(1533,1153058409375604949),(1538,1837521980522930254),(1542,77380144799411771899814089),(1543,126035128930331057606770765),(1544,8301994206003069091976),(1552,716156463525970052),(1553,5903674260050381176964),(1554,711654512695975969),(1558,136903762026520),(1559,126459139006569),(1568,113945760035719670531948623),(1569,1783478785128718412),(1572,12617969311018800898073),(1574,972865490711109768),(1581,1711436585126027349),(1597,1711436585125765173),(1598,1720443784716410974),(1601,113945870734198511432958029),(1602,222105711403052),(1612,14020088513049668362285),(1613,10201538625),(1625,1720439935150301243),(1632,1013398437112283152)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2691860 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x207c41b84ef1039 0x12fc28784d109a6 0x20cc33483fb168a 0xe9420e807f1052) (w 0x84203fc8f70a5a 0x22ac07f85ff0c02 0x1f7452683fb10ae 0x19a44158b448133)) (q (w 0x5a40a3816a814b 0x3c08280890842 0xdac02e856501aa 0xb7c04c80a501fe) (w 0x14b426884cf053a 0x130c25c84ff0792 0xfec25f86770a1e 0x2263348b4511ee))) (q (q (w 0xa7407a811b1145 0x22455984cb076a 0x12fc3ee84b9149a 0x23dc3348677168a) (w 0x2261fd813b0792 0x13fc41580ff08c1 0x2241b38669168a 0x12fa044c89b00f2)) (q (w 0x3d633483fb0a4a 0x21c45681d30135 0x219414e806b033a 0x12fc1de83ed05ca) (w 0x232c419884d09a6 0x19dc3ef896101ea 0x1fc1d380890cd2 0x1fe151888f11ee)))) (q (q (q (w 0x17fc1bf83830421 0x1f7452687d50f5a 0x19a41fd8899010f 0x2642b289e7005e) (w 0x17433486770752 0xbc4f3408986d6 0x20413f811d0daa 0x180419884330422)) (q (w 0x174044856d0066 0xb7c05280ff06d6 0x143c27f87d5088e 0xa743ee8a4d0986) (w 0x2c2c39d870b1612 0xe7c1fd84bf09a2 0x2d1428583a90a06 0x19a433b87df144e))) (q (q (w 0x224403f88f700f2 0x2fd2040c88f1136 0x1de03b80850fb6 0x22b40e9809d0136) (w 0x219414e806b033a 0xef447883ed05ca 0x213426980c3097e 0x258407a88cb1066)) (q (w 0x23dc33486770fbe 0x216151808100fe 0x74c1dd80770139 0x1ac0ce829d1142) (w 0x143c1f682e510b2 0x30c39384bf1182 0x21040838669104e 0x20404288b30546))))) (q (q (q (q (w 0x23dc296807f0742 0x1fe35a824880ef 0xa744468081913e 0x21633484bf09a2) (w 0x9a410680c9026d 0x1ac0f980750106 0x4ec4d68857101a 0x1924127808080eb)) (q (w 0x256430c8b710876 0x19a433b87d71226 0x1cc33040818a16 0x159408e88071392) (w 0x22a041c13b135a 0x27241b5812f09f6 0x1ac032805d100e 0x1fc04080b10106))) (q (q (w 0x1354017829d00ea 0x1f5c4ac852d1616 0x1f7c4b081351586 0x142c27f86690cee) (w 0xff44d6852f07da 0x1e4287813b010a 0xca203ac8f700ee 0x272408e814915ca)) (q (w 0x206c035866100e6 0x18640eb81a900fe 0x14f41f6888d00e7 0x19a433b87df12c2) (w 0xcbc4cf85628103 0xc942ee882f05ea 0x1ad41758bcf1312 0x2044128803106e)))) (q (q (q (w 0xfbc2618175053a 0x1d429e853907fa 0x1f5c48780770c32 0x1f7c4b087d51242) (w 0x224447b86690cee 0x14fa03ac88f0546 0x2eec3ef896114be 0x20e0cf80bc8103)) (q (w 0x93a042c79710aa 0x1f5c489867f0402 0x226281850b1776 0x1e42878085113d) (w 0x1864040852f0112 0x2eec3ef8961026a 0x1e647b807700ea 0x26c1f38ab90651))) (q (q (w 0x7cc040c1b30d6a 0x201441f885100d6 0xff41f78175103a 0x297429c829d07da) (w 0x1f7c4b080790a7a 0x1dc30c88f71776 0x1da203cc2a300ea 0x233c287885b0106)) (q (w 0x19dc3eb891301ce 0x228a042c8430cd2 0x1ac0f9829d0102 0x14f41f683fd1022) (w 0x233c3ef8961010a 0x19dc3eb891301ce 0x1e409c88430cd2 0x223c03a807711ee)))))) (q (q (q (q (q (w 0x4c4017800e80eb 0x1de05880c901aa 0x2cc17a810f0d5d 0x226c37d84c71016) (w 0x223442a889f0122 0x2484334813b11ee 0x2eec3ef89610faa 0x1d429884c509a2)) (q (w 0x7842fe836e80f3 0xcc19788090422 0x111c01780871132 0x1f7452687df144e) (w 0x544097805c8067 0x1cec01940818aca 0x134460287570e1e 0xa019c4cf098a))) (q (q (w 0x279c019804b0c0a 0x227c048889b0102 0x2484334813b111a 0x2eec3ee8a4d0faa) (w 0x5cc03c84d10986 0x23dc03a8533053a 0x223403f85088007 0xe001829d0067)) (q (w 0x3fc02e812f015d 0x143c44688550aca 0x75c11780728097 0xfb41fe85c1111a) (w 0x5cc03b804b0a6a 0x25841ae87d712b2 0x1d40018bbb0fbe 0x223c411829d11ee)))) (q (q (q (w 0x227a001c8910546 0x18340618441011e 0x19dc3eb8959107a 0x1d400185310cd2) (w 0x20c44d404b91ee 0x14d444f885507f6 0x149444680c302f2 0x23dc447883d1046)) (q (w 0x19dc3ef89610096 0x1d4001829d0cd2 0xc03a87cd11ee 0xcc42940039122) (w 0x942b540338006 0x2fd42fa81c501a2 0x2af42878855004b 0x64c53c831f05ea))) (q (q (w 0x75c03f81a9113e 0x1f8c429828b111a 0xcc334858b11ee 0x12e14e88230006) (w 0x1ac04d89611735 0x5f4481880b0ffe 0x162c42a80430a1e 0x214c2d981730cd2)) (q (w 0xbd401287e30516 0x227c0c98a79063e 0xa2c44681d700fe 0x162c47b87e310a6) (w 0xc14e803302e6 0x9615188230096 0x202a019c65d113d 0x150c1be806b0a56))))) (q (q (q (q (w 0x1fb40dd89690882 0xcc07382d10ca2 0x208c292888d03ae 0x1f8c429883d0c1a) (w 0xa742c588f7111e 0x22441518003004a 0x960ca87428007 0x142c1f78609175d)) (q (w 0x20c42ca88268067 0x76c24b823a8087 0x227432c85088097 0x1d644a80738d06) (w 0x78a03bc18f04a9 0x1e6038833f0852 0x1e404f805d0469 0x124c14c8bcd0356))) (q (q (w 0x196420f407980ea 0x1fc3ec86c680ff 0xbec28c407f80f2 0xc3c1718335069e) (w 0x2124337807b0aa6 0x132426d884b109a 0x195444f877d09be 0x225414c82030cae)) (q (w 0x1e403f810b145e 0x22740398447002e 0x1e635d821680e7 0xe203fc9a31051) (w 0x76c33e40818462 0x2ec2042c4970107 0x5c3a8854707ba 0x83c42140878926)))) (q (q (q (w 0x22622c88cb118e 0x1fe442084810075 0x2134425884918fa 0x22604484df103a) (w 0x116446584bd118d 0xd14197805a8117 0x5c4768023102e 0x12f444d40238902)) (q (w 0x195c05f8023112e 0x20cc27c882e8047 0x8c447405b9062 0x6b417a808b00b6) (w 0xe9c04480510362 0x162c04384ff0a3e 0x21433e889f06e2 0x1af432a86590cae))) (q (q (w 0x1d444e8493002e 0xddc07840238986 0x6bc48887af0462 0x154c2ef803b0452) (w 0x120432b88a91432 0x17fc33788a10f82 0x19fc00b88ab115a 0x196445184db0992)) (q (w 0x195c0c588a88077 0xee32c88a30076 0x24943f48c7b0101 0x22a42c685df09d2) (w 0x244c3d18a6d0cae 0x13fc63e87f90ff6 0x17fc02f867f0076 0x209445588ad0cde))))))) (q (q (q (q (q (q (w 0x227400b80730046 0x8e03a814b00ea 0x8c35c814b042d 0x8e03a889d0926) (w 0xee09080651391 0x125400480dd0f49 0x125435f806c80a3 0x196005888c80b7)) (q (w 0x8e0398023113a 0xe9a036c10308c1 0x50c2fc407391ea 0x1d60f2826b0ad6) (w 0x95c040c0cd00b9 0x19a043c0ff126e 0x9c0ea406782f2 0x5fc2878176804f))) (q (q (w 0x484064805c8113 0x174112408b824a 0x23e04580fb1392 0x1e3c30582271319) (w 0xb0c15d80330c92 0x166454d85390d56 0x5fc287809705f6 0xd7c11540338cde)) (q (w 0x20ba048c4990812 0x1d8401c40978cae 0x1eb449089250846 0x14fc3c9878d04a2) (w 0xe62ff801b0cde 0x2662ca85a111c9 0x17fc33783771659 0x22ac04dc5df15aa)))) (q (q (q (w 0x227204ec0991152 0x120407140a58cb2 0x2be44f88910a46 0x20c4021809b012d) (w 0x227c00b8023015e 0x226c052889d0d06 0x3fc5e04043911e 0x278c44b88550072)) (q (w 0x126c1b4888d0112 0x27c02e86570016 0x19642c5889b07f6 0x8c34186c30cfa) (w 0x2274021800b0936 0x1e6c0934039912a 0x2c466081268113 0x193454883ff021a))) (q (q (w 0x2cfc3e3864f0c82 0x19fc197815d0bbe 0xb1c04c88c911ca 0x25c04d8896812f) (w 0x5c44d8099013a 0x27c02e86570016 0x196424d8655113e 0x10c44e80230072)) (q (w 0xa640324039911e 0x22740218039012f 0x111c0c688968073 0xdd432b8369113e) (w 0x212021c8950caa 0x10e021854d0d7a 0x10c18586830095 0x12e011889d0072))))) (q (q (q (q (w 0x12c14d837500f5 0xe444e80230086 0x1b0a021ca331136 0x2c085837500f6) (w 0x10c04b8655010a 0x2dc201cc89d0072 0x224405c883d0f06 0x2af2021ca29112e)) (q (w 0x5ec2878b0715fa 0x118c337882310aa 0xb6435d86590086 0x223430c81d700f2) (w 0xe432b86c706d2 0x2252021c023113a 0x229a025c0790926 0x10c02582dd04aa))) (q (q (w 0x227401c818f088e 0x7e401e85428087 0x2f345198042807b 0x12e0f388a68087) (w 0x9420783f30245 0xcc434402581fe 0x23bc46088cf13be 0x2161c488548067)) (q (w 0x17432c80250066 0x27c24d80170346 0x227a012c09700ca 0x2252019c8550712) (w 0x266012805d8406 0x9414c800b1559 0x86401340258132 0x266c09183a70482)))) (q (q (q (w 0x5c04280ff0472 0x174c048865700e2 0x19401286c70936 0x2c0254027812e) (w 0xa64013805c8097 0x10c01280270096 0x8e011889d0072 0x961aa851313e5)) (q (w 0x145c62489f118f9 0x113a013c46b084a 0x128c4ae4039894a 0x482021c18909b2) (w 0x1d2025c15b0f36 0x7941a181cb0ec6 0x1d635f81d080bb 0x8c449801700ad))) (q (q (w 0x2254447889b113a 0x216011889280af 0x2234358829f12ad 0x227c422829b113a) (w 0x1232048c89d06ea 0xbdc17c87c5060e 0xbc4058353016a 0x48c092879b033a)) (q (w 0x76c038812b1252 0x6c162829910aa 0x14c44686350b1a 0x224441185ff0016) (w 0x8c048893b1132 0x141c10e8375002e 0x226c44e8057010a 0xbe03288228037)))))) (q (q (q (q (q (w 0x227400d81830312 0x136416882d48037 0x25e28383588123 0x228a04cc0910442) (w 0x226a04dc8290016 0x20a04cc89d0132 0x208c14c809d895e 0xc2c34480910d86)) (q (w 0x21400d80570132 0x25c44d4057913a 0x15c0c181890442 0x6e00d8085113a) (w 0x20f202bc6c30139 0x224200dc8950036 0x17c32c867f0202 0x223c0118893113a))) (q (q (w 0x12a435e80828123 0x20c2a4807a8107 0x2440a58375113a 0x225200dc83d0036) (w 0x29444840838716 0x8c449821d0123 0x65407c808a812f 0x1a4030800e8133)) (q (w 0x2761c5822080d3 0x274413800b1141 0xbe017889c8017 0xda204ec6bd0359) (w 0x33c45940838106 0x22741b48083116e 0x20e04280a5012e 0x237446481551175)))) (q (q (q (w 0x22540058892813f 0x2e44e80230106 0x227400b809f0041 0x8c4498097014a) (w 0x1fc42f382228043 0xa432889a10382 0x147204fc4d1058e 0x1a4c0fd85e70c8e)) (q (w 0x1de448987b30446 0xcb42ca82c70eea 0x15e428083fb00fa 0xd2057c4d1084a) (w 0x244c3d686930c8e 0xc41c2874b0e92 0x27c5e880af164e 0x310c1cf87050e16))) (q (q (w 0xcb419885010a0a 0x1094268807d0af2 0xd441fd846d1122 0xc633982c70b2a) (w 0x209c0ec86c30ab5 0x1a2444e80311172 0x25c005830b014a 0x8c0418893112a)) (q (w 0xccc44840318042 0x308201ac097014a 0x216408e805916fa 0x2dcc1e680b10376) (w 0x258403581a70052 0xcac4078969152a 0xd8422887ed0fe2 0x209c23284d10446))))) (q (q (q (q (w 0x177c2c680351166 0x29400d80210062 0x224c44a80970016 0x2c14c80230106) (w 0x2940a688908017 0x1c32010c895010a 0xd5c4ac891315aa 0x73c4f987f907f2)) (q (w 0x9454580b7018a 0x19fc2ff857d0a0e 0x962688465084a 0x224c052809b0442) (w 0x227404b83750046 0xa60058021112a 0xa64185868900ad 0x227401280171062))) (q (q (w 0x225444980290122 0x2c1ba80210046 0x2152005c89b012e 0x223435e8015004e) (w 0x227400d800b06d2 0x8604b8091010a 0x9604580a30131 0x2a010c021005d)) (q (w 0xa6c010c0210296 0x12b40d58024804f 0x119c0af882310aa 0x1ec339842506a2) (w 0x214013809106d2 0x6c04b800b0042 0x226c005814b113a 0x2a64103803c8017)))) (q (q (q (w 0x25cc451401b8796 0xac2010c2d91142 0x29a43bd83ed0ffe 0x2154530817b10fe) (w 0xd44471883d060a 0x75c44a88990a0e 0x21400b84750a92 0x19fc44e800b031e)) (q (w 0x227400586190042 0x1aec2a4402180be 0x86005889d0042 0x227403c849f1121) (w 0x2fec45140258016 0x63c01086b9004a 0x1f62010c89d0016 0x145c076838f013a))) (q (q (w 0x5c00d885514c2 0x1e4259821d031e 0xdd4011842f0216 0x75c44e861905b2) (w 0x842a480850016 0x6e005889d13f2 0x6a010c4711129 0x26200dc29f0536)) (q (w 0x30b433e402581b2 0x2274356889e804f 0x1aec01340298016 0x2274005818f104a) (w 0x6c04d80650036 0x6c411402f913a 0x96012883c8063 0x141c0218031094e)))))))) (q (q (q (q (q (q (q (w 0x224c339802906a2 0x6c005818f004e 0x22440e68023113a 0x9c3568033005e) (w 0x22740c7802f1122 0xc2013c01b0016 0x9a014c89d00ca 0x2232013c0290532)) (q (w 0xce30c802f85b2 0x224a01ac89d0016 0x227a01ec0230a0e 0x10e44e800b0346) (w 0x19fc42a823d0049 0xf402188230712 0x6c013893b006a 0xa6401940259122))) (q (q (w 0x94013800b113a 0x127c03b800a804b 0x22540a5889d112a 0x5144144027804a) (w 0x9c005889d0036 0x159a012c025112a 0x7ec5ed868f027a 0x1dec4898c0f0ffe)) (q (w 0x18642bf867f0eea 0x87426884250016 0x9e01280231126 0xd4401385070785) (w 0x874268889d0442 0x94011801b1126 0x9c10481cc804f 0x9e01280231126)))) (q (q (q (w 0x9c44a82031045 0x52c005889d0036 0x392013c027112a 0x1fb40ff89690656) (w 0x6044eb834b01a6 0x209c44a84d101be 0x9c16c8825058e 0x87444e800b0c32)) (q (w 0x8c00d8893004a 0x2c013882703ce 0x209414c801b113a 0x2c30c802705b2) (w 0x14d200dc01b113a 0x9c01740338522 0x9e005889d0c32 0x224c01282af0439))) (q (q (w 0x224c0e686730046 0x9644a80270046 0x2c44e81450035 0x1194517401b804a) (w 0x22740188203112a 0x6c01188930016 0x2252005c0290532 0xa8c005401b890a)) (q (w 0xa7400540239046 0x9e0a0889e804b 0x91c014cbd3090d 0xc604a8890805f) (w 0x13d444980130155 0x2c33480108027 0xc444940118fae 0xd61b183be8063))))) (q (q (q (q (w 0x1afc5f5824b04b1 0x223401ec52103ae 0x226c0c98023004a 0x10e44c8893112a) (w 0x1a6c4698071005d 0x18642c580230fa6 0x214a017c00b0b3e 0x1864017889304c6)) (q (w 0x2264011800b0086 0x96410f8040805f 0x1060eb86bf01ba 0x10e0f680710435) (w 0x1afc01e82f304b1 0x1e5c011805b03ae 0x223201ec00b0d12 0x8c02bc89f003a))) (q (q (w 0xa201ec025007a 0x226a014c07103de 0xf644a8893007a 0xd1a014c2470051) (w 0x2244565805109e6 0x5c40088913107a 0x6dc02a86770fae 0x1e5c02b8897111e)) (q (w 0x125401e802f0052 0x2c33488930046 0x4644a8899004a 0x11fc061808f1079) (w 0x15c4478891036e 0x8c24a800b111a 0xf604780228053 0x98c33180250051)))) (q (q (q (w 0x8c4498011005e 0x2232008c8951132 0x226c01188950082 0x4422380250a76) (w 0x24a402540298016 0x223442a81b701ba 0x3ca017c0230942 0x374608879b03be)) (q (w 0x11c03881ef111a 0x2254005802f02ae 0xa400880250046 0x2c00884470a76) (w 0x20409240298cc6 0x14ea020c0230242 0x2c00884470052 0xd042ae40119132))) (q (q (w 0x7bc1b1816703fa 0xe60d480388053 0x2232025c0a10111 0x198c3f14051804a) (w 0xc7c17a8aa300ab 0x44283800b08de 0x8c0d481d70ada 0xc6431d405980a2)) (q (w 0xfc1f283dd049a 0x65c30881dd0b0a 0x111c41e805914f2 0xfe02881d703da) (w 0x20f444d8015008d 0x19d401f86c10016 0x44005865f0a5a 0x270201fc0510ada)))))) (q (q (q (q (q (w 0xfc26c82d100aa 0x15b4008800b08de 0x2843cd8062807f 0x7c4286885502e6) (w 0x1c401c883d0db6 0x11bc01f8375094a 0x15b400885070016 0x197c44f80510046)) (q (w 0xf60d4803c807f 0x11e252819f0095 0x20f2025c03f1125 0x215424286db007a) (w 0x12c2478087111e 0x22342b680110016 0x964db8023004a 0xfc01280291125))) (q (q (w 0x96c34940258046 0xfe3f387670053 0xa2025c0251121 0xa626889591226) (w 0x1e3c5fc837b111d 0x227c33f84d10052 0x44c012852d11fa 0x12c000856d0022)) (q (w 0x602581090016 0x149c01b861d0b69 0x1fac5fc8a8b0232 0xa43ba878f0ff2) (w 0x23f444f867f0a12 0x2c12e85070a5a 0xba44488113084a 0x15b4008800106ea)))) (q (q (q (w 0x1ca000c893004a 0xa624c80ff01ee 0x3094292860d0a6d 0x143c028806f044a) (w 0xac1f6802910aa 0x7f41db839b0656 0x7bc1b18b1d1122 0xc24c826300e2)) (q (w 0x15b400880250002 0x1c52000c0230016 0x61c22987090856 0xd443ea8609000e) (w 0xa2c447867708fa 0x2c23785071132 0x21d401740078002 0x128402080eb111e))) (q (q (w 0x1c0088895036e 0xc2c00580010e7a 0x1e013802300a2 0x96005846f014d) (w 0xbc02984170031 0x4444a80751136 0xc2c0238039004a 0x1c038865f00a2)) (q (w 0x1e44980270046 0xfa008c0011131 0x9742848425008a 0x11bc28380111122) (w 0x19fc34480070016 0x9c003800b0a76 0xf401140079126 0x1c9c0554011800e))))) (q (q (q (q (w 0x20f442a81790a1e 0x1264038801107d2 0x1c01180510cd2 0x197c00140198016) (w 0x6600580070032 0x226c0778ad30159 0x5641f683591122 0x20f442a80670a1e)) (q (w 0x1264038801107d2 0x2c003802300a2 0x6444f80011132 0x20f4287850c804b) (w 0x6c008826d10aa 0x223c2478009010e 0x6444f80250006 0x2c003802300a2))) (q (q (w 0x17f44dc40038a5a 0x1b6c129889f15ca 0x149442a81790a1e 0xfa423d860d107a) (w 0x1c40eb88910022 0x30bc47d80530932 0x162c2c785930516 0x14418586690006)) (q (w 0x226400580070046 0x10c408640038002 0x225c0548a1d02a6 0x183426f80e900ba) (w 0x49c626889b0186 0x1c403a8031012a 0x444c8669088e 0x15c33f801d036e)))) (q (q (q (w 0x4441e800b0616 0x1c0018895092a 0x10200cc0510046 0x6dc00480dd138e) (w 0xc44a849500a2 0x62004c023000e 0x17b4447807511f6 0x224417087ed135e)) (q (w 0x4433f883d0012 0xc44a849500ae 0x8c028830b1132 0x600580070002) (w 0xe376842b14f9 0x600582a10001 0x451d4007840a 0x2e00086168013))) (q (q (w 0x47a008cc9b1069 0x126406b8195070e 0x4a200cc00101fe 0x6e23785070cfe) (w 0x227c00ec0010d39 0x9600082d68047 0x32a014c001052d 0x406d402b8002)) (q (w 0xc60008386805f 0xf7a01bc0010725 0x420140398002 0xfe0008406807b) (w 0x7d2020c0010591 0x407040458002 0x12e0008438808f 0xa52028c0010895))))))) (q (q (q (q (q (q (w 0x406b40538002 0x15e000842c80ab 0x106a02cc001037d 0x416d405b8002) (w 0x17e00081a480bb 0x71a002c0010009 0x40e140638002 0x19e000826080cb)) (q (w 0x722035c00104bd 0x40fb406f8002 0x1d600081b480e7 0x482000c0010335) (w 0xdc494800f0056 0xec03540378e06 0xee24a80550356 0x2272035c18514ed))) (q (q (w 0x11ec44a4077854e 0x1ee17d876c80f3 0x224203ec5bd04c9 0x13c08e4081800e) (w 0xc402a819500c6 0x8a022c0ff008a 0x19dc3ea892100f6 0xbc4c88bee809f)) (q (w 0x3bc03881230056 0x852015c00b0932 0x19e41ae818909ae 0x114292883d1412) (w 0x223c5608053113e 0x215407f802b1012 0x1f7c4ac8961009e 0x225c21786770fae)))) (q (q (q (w 0x6e2017c00b1136 0x65c07f80630082 0xac58e8bef024e 0x1f41b1849900e2) (w 0xbc2c58c2f0fc6 0x10bc1528c9b1136 0x2c0408079005a 0x644405402f912a)) (q (w 0x640288525033a 0x6600586190f7e 0x11429282331079 0x223c58b83fb113e) (w 0x1f5c42a80191012 0x22543df87b7009e 0x18641528c9b112e 0x1e4016842f005e))) (q (q (w 0x223444e800b0102 0x6645cc40199126 0xc2c03a402f80b2 0x13e031800e808b) (w 0x14618582a900e9 0x75c077806f005d 0xc400a80690d82 0x1840ef80c0802b)) (q (w 0x1e3c2af86d88063 0x11a029c5391232 0x2d94583891905fe 0x215433f817b0a1e) (w 0x4ec334889f0a12 0x143c02940478616 0x215433f815902f6 0x1444b8889113e))))) (q (q (q (q (w 0x11c005842f0a36 0x1e400e8045085e 0xd8c0268110808f 0x90c592889915c6) (w 0x1be44ac87ad1242 0xb4c16083ab15b6 0x1f5427f85030a16 0x2ec25f87e10fae)) (q (w 0x225c33486770e4e 0x1360058183111e 0x1a400780630a85 0xd8c01884ff00da) (w 0x3bc0268c2f00a6 0x223c33f861903ae 0x60c3348897007a 0x226a007c00b008a))) (q (q (w 0x222441e800f003e 0x142401e888f002a 0x10bc3348005113e 0x74005889700f2) (w 0x225400c8081008e 0x2274449801900a2 0x560058896801f 0x594007c009001d)) (q (w 0x1d640198bd88033 0xebc64287b90006 0x84c22987ad12c2 0x1f7c17b86091226) (w 0x2a8c23e87d70faa 0x19c42c785530cee 0x225c237867f0a0e 0x18c61140038016)))) (q (q (q (w 0x65c42a8041032a 0x226428480710b32 0x1a243388447037a 0x2c02a846f0cfe) (w 0x208c003889b0036 0x6444e888d0006 0x2444e87f7001e 0xa2001c009054a)) (q (w 0x16402d802f00ca 0x22240c181168037 0x75c018801b107a 0x4fc2d38c2f10aa) (w 0x226c448825d112e 0x6f40058005088e 0x2c2838671088e 0x3c0038045113a))) (q (q (w 0x2232001c0090006 0x32cc1d7898d1932 0x258411b8acb0aea 0x2a8c23e89131242) (w 0x1f5c3ea87df1882 0x141c33887b70b3e 0x3444e85df0cfe 0x64001800f002a)) (q (w 0x84c3268c48801b 0x32cc1d7898d0596 0x258411b8acb0aea 0x11f448984531242) (w 0x1f543ef8c411546 0x19c43db859f0fae 0x22742ef867f0a0e 0x7e06788908037)))))) (q (q (q (q (q (w 0x52006c0090019 0x3c02280210036 0x6e00c800d0006 0x248441a8bed0441) (w 0x2b5405887e7007e 0x20a403f84650afa 0x14185867100e6 0x6400f800b0d12)) (q (w 0x3c001800d000e 0x225400d80171132 0x12407d804e8007 0x3bc038802b06ca) (w 0x125404a84150456 0x3607c8120800b 0x68407f80390119 0x10c002400f892a))) (q (q (w 0x6600587e3000b 0x29ea00dc02509b9 0x1afc0d8805904ce 0x2b64347401f83ae) (w 0xea010c67f0d4a 0xa641180258296 0xc0128c9b1139 0xc0a5801f111a)) (q (w 0x223c0258080804b 0x52c4118005107a 0xc016889d113e 0x1600e8015004a) (w 0x248419082f50041 0x1f5415c84151226 0x19dc05d888f0fae 0x20424184df0096)))) (q (q (q (w 0x20f435f81d70046 0x19a4001814b0fee 0x94002889d002a 0x62002c0091126) (w 0x6641180030296 0x1afc0eb8035185d 0x2542488415111a 0x169400c82a7111e)) (q (w 0x162c001814b002a 0x24ac44e800b000a 0x1644d88930006 0x111c42a81e9004d) (w 0x128402b800c8033 0x24f401b400d8342 0x227a00ec835117e 0x4e223852d0026))) (q (q (w 0x2aec2fd823f1819 0xc20a80ef0c7a 0x68400e40218016 0x14ec466848b10ce) (w 0xdd40038067067a 0xc0a584470a5a 0x3f200ec0771046 0x6444787fb135e)) (q (w 0x3444e8005002a 0x1dc41180030296 0x14b41168005003a 0x240018005088e) (w 0x75c00d8020801b 0x6600186bf00be 0x21ba009c0131139 0x1d7c2fe889903da))))) (q (q (q (q (w 0x223c3f1851708fa 0x6453088550036 0x11dc35f805f03ae 0xc0a584470fee) (w 0x4c44e800b0d12 0x1400680750006 0x11ac0498a648027 0x298429d88cd10ce)) (q (w 0x227c00f805f067a 0x42c00981150416 0x19c4223852d00ea 0x34001814b000a) (w 0x2002c89b0012 0x1ac481880b09fe 0x1fcc3f387391242 0x7ac42a8acb05f6))) (q (q (w 0x3c0028897107a 0x8c00586890006 0xb4001814b0052 0xb8a000c8930022) (w 0x3600286ef062a 0x1da000c0090001 0x3e000889f0caa 0x34186831302dd)) (q (w 0x2c00288971132 0x40078077002e 0x2b7428f82448003 0x1430c81ef06c6) (w 0x202005c0030922 0x31c121400d80ba 0x1eb44908acb18b6 0x1f5464189130426)))) (q (q (w 0x19fc24186770fae 0x164c2ff85df0cd2 0x1d40408553000a 0x3e00080150046) (w 0x2264001814b0015 0x343eb400b801e 0x2c44784891696 0x8c000801500ea)) (q (w 0x2272000c669000a 0x644980010012 0x111c29680070a75 0x2444e80030002) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h28 h63 h64 h91 h122
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have good : Claims4 f s2691860 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3886,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1040 u92 92),Z2031,Z2812⟩,⟨⟨(R Z323 u5 5),Z4039,(R Z323 u5 5),(R Z323 u5 5)⟩,(R (R Z1256 u17 17) u27 27),Z2238,(R u57 Z3111 57)⟩,⟨Z547,(R Z1574 u27 27),Z2383,Z3467⟩,⟨Z788,Z1841,(R (R Z2641 u113 113) u123 123),Z3737⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3923,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1108 85),Z2062,(R Z2881 u64 64)⟩,⟨⟨(R u1 Z408 1),Z4067,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u28 Z1409 28),Z2262,(R u63 Z3231 63)⟩,⟨(R Z614 u92 92),(R Z1654 u92 92),Z2415,Z3566⟩,⟨Z810,(R u101 Z1889 101),Z2659,Z3775⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3949,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1166 85),(R Z2143 u58 58),(R u57 Z2920 57)⟩,⟨⟨Z477,Z4112,Z477,Z477⟩,Z1510,(R (R Z2325 u105 105) u125 125),(R Z3311 u127 127)⟩,⟨Z694,Z1753,Z2466,Z3641⟩,⟨(R Z906 u17 17),(R u101 Z1938 101),Z2681,Z3824⟩⟩,⟨⟨⟨Z177,Z3973,Z177,Z177⟩,Z1214,(R (R Z2222 u105 105) u123 123),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z502,Z4138,Z502,Z502⟩,Z1537,Z2349,Z3339⟩,⟨Z748,Z1797,Z2554,Z3689⟩,⟨(R (R Z983 u81 81) u91 91),(R u101 Z1995 101),Z2765,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3900,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1062 85),Z2043,(R u63 Z2823 63)⟩,⟨⟨Z344,Z4046,Z344,Z344⟩,Z1294,Z2243,Z3158⟩,⟨(R Z564 u91 91),(R (R Z1605 u91 91) u127 127),Z2389,Z3500⟩,⟨Z793,Z1845,(R (R Z2646 u113 113) u123 123),Z3752⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3929,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1112 85),(R u57 Z2074 57),Z2888⟩,⟨⟨(R u65 Z434 65),Z4071,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u28 Z1414 28),Z2266,(R (R u63 Z3235 63) u64 64)⟩,⟨Z618,(R Z1658 u92 92),(R Z2432 u127 127),Z3596⟩,⟨Z815,Z1905,Z2663,Z3782⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3953,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1170 85),Z2175,(R u57 Z2924 57)⟩,⟨⟨Z486,Z4117,Z486,Z486⟩,Z1514,Z2335,Z3319⟩,⟨Z714,(R Z1763 u97 97),Z2483,Z3652⟩,⟨Z924,Z1958,Z2685,Z3828⟩⟩,⟨⟨⟨Z183,Z3979,Z183,Z183⟩,Z1218,Z2226,(R u63 (R u57 Z3000 57) 63)⟩,⟨⟨Z510,Z4145,Z510,Z510⟩,Z1541,Z2356,Z3399⟩,⟨Z771,Z1809,(R Z2567 u58 58),Z3708⟩,⟨(R u28 Z997 28),(R u101 Z2000 101),Z2770,Z3874⟩⟩⟩,⟨⟨⟨⟨Z35,Z3907,Z35,Z35⟩,(R u21 Z1080 21),Z2051,Z2839⟩,⟨⟨Z374,(R (R Z4054 u27 27) u91 91),Z374,Z374⟩,(R u28 Z1302 28),Z2254,(R (R Z3180 u58 58) u64 64)⟩,⟨Z587,Z1609,(R u63 Z2394 63),Z3515⟩,⟨Z797,Z1864,Z2650,Z3760⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3933,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1133 21),Z2119,Z2905⟩,⟨⟨Z459,Z4077,Z459,Z459⟩,(R u85 Z1475 85),Z2270,Z3303⟩,⟨Z647,Z1727,Z2439,Z3611⟩,⟨Z819,(R u37 Z1910 37),Z2667,Z3787⟩⟩,⟨⟨⟨Z159,Z3959,Z159,Z159⟩,Z1191,Z2194,(R u57 Z2928 57)⟩,⟨⟨Z492,Z4124,Z492,Z492⟩,Z1519,Z2341,Z3325⟩,⟨Z720,Z1773,Z2487,Z3658⟩,⟨Z929,(R u37 Z1969 37),Z2689,Z3835⟩⟩,⟨⟨⟨Z187,Z4022,Z187,Z187⟩,Z1222,Z2230,(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨Z521,Z4163,Z521,Z521⟩,Z1546,Z2366,Z3425⟩,⟨Z775,(R Z1814 u97 97),Z2606,Z3715⟩,⟨Z1012,Z2017,(R Z2778 u53 53),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3914,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1103 85),Z2056,Z2859⟩,⟨⟨Z403,(R (R Z4058 u27 27) u91 91),Z403,Z403⟩,(R u28 Z1405 28),Z2258,(R Z3208 u125 125)⟩,⟨Z600,Z1636,Z2404,Z3524⟩,⟨Z806,Z1868,Z2655,Z3764⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3940,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1145 21),(R Z2138 u58 58),Z2909⟩,⟨⟨Z471,Z4106,Z471,Z471⟩,Z1500,(R u37 Z2278 37),Z3307⟩,⟨(R Z665 u69 69),(R Z1734 u33 33),(R Z2458 u64 64),Z3619⟩,⟨Z827,(R u101 Z1934 101),Z2677,Z3817⟩⟩,⟨⟨⟨Z172,Z3969,Z172,Z172⟩,Z1201,(R (R Z2217 u105 105) u123 123),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z498,Z4130,Z498,Z498⟩,Z1529,Z2345,Z3331⟩,⟨Z727,(R Z1787 u33 33),Z2547,Z3666⟩,⟨Z955,(R u37 Z1974 37),Z2693,Z3860⟩⟩,⟨⟨⟨Z290,Z4030,Z290,Z290⟩,Z1227,Z2234,(R u122 Z3090 122)⟩,⟨Z539,(R u63 Z1562 63),Z2371,Z3439⟩,⟨Z781,Z1820,Z2618,Z3721⟩,⟨Z1031,Z2025,(R Z2803 u117 117),Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3895,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1041 u92 92),Z2034,Z2813⟩,⟨⟨Z331,Z4040,Z331,Z331⟩,Z1288,Z2239,(R u57 Z3112 57)⟩,⟨Z551,Z1582,(R u63 Z2385 63),Z3471⟩,⟨Z790,Z1842,(R (R Z2642 u113 113) u123 123),Z3742⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3924 u27 27) u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1109 85),Z2063,(R Z2883 u64 64)⟩,⟨⟨(R u1 Z414 1),Z4068,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u28 Z1410 28),Z2263,(R (R u63 Z3232 63) u64 64)⟩,⟨(R Z615 u92 92),(R Z1655 u92 92),Z2417,Z3568⟩,⟨Z811,(R u101 Z1891 101),Z2660,Z3776⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3950,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1167 85),Z2161,(R u57 Z2921 57)⟩,⟨⟨Z478,Z4114,Z478,Z478⟩,Z1511,Z2329,(R Z3314 u127 127)⟩,⟨Z698,Z1754,Z2472,Z3644⟩,⟨Z920,(R u101 Z1939 101),Z2682,Z3825⟩⟩,⟨⟨⟨Z178,Z3974,Z178,Z178⟩,Z1215,Z2223,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z503,Z4139,Z503,Z503⟩,Z1538,Z2351,Z3341⟩,⟨Z749,Z1799,(R Z2562 u58 58),Z3690⟩,⟨(R (R Z988 u81 81) u91 91),(R u101 Z1996 101),Z2766,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3902 u27 27) u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1066 85),Z2045,(R u63 Z2824 63)⟩,⟨⟨(R Z349 u69 69),Z4047,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1296,Z2251,Z3166⟩,⟨Z565,Z1606,(R u63 Z2390 63),Z3501⟩,⟨Z794,Z1851,Z2647,Z3756⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3930,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1128,(R u57 Z2076 57),Z2894⟩,⟨⟨(R u65 Z437 65),Z4072,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1449 21),Z2267,(R (R u63 Z3236 63) u64 64)⟩,⟨(R Z640 u5 5),Z1712,(R Z2434 u127 127),Z3598⟩,⟨Z816,(R u37 Z1906 37),Z2664,Z3783⟩⟩,⟨⟨⟨Z141,Z3954,Z141,Z141⟩,(R u85 Z1171 85),Z2191,(R u57 Z2925 57)⟩,⟨⟨Z488,Z4120,Z488,Z488⟩,Z1515,Z2336,Z3321⟩,⟨Z716,Z1765,Z2484,Z3653⟩,⟨Z925,(R u37 Z1959 37),Z2686,Z3829⟩⟩,⟨⟨⟨Z184,Z4017,Z184,Z184⟩,Z1219,Z2227,(R u57 Z3001 57)⟩,⟨⟨Z512,Z4146,Z512,Z512⟩,Z1542,Z2358,Z3412⟩,⟨Z772,Z1810,(R Z2590 u113 113),Z3710⟩,⟨(R u28 Z1000 28),Z2009,Z2771,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3909,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1081 21),Z2052,(R (R Z2854 u117 117) u127 127)⟩,⟨⟨Z376,(R (R Z4055 u27 27) u91 91),Z376,Z376⟩,Z1305,Z2255,(R (R Z3181 u58 58) u64 64)⟩,⟨Z592,(R u28 Z1611 28),(R u63 Z2399 63),Z3517⟩,⟨Z798,Z1865,Z2652,Z3761⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3936,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1140 21),Z2122,Z2906⟩,⟨⟨Z463,Z4103,Z463,Z463⟩,(R u85 Z1481 85),Z2271,Z3304⟩,⟨Z648,Z1728,Z2450,Z3613⟩,⟨Z820,(R u37 Z1911 37),Z2674,Z3789⟩⟩,⟨⟨⟨Z160,Z3964,Z160,Z160⟩,Z1194,Z2195,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z495,Z4125,Z495,Z495⟩,Z1520,Z2342,Z3326⟩,⟨Z721,Z1774,(R u57 Z2490 57),Z3661⟩,⟨(R Z932 u81 81),(R u37 Z1970 37),Z2690,Z3854⟩⟩,⟨⟨⟨Z284,Z4024,Z284,Z284⟩,Z1223,Z2231,(R u57 Z3013 57)⟩,⟨⟨Z525,Z4165,Z525,Z525⟩,Z1551,Z2368,Z3427⟩,⟨Z777,(R Z1817 u97 97),Z2613,Z3716⟩,⟨Z1016,Z2019,Z2790,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3916,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1104 85),Z2057,Z2862⟩,⟨⟨Z404,(R (R Z4061 u27 27) u91 91),Z404,Z404⟩,(R u28 Z1406 28),Z2259,(R u63 Z3225 63)⟩,⟨Z609,Z1647,Z2409,Z3525⟩,⟨Z807,Z1869,Z2656,Z3769⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3944,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1156 85),(R Z2140 u58 58),Z2910⟩,⟨⟨Z472,Z4107,Z472,Z472⟩,Z1501,Z2299,Z3308⟩,⟨Z671,(R Z1735 u33 33),(R Z2459 u64 64),Z3620⟩,⟨Z883,(R u101 Z1935 101),Z2678,Z3820⟩⟩,⟨⟨⟨Z173,Z3970,Z173,Z173⟩,Z1202,(R Z2218 u105 105),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z499,Z4133,Z499,Z499⟩,Z1530,Z2346,Z3333⟩,⟨Z730,(R Z1788 u33 33),Z2548,Z3668⟩,⟨(R (R Z957 u17 17) u27 27),Z1983,Z2696,Z3861⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z4034 u27 27) u91 91),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1228,Z2235,Z3095⟩,⟨Z542,(R u63 Z1563 63),Z2376,Z3446⟩,⟨Z784,Z1824,Z2619,Z3722⟩,⟨(R Z1036 u92 92),Z2028,(R Z2804 u117 117),Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3896,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2035,(R u63 Z2814 63)⟩,⟨⟨Z334,Z4041,Z334,Z334⟩,(R u28 Z1289 28),Z2240,(R u63 (R u57 Z3117 57) 63)⟩,⟨Z556,Z1587,Z2387,Z3491⟩,⟨Z791,Z1843,(R Z2643 u113 113),Z3746⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3925,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1110 85),(R u57 Z2067 57),(R Z2884 u64 64)⟩,⟨⟨(R u1 Z417 1),Z4069,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u28 Z1412 28),Z2264,(R (R u63 Z3233 63) u64 64)⟩,⟨(R Z616 u92 92),Z1656,Z2421,Z3569⟩,⟨Z813,(R u101 Z1895 101),Z2661,Z3778⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3951,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1168 85),(R Z2165 u105 105),(R u57 Z2922 57)⟩,⟨⟨Z479,Z4115,Z479,Z479⟩,Z1512,Z2330,Z3317⟩,⟨Z700,(R Z1760 u97 97),Z2479,Z3645⟩,⟨Z922,(R u101 Z1940 101),Z2683,Z3826⟩⟩,⟨⟨⟨Z181,Z3977,Z181,Z181⟩,Z1216,Z2224,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z504,Z4141,Z504,Z504⟩,Z1539,Z2353,Z3352⟩,⟨Z751,Z1800,(R Z2563 u58 58),Z3694⟩,⟨Z989,(R u101 Z1997 101),Z2767,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3903,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2048,(R Z2829 u53 53)⟩,⟨⟨(R Z352 u69 69),(R (R Z4050 u27 27) u91 91),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u28 Z1299 28),Z2252,Z3178⟩,⟨Z566,(R u28 Z1607 28),Z2391,Z3505⟩,⟨Z795,Z1853,Z2648,Z3758⟩⟩,⟨⟨⟨Z87,Z3931,Z87,Z87⟩,(R u21 Z1130 21),(R u57 Z2080 57),Z2900⟩,⟨⟨(R u65 Z443 65),Z4075,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1458 21),Z2268,Z3301⟩,⟨(R Z643 u5 5),Z1723,Z2435,Z3608⟩,⟨Z817,(R u37 Z1907 37),Z2665,Z3784⟩⟩,⟨⟨⟨Z146,Z3957,Z146,Z146⟩,Z1180,Z2192,(R u57 Z2926 57)⟩,⟨⟨Z489,Z4121,Z489,Z489⟩,Z1516,Z2339,Z3322⟩,⟨Z718,Z1770,Z2485,Z3654⟩,⟨Z926,(R u37 Z1960 37),Z2687,Z3830⟩⟩,⟨⟨⟨Z185,(R (R Z4018 u27 27) u91 91),Z185,Z185⟩,Z1220,Z2228,(R u57 Z3002 57)⟩,⟨⟨Z516,Z4150,Z516,Z516⟩,Z1543,Z2359,Z3420⟩,⟨Z773,Z1811,Z2594,Z3712⟩,⟨(R u28 Z1003 28),Z2011,(R Z2776 u53 53),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3910,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u21 Z1083 21),Z2054,(R (R Z2856 u117 117) u127 127)⟩,⟨⟨Z400,(R (R Z4056 u27 27) u91 91),Z400,Z400⟩,(R Z1313 u58 58),Z2256,(R Z3183 u58 58)⟩,⟨Z593,(R u28 Z1617 28),Z2400,Z3519⟩,⟨Z804,Z1866,Z2653,Z3762⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3937,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1142 21),Z2124,Z2907⟩,⟨⟨Z466,Z4104,Z466,Z466⟩,(R u85 Z1487 85),Z2273,Z3305⟩,⟨Z650,Z1729,(R Z2456 u64 64),Z3614⟩,⟨Z821,(R u37 Z1913 37),Z2675,Z3810⟩⟩,⟨⟨⟨Z161,(R (R Z3965 u27 27) u91 91),Z161,Z161⟩,Z1196,Z2196,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z496,Z4126,Z496,Z496⟩,Z1521,Z2343,Z3327⟩,⟨Z723,Z1782,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3663⟩,⟨(R Z934 u81 81),(R u37 Z1971 37),Z2691,Z3858⟩⟩,⟨⟨⟨Z287,Z4026,Z287,Z287⟩,Z1225,Z2232,Z3052⟩,⟨Z530,Z1553,Z2369,Z3428⟩,⟨Z779,Z1818,Z2615,Z3718⟩,⟨Z1027,Z2022,Z2792,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3918,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1106 85),Z2058,Z2865⟩,⟨⟨Z405,(R (R Z4062 u27 27) u91 91),Z405,Z405⟩,(R u28 Z1407 28),Z2260,(R u63 Z3226 63)⟩,⟨(R Z612 u92 92),Z1648,Z2412,Z3545⟩,⟨Z808,Z1870,Z2657,Z3773⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3945 u27 27) u91 91),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1157 85),(R Z2141 u58 58),Z2911⟩,⟨⟨Z474,Z4110,Z474,Z474⟩,Z1504,(R u101 Z2304 101),Z3309⟩,⟨Z674,Z1749,(R Z2460 u64 64),Z3632⟩,⟨Z898,(R u101 Z1936 101),Z2679,Z3821⟩⟩,⟨⟨⟨Z175,Z3971,Z175,Z175⟩,Z1203,(R (R Z2219 u105 105) u123 123),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z500,Z4134,Z500,Z500⟩,Z1532,Z2347,Z3335⟩,⟨Z736,(R Z1791 u33 33),Z2551,Z3670⟩,⟨Z969,(R u101 Z1985 101),Z2753,Z3862⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4035,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u57 Z1242 57),Z2236,(R (R Z3103 u92 92) u123 123)⟩,⟨Z543,(R u63 Z1569 63),Z2380,Z3449⟩,⟨Z786,Z1830,Z2630,Z3733⟩,⟨(R Z1037 u92 92),Z2029,Z2806,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3897,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1060 85),Z2042,(R u63 Z2815 63)⟩,⟨⟨Z335,Z4042,Z335,Z335⟩,(R u28 Z1290 28),Z2241,(R u63 (R u57 Z3118 57) 63)⟩,⟨(R Z559 u91 91),(R (R Z1601 u91 91) u127 127),(R u63 Z2388 63),Z3496⟩,⟨Z792,Z1844,(R (R Z2644 u113 113) u123 123),Z3749⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3928,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1111 85),(R u57 Z2070 57),(R Z2885 u64 64)⟩,⟨⟨(R u1 Z420 1),Z4070,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u28 Z1413 28),Z2265,(R (R u63 Z3234 63) u64 64)⟩,⟨(R Z617 u92 92),(R Z1657 u92 92),Z2426,Z3570⟩,⟨Z814,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2662,Z3780⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3952,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1169 85),Z2170,(R u57 Z2923 57)⟩,⟨⟨Z480,Z4116,Z480,Z480⟩,Z1513,Z2332,Z3318⟩,⟨Z702,(R Z1761 u97 97),Z2482,Z3651⟩,⟨Z923,(R u101 Z1941 101),Z2684,Z3827⟩⟩,⟨⟨⟨Z182,Z3978,Z182,Z182⟩,Z1217,Z2225,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z505,Z4144,Z505,Z505⟩,Z1540,Z2354,Z3390⟩,⟨Z764,Z1808,(R Z2565 u58 58),Z3707⟩,⟨(R u28 Z991 28),(R u101 Z1998 101),Z2768,Z3873⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3906,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1078 21),Z2049,Z2838⟩,⟨⟨Z363,(R (R Z4053 u27 27) u91 91),Z363,Z363⟩,(R u28 Z1300 28),Z2253,(R (R Z3179 u58 58) u64 64)⟩,⟨(R u28 Z577 28),Z1608,(R u63 Z2392 63),Z3506⟩,⟨Z796,Z1862,Z2649,Z3759⟩⟩,⟨⟨⟨Z88,Z3932,Z88,Z88⟩,(R u21 Z1131 21),Z2117,Z2903⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4076,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1470,Z2269,Z3302⟩,⟨Z645,Z1726,Z2437,Z3609⟩,⟨Z818,(R u37 Z1908 37),Z2666,Z3786⟩⟩,⟨⟨⟨Z154,Z3958,Z154,Z154⟩,Z1182,Z2193,(R u57 Z2927 57)⟩,⟨⟨Z491,Z4122,Z491,Z491⟩,Z1518,Z2340,Z3323⟩,⟨Z719,Z1771,Z2486,Z3656⟩,⟨Z928,(R u37 Z1961 37),Z2688,Z3833⟩⟩,⟨⟨⟨Z186,Z4019,Z186,Z186⟩,Z1221,Z2229,(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨Z519,Z4152,Z519,Z519⟩,Z1545,Z2365,Z3424⟩,⟨Z774,(R Z1813 u97 97),Z2600,Z3713⟩,⟨(R u28 Z1007 28),Z2016,(R Z2777 u53 53),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3911,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1085 21),Z2055,(R (R Z2858 u117 117) u127 127)⟩,⟨⟨Z401,(R (R Z4057 u27 27) u91 91),Z401,Z401⟩,(R (R Z1335 u89 89) u92 92),Z2257,(R (R Z3184 u58 58) u64 64)⟩,⟨Z596,(R Z1630 u64 64),(R u63 Z2401 63),Z3521⟩,⟨Z805,Z1867,Z2654,Z3763⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3938,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1144 21),Z2135,Z2908⟩,⟨⟨Z469,Z4105,Z469,Z469⟩,(R (R Z1496 u89 89) u125 125),Z2276,Z3306⟩,⟨Z656,Z1732,Z2457,Z3615⟩,⟨Z822,(R u101 Z1932 101),Z2676,Z3816⟩⟩,⟨⟨⟨Z162,Z3966,Z162,Z162⟩,Z1197,Z2214,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z497,Z4129,Z497,Z497⟩,Z1527,Z2344,Z3328⟩,⟨Z724,Z1785,Z2541,Z3665⟩,⟨Z936,(R u37 Z1972 37),Z2692,Z3859⟩⟩,⟨⟨⟨Z289,Z4027,Z289,Z289⟩,Z1226,Z2233,(R (R Z3073 u58 58) u64 64)⟩,⟨(R Z533 u27 27),(R u63 Z1557 63),Z2370,Z3430⟩,⟨Z780,Z1819,Z2616,Z3719⟩,⟨Z1028,Z2023,(R Z2802 u117 117),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3919,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1107 85),Z2060,(R Z2880 u64 64)⟩,⟨⟨Z406,(R (R Z4063 u27 27) u91 91),Z406,Z406⟩,(R u28 Z1408 28),Z2261,(R u63 Z3228 63)⟩,⟨Z613,(R Z1653 u92 92),Z2413,Z3560⟩,⟨Z809,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2658,Z3774⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3946,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1159 85),(R Z2142 u58 58),(R u57 Z2919 57)⟩,⟨⟨Z475,Z4111,Z475,Z475⟩,Z1507,(R u101 Z2317 101),Z3310⟩,⟨Z683,Z1751,(R Z2461 u64 64),Z3635⟩,⟨Z901,(R u101 Z1937 101),Z2680,Z3823⟩⟩,⟨⟨⟨Z176,Z3972,Z176,Z176⟩,Z1213,(R (R Z2220 u105 105) u123 123),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z501,Z4137,Z501,Z501⟩,Z1536,Z2348,Z3337⟩,⟨Z741,Z1796,Z2553,Z3680⟩,⟨Z972,(R u101 Z1987 101),Z2764,Z3863⟩⟩,⟨⟨⟨Z300,Z4038,Z300,Z300⟩,(R u57 Z1245 57),Z2237,(R u63 (R u57 Z3106 57) 63)⟩,⟨Z545,(R u63 Z1573 63),Z2382,Z3458⟩,⟨Z787,Z1839,Z2639,Z3735⟩,⟨(R Z1039 u92 92),Z2030,(R u63 Z2811 63),Z3885⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
