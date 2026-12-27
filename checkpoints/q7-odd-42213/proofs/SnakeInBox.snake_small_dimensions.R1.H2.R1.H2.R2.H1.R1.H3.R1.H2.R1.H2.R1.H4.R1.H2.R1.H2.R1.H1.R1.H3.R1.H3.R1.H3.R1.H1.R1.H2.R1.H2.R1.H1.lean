import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2712254 : Store4 := (node (node (node (node (node (lf 57349) (lf 16174686383) (lf 12839366271999406604316) (lf 9445872513900345131196)) (node (lf 7674566190327676371080) (lf 68723570810925) (lf 1892455) (lf 3195173)) (node (lf 120407194837147) (lf 113812943986823) (lf 1135039063399170220) (lf 3260777)) (node (lf 1368103) (lf 53331750395977) (lf 2056403) (lf 126454441230366))) (node (node (lf 7231862348606289805445) (lf 11363464594523139899412) (lf 69825364418639) (lf 9445881521099197104318)) (node (lf 29139004465157) (lf 69823350956091) (lf 66527500755045) (lf 3424565)) (node (lf 86441664369572614550798358) (lf 936859236700815496) (lf 132507191861423) (lf 3424633)) (node (lf 1450121) (lf 123709085524113) (lf 16980549861) (lf 109964048269376))) (node (node (lf 1122313) (lf 12282290327) (lf 140202699579599) (lf 141304224555201)) (node (lf 47830836371463) (lf 140200551866527) (lf 16175145191) (lf 3293509)) (node (lf 53330676293663) (lf 7315497029) (lf 13577312604388730732592) (lf 3539327)) (node (lf 12685025453) (lf 122609976533143) (lf 16712130775) (lf 139651399532616))) (node (node (lf 13490069641) (lf 94905178124558541550665754) (lf 6913040483) (lf 3416479)) (node (lf 6715326495144419672198) (lf 12953575585) (lf 68727060930637) (lf 3178845)) (node (lf 123705863938193) (lf 6375989319) (lf 974899) (lf 86871887822876)) (node (lf 11879702695) (lf 8120770585) (lf 8523833435) (lf 125359358771296)))) (node (node (node (lf 1106053) (lf 16174817457) (lf 139103322218701) (lf 9445872510601273245884)) (node (lf 1204243) (lf 139100906021021) (lf 108203214755541699262988326) (lf 3227943)) (node (lf 837756402579759250) (lf 127008023109831) (lf 62129856897103) (lf 3211631)) (node (lf 1324114368627269638) (lf 62128917192721) (lf 1728691) (lf 1474612))) (node (node (lf 4764917767) (lf 11363716799950764670996) (lf 123710025195735) (lf 141304359002353)) (node (lf 86321931657349) (lf 35738356146207) (lf 66528037642341) (lf 3408183)) (node (lf 105014166282391) (lf 647245) (lf 1144046262788341966) (lf 3187075)) (node (lf 163831125229612) (lf 1522266157846519826) (lf 8523817079) (lf 126456722931776))) (node (node (lf 110510650499207) (lf 2039991) (lf 9371954918371161129118) (lf 9482770506746634698944)) (node (lf 84023517546408279781031942) (lf 7084410014100092207262) (lf 136905372803301) (lf 3162443)) (node (lf 35736342700049) (lf 15906513101) (lf 132507057856721) (lf 1179664)) (node (lf 15906218125) (lf 1108003719927611542) (lf 17114783927) (lf 1884262))) (node (node (lf 95118293082253) (lf 12819325083) (lf 1876069) (lf 3277079)) (node (lf 1677910037) (lf 125907840344261) (lf 13429734148748914294828) (lf 3318163)) (node (lf 7084274890716363292816) (lf 7449731087) (lf 811059) (lf 1277980)) (node (lf 11745419407) (lf 6376104027) (lf 16980598971) (lf 139653010145376)))) (node (node (node (lf 1089541) (lf 3557187603) (lf 1008927827197264028) (lf 14093884496544902529086)) (node (lf 10403094675) (lf 139100905971885) (lf 9076870068535266394310) (lf 3244331)) (node (lf 51129505521685) (lf 1035941177416278150) (lf 69826438291535) (lf 3457393)) (node (lf 127005875364007) (lf 132506252353743) (lf 8121131109) (lf 117659958689846))) (node (node (lf 13355786375) (lf 34638307581975) (lf 140202833862871) (lf 141304358969569)) (node (lf 1237015) (lf 69823216705567) (lf 13282196226605860044872) (lf 3375425)) (node (lf 8191075032088930599054) (lf 1794253) (lf 1974385) (lf 3416479)) (node (lf 12483674284) (lf 1761367) (lf 8523800679) (lf 1638472))) (node (node (lf 84122371432581) (lf 2039989) (lf 123710025212065) (lf 3195139)) (node (lf 118208171548823) (lf 35738356260913) (lf 16712016101) (lf 3342667)) (node (lf 88521357631633) (lf 13758931085) (lf 9445818464106941382832) (lf 100065759117336)) (node (lf 3288719375) (lf 8120967255) (lf 2039929) (lf 2080894))) (node (node (lf 918828892453707908) (lf 68723839311931) (lf 107598678058756990325784612) (lf 3522841)) (node (lf 10268893333) (lf 125358017388676) (lf 132507057823917) (lf 3342691)) (node (lf 1315079681447600132) (lf 14966972615) (lf 2007267) (lf 131951865233436)) (node (lf 16040452239) (lf 9224371956933029675162) (lf 14020088513050675347548) (lf 139653278580836)))) (node (node (node (lf 13221568645) (lf 12550840499) (lf 69825498701903) (lf 141304358887647)) (node (lf 29138736029715) (lf 9298023808194401697948) (lf 9076870068535266164902) (lf 3457327)) (node (lf 8117288054694580748428) (lf 110514274869385) (lf 132507192058063) (lf 3391859)) (node (lf 1450151) (lf 114912724066449) (lf 7852564533) (lf 131953610063926))) (node (node (lf 11208417415) (lf 11437512780695877238806) (lf 140202833862815) (lf 141304224751857)) (node (lf 47832447000599) (lf 140200686117051) (lf 128108608659657) (lf 3506497)) (node (lf 35736342749213) (lf 5436448837) (lf 13577312605488510992464) (lf 3383707)) (node (lf 7315267629) (lf 52232641372183) (lf 7986798647) (lf 126457259802696))) (node (node (lf 110511187370117) (lf 1116998272919437464) (lf 9445746397716005126304) (lf 3293443)) (node (lf 118209782145171) (lf 1441187619047702560) (lf 16175145161) (lf 3178841)) (node (lf 123705863954577) (lf 8707854109071898083468) (lf 958563) (lf 117657945423896)) (node (lf 7449468967) (lf 8120885273) (lf 2056315) (lf 131955757547606))) (node (node (lf 783713206245908614) (lf 35738221977629) (lf 9003074085041039229092) (lf 3440927)) (node (lf 10404368998033204142098) (lf 56630151012359) (lf 139104127590605) (lf 3408231)) (node (lf 12148056197) (lf 16040714383) (lf 2023651) (lf 1294366)) (node (lf 62126769446957) (lf 68725987057741) (lf 14020088509751603462204) (lf 139653412798566))))) (node (node (node (node (lf 155653) (lf 11879686289) (lf 139103322218715) (lf 9445872513900345000124)) (node (lf 7674638247921714299016) (lf 68723570810909) (lf 61029942616103) (lf 3227941)) (node (lf 120407060603027) (lf 127008023060679) (lf 1135037413527748780) (lf 3309933)) (node (lf 56628540203047) (lf 62128917192781) (lf 2056371) (lf 131951999451166))) (node (node (lf 1105927) (lf 11363716799950764785700) (lf 69825364418591) (lf 9445881518900173848766)) (node (lf 10182728842672787832836) (lf 35738356211759) (lf 66528037642343) (lf 3506485)) (node (lf 86441664369572614550798350) (lf 1044945627757707400) (lf 140203773452495) (lf 3449251)) (node (lf 1908873) (lf 132506252353681) (lf 16980549813) (lf 1572928))) (node (node (lf 13745036271623) (lf 1499317) (lf 122609976598687) (lf 141303956250849)) (node (lf 47832447049751) (lf 105015642808479) (lf 136904835915977) (lf 3211591)) (node (lf 35736342732825) (lf 7315628109) (lf 141303419363565) (lf 86871082516496)) (node (lf 15906250925) (lf 1108007568553951430) (lf 16712130743) (lf 1753174))) (node (node (lf 13490135177) (lf 12819341499) (lf 194620404039779) (lf 3547567)) (node (lf 7896026205551489900678) (lf 12953559201) (lf 68727060930605) (lf 3211615)) (node (lf 123708011454621) (lf 7449731143) (lf 1007715) (lf 98966515908636)) (node (lf 12819243183) (lf 1549291054145536024) (lf 8523833403) (lf 126458870415456)))) (node (node (node (lf 1204357) (lf 16174686353) (lf 123709890863261) (lf 2089087)) (node (lf 1543675923) (lf 139101174472885) (lf 131407277777095) (lf 3309863)) (node (lf 981886983952629915) (lf 118211393151111) (lf 62129856897071) (lf 3244399)) (node (lf 15503581351) (lf 123709085573321) (lf 9224480056518695862450) (lf 105565330604086))) (node (node (lf 4765048839) (lf 12685058213) (lf 140202833862875) (lf 141304359002337)) (node (lf 99516339626117) (lf 69823350956079) (lf 62129454227529) (lf 3424567)) (node (lf 122606352326807) (lf 745549) (lf 1080995317645164718) (lf 3219847)) (node (lf 1433773) (lf 14698602707) (lf 8121147495) (lf 131954281152576))) (node (node (lf 10268778631) (lf 16711606425) (lf 1843297) (lf 9482770504547611443392)) (node (lf 87421443301523) (lf 9371810785588751548574) (lf 132506789388489) (lf 3195211)) (node (lf 53330676293657) (lf 14027432077) (lf 9445818464107210014928) (lf 117657408552976)) (node (lf 1433647) (lf 1108007568553853078) (lf 16577781975) (lf 1966192))) (node (node (lf 112710479126669) (lf 9224227824150620029082) (lf 59930430971941) (lf 3293463)) (node (lf 1677910025) (lf 112713432342661) (lf 13429788193594314162220) (lf 3342687)) (node (lf 1351717) (lf 14027448519) (lf 111830139851395718072385586) (lf 117658213859356)) (node (lf 16040452263) (lf 6376087635) (lf 17114816731) (lf 126459138850916)))) (node (node (node (lf 2483200005) (lf 3959873587) (lf 1135028616763637916) (lf 14093884496544902398014)) (node (lf 10403111059) (lf 139100905971869) (lf 9076870068535266394278) (lf 3260715)) (node (lf 51131384602653) (lf 1035945575865442438) (lf 69826438291503) (lf 3482023)) (node (lf 127005338427527) (lf 123709085573265) (lf 8121131061) (lf 123157516910646))) (node (node (lf 10134610055) (lf 11437260579116744491030) (lf 123710025162911) (lf 141304358904033)) (node (lf 30238247673875) (lf 69823216672815) (lf 13282196226605860028488) (lf 3408193)) (node (lf 8191210140627843104918) (lf 1794255) (lf 62129856946225) (lf 3441021)) (node (lf 1417261) (lf 6376054807) (lf 8523800663) (lf 117661166649416))) (node (node (lf 9731907717) (lf 1581209) (lf 1153045214564942032) (lf 3227907)) (node (lf 118207768879239) (lf 35738356162593) (lf 15638241481) (lf 3227987)) (node (lf 123705863954589) (lf 15906611405) (lf 9445818463007429755056) (lf 105563317338136)) (node (lf 7449485359) (lf 6510272537) (lf 1693419988264583272) (lf 123159664394326))) (node (node (lf 87420906365063) (lf 33539064504349) (lf 130307766132933) (lf 3162395)) (node (lf 10805780631) (lf 1630279) (lf 139104396091597) (lf 3391845)) (node (lf 1315106069726666756) (lf 16040714439) (lf 2007251) (lf 100066161770526)) (node (lf 1450033) (lf 1810525) (lf 14020088513050675347516) (lf 131956831289446)))) (node (node (node (lf 13221601413) (lf 12148170899) (lf 69825498701855) (lf 9445881521099734106334)) (node (lf 29139004465171) (lf 9298023808193998979228) (lf 9076870067985174806694) (lf 3178801)) (node (lf 8117414157133615939732) (lf 128107132035271) (lf 132507192058031) (lf 3252619)) (node (lf 1368201) (lf 132506252353741) (lf 16980582645) (lf 136351656640566))) (node (node (lf 13355901063) (lf 11437512784544503480342) (lf 140202699612375) (lf 141304224751841)) (node (lf 30238650327059) (lf 140200686117039) (lf 15638257893) (lf 3522881)) (node (lf 18144022437905) (lf 6241787981) (lf 13577312605488510992432) (lf 3408255)) (node (lf 4094009381) (lf 103367511432038389123694614) (lf 7986667575) (lf 131954818023496))) (node (node (lf 13490004101) (lf 4228358203) (lf 1153045214564843680) (lf 3318163)) (node (lf 118208171532423) (lf 11806208975238779502624) (lf 16712016073) (lf 3211609)) (node (lf 123708011454623) (lf 5436465223) (lf 958515) (lf 126454038577176)) (node (lf 4228243471) (lf 8120967241) (lf 8523849851) (lf 136353804124246))) (node (node (lf 927837190414786694) (lf 68723839311925) (lf 8707908163813707907236) (lf 3490079)) (node (lf 10404369013426366930962) (lf 12027664488512367419398) (lf 139104127590573) (lf 3424615)) (node (lf 15369412773) (lf 8781650092566125265038) (lf 2023635) (lf 117658348077086)) (node (lf 62126769446929) (lf 53332555702301) (lf 141304224522429) (lf 136355548954736))))) (node (node (node (node (lf 155655) (lf 16174686381) (lf 123709890977949) (lf 9445872513899808129212)) (node (lf 7674638256168252850312) (lf 103916399665309) (lf 108203214782563847118798918) (lf 3309861)) (node (lf 120409073885339) (lf 118210990497927) (lf 1957999) (lf 3342701)) (node (lf 56628540137479) (lf 62128917192777) (lf 1859795) (lf 136350046027806))) (node (node (lf 1543626759) (lf 11363716799950764785684) (lf 69825364353055) (lf 9408965512754617893054)) (node (lf 86321931657363) (lf 35738356211743) (lf 62129454243913) (lf 3522869)) (node (lf 86441664369572614550765582) (lf 1044949476249747592) (lf 140203773452463) (lf 3473785)) (node (lf 1044931881714614408) (lf 8855378520966094717072) (lf 16443547829) (lf 117660629778496))) (node (node (lf 13745036271621) (lf 1581239) (lf 140202699579551) (lf 141303419248833)) (node (lf 47832446984199) (lf 140200551833775) (lf 16712016103) (lf 3227975)) (node (lf 35736342732817) (lf 14027432133) (lf 132507192107217) (lf 100065222246416)) (node (lf 15906218149) (lf 999917328870719638) (lf 17114783975) (lf 1835104))) (node (node (lf 86321394720901) (lf 12685107355) (lf 15504023779) (lf 3383707)) (node (lf 1253401) (lf 1613893) (lf 68726792429645) (lf 3244383)) (node (lf 123705863905425) (lf 5302181903) (lf 1007699) (lf 100066027552796)) (node (lf 11879702671) (lf 1549304248285069336) (lf 17114833147) (lf 131956428636256)))) (node (node (node (lf 1204359) (lf 3691421747) (lf 139103322218653) (lf 69826438225983)) (node (lf 1812111379) (lf 139101174472877) (lf 128108608413863) (lf 3162411)) (node (lf 1286173) (lf 127008023044231) (lf 69826572574799) (lf 3285391)) (node (lf 15503646887) (lf 132505178595529) (lf 2007157) (lf 109963377180726))) (node (node (lf 10134560903) (lf 9002857884217955877012) (lf 123710025195679) (lf 141304359002305)) (node (lf 810733705035423890) (lf 69823350956063) (lf 66527500738633) (lf 3522871)) (node (lf 122606218076311) (lf 181425459019852) (lf 1144046262788145326) (lf 3375485)) (node (lf 1532077) (lf 14430134419) (lf 8121147479) (lf 136352327729216))) (node (node (lf 110511187370119) (lf 1581237) (lf 6510321697) (lf 3162371)) (node (lf 118207768879251) (lf 9371810785588483047582) (lf 16175145189) (lf 3244363)) (node (lf 53330676293649) (lf 14832738501) (lf 9445818464107210014896) (lf 131951059927056)) (node (lf 3288719399) (lf 9076798001593970114710) (lf 16577781943) (lf 2031736))) (node (node (lf 112710479093893) (lf 1548349) (lf 107598678076773038304280644) (lf 3375385)) (node (lf 2214797333) (lf 125907571875973) (lf 139104396091621) (lf 3490145)) (node (lf 55528894341157) (lf 14966989007) (lf 2023669) (lf 123155772080156)) (node (lf 12819226767) (lf 14967087323) (lf 17114816699) (lf 131956697071716)))) (node (node (node (lf 4630683653) (lf 3691405331) (lf 1826911) (lf 14093884496544365527102)) (node (lf 7748434236364146507923) (lf 139100905906333) (lf 8781695141208057757862) (lf 3309867)) (node (lf 88521223397525) (lf 1646665) (lf 13503521126143398363182) (lf 3539313)) (node (lf 1035927981531652230) (lf 123709085556937) (lf 8389566565) (lf 125356540198966))) (node (node (lf 11208351879) (lf 11437512784544503578662) (lf 140202833862863) (lf 141304358904001)) (node (lf 30238650343447) (lf 69823216672799) (lf 132506789404901) (lf 3440961)) (node (lf 8191210140627843072142) (lf 14631420108) (lf 62129856913457) (lf 3539325)) (node (lf 3288703013) (lf 5839052823) (lf 8523800631) (lf 123158724870216))) (node (node (lf 110510650499205) (lf 2040001) (lf 1013431976714698912) (lf 3252619)) (node (lf 118209782161559) (lf 11806208975238779502624) (lf 136905372803273) (lf 3277139)) (node (lf 88521357598865) (lf 14832738445) (lf 974965) (lf 109961363914776)) (node (lf 4228243495) (lf 8120885321) (lf 17249018089) (lf 125358687682646))) (node (node (lf 96217938927759) (lf 68723570860085) (lf 130307497435301) (lf 3244315)) (node (lf 720660063086346376) (lf 56630151028807) (lf 139104396091565) (lf 3457381)) (node (lf 11611185285) (lf 13893165199) (lf 2007219) (lf 105563719991326)) (node (lf 35737416622097) (lf 68725987057755) (lf 14020088513050675216444) (lf 136354877866086)))) (node (node (node (lf 13221666949) (lf 1482805) (lf 69825364451415) (lf 9445881521099734106302)) (node (lf 29139004497941) (lf 1564735) (lf 1908841) (lf 3375413)) (node (lf 8117414155484147122316) (lf 114912455614601) (lf 140203907735759) (lf 3375481)) (node (lf 1450149) (lf 123709085556881) (lf 16712114405) (lf 138550679928886))) (node (node (lf 13356032135) (lf 12819292327) (lf 122610245099679) (lf 141304224751809)) (node (lf 47832446984211) (lf 105015911309471) (lf 136905372803303) (lf 3547567)) (node (lf 35736342749209) (lf 7315529805) (lf 13577312605488510795824) (lf 3441023)) (node (lf 7315234853) (lf 122609976631495) (lf 17114800375) (lf 136352864600136))) (node (node (lf 10268844169) (lf 4094124083) (lf 1153045214430625952) (lf 3326211)) (node (lf 118209782210711) (lf 1441187619047604256) (lf 1941613) (lf 3227993)) (node (lf 88521223381137) (lf 6376005711) (lf 1007735) (lf 131951596797976)) (node (lf 7449600047) (lf 6510157849) (lf 8389615707) (lf 138552827412566))) (node (node (lf 927837191354310790) (lf 68723839311917) (lf 9003056068993060733092) (lf 3522847)) (node (lf 87421711769747) (lf 118211393167559) (lf 139104127393965) (lf 3539303)) (node (lf 15369281669) (lf 1712209) (lf 2023603) (lf 123155906297886)) (node (lf 11216124826914795126800) (lf 68725987057693) (lf 139104127525053) (lf 139654083887216))))) (node (node (node (node (lf 141838207991812) (lf 132504104607917) (lf 139103053766813) (lf 9335178535360133824700)) (node (lf 7674638256168252833928) (lf 139100906021045) (lf 108203214782563847118798886) (lf 3211559)) (node (lf 120407194820755) (lf 127007083520135) (lf 69826572574823) (lf 3162479)) (node (lf 1324087980348203014) (lf 62127843385361) (lf 1859763) (lf 139648580960286))) (node (node (lf 2617434119) (lf 11363716796102272647188) (lf 105784551419033653416149022) (lf 141304359002361)) (node (lf 99516339626131) (lf 69823350956087) (lf 66527500755017) (lf 3359031)) (node (lf 88521357615255) (lf 1044949476249731208) (lf 140203773255855) (lf 3539321)) (node (lf 385069) (lf 1728595) (lf 2023543) (lf 125357211287616))) (node (node (lf 9731907719) (lf 1499289) (lf 140202699514015) (lf 9482770506747171700928)) (node (lf 84023517438318590189256710) (lf 140200551768223) (lf 15638257865) (lf 3293511)) (node (lf 53330676293661) (lf 14832771277) (lf 141303419363537) (lf 105562780467216)) (node (lf 15906349229) (lf 1108007568553951382) (lf 17114783959) (lf 1867876))) (node (node (lf 95117487743109) (lf 16845873339) (lf 15436906723) (lf 3178773)) (node (lf 18143619768341) (lf 1459208065542299652) (lf 68726792429613) (lf 3293535)) (node (lf 123708011454617) (lf 7449862223) (lf 1007667) (lf 109961632350236)) (node (lf 16040468655) (lf 1794139) (lf 16980599003) (lf 136354475212896)))) (node (node (node (lf 9798992004) (lf 3959857203) (lf 139103053652125) (lf 14093884496544902529118)) (node (lf 10134659219) (lf 103915996946589) (lf 131407143297191) (lf 3195179)) (node (lf 51129237069845) (lf 963883583378350214) (lf 69826572574767) (lf 3375473)) (node (lf 15503515783) (lf 114912858284177) (lf 8389599349) (lf 1490998))) (node (node (lf 11208302727) (lf 1499191) (lf 123710025162959) (lf 141304358969585)) (node (lf 810733705035423876) (lf 69823216705591) (lf 66528037642313) (lf 3359035)) (node (lf 105014031999119) (lf 1695949) (lf 1144045712428351662) (lf 3391869)) (node (lf 1532079) (lf 14698569875) (lf 8121147447) (lf 139650862661696))) (node (node (lf 13490004103) (lf 1482905) (lf 12986944728738600452128) (lf 3187075)) (node (lf 87421443301511) (lf 1581121) (lf 136904835899593) (lf 3293515)) (node (lf 88521357631641) (lf 15906480325) (lf 9445818464107209818288) (lf 86871619387416)) (node (lf 4228259887) (lf 6510272585) (lf 16577650871) (lf 2064508))) (node (node (lf 918828892453732493) (lf 35738222026805) (lf 107598678076773038304280612) (lf 3490073)) (node (lf 10330320810210796666888) (lf 112163609419908) (lf 132507057823949) (lf 3514795)) (node (lf 55528894275589) (lf 16040730831) (lf 2056437) (lf 126454307012636)) (node (lf 16040583343) (lf 14967070875) (lf 2072701) (lf 136354743648356)))) (node (node (node (lf 4630814725) (lf 12282405043) (lf 69825498701915) (lf 14093884494345342271550)) (node (lf 1220629) (lf 7084401006900703232156) (lf 9076843046387410583718) (lf 3326251)) (node (lf 103914654638235) (lf 114912455614661) (lf 140203907735783) (lf 3359091)) (node (lf 1368229) (lf 132505178579145) (lf 8389566517) (lf 126456051843126))) (node (node (lf 13355835527) (lf 11437512784544503578646) (lf 123710025097375) (lf 141304358772929)) (node (lf 30238247673863) (lf 69823216607263) (lf 136904835916005) (lf 3473729)) (node (lf 1318945) (lf 1679437) (lf 62129722695729) (lf 3359103)) (node (lf 4094042157) (lf 47834326425623) (lf 7986798679) (lf 125357748158536))) (node (node (lf 10268778629) (lf 2039961) (lf 1153045214564941984) (lf 3260675)) (node (lf 118208171532435) (lf 1441187619047702576) (lf 16712081641) (lf 3424599)) (node (lf 123705863954585) (lf 15906480269) (lf 1007733) (lf 1245208)) (node (lf 3154436111) (lf 5839069209) (lf 1153058410315284712) (lf 126458199326806))) (node (node (lf 113810124972175) (lf 35738221977645) (lf 9003074085041039229124) (lf 3359007)) (node (lf 1269787) (lf 56630687899719) (lf 132507057627309) (lf 3359079)) (node (lf 15369347237) (lf 16040845519) (lf 2056439) (lf 109961766567966)) (node (lf 62126769446959) (lf 68725718605853) (lf 14020088513050138345532) (lf 138553901154406)))) (node (node (node (lf 13221798021) (lf 33538661720085) (lf 69825364451359) (lf 9445881521099733975230)) (node (lf 29138736029701) (lf 35738356244535) (lf 62129454243941) (lf 3391797)) (node (lf 1302559) (lf 1044949476249747652) (lf 140203907735727) (lf 3408249)) (node (lf 1351817) (lf 132506252353737) (lf 16712114357) (lf 139650191573046))) (node (node (lf 7305658333200028598407) (lf 12819292311) (lf 140202699612319) (lf 141304224686305)) (node (lf 30238650327047) (lf 140200551866551) (lf 132506789404873) (lf 3178821)) (node (lf 35736342749201) (lf 6241755205) (lf 13577312605488242360368) (lf 3506559)) (node (lf 7315365933) (lf 118211661586583) (lf 16712130791) (lf 138551887888456))) (node (node (lf 110511187435657) (lf 8254890043) (lf 1859683) (lf 3350935)) (node (lf 118209782145159) (lf 1441187618913386528) (lf 68727060930661) (lf 3277145)) (node (lf 123705863938201) (lf 7449747535) (lf 974931) (lf 136349643374616)) (node (lf 91277957943850287122137102) (lf 8120967193) (lf 8389615675) (lf 139652339056726))) (node (node (lf 6493974569610265067656) (lf 68723839311901) (lf 9003074085041038983332) (lf 3178789)) (node (lf 102815008792731) (lf 127007486189767) (lf 1080994217999302828) (lf 3178857)) (node (lf 125906229436549) (lf 62128917192783) (lf 2056419) (lf 125354929586206)) (node (lf 11879702673) (lf 68725718491165) (lf 9445872513900345131228) (lf 139654889193596))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x200609c82a505b1 0x1f121edc3db0f61 0x184a401c7c307a2 0x16d415a88058bb6) (w 0xae415d81b0900f 0x157c2b286128573 0x157e39886f28577 0x1596304856f0c09)) (q (w 0x18162e384410785 0x1cba304c7390d4d 0xd3408e46f38e62 0x15c423f480986a2) (w 0x19fc0b9447b88f6 0x1c326864f08ff 0x203628386109017 0x203e2bd85810c35))) (q (q (w 0x24608a80910211 0x184c08ac567046d 0x204e21583349023 0x83411b4815886a) (w 0x17fa40cc0c3102f 0x171c1e3481b8bca 0x207e39c8736903b 0x32e06580cf001d)) (q (w 0x33e1e2857b0795 0x8921e2c42f05fa 0x95c3d64821813a 0x166c313881a9047) (w 0x1f3c27687c69037 0x15dc2ff48258f96 0x20a62308484904f 0x20ae39b87390e39)))) (q (q (q (w 0x1f9c3c2815b0f59 0x1eb639886b28f0b 0x208a365c72b0d95 0xe7c22947e784a6) (w 0x20b62f286029047 0x1c5e33287170ad5 0x115a417c59b0bad 0xb1c0d848318c6e)) (q (w 0x20d631385d69067 0x14fa350c7230d41 0xc1401f48378946 0x20ee304869c9073) (w 0x1a7241ec4d308ed 0xc0c24b46658cca 0x1bb637786ec907f 0xf22420c7ad0d3d))) (q (q (w 0x9543af48438606 0x183a3a9c7e70ea6 0x10cc1e347e78bb6 0x211e2ed8610908b) (w 0xf2a424c5e50c01 0xf2e2e38445060a 0x184a425c305019d 0x63c01f484d854e)) (q (w 0x214639c86b0909f 0x1ac2429c62b1059 0x75c11a48558c12 0xe7c22e41d783b6) (w 0x215e106822683b7 0x88242cc29d05b9 0x1f7a110c2290ab6 0x1c3a114c5bd0b82))))) (q (q (q (q (w 0x13b42b2470f8e72 0x196e32d866a90b7 0x1f32335c85505b9 0x20942b2485d8b36) (w 0x21862d1878890bf 0x1b3a431c507106d 0x6a419686950dd2 0x219e182800e90cb)) (q (w 0x1a5a434c28b0c05 0xf2234bc1a90cbe 0x1cc438f486b8ae6 0xd14192486d8d3e) (w 0x1cc434f486f8646 0x91c12b879a90e3 0x21d6279856490e7 0xafc0d84877881e))) (q (q (w 0x21464288736857f 0x210416f487985ba 0x1f140b387a290f7 0x57c0a7877c90fb) (w 0x21fe39187208efb 0x220e2e988818d6a 0x10cc067488585ba 0x1bde39c86f6910f)) (q (w 0x152a444c5e10c25 0x179c1f8488b89da 0x223e2048452911b 0x116a34ac6950351) (w 0x1cda448c1570872 0xbfc19a470f8e1e 0x131c1938325069a 0x22561b9852e9127)))) (q (q (q (w 0x152a44bc6450aa1 0xd3419a4899869e 0x116c22e837107da 0xebc08183f09137) (w 0xebe10285528207 0x1aa244ec56f0c3d 0x227e34f82370cc2 0x1eca065c0cb0ef1)) (q (w 0xb62450c30905fe 0x1a8439948a390aa 0x1cce3918732914b 0x1f0a452c8a50be9) (w 0x229e1ee87b10606 0x1cb202fc05f01e9 0x11342fa48a98c12 0x1ce4358872d05b2))) (q (q (w 0xa9c2da82350d4e 0x22a411a444d8bb6 0x176c15385b50bea 0x22a615382348d4f) (w 0x16d415388a30469 0x1eb63d6872e9157 0x95c3ab48ad85b2 0x22ba453c8a7115f)) (q (w 0x1132453c8a707a6 0x1cd2226c27b0b2e 0x1b2c38448b18cc6 0x1b5a384c515065a) (w 0x22c42f946d78e46 0x179430d48b18d5a 0x1cf439186aa9167 0x1a4438d86528d57)))))) (q (q (q (q (q (w 0x71428048b5800e 0x6c245bc47708fa 0x88a143c2870522 0x101c1f848b9841a) (w 0x13e423b48bb8202 0x22fe1068234917b 0xa540d848c18b6a 0x197c32e42898512)) (q (w 0x19762ed85f0852b 0x162a32fc2a71181 0x176c2fa48c18bce 0x23162ce85d69187) (w 0x894463c84105b1 0xdac27b83349193 0x152a465c5510a9a 0x175a466c5510386))) (q (q (w 0x234630e88cf8ade 0x140a40cc5bb1031 0x6c2469c54b119a 0x1eb42f948d58bda) (w 0x236627185f291af 0x1a338c6630ce1 0x11da329c6550ca6 0xd2428146558b3a)) (q (w 0x4ca46dc54d0aa2 0x198c35640ff81fe 0x198e33186a48d5b 0x6a2352c8b50351) (w 0x15a411a46918d22 0x23762b1846c916b 0x6c2366c6cd0659 0x1c42142c28f050a)))) (q (q (q (w 0x4041f8428f8e26 0x22a2388c5eb087e 0x19ac45448df8b6a 0x8ea335c5b5054e) (w 0x184a454c5b5016a 0x193400348e18ace 0xad4454464d8c9e 0x17ac21f86248c9f)) (q (w 0x16ec152823a9153 0x23962f2861c91c7 0x8ce11d85610465 0x17d211dc8a3117d) (w 0x1a7c39782250ace 0x1ca433946618cc2 0x1a7e16086248ce7 0x88a397c2a5117d))) (q (q (w 0xa042f948c7918e 0x1b2c37148e789c6 0x17b434f46cb865a 0xa640d6829a8d3f) (w 0xa6e41d82248533 0x2e413d86e391c6 0x1e3c3d18779041a 0x9ec06186e291c7)) (q (w 0x1d443a9874f041a 0x215411946e391c6 0x1d2c05a81fb05ba 0x1f643d2877b0f22) (w 0x1e243e786e30eb2 0x3c0418095012e 0x11741758351026e 0x20541ca8893064e))))) (q (q (q (q (w 0x16740d6826911b6 0x15cc2ba858d0b36 0x175c07182c900fa 0x17440c0842b0872) (w 0xdc4187861d053a 0x9540cd88cf0c36 0x12340cc82510316 0x1f1401e848f0b7e)) (q (w 0x10c43e240e3914e 0x38c2eb856f0c36 0x229c247848d0b7e 0x38c11e88d081c7) (w 0x1f44247848d0b7e 0x10cc22a40e384ae 0x8f61a784788333 0xb7a134c8a70f89))) (q (q (w 0x9a2187c27f0286 0x38e07187d10c62 0x9a621182ad0c25 0x12362a883490a99) (w 0x183a247c1e900f9 0x1c8c39e45758a0e 0x12dc23284968dc7 0x10bc1e1474f8b7e)) (q (w 0xeac21483c2902b 0x233e1d683c89127 0x187a468c5cf01b2 0xdcc29648db8872) (w 0x1444289886491c7 0x23ae211880691d3 0x1172476c5630909 0x1cda477c409072a)))) (q (q (q (w 0x1b8c37d46658cca 0x1cde219845a8dc7 0x23c61c8842f08b5 0x115a479c40b08b9) (w 0x17ca47ac429080a 0x1c4c37a48f789be 0x1c8639987208deb 0x163c3e747338bea)) (q (w 0x23ee276860091f3 0x23f63e585070f91 0x117247fc031092d 0xe7c2a849018692) (w 0xa5400349038996 0x241621880ce852b 0xafa03ac0750269 0x118424342bf858a))) (q (q (w 0x241e1838324858b 0x1aea484c4311039 0xe1c2a046bb8d7a 0x243623084889217) (w 0xc92487c07706f5 0x1bea488c39f097e 0x119424846fb8e46 0x19f635e867c8e47)) (q (w 0x2352134c5db04d1 0x1af6311861f0a3e 0x176411b829d0c3d 0x20cc35e49138ace) (w 0x20ce2e285170d3e 0x23540d882c10c3d 0x18842bb86228583 0xd601a848e8c43))))))) (q (q (q (q (q (q (w 0xf2a247c59310ad 0x16c440643cb81b6 0x215e2d486128c47 0x9a2426c5b51099) (w 0x17bc42f42698b66 0x244e2ae891290bf 0x1a32cc659000d 0x195c00346518ca2)) (q (w 0x195e34681a8800f 0x6a2346c68f0351 0x1a640ef41a98d26 0x986357826083bf) (w 0xcb2347c6c90659 0x1b4419646938d9e 0x1a6636983a8865b 0x118a1d4c6d50751))) (q (q (w 0x1c642b544638de2 0x19de39c86768ad7 0x15aa130c73904c1 0x1c4c0ef456b8e62) (w 0x19be377866e83bf 0x1c1a33dc6ef0cf5 0x1ca432b46af8e52 0x1a3e394868e8caf)) (q (w 0x1942340c72b0d01 0x1cac34646518e56 0x1a0e38d86828d1b 0x1b12344c71b0d11) (w 0x1c6c36e46c58e36 0x1a6638d86988d93 0x1a367c70d0e01 0x1c340d440078e1a)))) (q (q (q (w 0x1b0637486c08353 0x1b9a363c6e90d8d 0x1ba432c46d18dd2 0x1a4e37486928cb3) (w 0xb52369c88305bd 0x1b56152881910aa 0x1a9236ec2ad1109 0xc9a373c211041e)) (q (w 0x1ba6265839f05da 0x1bbe15280c3046d 0x125a378c59511ed 0x1c1e0c687018b9a) (w 0x23ac3a086ad046d 0x16b4061820d056a 0x13fc0e386028e1b 0x174c43682248e27))) (q (q (w 0x220416c4719841a 0x1ca613c86d28e37 0xab438dc71b0ba5 0x7ec26f890a8e57) (w 0x1ce626c83248e63 0xf543d8486d873e 0x23ae2c887c69103 0x22cc30f81ef0591)) (q (w 0xa943cf48f78bca 0x7ec442490b855a 0x220e4418800910b 0x245625484af0f6d) (w 0x12b63e384ad0f61 0x245e3e384a90f95 0x246625084a90fe5 0x1d8e13d827f0ec5))))) (q (q (q (q (w 0x114a389c7130bfd 0x9e436a491b8722 0x21ee43d82228dab 0x24760358399010d) (w 0xb9a03fc1f100fd 0x179430f491f8d7e 0x248e05986529243 0xcb2444c4171111)) (q (w 0xf221bfc37f0706 0x2d440849258b02 0xeac45d4811856a 0x25245dc5e7087a) (w 0x3f410d83ad01ae 0x85411b40fd814e 0x2482494c0b3124f 0xd4c27f492b8b8e))) (q (q (w 0x24be2f48602925b 0x185a498c35100e1 0x180a499c2b50836 0xbf4302493586a6) (w 0x141c2d88484926f 0xbcc18187f508c2 0x24ee2b382349273 0x24f60328055010d)) (q (w 0x248a49fc2b10c25 0x2d411b4923816e 0x212e06d884a9283 0x1bc24a1c4df08d9) (w 0x1f3c3e389458bb6 0x252622180ce928f 0x3a4a5c5df0be9 0x18424a6c0d701b6)))) (q (q (q (w 0x24ec4a7c1cf03a6 0xf0a49dc1cf039a 0x22ca4a8c5cb0606 0xa424449538c52) (w 0x74c0e682c48053 0x1bd637a872492ab 0xb9a014c0270051 0x145c2a849578672)) (q (w 0x256e230846c92b3 0x215a4aec0fb0245 0x12424afc2a10bc6 0x118401449618606) (w 0x16ac48649638b56 0x237646e85f2921b 0xb120e8c1d112b9 0x168c3e7495d8b56))) (q (q (w 0xbcc20a80ce92cb 0xaa615482dc92cf 0x22ca4b4c5e30c21 0x13d4424496b8a3a) (w 0x13a24b6c5a30522 0x124a349c6930e06 0x18520c8c51b0322 0x214430ac6170aba)) (q (w 0x101c19a461785ba 0x17a43034703881e 0x8dc2b3884c92df 0x1af24b8c609103e) (w 0x184a4b9c6350572 0xbcc0674975903e 0xc0c19249778162 0xe341cb833492f3)))))) (q (q (q (q (q (w 0x22b645688c292f7 0x7bc160497d854e 0x25b64b6892b1166 0x25fe30d857f0921) (w 0x1af237ec6ad0df9 0x235c16c4981858e 0x106420b86cc91af 0x10662da8610882f)) (q (w 0x260e3e884450ef1 0x20124c2c5050c29 0x137c2a04987903e 0xf342c284969313) (w 0x26362af846c9317 0x8da4c7c2fd0669 0x25c24c8c6b10c12 0xa9420d89718b6a))) (q (q (w 0x265617583269327 0x12419249978732 0x266e1c783249333 0x267643782f10645) (w 0x265a4b8c2a712e1 0x6418f405580aa 0xbc418f4997864a 0x26860f7852a933f)) (q (w 0x33a495c92b1166 0x3a4d1c30501be 0x147446949a5875a 0x147c163861c934f) (w 0x16f431785d69353 0x26b61b7852c9357 0xb72154c1f50551 0xf743de495592aa)))) (q (q (q (w 0xa9411b49af87be 0xac17d49b1816a 0xa8c0c182349367 0x61411c49b58b72) (w 0x1a4432c8923136f 0xd6c24249b98d2a 0x10ec1e1435b86be 0x2d415282329377)) (q (w 0x26e62dc89b88467 0x182c24880e30925 0x9ec2f940e38b7a 0x26fe1b98310937b) (w 0xe2c22d49c18916 0x4c40f6807a9387 0x1ee199842d0266 0x4c616581af0599))) (q (q (w 0x215a165c3710625 0x18fc2ff42cd882a 0x271e27685fe938b 0x21124e0c9c10c35) (w 0xbc47f49c981a2 0x23fe2778552805f 0x14aa4e5c0d5078d 0x3a245c3730916)) (q (w 0xbd4242404d809a 0x141c30a42f58a12 0x229e4538490939b 0x19524e7c46508f1) (w 0x229a32ac4b708ca 0x229e2df84b708ca 0x250a2bac5b10ae9 0x14e24a1c4610b2a))))) (q (q (q (q (w 0x1c3e28385750e1e 0x18424e8c39f0aa5 0x127c23749d38dc6 0x4b408c49d588c2) (w 0xe7c22d41198256 0x4b615282dc8257 0x1bd62e986f508d9 0x148c4ebc2ff0921)) (q (w 0x145c30d49d98b8a 0x18c07a49db8b8a 0x147421a862093bb 0x2786176832093bf) (w 0x267a421c5cb1085 0xe7c279899f932e 0xa3430049e393a2 0xa3627d85a10bca))) (q (q (w 0x26aa02fc15500bd 0x8344a0415589aa 0x279e2df85d693cb 0x264416c49e98986) (w 0xc0c261886e93d7 0x27be282848493db 0x175a426c5db1099 0x279a4f8c5bf097a)) (q (w 0xad44f249f3896e 0x27de0ac845a93eb 0xee1e1803b078d 0xb724fcc30b019d) (w 0x14b24fdc2a50282 0x125c248819306ee 0x170432185d68327 0x33c2b9819313fb)))) (q (q (q (w 0x125c01c89050792 0x11e20c9c5c1061a 0xe41e449ff89da 0x280e0a984569403) (w 0x281630d89a10c3d 0x165c1124a078b7a 0x9e41124a09841a 0x283618383229417)) (q (w 0xea4e3c5a1138d 0x1592507c5770b02 0x155c2e949019202 0x28462d782a70c46) (w 0x284e320816708ad 0x279250ac14305b1 0x10cc4254a179146 0x286e10682249433))) (q (q (w 0x115250ec39b08a9 0x4f416c4a1f872a 0x114a511c2a51443 0x78c2a74a258862) (w 0x27e606989f88a9f 0x1402374c0590dd1 0x119423e4a278392 0x2236214888c9453)) (q (w 0x23ea434c64110d1 0xa9c16b48fb8b42 0x172c18184989457 0x2362517c4c7145b) (w 0xa9c11b48d984fa 0x10e44fb4a31841a 0x7ec1c3853e93ef 0x28ce1d5803a870f)))))))) (q (q (q (q (q (q (q (w 0x21a51ac3ad1085 0xa4c47d4a3780d6 0x18a44b642938bca 0x28e617f832492db) (w 0xf0a51dc14705b1 0xeac1e34a3d8622 0x29061cf8326947f 0x17fa521c63f10b5)) (q (w 0x16842f284ed0c52 0x291e1318564948b 0xb624b5c43512d5 0xd3c1784a4984f6) (w 0x269a525c31f132e 0x269e319832f0722 0x33c1e3830d1349 0x1cc42749a58b96))) (q (q (w 0x2a4007484f861a 0x79c2964a4d814a 0xdcc0188312949f 0x1242528c31f064e) (w 0x7640c34a538b8a 0x243a244c4850912 0x129417a490f871e 0x156c2aa823685eb)) (q (w 0x6c4144896e8ab7 0x100c1d5888c92df 0xe2c1ca8334911b 0x129c25787f294ab) (w 0x71c13181b08fe7 0x89252bc6030bfe 0xeac4dd46e78dce 0x35406749bb8b8e)))) (q (q (q (w 0x7c41bc852a81ab 0x35621880d494b3 0x21252dc13905b1 0x213a52ec3a302ca) (w 0x11944b04047808e 0x25863558610909f 0x38a52fc34908ed 0xdb422e40e38a2e)) (q (w 0x298e15682d894c3 0x28d2071c4bd01c5 0x7c1774a65819a 0x13cc1cd8552803f) (w 0x2406204890094cf 0x29a60b283a308b5 0x24f2535c4310785 0x289a49ec1610742))) (q (q (w 0x18b41464a2786ae 0x18b6250890c851b 0x258a486c4a112b9 0x1704422495d8942) (w 0x21a62d18868908b 0x11a149c6290525 0x16d4499404781b6 0x1bbe2dd86ee81b7)) (q (w 0x1cc236ac1390da9 0x4fc15447318956 0x1c662d787188553 0x24aa499c5b51275) (w 0x128c508492b8b8e 0x1ca62c987289277 0x220a395c5a90e55 0x16a436e48838b5e))))) (q (q (q (q (w 0x16562ca88dc8dbb 0x2ba46ec63f13c5 0x1262056c0ad0016 0x1c62057c4950af2) (w 0x171c4b644958b26 0xc8c00e899c8933 0x1c6604788ce803b 0x89a467c4630e2d)) (q (w 0x18ac459496382de 0x278e1a7856492db 0x121a508c34d003d 0x22d60e981cf116a) (w 0x162e2f285c90b15 0xa4627a82910ac9 0x29b62d485af0f3d 0x115a226c20d0899))) (q (q (w 0x76429f4a6194c2 0xfac1d44a6f839a 0x8344c882d68753 0x31a4c8c2a70b6a) (w 0x31e11b8235004e 0x8d601c803d019d 0x29c60168031019d 0x2692415c82b0ba5)) (q (w 0x29ce005843301ae 0x29d62e583031125 0x29de38984fb0bfd 0x20be2e08639105d) (w 0x2382510c2ad1441 0x50446445618ac2 0x106c30985570ac2 0x1a2c0c448e1855a)))) (q (q (q (w 0x7642418a798cb2 0x25c432f808b017e 0x1d5a53dc6090836 0x29ec3c78a7d848e) (w 0x155c30a87cd0ba6 0x1ac4009841b0c26 0x238416c86b510fe 0x1f3243fc141055a)) (q (w 0x21fe43f8a7b87be 0x48409180250529 0x29fe050810f0136 0x155c43f86a10445) (w 0xab420d85610c26 0x1a8435a82d88d43 0x1122350c2ad0282 0x12e442746b587da))) (q (q (w 0x21fe124878e909f 0x1b7a540c2ad13ca 0x2a0e1f284b30d9e 0xe0c1f286c90d99) (w 0x95c3a84383870a 0x23409043858492 0x19cc333408d8116 0xe1207dc0a301f6)) (q (w 0x19ce3048a811326 0x14540b684b30911 0x11b2259c70b0d22 0x144c23f84b18962) (w 0x1b3419e84b3034e 0x1afc1af895706fe 0xda4091437f8dfe 0xfec08786cd06d3)))))) (q (q (q (q (q (w 0xa54345837f089e 0xed406086530cb2 0x18542b086ef079e 0x178c2b185571112) (w 0x23433380a30c26 0x4c156841b0282 0x29fc1b4832c86ff 0xe121b4c3fb021e)) (q (w 0xe043668653017e 0xf941b4844f06be 0x199c36c80a306fe 0x222454080130ba2) (w 0x106c0a0808d0c2a 0x12c40b94369855a 0xa21bfc1a70a26 0x1a4428a816d1506))) (q (q (w 0x1b2434086cf06fe 0xce41f286db0dbe 0xe0c347833d0702 0x3ec087844f06be) (w 0x193406080250246 0x155c33983690d5e 0x1bdc00985d10ac6 0x18245408141011a)) (q (w 0x178c30a88890cee 0x1bb4156841b0c26 0x1ac435986b90abe 0x2384156814105b2) (w 0x15840a088c70d42 0xab420d86130aae 0x63425d8492804b 0x28bc4d7408d88ca)))) (q (q (q (w 0x1e6c0c688730ebe 0x16d443f87db0fea 0x942d985b10b52 0xab420d86150a0a) (w 0x1d0435d82d8804b 0x50415680250183 0x1a5433a81d0804b 0x61a07dc6590ca6)) (q (w 0x152a087c6910d12 0x22fa091c4f3072e 0x60c28982b312c2 0x173c06c83c683a3) (w 0xd344f14339875a 0xda61f087cc86bf 0xdfe2d485ab0ff1 0x20e21c0c09d0ed1))) (q (q (w 0xe0e069823514e2 0xed634786e10801 0xf3e4d28311019d 0x88c11280131015) (w 0x183c1ae853887cb 0xa3c38e881f0a1a 0x6bc14b43fb8e4a 0x72403741af8356)) (q (w 0x8dc42a880080df 0x22043e14401854a 0x16ec05c8236889f 0x173404644b1841a) (w 0x12ce2ed880c811b 0x174a286c41f11d1 0x219228ac5db0e66 0x4f436e44e389c6))))) (q (q (q (q (w 0x6ec0df846e8b67 0x16f42cd88348377 0x183e42082d6837f 0x28f2339c19d08f1) (w 0x52c16e46778076 0x1a2e2c885d28d03 0x2192347c03d1401 0x228c25846a18a16)) (q (w 0x1ae62ed85f28d5f 0x89411b808b07c9 0x23643788185041a 0x176c2cb827b0cbe) (w 0x1bcc3a086630d5a 0x16c415384b30e76 0xde01b83108967 0x196235fc0991371))) (q (q (w 0xa844b446c992ba 0x1b661d084548d9f 0x17c236fc5a10c0d 0x17ca370c5dd07d2) (w 0x2192376c5df04ea 0x176c2ba46ef836e 0x16a441588048dff 0x7e416b470b8b1e)) (q (w 0x1d460a58a488e67 0xb62405c68d0d0d 0xcec29c480d853a 0x1c7c37984e10be2) (w 0x62229cc725051e 0x202e28785f19016 0xa8615582a10d29 0x185241ac8ed0c45)))) (q (q (q (w 0x15cc1e3480b9016 0x21062b184869073 0x7760ea81dd090d 0x1e06380070cd1) (w 0x14fa063c5a108f1 0x22121aec36706ba 0x18ac49046698292 0x1014205833490e7)) (q (w 0x23662ef85f29147 0x238613b816d0441 0x257625f839f063d 0x264e27684cb0aa5) (w 0x23624c2c985015d 0x178c49f48d984e2 0xd8c2f0832c8bc7 0x1852196c6150c26))) (q (q (w 0x57c0ed493f8a1e 0x55c3b041db881a 0x26be2bf84768ec3 0x278e3c9863f0f31) (w 0x249a500c4b508ed 0x119450040bd817a 0x28061518694924f 0x2902517c4c7063d)) (q (w 0x11e251ec06309b2 0x5de266817709e2 0x8662be821911ed 0x17e2032c0650041) (w 0x12ec5144a7f84f6 0x9bc13b86949453 0x2a0e031886c9503 0x1db2238c46108e1))))))) (q (q (q (q (q (q (w 0x27423b0c77d0ec2 0x24c08d476d89b2 0x80410281b08237 0x2a1626c81a50efb) (w 0xaf616182bd0361 0xdc4161c3730c35 0x79c1434a878626 0xe5c09186010aa6)) (q (w 0x1542544c5a309e6 0x88a545c39f09b2 0x1ca20b6c27702da 0x7540c44a8d83f6) (w 0x2a462878610951f 0x6c2549c1bd0445 0x14ea07fc2bd01fe 0x238c2494a958a1e))) (q (q (w 0x11ec5138020952f 0x20b6313882c944f 0xcd254cc0110cb1 0x1ea54dc393073a) (w 0x18fc4e3407b820e 0x23b628388ec953b 0x2a7e27684cd08f1 0x7227dc4fb0361)) (q (w 0x1c52550c4c7060e 0x159c3084aa38d76 0x142c0c18486954b 0x138627084e28a17) (w 0x175a271c5270c49 0x22da293c5bd0c62 0x103450142ef85de 0xb064c082c09407)))) (q (q (q (w 0x260629185c512d9 0x2a9e27782e908f5 0x2aa620184090669 0xb1254ac1f71529) (w 0x70c28042c593a6 0x2a0c44d8a3c8387 0xe5c2a94501873e 0x28f652589d093a7)) (q (w 0x16de2db85bb0f2d 0x2a0e0a984390255 0x14fa352c1850d49 0x7ec16e4aab8712) (w 0x7d430b414d829a 0x280614f8a0083eb 0x214e206828910a5 0x17fa556c2ad1399))) (q (q (w 0x168427c82e9135e 0x2a7c53382f0935f 0x265c18f819f0342 0x1d6a54fc39f10da) (w 0xa3415c4aaf84ae 0x18741bb8920851b 0x133c2eb42b98bca 0xbb40bf847c9563)) (q (w 0x27fe2d089fe82ff 0x1f863f284a90fc1 0x28a6176817d1451 0x264a54bca97092d) (w 0x128c3f54993873e 0xba445e47ed8fda 0x2a860278aa0917b 0x15cc2b7810507e1))))) (q (q (q (q (w 0x275e28c89d69567 0x1582290c5210a95 0x101c303456190a2 0x4dc4064ab58bce) (w 0x273e25a89ce901b 0x2a02295c52b11c9 0x17a427d48e58cb2 0x2ade485877289f7)) (q (w 0x1c4a55cc6ab1399 0x57c22e47138692 0x180c27d85649577 0xae429544fb8512) (w 0x2af613182968a57 0x2a02389c7130bfd 0x103427d4abf83ee 0x142628486a089f7))) (q (q (w 0x103c1cc806b06b1 0x115a1acc4f905d2 0x1584464440f9026 0xa9c30782248ac3) (w 0x6c498460f841a 0x1be1ab806e8d43 0x2a9a427c5cb109d 0x16744f949318996)) (q (w 0x25ae315896a93e7 0x1f9a533c63f14cd 0x163c32e4aa78b52 0x76e31f81da8cbb) (w 0x1b6205ec5bb0179 0x16745584ac182ca 0x28c62da8a309563 0x5fa561c6430255)))) (q (q (q (w 0x18fc4c9417f8b4a 0x286e2c98a1a9327 0x275a0c8c5cd0321 0x111424c45cd897e) (w 0x258e2cc89628933 0x239a4c5c5cb1315 0x16640b648e78b2e 0x26f62cb89bc82db)) (q (w 0x1ea4ebc59714fd 0x190c541407b801a 0x142e2dc850a94ff 0x74227dc5a109f5) (w 0x85c10c41d18b6a 0x23764c988dc8433 0x2a7a45ac1831169 0x16e445a49938c7e))) (q (q (w 0x264e26c8992916b 0x2a0e2cd863b13d1 0x2ab242cc6bb10b1 0xa9c40c86ab0846) (w 0xaf403a80fe953f 0x3fe49a884880eb 0x103a15ec1010265 0x10d44e1440f94c2)) (q (w 0xb62207c40f1552 0x133c19145618ac2 0xb1c271493585da 0xfb431042c7888e) (w 0x2a242a6841103c6 0xa4c4e384ed0996 0x179447d82870a3e 0x14407a42938c52)))))) (q (q (q (q (q (w 0x14ac13182c880a3 0x18e44f84411835e 0x138e3568a30888f 0xe7c143851f0a95) (w 0x1794314829311f6 0x10b422b429389da 0x24bc0d8454b8806 0x1fb22a6c5a3050e)) (q (w 0x15c430147ed9232 0x2c451849198afe 0x1eec25187b8925f 0x1f3454187c49513) (w 0x2b161c984549507 0x2b1e31f86290fd1 0x2afe16c8abf05b9 0x78c0d84ac98542))) (q (q (w 0x2b2e0fc82a083c7 0xb7a566c40d0ed1 0x2a02565c2d91596 0x69e5648acb034e) (w 0x8922b0c2ad0ac1 0xe841934ac9841e 0x8840da82de9597 0x4f43574acf84ee)) (q (w 0x2a0c3d84ad1854a 0x2a0e1eb83d307b2 0x2b4e13b81f90c1d 0x3141d9895f1015) (w 0x202e1538a310cbe 0x2024afca830ead 0x28a541c01b0032 0xfa051c64d0cce)))) (q (q (q (w 0x1cc040464d86f2 0xd141b7833480e7 0x2b561cd83348ccf 0xcd24e7c5a1139d) (w 0x9e44808acd14c2 0x57c3b4490184da 0x2b5e038808294c3 0x2b660d581ad0591)) (q (w 0x276a47dc57f11f5 0x1a840414adb8856 0x1a8604e8a1a8107 0x114a3f9c7f31511) (w 0xa6c2584a898716 0x10d621a89808537 0xb9a148c2910a99 0x59c28043418682))) (q (q (w 0xb640fc8a008a03 0x12e4193454d85be 0x44c08884949303 0x2b7614f868c8227) (w 0x11da1c7c38f1471 0x28c21a2c349068a 0x9e452d4a398172 0x1b660b086d894b7)) (q (w 0x125256fc1f31455 0x22c0514ae1813a 0x7f432b869a95c7 0x1a34137822283fb) (w 0x62453c868702de 0x8dc062816d0b32 0x1ab433188bf017a 0x131c24b40bd841a))))) (q (q (q (q (w 0x9ec46b40c58606 0x1a6e11f861e8313 0x174a572c5cf0862 0x146439147218e42) (w 0x2b9e2b983c28e47 0x62609e82ad0311 0x1242574c997001d 0xfdc0514aeb8986)) (q (w 0x26f2366c6530d9a 0x1cd43088aed8a66 0x183c34e8663103e 0x176c2cb820d044a) (w 0x10dc562460f8b6a 0xacc0c182c4958b 0x16d44fa42c58b6a 0x24ae315892a93eb))) (q (q (w 0x24c13281170211 0x2440104aef824e 0x3c0d681c9038a 0xec27f8317063a) (w 0x15942b685a10786 0x24c0938aef0c06 0x7161b487bc8123 0xb740e4caa30a79)) (q (w 0x1e4428381fb054e 0x1e943ec874b0fae 0x2ac42e085c30452 0xdf44f4839f0e26) (w 0x8a62cd85ff09ba 0xe942a4882f0f85 0x17fc19883330452 0x8a62f384030b36)))) (q (q (q (w 0xc763d883d70ead 0x7ec28381c905b5 0x1f243e587d1054e 0x170c3c787a30e92) (w 0xe7c50387131562 0x1374114831d13d2 0x166c30185ff04da 0x4dc2f383330f9a)) (q (w 0x55c0ad845306fa 0x726201845702b2 0x1d5a114c3d90ead 0xb6e2e887b106d2) (w 0x100c22b81570392 0x1c4c0bf8788863b 0x15b42bc831b0e52 0x28fc06785ab0946))) (q (q (w 0x41c093800f0f92 0x223450c8a7503f6 0x1e8c3a487c30f96 0x72411485e70ed2) (w 0x54c0ad815702b2 0xc741cf8457026e 0xa5a093c40308a6 0x29dc132847d0456)) (q (w 0xc5c18d86030e26 0xf1c067856d0af2 0xcc41d5888d0122 0x57c229839f0bce) (w 0xc42048c40308ae 0x2bbc08480cf001a 0xec188400d84ca 0x180c2b6867682ff))))))))) (q (q (q (q (q (q (q (q (w 0x6440d8400d801a 0xf0c01d80e10622 0x15b427a8549147e 0x45c48c86030aca) (w 0xccc1d5888d020a 0x40c093845308ae 0x124a081c4030bce 0x15942a485450482)) (q (w 0x24c57780e11232 0x342e58a3f0076 0x179c19983ab111a 0x115c0b1812708a6) (w 0x13fc1d181690806 0x180c2b281ad0b42 0x28fc0498aef0212 0xcc4199800d0b96))) (q (q (w 0x100c22984570bce 0x41644683ab024e 0x4140b081030749 0x114c22b83310666) (w 0x3cc51f41038806 0x41613c872a81e7 0x163442e8861095a 0x28fc3e88aef0c06)) (q (w 0x1de43b487a3153a 0x341d285cb13b6 0x40c509815f02ca 0xcc419983ab111a) (w 0x115c09b84530bce 0x113c006c1270806 0x152426887128207 0x5962ff84530bae)))) (q (q (q (w 0x1b5c39f82bb0775 0xbdc09086790cf6 0x3dc15a84230186 0xfc43e8878f0f92) (w 0x169c2de85c30b7e 0x1ec43e681650af6 0x40c42e87790f86 0x115c09b85e7001a)) (q (w 0xa5a006c1270806 0x45c1718169049e 0x49c22b83f104ca 0xe7c1988a770742) (w 0x100c3018453001a 0x2343e440f78bce 0x2484251878f135a 0x6bc55e87290daa))) (q (q (w 0x1da42d687cb0f12 0x57c43e81fb049e 0x1f0c3e682291426 0x3dc2bd83ab1562) (w 0xcc4301871314ee 0x115c09b844b0bce 0x1f2c09387790e92 0x114c006839f0742)) (q (w 0x2a3443e408d8806 0x1da43e185ad0452 0x112c5778117147e 0x1f2c3a48457026e) (w 0x15cc1f888610ada 0xe7c2d089170bce 0x341d0808d10ba 0x1ca207bc40308a6))))) (q (q (q (q (w 0x1da40fd87c30b5a 0x284c0af887d0122 0x1d2422b81370896 0x168448b88610f96) (w 0xe84046885d073e 0x2462018453001a 0xf640498a3f0f85 0x216430f41038212)) (q (w 0x1b742a087d10e2a 0x40c0b187a303f6 0x13fc0d680910eae 0x245c07b856509ba) (w 0x16342d0885d07e2 0x1f2c046856d0ae6 0xe7c1d087490ef2 0x4dc1be8127001a))) (q (q (w 0x179c198845708a6 0x4f43a1400d8806 0x4ec3a3408d8292 0x32048c08d0eea) (w 0x113c3e640f78852 0x42617e83c28207 0x1ec208bc42f1511 0x10bc084412187c2)) (q (w 0x268c19c8ae88213 0x49e217838b05fa 0x270a09dc2b71521 0x161424d4165885e) (w 0x25b20c8c5cb0786 0xdac19a41ad8b8e 0x8ae2b688268393 0x29aa120c56d15cd)))) (q (q (q (w 0x3dc19a42658b8e 0x2b8456642978c82 0x1f343c787570f12 0x1804145826d048a) (w 0xbc4239849d0517 0x29c42e08321064a 0x10bc0848241141e 0x3c52a8335022e)) (q (w 0x190407b8253131e 0x1274267828a8577 0xc8419282f108e6 0xcd408b842f14e2) (w 0x16042b9800f14aa 0x3dc129898f0576 0xb8c1af41178c82 0x23bc1ca802d0642))) (q (q (w 0x2492145c3050c82 0x21ac2ff42bb8aee 0xc82115c2bb0456 0xa2c115834f009e) (w 0x19041ca8409060a 0x38208bc117001e 0x155c2fc428b8012 0xc2452942bb8bee)) (q (w 0x36400742f78a46 0xa0c35040d981be 0x171c218887281bf 0x181c2f2864a862f) (w 0xb341e3431b8aca 0xb362bb85810bb2 0xc762be85890785 0x921afc9750d61)))))) (q (q (q (q (q (w 0x12dc23e43a384f2 0x177c2ee84e0874b 0xa6e106829a8777 0xb5a23ec64313e1) (w 0x13b44e7449b84f6 0x16a4415861089eb 0xed227fc58f0bb6 0x1b2c213453d8686)) (q (w 0x6b621881ac8a8b 0x287a2a4c5110a89 0xdac188457b8816 0x18dc218845a8b4f) (w 0xabe15789688b87 0x179e24389b30909 0x238a2fbc15b0e6d 0x12dc3a784930a4e))) (q (q (w 0x115a2fcc5bf0b3a 0x52416f4607868e 0x172c062464b83f6 0x19de1d08198818b) (w 0xf0a03ac0dd00e9 0x34444346798b82 0x128c28384fe8cf7 0x83413d89ea8d43)) (q (w 0x85c2d1858a8d97 0x12440f5852c8b47 0x10bc01d4491892e 0x1b5e214803a8dab) (w 0x32389c1671061 0x297c45b472b8c56 0x25523a3c31f0e7f 0x1ca0eec46103ba)))) (q (q (q (w 0xbfc4cf40498092 0xc2439140738986 0x165c13d88c685ff 0xdcc1bb80ce8e47) (w 0x172c1848814904f 0x20c60f8852c902b 0x21a380c4650e01 0x51416f485980ba)) (q (w 0x10a451f486b84fe 0xe44321845290e7 0x167423283a490fb 0x221e181895c874b) (w 0xc4a446c4d5105d 0x22de00480591302 0x8340a1809d1191 0x21341b3861091c7))) (q (q (w 0x26c013881f0d9a 0x27ac1ff86b10026 0x25f416c87231192 0x16d42ed820d1156) (w 0x9fc2cb82a711c6 0x206615288188d9b 0x242248cc63312b1 0x149c2b7857315ca)) (q (w 0x13de27b89d29243 0x1244197836f00e5 0x2a407a407395d6 0x7c60f8807c8923) (w 0x6c2456c2ad1159 0x4a422d41b183de 0x25564b886b0924b 0x26924aec0d7001d))))) (q (q (q (q (w 0xe4456a494d929a 0x25c60b0845c92db 0x38a4b6c42912d9 0x2812071c9f10ae2) (w 0x9042b782fd0606 0x170431884310a4e 0x15440e381b092eb 0x256a0d8c2630aa6)) (q (w 0x122c1e141c7893e 0x187c2b785810bae 0x160430f448b8b7a 0x23fe1cb88fe92b7) (w 0xc4217fc5cb05fd 0x19724c0c9bb1466 0xde40f8465d8e42 0x26ce2e789ca83e3))) (q (q (w 0xdac4e1c80f0c09 0xa9c20c436b86de 0x1bdc40f88348833 0x16a428a48358a0e) (w 0x20ac4e645158b1e 0x26de01489b69057 0xa362e3828d0571 0x125a15cc2f30909)) (q (w 0xc0c23284b903d6 0x7ae294852d0b96 0x43a08ac1150831 0xe844fb45298056) (w 0x24ae218892a8a5b 0x243a026c0590099 0x171c4a9490f904e 0xbfa4a9c51d0882)))) (q (q (q (w 0x54403a42ff896a 0x12d62e3897280eb 0x25ce214842f0669 0x281235cc58f0d71) (w 0x7bc45949cb8bd6 0x273e2f2861f14ae 0x11520f6c1ed00f9 0x16521a5c34b06aa)) (q (w 0xb721aac55f0de6 0x12ac1c342dd854e 0x125c18c83a4870f 0x1194267819b033e) (w 0x150c0e144cf8b7e 0x1df20e1c493034a 0x150e2a8861b0bda 0x70613181c103c5))) (q (q (w 0xf0c48283ad01c1 0x1da20f1c5c70862 0x23022cac7a304fe 0x2ac00745ed8756) (w 0xda43af40a7814e 0xd4432a40ab8f7a 0xd0c384435186ae 0xd9c1f481d30a6a)) (q (w 0xb5c2e988c3137a 0x1c7c39a88570c22 0x21c4331881f0d66 0x176c2c785a90d3a) (w 0xfa4384435784f6 0x18440e9853306ce 0x1aec2d482d710ae 0xd0c38e881f0e4e))))))) (q (q (q (q (q (q (w 0x9ec46185db137a 0xda638f86f30b1e 0x13d230dc397064d 0x13d627689271422) (w 0xb6232ac64313e5 0x2a3c11c470981ce 0x27bc31247bd846e 0x17ca42bc5d90ac6)) (q (w 0x6e613e82d70372 0x9fc16b87ad1185 0x166c22347ad854e 0x38e31780e2888f) (w 0x22f2395c42b0e55 0x191428048bd8b42 0x170e0b385c28a03 0x2baa376c5970dd9))) (q (q (w 0xeac36b48c18b7e 0x19de0ac86768daf 0xaba47fc4cb11fd 0x11041b542af8b6a) (w 0x6c60e081b086d7 0xa4a0e0c4411385 0x11942fc42938996 0x20d62d888348bf3)) (q (w 0x622493c5b9136d 0x104414c41898b2e 0x1ce2df80728533 0x1f205ec5bb0179) (w 0x206043808103ca 0x2b6a0f2c2e9064d 0x1af2208c6330bd6 0x234a2e4c5c9057e)))) (q (q (q (w 0x78424948999132 0x7862e2857f11aa 0xcd21bdc39106f5 0x221c17f8a7505d2) (w 0x26de319889091ab 0xfa62ee83e90be9 0x28824aac95514c5 0x2082134c26910a2)) (q (w 0x3a410c5970506 0x96c11b40d381a6 0x12e441f49c384ba 0xea41fc5cb08ca) (w 0x10624e9c5c70862 0x3060a182a70182 0x1cda264c4c913f9 0x2a6a303c4330c0e))) (q (q (w 0x103447ac45d11ea 0xe5418849ef82c2 0xcbc2298a0f0786 0x2a9a4f8c5810aee) (w 0xaf21b1c36106c6 0x3a15ec43f029e 0xdac22d443f809e 0x2486318892093ef)) (q (w 0x284622b834708b5 0x23220bfc17f0481 0x135c4fe4a13841a 0x5240fd82dc943f) (w 0x16602c849085bb 0x28ce18f834d133d 0x14b2529c89b1481 0x15ec4c7452d8c62))))) (q (q (q (q (w 0x40420283f094af 0x256631a89588203 0x242252fc1370da5 0xc92531c0cd075a) (w 0x118437a43018602 0x26da37ac5910942 0x7ec43549b7873e 0x2666183899890d7)) (q (w 0x255e34a86c112ad 0x29ae138821313d5 0x10e4318889d0a4d 0x1db60d0876c913b) (w 0x2902479c15311e5 0xd361a683530eda 0x5fa1a9c59d0991 0x16c193417f8ae6))) (q (q (w 0xd2423d44c985da 0xba4437831f033e 0x25ec02d89948edb 0x17544e04995866a) (w 0x14605480508bab 0x22124e0c2a30cad 0x29de2d782a5027e 0x3444a680570921)) (q (w 0x272e19989ca8923 0x222a01bc375006d 0x152c19a43758c7e 0x23bc207454b91de) (w 0x222e1b08484881f 0x8dc49380bb0cb1 0x19fc34286570426 0x11b40da801702e2)))) (q (q (q (w 0x1ab42af86f708de 0x1184393871f0e3a 0x1b5c36a833482e3 0x11b631f888e8427) (w 0x4c05d80bf0145 0x3d205fc9eb0147 0x2a44349405d80ba 0x2014308836710ca)) (q (w 0x195e476857486cf 0x290220bc923082d 0xe7c44d82cb0062 0x19fe50c800e8063) (w 0x77a080c42d0201 0x75c2898183116a 0x24cc0ef46858566 0xacc0eb85130306))) (q (q (w 0x27d4355880683af 0x8e40ea86a483bf 0x75610685af102e 0x1a4e2e3843b147d) (w 0x1ae236ac4310b91 0xc0c4cb47218e42 0xa0c3904807897e 0xe043c4488f8b26)) (q (w 0x16b42d587d6916b 0x81e10384f691db 0x117227bc3d90f85 0x13fa1f6c45b07da) (w 0x10a441149278a0a 0x6f60de82209267 0x219235cc2810d72 0x1da2158c2b1056e)))))) (q (q (q (q (q (w 0xf7c3ab42b787fa 0x92e125875690cb 0x119418182ed0e8d 0x28fe2b389bc8e8f) (w 0x622134c2690ef1 0x9a43e841898bb6 0x702134c7570f86 0x1172544c5230612)) (q (w 0x9f434b439d873a 0x28fe51f8224951b 0x294a547c2490f25 0x4f42b04a53873e) (w 0x2a7605387688ac3 0x279a06cc0d91085 0x25c24f3c59b0c76 0xa7c5354971881a))) (q (q (w 0x1d7612b875c94d7 0x3e607c85df04c1 0xc8c05786670649 0x124c282841884c3) (w 0x1a9c3968181103e 0x1e222efc5db1186 0xa944f5466784a2 0x18543558a30954f)) (q (w 0xf0c1e484150162 0x2bc2828adb854e 0x2b8643f85bf0606 0x197c05881811315) (w 0x17443a9498b9462 0x34e06989a48ea7 0x34e06980cd1349 0xe924a4c0d11291)))) (q (q (q (w 0xbc483423d847a 0x22de17688b6920f 0x265a4d2c627139d 0xbc1914ae594aa) (w 0xe4130402f860e 0x1494245402d805a 0x5841ce40398c42 0xe760b088f484c3)) (q (w 0x1ec2245c5e10a89 0x119411e43dd87ba 0x1aac20c423d896e 0x148c22088b28a4b) (w 0x1aae1e987c28a8b 0x17c247ac27911c5 0xb944c64ae784de 0xc8c35485350a66))) (q (q (w 0x6040cd88bf0cd6 0x52c57082a715b6 0x1e8c2c2845f0b6a 0x6fc31e80730fa2) (w 0xf7426189e90606 0x8342df87c30f96 0x3944af859b10fe 0x16642348447115e)) (q (w 0x9bc46442e58cce 0x2cc04f8a788c7b 0x83415389eb1192 0x279a335c5b50b32) (w 0xb9617287c5098a 0x26363a086ad13e9 0x257c3e181eb07b9 0x6fc45780e5088e))))) (q (q (q (q (w 0x12dc4f387c5114e 0xf72223c2e50f8e 0xdbc3a7819b064a 0x1f1445384470612) (w 0x1f0c3e384b713ce 0x22bc072895f05ca 0x17c40e58a9685cb 0x181a0e5c4810302)) (q (w 0x26ec19a415b82b6 0xc942a3836f135a 0x20fc3b684cf0316 0x27cc2618303109e) (w 0x111c35587c4888f 0x1aac45744cf915e 0xc0c4dd46ab8f8a 0x151c4cf474f8d56))) (q (q (w 0x1aaa2a3c4c31182 0x19242a3876d8606 0x133c17283350e9e 0x19222a3c25513d2) (w 0x151c2e689d904aa 0x130c17285bf13d2 0x24178802e8a8f 0x17360cd8496805f)) (q (w 0x3823a7c4c30b7e 0x229e42183c3087a 0x267400583350d56 0x23044cf836f0e9e) (w 0x22bc072887f045e 0x133c2a3802f0ae6 0xbe3b685bf0986 0x1f442a3c1df0ef1)))) (q (q (q (w 0x1f3c19a89bb087a 0xb9433388af10fe 0xf0c4cf836d082a 0x130c2df86ab0606) (w 0xbe0178585099e 0x1aac062819b13d9 0xdb60178571018b 0x1122062c0c5005d)) (q (w 0x2bc007861901ae 0xf0c0cd805b009e 0x1aac18189ed1086 0xcbc26185bf0b0a) (w 0xdb44f4802f0662 0x1494518402f818a 0x190c54540c58bb6 0x264428281f30f96))) (q (q (w 0x9ec45780b9018a 0x21fc33382e50f9e 0x1f2a1b6c02f0f86 0xdb61b687d101c6) (w 0xa74153889d0fa1 0x31221ec87f0b7e 0x14b43e885db15da 0x1bcc35887490936)) (q (w 0x1abc35486090292 0x2b443bc843d0962 0x130c457887f0172 0xbc3e7866704f6) (w 0x1e8c1b687c305ca 0x10540ef877486db 0x3c570867914e6 0x1f440cd804f0b0a)))))))) (q (q (q (q (q (q (q (w 0x21fc23e852700e6 0xb943e78667115e 0x29d45728447133a 0x130c1b68303005e) (w 0x1cc2b885cc80e7 0x111c53a8ae5133a 0x130c2df836d0606 0xf74017c255005e)) (q (w 0x1bc43e34073915e 0x38c2ce89130f96 0x1f4429386310862 0x131412a87a31462) (w 0x199c2df87c50f86 0x3ac17287cf10fe 0x1a743048283115e 0x1f3c41086630e6a))) (q (q (w 0x199c10682e500e6 0x149a075c8af10fe 0x66e01785bf0baa 0x16d42ed8945119d) (w 0x11f43e5819b0fa2 0x16042b983a7052a 0x211406780090022 0x2dc3bc8433129a)) (q (w 0x120405880b50166 0x165c43f820d115e 0x9543d1419b8cce 0x66c0778143052b) (w 0x1cd407587c50f86 0x1a7435186630cde 0x1cc3e788210506 0x274172887f041a)))) (q (q (q (w 0x115a075c667115e 0x177c36583f3026e 0x165c106827b054e 0xf1c05887a30b6a) (w 0x105421985468337 0x190c2b885730336 0x21fc2df84bd08fa 0x138a0cdc667115e)) (q (w 0x251c46b873501ce 0x1f1c3e584df0c1e 0x66c3d1827b054e 0x165c457887f0bb6) (w 0x95433382e50f9e 0x1d24147873081cf 0x1adc3d887c70f96 0x4dc3d1827b05b2))) (q (q (w 0xe422b839d053a 0x10c454480e31146 0x199c07387d10c62 0x1f3c12a8769005e) (w 0x23201cc7c505ca 0x17e4249813700fe 0x6740cb819f0e46 0x8f41a88a7302d6)) (q (w 0x8342df82ef001e 0xbc17288af0cce 0xa9c23281930caa 0x12dc29387d110fe) (w 0x1ab446f407f8b3a 0x70c2f981810e6a 0x8f423c801909ba 0x9ec03f817d074a))))) (q (q (q (q (w 0xb9443f820d0b7e 0x27cc23286670b2e 0x12dc29387d10bb6 0xe43e287a30b3a) (w 0xb9403987cf04aa 0x1d4200cc7c301d6 0x176c153841910a2 0x1ce15286ca8073)) (q (w 0x27ac0ec80b70cd5 0x9ec01c844d054e 0xe62da820d0296 0x6645783d70031) (w 0x6600c802f0f61 0x28e406285331161 0x165c05c827b1322 0x9543d0402f8bb6))) (q (q (w 0xa0454985f280ff 0xf40d2408d8b2e 0x29445258319150e 0x5ac0f98a8b13a2) (w 0x21c4358822305aa 0x206415286a90c12 0xe7c1d8820d027a 0x22d414e829a81c7)) (q (w 0x38c3bc8a7f11b6 0x1f3c2b7858d04f6 0x1e8c55881bf1356 0x9443c480190f62) (w 0x38e12a86310b7a 0x2c030820b15ad 0x3840b48ad900fa 0x274c48488a30252)))) (q (q (q (w 0x269c1a6851f0c3e 0x114c2a1856f0ae6 0x149c1a9839f0256 0x16f43d287a10862) (w 0x92412a863104ae 0x2c444f8a0880fb 0x187c48488b5053a 0x15bc2b989a71146)) (q (w 0x10c429383531046 0x1f243e187b10b72 0x6fc3e7807d04f6 0x1e2400c820d01c6) (w 0x1e3c31885bd04a2 0x1f612b87570492 0x1d2414e81490d95 0x2b443bc852d11b6))) (q (q (w 0x15bc13d87570172 0x1f3c3e185b70a4e 0x1e2403e8975037e 0x642de825704a2) (w 0x1e8c31887b10492 0x1f6124878f04aa 0x1f603e84db0f61 0x6b41b58925104d)) (q (w 0x5fa071c4311256 0x39e2b782410586 0x9243cc40eb8862 0x1dbc4718aae82ff) (w 0x6425982a70ec6 0x9543d187890b2e 0x1f4443f82510f9e 0x444112419380fa)))))) (q (q (q (q (q (w 0x165c10686cd1186 0x1bcc333811184fe 0x21343a0873b0cc6 0x64c3d587fd0ee2) (w 0x105403e825510fe 0x18451b41938f9e 0x10b43a683350742 0x7cc09b8149086e)) (q (w 0x288c16b82d90f06 0x66e13d8666832f 0x21343a086bb032e 0x1d740bf8415054e) (w 0x9543dd87ab0ffa 0x5fe0c987cf00fa 0xe8403081e50669 0x1d143ca8437085a))) (q (q (w 0x288432589450ee6 0x1d0439d86bb0de6 0x9243cb879f0dfe 0x5fc20a801909b6) (w 0x1e320c9c7cf00fa 0x64c1c241978492 0x93c3c44193832e 0x1f3c0cd8192832f)) (q (w 0x954124878a8327 0x5bc4ab41938326 0xb1438781c70dda 0x157c28384df13aa) (w 0x1bcc2ed88e70b2e 0xc4a0cdc6ff0e76 0xba418f8327009e 0x10dc2168a55066a)))) (q (q (q (w 0x1d4c4fa87750866 0x1ab426d81930f4e 0x1f43d786ff0e82 0x1f3c12a80190f52) (w 0x66a0cfc17f082a 0x1f3c20a819f093e 0x643d4819302fe 0x199c03e82550f5e)) (q (w 0x150419d85088337 0x1f43e8419f8a76 0x71e25987c88387 0x640cd86670386) (w 0x66e0c9817f0f9e 0x1ee40c984b30ccd 0x1f40cd87c10032 0x66c03f817f0f9e))) (q (q (w 0x1ddc21987b280ff 0x1d0435689f51472 0x1e243d082a70c2a 0x94412a878d0eaa) (w 0x1f04283824904ae 0x1f400c87b90f76 0x10dc2a5417f882a 0x27d43a5877b02b2)) (q (w 0x1d0435d86ad05ba 0x1e4415385070c2a 0x1f643ef87590fae 0x28e20c9c4150f4a) (w 0x1d5c3e882a71572 0x1f2c3d1878f0f92 0x175c3c485c10326 0x954124825104ae))))) (q (q (q (q (w 0x166c31d817f09b6 0x105403e801900fe 0x290427982f080ff 0x2402789c5138e) (w 0xdc4018831308a2 0x175c2bb85791326 0x135c00c859b105e 0x9a43d1417f8c86)) (q (w 0x11d4542826b04da 0x27f40bf87cf04ae 0x29042eb857d0aee 0x13c436803d09ae) (w 0x1f432182490262 0x154a01ec07f04aa 0x10b41f7803d0ce6 0x15e41cf82f1066a))) (q (q (w 0x290400486430bae 0xf603f84d7009e 0x22642a981e71129 0x21b401e82e9069e) (w 0x135c00c804f1482 0x1fc0bf839f0c86 0x9ec134403d80fa 0x1f3c128878904ae)) (q (w 0x135c4fe807d02fe 0xcd421687a300fe 0xc7c0d089d1069e 0x6401e82cb10da) (w 0x190c4fe839f04aa 0x240a01ec07f09ae 0xddc4cf886d0342 0x4c61cf832f06e2)))) (q (q (q (w 0x1fc26b8643007a 0x28cc4c78030807b 0xe7c22e83ed069a 0x6ac28189d08063) (w 0x267c469889503ce 0xa9c55b4193873e 0x1f440cdc5db11ae 0x1f3c2cb824904f6)) (q (w 0x9443c4807d02fe 0xf42ce8031026e 0x6403f84d70c86 0xd3c52884330f46) (w 0x22540f389d109ba 0x5fc01e859d0326 0x6403e864304aa 0xc603f839f09ae))) (q (q (w 0x154444c81a11481 0xc451e41a1873e 0x16740d0852f03ce 0x135c00c8131007a) (w 0x1fc0bf839f0c86 0x104a018c7b100fa 0xcbc229845b02be 0xd340c9403d8666)) (q (w 0x136c00c86431046 0xeb406b83c680ff 0x155c13c829a8263 0x280c30888b50ed2) (w 0x1ab43bc863b0e82 0xbc51c8a9f0f9e 0x1f2c124878f054e 0x16c412a87a311fa))))))) (q (q (q (q (q (q (w 0x9443c480190f92 0x5fe15386ca805f 0x1f3c56682790d5d 0x1e3c15380b902fe) (w 0xe7c124813708a6 0x1e2401786431586 0x16c412a87a304a2 0x175a017c0190f92)) (q (w 0x1f2a0c9c59b0c76 0x2ac43c7807f0966 0x1f2412a87a30492 0x136c0c987cf0032) (w 0x686259887e80ff 0x1f3c03f86430f96 0x170412887890326 0x1e8c3e4802f0f86))) (q (q (w 0x136c018807d0032 0x70c45787b104aa 0x83415388c8805f 0xcd452a83008063) (w 0x263c221890e80fb 0x6ae14f89c080ff 0x9820e1c5c11125 0x171c4e541d98816)) (q (w 0x170441c85d683cb 0x16f421589ca83cf 0x10c4502423d8032 0x93e2b9856f126e) (w 0x36a128c49f1285 0xdcc45940db931a 0x9862e384410c0a 0x28b2134c2fd1291)))) (q (q (q (w 0x20ec06f426b897e 0x207c08a40df93ca 0xa9c393871d0d5a 0x10bc43e41158b6a) (w 0x147c2a7861c8537 0xb0622282c08587 0x1ac2162c5970cc1 0x160416342cb930e)) (q (w 0x10ec4c042c7926e 0x86c3c442d58666 0x143c4a7853e8437 0x50c04e8ace85cb) (w 0xb3c323839c85df 0xc0630587690ba2 0x466526811900bd 0x12408c84f70ead))) (q (q (w 0x2b34562833500d6 0x1f342198159021a 0x10b454d89710c76 0x25c431d87cd089e) (w 0x12621684331536 0x2a6c31d88bb0205 0x12422a84570742 0x1260868159159a)) (q (w 0x40e2e1863706d5 0x1e2208cc22d0f11 0x16943c4422d8b3e 0x93612687888627) (w 0x1e220bcc1790f11 0x85c3c442438486 0x5ee0bd8788842f 0x1e2212cc21d04b1))))) (q (q (q (q (w 0xa1c3c44285850a 0x3f607e8788850f 0x1e2218cc9650f11 0x21a43c4433b8932) (w 0x2b610e80ac869b 0x1e220d7c21d035d 0x87414c42198432 0xa4e14987888533)) (q (w 0x1e2210ec21d1579 0x168c3c442918522 0x29e053878886a3 0x1f221b6ca9d0f11) (w 0xdde3e683718032 0x7b21c2c0c300e5 0x107c158412f825e 0xabc4dc41ed884a))) (q (q (w 0x96c4a786ee8563 0x1c841fd853b0dc2 0x1c94147871f0de6 0x1c7440f87e709fe) (w 0x163c2d485d30a72 0x164c082439d8bb6 0xe9618a802e820b 0xa344248299050d)) (q (w 0x1f419082f108e6 0x10c40f1800914e2 0xe2c19780e301ee 0x93c429892b06e6) (w 0x6b40f7862b0b8e 0xe943e6407d862e 0x78e07e867e81c7 0x4ac52a8a7503c9)))) (q (q (q (w 0x21020f2c43108b6 0x9c4546424f8aba 0x161426389d8851b 0xa6618185cb0786) (w 0x165c43886f3147d 0xdce04780e0865f 0x384439898f0791 0xb1438f42138426)) (q (w 0xa0e04e82830ba6 0x263a1f6c6510db5 0x1e8a1fdc4030812 0x2852201c2a7049a) (w 0x10de16787690b2a 0x35c00784d9132d 0x11542028a57019e 0x28641cf843302a6))) (q (q (w 0xe7c32285f6887b 0x1c2c1fb8548888f 0x20f2224c51509fe 0x12843e382e909de) (w 0x15e43e882a70892 0x16541e389090ada 0x11b400787cf075a 0x112c4c78995066e)) (q (w 0x13643b4839f0762 0x1e8c18a802f0f9a 0x33c18187c9078a 0x1ec42c875688e7) (w 0x1eb409b814303e6 0x1c41f883f312fa 0x15e4198810702ee 0xf1c239856d0aee)))))) (q (q (q (q (q (w 0x165400783ad01ae 0x286421e84c90ed2 0x1f1c3e587b1073e 0x127425084a3094e) (w 0x163c1678433023e 0x11241ff851480e3 0xfa429e407b84fe 0x1c7c37985150e42)) (q (w 0x2a620bbc58f0ba6 0xc2c316800f030a 0xf843ab430b85e6 0x1bdc18589490663) (w 0x120447e843d0f62 0x1a543b4827b01fa 0x118438b821504e2 0x6e419586e109d2))) (q (q (w 0x1c7c37987270d76 0x109c1f585070e0a 0x1ec0bb828d0dd6 0x47c1d8844b0a26) (w 0xa9c38584ff0a22 0x1c42e9871d0bb6 0x28720dcc5b50b1e 0xf9c0dc83350816)) (q (w 0x5dc14686eb084e 0x144c03d876902a6 0x13fc38588fd0a22 0xec408f844b00e2) (w 0x120415385b50866 0x1ee123878e80e3 0x241c0c8849d124d 0x16141d680e1046a)))) (q (q (q (w 0xc0c1ca80cf0786 0x8bc27b81210b96 0xad41bb80e50f92 0x8c408740e18ef2) (w 0x10c44ad826482ef 0xd8c3e885c70c66 0x20dc37a87cb09d6 0x1f14194835b05ce)) (q (w 0x1f0c1f08a7b0bce 0x1c94147881f07b2 0x1b1c360829d05e6 0x96c34b87050d2a) (w 0x1c7c2af81bb05a2 0x1aec0ee84610b22 0x1c9c38e86f71052 0x6e62e884a10d16))) (q (q (w 0x1de44828a1912b9 0x1ec43e282318fa2 0x13dc53d8115025a 0x6e4008818707c2) (w 0x96c348868902ee 0x243401585d105a2 0x1aec0ee882905e6 0x6ec38e86f70e4e)) (q (w 0x1284345871f0abe 0x8c2096c4610b22 0xd841b2832d024a 0x1ec42f387c50652) (w 0xf8427b83d914f6 0x19f423085d10022 0x20a4179881f0e4e 0x1284345871d0dee))))) (q (q (q (q (w 0x1964494810e824b 0x1a5434b86c7024a 0x20a4486802b0d5a 0x6ec38e86f703ba) (w 0x11842c8871f0abe 0x1a2c39386bb025a 0xe9c2c541258942 0x1f443e78319042e)) (q (w 0x25a4138878f0ad6 0x9bc4e1825f04ba 0x119c2c88461024a 0x1ab438f848108d2) (w 0x1a2c38e881f0e4e 0xf32092c12d0942 0x1e3c2e380b51306 0xe9c1db83510f86))) (q (q (w 0x9c42b587d10f9e 0x9bc12f825d12d2 0x33a0bbc0b105e6 0xf7c21341879306) (w 0x106430a85e106c2 0x2e405a87c3030e 0x1a5436880b105e6 0x20a4096812502ee)) (q (w 0x12042348467103e 0x1bdc39386bb03ba 0x1c7c2af81bb0e3a 0x11842c884a10d16) (w 0x4b40928177021e 0x119c2c884610376 0x1c7c2af848108d2 0x20a4486802b103e)))) (q (q (q (w 0x1bdc39386bb03ba 0xae250868b0e3a 0x8e205cc44b1005 0xfcc4be410f841a) (w 0x24c08c83f104da 0xcd42148873011e 0x161c2c281090426 0x11e449885790afe)) (q (w 0x1364117831302f6 0x1c2c28684fe811f 0x1f1c25084e709ca 0x100c2c784dd011e) (w 0x5c2047c0710ef2 0x1a2c01586dd0a26 0x4f42c785af0942 0x162410d82128057))) (q (q (w 0x13c43641258afa 0x49408c836d060a 0x1f1c189817b1262 0x66c136827f0056) (w 0x1ec40388779027a 0x174453d83e10f8a 0x163c305822f01ca 0x39404782a709ee)) (q (w 0x16bc05a8a6b09ee 0xae1ef87c5027a 0xc0c5508719001d 0x1f2440385cb11aa) (w 0x1f141cf84f70056 0x24c404408f87be 0x2554421826d0b2a 0x3840078415075a)))))))))) (q (q (q (w 0x25e4443899f009e 0x1f2440388d50606 0x13dc26c802b011e 0xe7c05a813d059e) (w 0xae3bc83df0f8a 0x13dc3e2843d0241 0x174c39386bb086e 0x16bc15383df0b1e)) (q (w 0x14c5418064811f 0xdb403b839302f2 0xc0402388a3001e 0x23c3e586690e92) (w 0x10dc086815301fa 0x1c9c1b487c50d76 0x17bc2d785d307be 0x1f2415384f70b1e))) (q (q (w 0x9043a3894c808f 0xc0c42781eb0886 0x1f2c48b84af0f62 0x19624e85ef0c16) (w 0x13c00780d71469 0xc0c023849d133a 0x1f12027c7c909ee 0x13c46a807790ca)) (q (w 0x1f24023806501ca 0x229a027c12109ee 0x16c192897b0756 0x131c032800b0012) (w 0x8bc0728047009e 0x13dc09083030b96 0x98f92 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,421969742839342269307199717212789095317508),(4,393703320499754701955973701657),(6,1153060607929073883),(12,2040039),(14,8560316181430479790216),(15,112163609419941),(18,4685909879624235917343),(20,108203214755541699262603271),(21,40047070528578365078166322152993095705),(22,70126220915305778919956615),(23,16711950408),(24,314471831225602389870454767636),(26,113260906135695),(27,126457260597391),(28,2576175535504918568270860653076505),(29,1108007568553951367),(30,77380550627781392704594073),(36,1139534411454455953),(38,110511187443849),(40,5903665252851260727429),(42,1044947826981871749),(44,7416311779893550694533),(46,720660063086346385),(47,7416307274094698725521),(50,594281042255881370649655976041),(55,130302598054029),(56,4564074523098005924599050870988855),(57,309520675531348156986387849238),(58,67103315912816914783772817),(59,15033630841),(61,1253430),(62,5172640919135090053105432059625624),(63,539806844529100977525486698641),(64,515045321926098099812703469702),(65,515042602433362833698198765704),(70,114859316620756203868667949),(72,864777999537676313),(81,16624095218389588881104917),(83,86321663098932),(85,136352864862328),(86,85772108734517),(87,1071984270166769830),(92,14362288225),(94,8782535928677774482651515682463790),(95,1315832450431440257448942230054333931317297173),(96,314473646274561299195126587417),(98,38388006954214600514904086),(99,9335115478367811158180),(101,84122774044702),(103,122060220711062),(105,1040453574142926980),(106,9408852905718818726041),(108,8523364151435908800644),(109,38387453493340096380002329),(111,2535600817611565187643751281172505),(113,15101141112),(115,633902378212016725990781411528),(117,633902378212016725990982738120),(121,9076798003793328611481),(123,1153060607929049303),(124,562193327975765808330108961174509393772562),(125,26125390024826175387184786943403835493996145197060),(127,77380661434362020106969276),(128,9224385467181551575197),(129,9408852905719422787737),(130,314473343821745462803484106781),(132,9076811512392852299977),(135,11437512780696078565398),(136,940927521831035315783253532701),(137,36573843384974869593858077),(138,13909417049207180025878),(139,76472860093842898354847876),(140,9002857882567748780084),(141,66497856775238581576958099),(144,13422764057),(145,77380587593335931865243849),(146,4564074536701151770123606389096500),(147,8560302678328783478967),(149,9445818456959444656288),(151,927846536733384838),(152,1108007568553533587),(157,115457101795695841719476255),(166,11806425167262682431505),(170,1148554810553671881),(173,9445746393866707673247),(178,9445746393866841956512),(182,11363649248705133297709),(188,11074052148),(189,15369281588),(191,314474553264073912597447180310),(196,38388006945207401125765145),(200,8781690632659889864870),(201,1139547611433074913),(203,1253428),(204,8302025743298779676831),(207,61146779985817827149733313980473409580),(208,75260318307017471092596789),(211,122113314269304000203890720),(212,220455974060076),(213,1751935993403334700),(214,1148557009174143191),(215,864795044049289269),(216,9445818460806795747517),(222,11363685274753373151252),(223,140204713124072),(224,9445881514500583710918),(225,1121520016971980998),(226,136352864600089),(227,69517920663847979962523701),(228,119860794851527),(229,42207978933214922353553953089818779654),(232,4686022490505305563183),(234,51510039263260711473697133034555457540),(235,8620969961438410985317472563249199),(236,1153045213423575185),(237,9335137992515777699993),(239,38388006882151508784439321),(240,77078282337941882249027756),(241,68010010358585532997468212),(242,9445881507353758081184),(243,9445854489604754432150),(245,76775645059170552631640265),(246,4685900878472496381983),(248,131402243891334),(250,314470018906806646047871598609),(254,4132331908230449299472),(259,77380144830927622167339181),(268,633902378470167539337678536756),(270,7084410015748688412725),(272,1387141674136010772),(276,10201538647),(277,77380587570808036982833302),(278,16712114228),(281,11437274089914821238809),(285,292173496603584993958035767328),(286,9445881520549575532763),(288,134705074331846),(289,1499188),(293,16711606296),(294,1581108),(295,13208422760010325221414),(296,13134644792563942072388),(300,1116998272919207989),(304,9445881522746920943823),(306,1148541614467727558),(308,968387732828315801),(309,8892402627247341117606),(321,2535600817613557656701535607037977),(322,103915527053364),(323,139100905914420),(324,139100905914525),(325,6715326495144419672197),(327,3481969),(328,9445872508950931685428),(329,9408979020804116783156),(330,2039872),(331,9335065929424517562561),(332,9408879931166014693577),(333,9187564039927376830671),(336,1819524072808636460),(340,1441187618040832017),(343,1720444884026351671),(344,4259864304158056736902230608373258644936081412),(347,85770296369245),(348,108206203191135883687157858),(349,1711436585126035516),(350,77077101530108245583274134),(351,140200551833772),(352,77380661402831872966623391),(353,633902378359595188228338614447),(354,15385147558008749203476),(355,77078097766904607815360671),(357,11843381721201604542526),(358,115461677007078480159907902),(362,9408947489558740263112),(365,13423018105),(366,96718751551107551914565649),(370,7748791630851748451635522590867503),(375,96725429056282854917644313),(378,108203214796074095909396553),(379,9408884439714182652111),(383,1085494519158989007),(391,11806479192864883712025),(393,16443547700),(395,1148557008301646014),(397,5132063721736688662495436910100668),(398,122060220711091),(407,126035128867268016761905172),(408,10201538633),(412,122060220588179),(413,9408979020803176914996),(416,1459226207484157956),(418,9003056068993060839629),(421,1013431975707672717),(422,9335178524913699397684),(425,1121528813736173783),(426,126035128867289459990233148),(427,765085332285368784425711026229),(428,9335083938325132976273),(430,13577312602189103489072),(431,11843381719552337100862),(435,4259615217133407037070513791978543282611765292),(436,933445177628180501811991920693),(437,1153061706769506511),(440,2039910),(441,6715326495144419696774),(442,76473450493253093336817872),(443,983142),(445,72846562295392469364818062),(447,139653412757623),(448,85765463941141),(449,8191322753158112985223),(450,309520676343049933326802747423),(451,111225344864158031679070225),(455,8560329695528098078856),(462,38388007003780588386484328),(465,4685909879623765975069),(466,16711950537),(468,1801492083522560018),(471,9445818463007429755053),(474,3542193746400837730332),(477,4612240023311276949550),(482,1013428127551529110),(485,1148536115969646727),(487,67103316016415098771914884),(493,13422764129),(494,13422567449),(498,6247269390239188037172375501029382),(502,189666963800068),(509,9335065932723656401095),(512,292173496529775496914805170198),(519,9445881522747591958688),(520,1148550411634614491),(523,314466089934835922396606816260),(524,14093884496544365289527),(538,1148557008704381135),(543,110510717608068),(547,8892344071655152689311),(550,38388006895667805359087654),(551,14362935417),(561,224307217989731),(566,9335137992517187403981),(568,107598678058758090038738980),(573,1062977070777794724),(575,1747451633954234372),(580,7261830582517546880698291272990726),(581,314473947989642491072568983582),(582,9445818464106941358256),(583,11363739315200122454036),(584,69823657405475453366673561),(586,4464580473187998277652),(589,11806479192865823432752),(598,125357748330601),(601,38388006967746290789048373),(602,9408924967162288283820),(624,37783101318059662709833774),(625,15975452360722967076886),(634,76473561187227784720392392),(635,14362288153),(637,9445872502354197463197),(639,4686036011203483729982),(640,1085491218744877209),(644,34156250045217882449068076),(645,108203030288100962167349295),(650,4686036011203080978492),(656,77380144848956864553672879),(660,2619698896935045136423),(661,633902378470275652120437309614),(668,933444573054567718107344601165),(670,4021822604766240948252),(674,77380661434359820211380431),(678,122113314206227216806109216),(685,1396180210076278806),(687,3416421),(688,2576153250165031459983562138394644),(690,1153060608667254972),(693,126035018231867610875183154),(698,14093884496544566927454),(701,8302034745000006516893),(714,105563586273341),(723,1035942826683719814),(729,314473344264642967556124303385),(737,9408852905719489896601),(740,9445881516150320717996),(753,14093884494344268242975),(755,59489565169092874325779411905010057288),(758,76473634987712128990503090),(760,3763397025106856566790),(763,9445746393866908999839),(771,9445746393866707402911),(772,3383607),(778,1720444884026638398),(779,38387453479834795660148768),(781,8892375591354986168456),(784,1153061708313116862),(785,14093884496544566927422),(798,287221736446438968159098896404),(805,11806425149670160539665),(806,72240955565824604694970503),(807,11437553313091718209561),(809,218254266122244),(811,7748766872050815147554488925798470),(812,222652312633348),(813,3318039),(814,314474553374993101358751350876),(815,11437553318590417379366),(817,3547445),(818,3137845),(819,2039860),(824,3547417),(827,8302025743298309906577),(829,1013428126947205273),(830,3547423),(832,11806353092076257017881),(833,3252517),(834,70622499146272975151635090492348579887),(837,1693419988264484965),(838,216057927548972),(839,1108003719927357575),(840,217707194990636),(841,140202431144086),(842,222105241501740),(843,224854020571180),(844,1787978535861379090),(845,77380661420849020725026967),(847,9408947493956987871391),(848,4686036011203685048382),(850,255033179546521786635035754500),(851,2576175539735826751410799137669158),(854,3547447),(858,9371954918371362455710),(860,940927521831035346569444827156),(861,3547457),(862,77380661402831873436532908),(863,421967249968925371922678417641454482661380),(864,3318085),(866,3252551),(867,3318087),(868,1002839635146589524105638330372),(869,309520675531379683284700364822),(870,38388006751547119590703133),(871,14093884494345342033979),(873,299617157098853693286259228704),(874,77380661380305078736838828),(875,1108009218089869447),(876,8302034753246343700625),(879,9335178530961617551548),(881,3137895),(883,6247269378149671555080554283057156),(884,8892362091551219982469),(886,1711436585125765173),(888,14020088513050473963580),(889,3416445),(890,4464643549974282149956),(891,3383655),(893,3449191),(894,2941239),(896,8560329707622524969126),(897,139103053660317),(899,1044962122311188663),(900,96716463925156080141918229),(901,4686036011203080994878),(902,38388007003766291043885087),(904,9408830389920510238877),(905,9408852909568585900185),(907,124826092412252981700476978),(908,1108003719121903763),(909,299617157098853693286393544736),(912,314474553374993101358751350844),(913,37781330218939061262123040),(916,299617156655956188533887336477),(917,140204712927451),(919,93696104744499372399837215),(921,11806425149670295044141),(923,9445746393866908729503),(924,1085481872896082056),(927,623995533130310267332200112324),(936,96718677692073663508422681),(944,725163659088871452),(958,16174760113),(962,9150310206077084893214),(990,767611684758568444479169282054),(1008,8855464099249048592480),(1014,1080990369707925609),(1017,1080990367828877417),(1024,11806208974138932191261),(1025,15034138745),(1026,14093884498194169839678),(1028,7564052382712138514580),(1029,520002966816196272971298560300370526380076),(1030,1441256894924070972),(1031,1153061708313116883),(1032,945879886451055134942964211737),(1033,1148541615004565708),(1034,1040455223410835663),(1035,11437512784544503603222),(1036,11437373174605322559519),(1037,1148557009912430812),(1038,1148539965200285846),(1039,3383679),(1040,11363757328498918924313),(1041,9445818456959444811977),(1042,130300450308196),(1043,131406069620886),(1045,2576165636820861038088427181686846),(1046,9408979025203170083004),(1047,1139547611097530583),(1048,1144046262788145295),(1049,77380661380308377741394079),(1050,124826276857169123924820030),(1055,1040457422434017446),(1057,1040449725517078678),(1059,14093884498194169970750),(1061,999917328266420359),(1062,14093884498192558989367),(1063,1071983720276877513),(1066,2629943),(1067,59488125434957518210115935308151054406),(1069,9445872508951536042172),(1070,16980549752),(1071,9445872497403911602276),(1072,16980549684),(1073,111225861422538290530746416),(1074,10201538657),(1075,968384434159108228),(1077,11806479219254303629329),(1079,1044947826982305928),(1080,3416373),(1081,1108009218089869462),(1082,9445872508950931939516),(1083,9445872508949925167261),(1084,1724914395571945504),(1085,287221736372624968617094840352),(1086,9187564039927511089359),(1087,2039862),(1088,13422764119),(1089,299616552193046385068060434461),(1090,2454463750954141672437497559515153),(1092,14093884494344469831742),(1093,886400735498763035597200941135),(1094,1139547611097391305),(1095,314474553374993096960435986461),(1096,9445881507353287975065),(1099,72846562326919316090921136),(1101,9445746390018014355616),(1104,1040445326731427912),(1105,123709890871453),(1106,11400650854583918886972),(1108,9408947493956786569375),(1109,38385793119740276106379296),(1110,314474553190408538990575878175),(1111,2039832),(1115,567041223198826935265331978373),(1116,11363716799950899028004),(1117,1139531116677685405),(1118,9335097462319832735945),(1119,11437512784544503603238),(1121,14020097521899197399100),(1122,1153058410315186405),(1123,287221736446443471758726299680),(1124,287221736446443471758726266900),(1125,633898146676441616215547707565),(1126,9445818464106941382829),(1128,118210789040275),(1130,8892371100951109099721),(1132,14020088509751603241019),(1134,76473450466227645402628272),(1135,11437553318590417354790),(1136,11363649248705133256724),(1138,19647295310230786880356356),(1139,14020088513050473570349),(1140,38387490413869084560539692),(1141,15301812341),(1142,126458199482487),(1143,9445872500153832251552),(1144,9445818456958974943392),(1145,9445746390018416697501),(1146,35061247124807245331931161),(1147,5192928284428498061084938158391454),(1148,16912425077),(1149,9445872508951536099516),(1150,131956831412335),(1151,9445818459157327061168),(1152,633901772974222031897009561653),(1154,1148541614467629206),(1155,74357498236005668173193351),(1156,1148541614467727510),(1157,1144014365272825887),(1160,8892371098750475092104),(1162,1026930674324349033),(1163,131956697145449),(1164,77077913376038260135559344),(1165,9445818456959444811983),(1166,61964864639088882328150152),(1167,1747438441694011396),(1168,9408961001457536655543),(1169,1787959290313760772),(1172,11437512784544503373843),(1173,77078356133924276428005582),(1174,1080994217999442092),(1175,11437661439067005837365),(1176,1085493418036633764),(1177,77380144799410672321093833),(1178,9187509983536231809157),(1179,1148536116574019785),(1180,59487983381331663684235822655876169829),(1181,945899833727092297571810943031),(1182,8301940153461960220805),(1183,14093884491595489198127),(1184,93696104730988573316341785),(1189,14020088509750529458235),(1190,1040453574142976132),(1191,14093884496544902029359),(1192,1040453574143393993),(1193,1148557009375387855),(1196,77077913376038258994585776),(1198,968361341193601156),(1200,11474446838078146199614),(1201,11363649242107861958661),(1203,118207567093831),(1204,14093884494345342009403),(1205,9408979023553701355727),(1206,1085491220221452497),(1207,76473561164703735578198173),(1209,123710025162956),(1210,77078208559972786263220425),(1211,122060219670551),(1212,8560329699926614810760),(1213,132505782591689),(1214,314474553190408538990576066592),(1215,633902378211985201893505482950),(1217,122609975935006),(1218,945856316234855744563084771390),(1220,111225787599528250737033264),(1221,51512290927688938728386912515430735925),(1223,981902929958609095),(1227,1044949476249747589),(1228,8560329696077853892743),(1229,8560221605838304977032),(1230,8560316181430479683716),(1231,8560316185279173566662),(1232,1080995317645164735),(1233,999917328266616967),(1234,77078356174465470442488028),(1236,77380661420849022000029855),(1237,1148554810553671912),(1239,77380587552798586611278025),(1240,93696104744499372198453273),(1241,999917328870596761),(1242,11437445232199360462895),(1243,9408924968810615922841),(1244,51509674068472335329081600336944316420),(1245,140202431144134),(1246,14020088513050138124341),(1247,1076486768202145926),(1251,9445872513900143747292),(1252,9076811512392851906713),(1254,14093884491596093440062),(1255,77380661434359821083853020),(1259,14020088505352482988085),(1260,9408884439714182586569),(1261,9445881521099398504670),(1262,905311496300576916),(1263,9445881516150522241214),(1264,8449545644995674964101),(1265,9482765964655509372982),(1269,292173496603584993957834391574),(1271,9445872500154502979729),(1272,633901168695811224612172914893),(1274,11437553313092724842521),(1275,77380661308245835431665824),(1276,999917328669024391),(1277,11806353092075787255839),(1278,9187577559523157352663),(1279,9335137996365948010660),(1280,1819489987813892140),(1283,633902378359608698477062373582),(1284,11363757332347545362452),(1285,93091568047714663261249556),(1286,8560329692229227577479),(1287,138003609215111),(1288,1153045214564819104),(1289,287221736446443472858439221268),(1291,2393485284176568270504228603289625),(1292,1013428127148531847),(1293,11363739317949035880468),(1295,1121530463808921815),(1296,11806488200064943775769),(1297,11806208974138932191257),(1298,9445881507354093740240),(1299,5111761501465224958596606862622853),(1300,1099005318040985733),(1301,11806488200064943972400),(1303,1040445876622377156),(1304,11437553318590417379350),(1305,8560316192426267582662),(1309,11806353092076257116189),(1312,8892375602350102446216),(1313,9335137994716412084412),(1314,1148557009375502556),(1315,9445872506202152755387),(1316,11806479192865823432736),(1317,8744801651410163278022),(1318,86321931657350),(1319,1144046262788145329),(1321,633898146455049152787792527496),(1322,123709689569481),(1323,557140121105158536195325821085),(1324,131957436235919),(1325,11806208975238309601309),(1326,72846082459332233862955144),(1327,398653267009889867181249232944),(1328,123705863905308),(1329,1148541614467260563),(1330,1040449724912705683),(1331,9335137996365679403184),(1332,9445818456959444263057),(1334,139650191532151),(1335,13577312602188096593959),(1337,1040455223410417811),(1338,1040455223679312073),(1339,299616552525263421529078882321),(1340,3763342978061292322820),(1341,16643792921),(1342,1499160),(1344,1819489987679658030),(1351,136904230830134),(1352,115457101795695841719599151),(1354,111225861386506744799698991),(1361,3023169),(1362,14093884494345342009395),(1363,292173496529775496914872295446),(1364,139103322218702),(1365,111225344864159682556985361),(1366,115457101755155197461012511),(1368,1153058410315161801),(1369,9039904516195933970589),(1370,9335151509363181977757),(1373,9445746396615687774361),(1375,122113314206227216940310560),(1376,8302034753246343667857),(1379,1157564208629399648),(1380,11363716799951167463444),(1381,8560302670631463428232),(1382,139103322218524),(1385,314471832996512338944708681748),(1386,1085491219885859022),(1388,864796144030818462),(1390,14499433610549794291756),(1391,11806713414131508543543),(1393,1033125767164584837124),(1394,8560302679977648242821),(1395,252559415309527806868046798854),(1396,8560226109437932355718)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2712254,get4 s2712254 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2712254 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1654023c3f30db1 0x1c6c3a4865d082a 0x245c53b84df0e16 0x1cc3e2802b0f96) (w 0x1de409e80b507be 0x163c2d787c70012 0x2609082a7059e 0x193c46a80650ef1)) (q (w 0x1d0453d86ad0f8a 0x60428284ff0832 0x484004883f109e 0x13dc2ed85d10f92) (w 0x1c403b4009854e 0x23f425184fe809f 0x1ec2032c4810f96 0x2d403983e10056))) (q (q (w 0x1942d78779027a 0x2402782a70012 0x1e8a004c4f701ca 0xcd2015c78f048a) (w 0x360b288ef001a 0x13e15582b30055 0x1242032c1eb109d 0x10c44fb40718866)) (q (w 0x1de2d48a9080e7 0x1c4a047c5a90275 0x38621885c3068e 0x3f64788aa908b9) (w 0x27aa096c59b1059 0x1cba09dc20d04f2 0x11fa0b8c80110aa 0x9ec11d41778356)))) (q (q (q (w 0x66e12987a4830f 0x28320dcc5670be5 0x148414341bb8972 0x18cc4ef41dd8bf6) (w 0x85e20d85e28427 0x114a10dc5931415 0x30c09d423194aa 0x16f44d240c3854a)) (q (w 0x8e61378ac8846b 0x22e211dc2ab127d 0x1b5c188425b836a 0x93a0e1c5c10386) (w 0x141c2d882e514de 0xa3c38e881f0dee 0x27c40e4425d8e4a 0x97e2c083c308a6))) (q (q (w 0x1a342b186c30bcd 0x9c62d889690c22 0x16c44a781cd049d 0x6419981c284ff) (w 0x22fc01388168387 0xace1538a3a851b 0x13cc43b82c30511 0x14740e042d1872e)) (q (w 0x1cac11841c1931e 0x21d2118c4310c56 0x148c19a42e58812 0x8c40d6807d0812) (w 0x254c23683348603 0x3dc1cf87d10862 0xc043e843058c82 0x190411780f7060a))))) (q (q (q (q (w 0x13dc071430181ca 0x59c20740e38602 0x38c3e886410eae 0x160422883c281c7) (w 0x59e30085650aee 0x28ba180c2530ead 0xc161a783950606 0x292c0d1c1a30641)) (q (w 0xc2e27c8395069e 0x45c04a80ad0499 0x25618080e500b6 0xad449c86e30c25) (w 0x45e2da87850fde 0x207c32b88110f01 0x1c9c38e86ad0dee 0x127408b88eb0ba6))) (q (q (w 0x17a40858095064e 0x16d422585830bb2 0x56c07b830101c6 0x23bc0b1834f09f2) (w 0x105416784f30f96 0xef41e082f3060a 0xe5420484530616 0x25618a802f0c82)) (q (w 0x207c4fa86570f01 0x1c9c38e86ad0dee 0x16d447587ed0ba6 0x127c37e89388217) (w 0x1fbc3fa82b51282 0xd34106810b0f0a 0x16d4225802f012a 0x23bc0ad830101c6)))) (q (q (q (w 0xc5427987cb09f2 0x10242298415059e 0xbcc1828641072a 0xbc40d140958616) (w 0xa5c1c582fd1496 0x2e005828a8217 0x19b430489f50ef1 0xe04192804101de)) (q (w 0x2c085824d09a6 0x17dc058813702c6 0xbf41c583c502ca 0x19041178095052e) (w 0x2e18080e501c6 0x59412082e302cd 0x2c32082fd085e 0x23bc17185648083))) (q (q (w 0x2c02082970812 0x13dc180400b8c82 0x1f32005c00b0083 0x2e18a800b005e) (w 0x95400581c50601 0xbc1f08300805f 0x1d5a005c00b0f62 0xf5c3d8402f8702)) (q (w 0x1a1c1518adc812b 0x1404587bd102e 0x1f32002c5af041a 0x1f0c1ea808b84ae) (w 0x38e3e183d70eae 0x30e2dd81390185 0x179429581af0c05 0x180449686028217)))))) (q (q (q (q (q (w 0x207c1278622822f 0x1d7a0adc5070dee 0x203c40e416590ca 0x59e3188431047e) (w 0x59c11f88271341 0xa9c1b441678032 0x83404e821a8347 0x71615b87ce835f)) (q (w 0x1e4211fc30304c9 0xc82127c00b048a 0x1f32132c34f0692 0x2994007424b8496) (w 0xa5e0e68a788517 0xcd2135c51b04d5 0x13c54842a390de 0xade19e848a809f))) (q (q (w 0xb92171c01315c5 0x179407f42e58c7e 0x10ec220833481ff 0xc063198a2485e3) (w 0x4ba182c4d7105d 0xf743ab40338066 0xc2e2cd87ce825f 0x1f3211ec6310479)) (q (w 0x16bc40b431187aa 0x1460ae80508633 0xb52190c5c50a89 0x110414c42d58b8e) (w 0x8d62cd82348533 0x281a087c5af021d 0x168427a43298032 0xcb62d586f48657)))) (q (q (q (w 0xb1a199c6330da9 0x171c16042c78b8e 0xa362d7828c8583 0x1c8219ec5a9111d) (w 0x15b4073434d8b52 0x37e2d780de81cf 0x412075c5c701d5 0x74c13f41058272)) (q (w 0x9fe13d832e83a7 0xe12197c55d10ad 0x16d440843518b76 0x7762fe81dc86b7) (w 0x1a121b1c5a91055 0x16e40eb43658b62 0x97e2bb825e83af 0xc8a18fca55063d))) (q (q (w 0x135c2eb432380c6 0x7f64a781fc86d3 0x21a1b6c39f12f1 0x14e033820300a6) (w 0x19e083842d0265 0x289a083c27b1411 0x1ce2099c17d05da 0x16d411b438580c6)) (q (w 0x4ac2d34237854e 0x2c40bf813708b6 0x105401d81e70482 0x15cc116830b109a) (w 0x642da84d713fa 0x1de201dc6430b82 0x33a095c7c30866 0x2c420a85630572))))) (q (q (q (q (w 0xad418c83630c22 0x207c37b87270d5a 0x16a42c985d30e3a 0x9dc39942b98a0e) (w 0xe4e1b789968617 0x7ac1b7890715d1 0x172c42784b908ca 0x84411341eb8606)) (q (w 0xe341c242278132 0x284a1cbc335131e 0x263c4cd43a7854a 0x16c21f43b7866a) (w 0xc1c0c780ae877b 0x65634781948783 0x1ab440f8aa51281 0xf3615a87270e3a))) (q (q (w 0x174c2ab89610ab5 0xf3615a80b5079a 0xde06780370269 0x4d617484cb0c35) (w 0x207c4e689671069 0x2c4271873487af 0x25c08343dd937a 0xe1e551838687c3)) (q (w 0x18421f3c4db0bad 0x3a44f543e990f2 0x3a610682a70062 0x123a197c32f0be9) (w 0x2b2200ac017002a 0x12ec38043eb84ea 0xd1c16143f1831a 0x13cc07f85ff050e)))) (q (q (q (w 0x273a07fc8610bca 0x101c45d88f71566 0x692143c5c70876 0x98c08b417582ea) (w 0x3a08bc2c915b2 0xeb41c1804d13c2 0x27fc533801e809b 0x99c2bf877d08ee)) (q (w 0x1684276885b138e 0x10bc48d401f899a 0x6440f4807884c7 0xdec53489f90cf6) (w 0x14ba03cc42f0612 0x9143c641918402 0x99e122878e83d3 0x291a005c7a30016))) (q (q (w 0x114c19a88f70692 0x94c4e489b301ee 0x2aa44e78573062e 0xb0e21885c70642) (w 0x40c06a804d022d 0x9841b581ef0bca 0x9040d68aa906f2 0xfec48281290862)) (q (w 0x1360f283170462 0x5ec0ee88fb13fd 0x13c41d740d5899a 0xe4401e41dd899a) (w 0xbac0798412807b 0xe1403188671482 0xe7c2e3843109b2 0x782079c15f14c6))))))) (q (q (q (q (q (q (w 0x78628b8919119a 0x38408182d50669 0x187c2f5833481c3 0x40e2e384310426) (w 0x256424683910669 0x145c20884c10412 0x81c170810284c3 0x81e26c8431096a)) (q (w 0xb260258057001d 0x2afa170c3db0f89 0xf0a190c9290cb2 0x18842c08a0f137e) (w 0x7521a3c5c70c3e 0xa7c50081770d92 0x10341b7845883ab 0x10c4315892b035a))) (q (q (w 0xbe617c84848693 0xdbe0b081530e85 0x24ac18b880d00e5 0xa943bc43798c56) (w 0x2c4068831906f7 0xdee1bd871a8707 0xe0c07a813702ae 0x91c3c78495012e)) (q (w 0x1c9c3568a630592 0xb6c1d7c5930ba6 0x100e3e485ab0fe6 0x4dc0b088850e91) (w 0x1da418b8349053a 0x100c13d82790f9e 0x16ac3e587f30b26 0xb843d181970f92)))) (q (q (q (w 0x2aa21a4c44f05b6 0xcd2201c9cf12d6 0x284419a440789e6 0x18cc16a803d02be) (w 0x91c16d403d8862 0x17ac1d5810085ab 0x103e55489ce8813 0x171c21886330805)) (q (w 0x1da40a2871a8807 0x23e43e7803d0b2a 0xd1c3a48403053a 0x10c41988a6901ce) (w 0x129c17083490c66 0x113c3e485ab0f62 0x38416d403d8f46 0xf6227803d05c2))) (q (q (w 0x254c14382d10669 0xc6a070c5e50c52 0x15cc19a870304ca 0x9b406783c90882) (w 0x2a450d869310ce 0x174404b80f1014a 0x171c07040a98b8e 0x344349833481c3)) (q (w 0x7ec55540e784d2 0x136315804c84cb 0x2aa2143ca550331 0x3cc22d42d192a6) (w 0x18cc41182d1073e 0x53c1bd40f38862 0x125404b89dd026e 0x1c9c356878f0706))))) (q (q (q (q (w 0xb863d185930ba6 0x1de2054c0a913b9 0x53c18dc74914ee 0x1e8c2c980a902ba) (w 0x1d22054c78f0f96 0x1de40fd809700be 0x9e440087290436 0x1c9c33186bb028e)) (q (w 0x17e10685930ba6 0x2a40aec27b0f9d 0xe0c02f876905c2 0x1f1403182470f1e) (w 0x1c9c33186ad0f96 0x21943d185930ba6 0x16ac01e87cb0946 0x1da202fc7c50f92))) (q (q (w 0x9ec13c87cf01c2 0x6d40ea40a98f46 0x51c3948a3b0136 0x22e417080130ed2) (w 0x91c3c780a9092a 0x1c9c33186ad0d76 0x164c2e9871d0dee 0x38643285ab0f46)) (q (w 0x1f143c7824710c9 0x2c43498396836b 0x1de40a082a513d6 0x2194031813501ce) (w 0x6d4117820d0152 0x17c07084a10f8e 0x16ac3d1803d0f8a 0x5741d7405f8f92)))) (q (q (q (w 0x1d43bc40a9809a 0x50c09e80530ed2 0xbe42704053826e 0xfdc1ff85690a12) (w 0x20841f5827f0dce 0x24f43b483810506 0x1b4c0e781f303f2 0x3c00880530e36)) (q (w 0x198c38f89a30672 0x1d241d0871d0dee 0x174c39386bb0c96 0x9642d585930946) (w 0x10c42e883790f9e 0x164c2e987270d76 0x1f2c25180a90eae 0x1e8c3e485ab00be))) (q (q (w 0x2b341184053807a 0x14c13d82790f9e 0x14e02f87a3007a 0x1da414e840b0205) (w 0x18cc2c982830e36 0xb443e7827b07e6 0x1de414e8a1680eb 0xccc16086bd0f1e)) (q (w 0x1d425087c703ba 0xb4409b87cf04f6 0x3cc18081e50eae 0x10c4029839f0c66) (w 0x1e8c3e485ab00be 0x200c029c03d0b8e 0x1de440c807a80bf 0x18ac3958a551122)))))) (q (q (q (q (q (w 0x174c39386ad0f86 0x24f43b440758b26 0x7ec32c87490136 0x1aec369854d03e6) (w 0x1c9c33188b90026 0x67a054c5930ba6 0x137c37889d70bba 0x38614f827b02ee)) (q (w 0x5b43e384d30265 0x61405482d301c2 0x2c40658319021e 0x55c4db89dd0f96) (w 0x22e404b87790026 0x9ec10681071032 0x1d412387cf0f1e 0x17c27b875700c6))) (q (q (w 0x1ab433186f3051e 0x174c393871f0e4a 0x1f244768593007a 0x17e3d180530f86) (w 0x29141ba851d1551 0x23fc0ce89308153 0x1724109842b066a 0xe7c31981dd057e)) (q (w 0x294c09b835081c3 0x18c4db83850ef2 0x3843c784f70eae 0xe7c31980a90f9e) (w 0x12843e587c71006 0x1f0c02f849d0946 0xf402987a30f92 0x10ec10c85ec80a7)))) (q (q (q (w 0xa4c07f8467066a 0xcec43089530c52 0x90c03e405f8b8e 0x295a026c03d009a) (w 0x1b640b08325080a 0x4ca03ec3a100c2 0x28640f180a700b6 0x11e02382ba8153)) (q (w 0x11a054c4d30151 0x11e3bf874309be 0xc7416382850231 0x295c19a81790482) (w 0x286420481e3014e 0x192c1b7857b008e 0xc7408c40478862 0x29c52b81790482))) (q (q (w 0x2864204815303c6 0x17c02640a78862 0xcd2026c053007a 0x208c20584050382) (w 0x462070c4310c66 0x6c436b869306e6 0xb0435e81250826 0x5ec18981dd1262)) (q (w 0x208c070839f0b8e 0x2192073c4310c66 0x3fe3e28053032e 0xc6a081c053032d) (w 0x1f2c26980a900fa 0x85435240a991f2 0x288c4d8823304fa 0x11c13680a6821f))))) (q (q (q (q (w 0x236400b810f0ef2 0x137c128850b08de 0x1e3c05487c708c2 0x1aec3e784310486) (w 0x1bcc2af87270d5a 0x174c38e86f70e3e 0x1f2c25185ab11f2 0x29644548412802f)) (q (w 0x19dc04380850696 0xe8421885c702b2 0x220c121878e808f 0xa7403080470ef2) (w 0x21ac38d81f30e92 0x1da42ca8143061e 0x174c39386bb002e 0x23e43e781030eae))) (q (q (w 0x1f2c25180ff009a 0x16ac3d18053007a 0x1bdc19740178f92 0x1c7c38e829d0de6) (w 0x128434582f30e36 0x90c07387c71466 0x7942ca83f3026e 0xe7c31980e10602)) (q (w 0x1f3c07f843101e6 0x5c26c805f11f2 0x1e8c029803d0b8e 0x8a200bc7c90b56) (w 0x5c3e18053032e 0x1f141298864802f 0x94c00b4047802e 0x58c0f284f6809b)))) (q (q (q (w 0x1343ab88210ed2 0x8342e987270cc6 0x1f2c3e484a30b56 0x1f3c31b8593007a) (w 0x5c16780470016 0x5c126801704ce 0x10410381e4809b 0x13431a803d008e)) (q (w 0xc340f84017802e 0xd601a8493092e 0xb6414681b715cd 0x50415289fb039a) (w 0x18ac161403d8e5e 0xc8c176828a8083 0x20fc0c78303098e 0x26ec14c82a2808f))) (q (q (w 0x13618184c700c6 0x2b941d6802d001d 0x29d4181823f120a 0x78417b8ad4805b) (w 0x18cc21889db0afe 0x131c01640538822 0x1a41018086805b 0x17144bf405f82a2)) (q (w 0x10c4315840e80d3 0x219402683da810b 0x1363e28803002e 0x1ec413d84af075d) (w 0x5c129802d0f46 0xb416a40a7809a 0x13dc53e40a9802e 0x29c3e740a98152)))))))) (q (q (q (q (q (q (q (w 0x5c01682db0082 0x2a43c785af0f96 0x26bc48b4041809a 0x2aa43958075066a) (w 0x16bc315800b086a 0x1d5c02680a90f1e 0x10422784c709ee 0x204c22a4075802e)) (q (w 0x266404088a300d6 0x1da43a483a1071e 0xd44061813f026e 0x134054878f023e) (w 0x18c00b84c70f86 0x10427b8757089e 0x247a040c0750f9e 0xc644eb81ab067e))) (q (q (w 0x1c7c1aa86ad0de6 0x1a2c26f816d0e4e 0x32c09987c7122e 0x25c00980f50162) (w 0x1f2c2c981071172 0x9ec031820d0b5e 0x32c15e40a78f9e 0x1cfc24d82ed053a)) (q (w 0x4043a4857303f6 0xcd422a8ac10bd6 0x1f3c3e5857b1146 0x39e3bc81570872) (w 0x14dc033829d0935 0x275c00780cb066a 0xc9c1f988b705d2 0xe845608999064a)))) (q (q (q (w 0x39c3b4886b0e92 0x174c48b846513b2 0x198c359871f0e6a 0x10e40ab80a710e2) (w 0x1f2c2c980810ef2 0x134054878f0b5e 0x5c26387c307aa 0x13dc3ab844f00c6)) (q (w 0x19e03a87cf0082 0x19c03ac2530f45 0x10602084f70eae 0x20cc034877d1195) (w 0x145c2e284390d3e 0x19e31984110982 0x30c1c28a6114a5 0x1e3c3ab839f00c6))) (q (q (w 0x1de405484f7089e 0x9843e187a300ce 0x104260863300a6 0xcc2020c017009a) (w 0x5c01687b1032e 0x1d5a00bc04d0082 0x5c27b802d832e 0x1cc49540178082)) (q (w 0x209c04240418c56 0x2aea026c5c7035a 0x252a029c769159a 0x5cc113406784ea) (w 0x2060be847a80d3 0x992042c20f0c79 0x322054c14d1546 0x18e41b440298052))))) (q (q (q (q (w 0x3263e685c110ba 0xf9c073c257025d 0x3ce2e087d10c4e 0x22ba07fc0e70f99) (w 0xd3c4b741038296 0x17c043832703fe 0x5441db806b0732 0x36c03087791176)) (q (w 0x95c05487570e92 0x92426d878f054e 0x1f2c07988fd01fe 0x1f34064801910ba) (w 0xd643a4405f87e6 0x110c30b833503f6 0x1ae45d87cb082a 0x16140be895d078d))) (q (q (w 0xba427c88bd08f6 0x24d2043c84b0b82 0xf0c1d6800f00b6 0x1ac4258087131e) (w 0x23f406d87791176 0x1e3c3e88757054e 0x1f1c12481bf04ae 0x40c252849f0f62)) (q (w 0x170400c83770f96 0x32402f80f3893a 0x1554200405f8f9a 0x9e410683a7016a) (w 0x10ec20340c9813a 0x43e4a9881b046a 0x872073c88d01cd 0x189c178810b09fa)))) (q (q (q (w 0x6440d8235025a 0x1f32085c59b0b82 0x155c0184119915e 0x21fc060c2790182) (w 0x1da40a381190702 0x39c08587d111fa 0x6402f82cf07e6 0x43c085405f8f9a)) (q (w 0x16e405f872281cf 0x9ec10683a7054a 0x2d455340bf8b2e 0x43e16587508217) (w 0x5fc087809f082d 0x9ec15385b50062 0x1e3a087c14b0b2e 0x1afa08fc24b017e))) (q (q (w 0x41c14f81f90026 0x1d4416f89b51172 0x9ec35d86ad0cc6 0x42a092c20d0b2e) (w 0x21fc096c20d0b72 0x43408f813384f6 0x1f340e2810306ee 0x127c4c4411f80be)) (q (w 0x7ec1c483450f8e 0x1541758749064e 0x33c2b98585131e 0x820a6c693103a) (w 0x1acc0b5887107c2 0x1d240fd864b10f6 0x9ec02a806d05d6 0xcd202ac20d0b2e)))))) (q (q (q (q (q (w 0xcd2036c711126e 0xeac1df86250726 0xa7402a806d0b02 0x1c540a680b10d96) (w 0x22bc2dc87cb024a 0x1e3c098800f00b6 0x1f444c183cb0492 0x71408185c107e6)) (q (w 0x47c0d0877909b6 0x1f341bb87cb01fe 0x15602f87cf00be 0x248c4dc867501f1) (w 0x2cc00981830c12 0x1c8c0c388c90d62 0x8342cb8a490d96 0xa7413d812d0b72))) (q (q (w 0x260c160861f0366 0x9243c7812d0ef2 0x18bc12b856f0eae 0xddc3e8810302aa) (w 0x9ec1fe80550b82 0x1563e680ff07ea 0x154457810f10fd 0x17c3e787cd07f2)) (q (w 0x170434d81e680ab 0xd6403f833480bf 0x27f43e2406d9176 0xb7203fc59b09ae) (w 0x2ce3e588fd070e 0x2cc3e884310469 0x136c3c787c70f62 0x64c124874909a2)))) (q (q (q (w 0x1f143ab863b13de 0x1fc12b85c10032 0x70a03fc05507e6 0x2b54059c6431266) (w 0xa6c3218abb01f3 0x2d40bf40ff8f8a 0x1de404885b90fa2 0x23cc0ec878f0602)) (q (w 0x2cc19a82490736 0x1f143ab829b0c86 0x24616780ff06ee 0x114c1b5825f0651) (w 0x2d6318823d0862 0x1f2c3e281a10fa2 0x1f3c048801906ee 0x1fe02a83f300fe))) (q (q (w 0xa9c304892f07ad 0x1f3c2598a8e8123 0xb6207fc0190fc6 0x6405a410386be) (w 0x23f4060878e816b 0x50c1c083050492 0x39c3e887690eae 0x30600c82cf0f9e)) (q (w 0x1e3c18086cd0fa1 0x2cc19a82490736 0x1b3443f40b38536 0x50c05980b50fa2) (w 0x3043e287690eae 0x114c43e80f88167 0x2d63188431016a 0x1fc02a83f30165))))) (q (q (q (q (w 0x66202ac7cd04ae 0x207c423407f873e 0x20617680808167 0xeac43985770201) (w 0x3f44b684568183 0x1e8c12a87cc81cf 0xa1a02ac05501f3 0x229450440c18182)) (q (w 0x16c0ba40fd8b2e 0x28c405b83208203 0x25f205bc5b5054e 0xcd2087c27b0b2e) (w 0x7a08fc3c510e6 0x1ba0a6c40d0c7e 0x84193847b0742 0x134c02d82ed02fa))) (q (q (w 0x299c4c788dc8043 0x28ca02dc63f01ee 0x634057406f87f6 0x28400340af8606) (w 0x41c003c20d0136 0x1cd40c286ad0cc6 0x1b3446186a70272 0x16e41068279054e)) (q (w 0x146403c409b8b2e 0xe3417e838480f3 0x566572800e8143 0x1faa0aec4d11189) (w 0x1f120b1c4a50956 0x5d62e084d10326 0x1d243b481611201 0x27bc3a4416184f2)))) (q (q (q (w 0x58411241778702 0x1f140e1863b02ee 0x1a7416e87c70b32 0x640b180910d62) (w 0x1e3c3d187d1041a 0x9240ba837104aa 0x5863e6812f0eae 0x1340f78129022d)) (q (w 0x17940208317035a 0x189c0ae82490f8a 0x166c12a87cb02c2 0x4bc3e685c10032) (w 0xbd41dd89d68083 0x1aa437c8735136a 0x3f416286630ac6 0x16e413d820d020e))) (q (q (w 0x1e3c25987a2809b 0x6412487c90fa2 0x1f3402087cf04aa 0x4b43bc40fd8f96) (w 0x228c039813702a6 0x1e3c13d804d0702 0x9540b387c90f46 0x2d42188631068e)) (q (w 0x1f2c3ab80190f8a 0x15402087cf01fa 0x22c3d8812f0f9a 0x1cdc30381c88083) (w 0xaca026c1570cf6 0x2c4036407384f2 0x1d2403982370ed2 0x1d040fd86bb0d5a))))))) (q (q (q (q (q (q (w 0x16e4106862307d2 0xeda036c2a70a0e 0x2a4043874900c2 0x1da445d80f300d6) (w 0x52c036855711ea 0x136c15385070eae 0x1de2035c7cd0082 0x1b6283875701b6)) (q (w 0xedc0a881f31239 0x1d2445d868100c2 0x24405487690d62 0x1f1c2cc849f11ea) (w 0x1ac15385070eae 0x1043e684db00da 0x1f3414a83770fa2 0xe43f5406b8f8a))) (q (q (w 0xe63ad87f90fee 0xe43e884b30f9d 0x3fc3f440398032 0x1ac3248ab10072) (w 0x10414a82cf0b82 0xe63e6887f0f9a 0x1f42035c0611595 0x64c3e7887f038e)) (q (w 0x170400c82950072 0x1f2c02087cd09b6 0x137c04087c68073 0x4c44eb800f09ba) (w 0x1de44c187350796 0x1f3c3e48133024a 0x182c2e080190296 0x25d43e284db037e)))) (q (q (q (w 0x15407c875709b6 0x21fc3e680410072 0x1f3412b87cb0f9a 0x10607589aa8073) (w 0x207c3e2803b10fd 0x9ec2cb88c30e5a 0xc1401dc7cf0fa2 0xe43e68055025e)) (q (w 0x9ec085406d81f2 0x8340a587cf0ef2 0x18bc00c80408103 0x1b409784d70f8a) (w 0x1f42020c7cd0072 0x22343e7814b021e 0x3e4446803b10fe 0x1f3401c804100aa))) (q (q (w 0x814080403b8eae 0x17c0988195001e 0xb0422283cb1352 0x135431785c10032) (w 0x1560aa85730ade 0x1f2443f85b90101 0x154446801901f2 0x1f3401c80410076)) (q (w 0x82c041806a8033 0x5a40198ad900c2 0x79449089090c3e 0x1704070839f0862) (w 0x15bc26a862f04aa 0x1540aa8573126e 0xcc00c87c48067 0x1f3401c80410076))))) (q (q (q (q (w 0x663e682570eae 0x176c461853d0be5 0xa8428981f48067 0x11432986590d22) (w 0x51436640398086 0x6600c87c28077 0x1f1400c83d30231 0x46404a80188083)) (q (w 0x2e00587ce8033 0x1043e683a50031 0x271c2bf89fe8033 0x10e14685f08083) (w 0x642c987090449 0x1561ed8018808b 0x1da43bc80490e91 0x17e12787a48093))) (q (q (w 0x1ae2428529090d 0x89202fc05f0fb9 0x1b600c85930372 0x159c2b4804f00d5) (w 0x62027c5070b56 0x5c3cf40818662 0x18fc195801e8107 0x21e00b87fe803f)) (q (w 0x164c376853d00cd 0x239402240678032 0xd941538237051a 0x26404f8019041a) (w 0xa040de806c808b 0x642c9823880db 0x164c12d8a2a8117 0xb8a04ac2770032)))) (q (q (q (w 0x44408388b9051a 0x642c982a71462 0x9cc11240a984f6 0x2d600c8593041e) (w 0x1f1202fc05f0fa5 0x10c32f400b8016 0x25e2021c019054e 0x1fc206dca7514aa)) (q (w 0xf7c15b40e1802e 0x16cc29f835d00ee 0x2a54287823b0556 0x1de0fb80190b26) (w 0x31e25d8465018d 0x3ae00c83df0015 0x1de418180dd019d 0x13dc3d8812b0f1e))) (q (q (w 0x6404083df0f8a 0x1841d08978819f 0x1ec43a480f3898e 0x33c2d981fb09ee) (w 0xf7c3e280810b26 0x1ab404580430032 0x16a42e987270cc6 0x562067c0190b26)) (q (w 0x131c1818a7511a2 0x8c27b87b10f1e 0x3b40d380b70cb2 0x1dc067809f0132) (w 0x1aec356881f051e 0x174c393871d0e4a 0x1f1404085930b52 0x1f42011c01907be)))))) (q (q (q (q (q (w 0x1f240118077802e 0x1e82011c01901d6 0x18fc00640b783d2 0x48c28d8288819f) (w 0x5a2076c63f05ca 0x1174076822b01ae 0x267c5258061077a 0xe7c1b688d51466)) (q (w 0x130431f82db0606 0x641ef87c50f96 0x1f3c00c84f7059e 0x8e01180eb0f92) (w 0x35e3e383f10f1d 0x262c0c084151309 0x1c9c35682a70cbe 0x62076c71d103e))) (q (q (w 0x20243b440f985b6 0xcd404980c904da 0x210c3c7877901d2 0x23445398149102a) (w 0xef43a483ad0e32 0xc7c52a897900c2 0x172c07c830314ea 0xf7c3e280eb0f92)) (q (w 0x127400c85930b52 0x6400b87d10046 0x24e1ef80188047 0x8c064c4f70031) (w 0x3f600b87de8047 0x8e00c83d90045 0x4f40a181490091 0x3ac3e8827701d2)))) (q (q (q (w 0x164c2d783df0f8a 0x8e0118019002e 0x2b94383858501b1 0xf7c3e28a750f1e) (w 0x8c024c303098e 0x1f3c3e4801901f2 0x1e92011c01909ee 0x3ba06cc791048a)) (q (w 0x196c30680390052 0x74c15081fd00d6 0x159c2b48211009e 0x41405a872905b2) (w 0x50c0d782ef0436 0x19c435d809d04f2 0x207c37b87270cc6 0x16ac2c985d30e3a))) (q (q (w 0x158c44540298032 0xa9c20c82710c2a 0x1f2c31f885e8073 0xe428387c5159a) (w 0x9b4540865912c6 0x286c1b28929051a 0x8341538095008a 0x198c35686bb0e4a)) (q (w 0x207c1d886f70e4e 0x16ac2c985d30e3a 0xbea022c0190016 0x1b1c03584890a22) (w 0x13e34686870d2a 0x2d606e81530181 0x2ab4212827704e1 0x9b452187cb11fa))))) (q (q (q (q (w 0x2d43bc82ad1442 0x1ec43c787690f8e 0x1aec24087c5159a 0x1c7440f86f70e4e) (w 0x642d585930ba6 0x2c1d88029008a 0xb9c275832c8183 0x3dc1318335066e)) (q (w 0x1f1456687cb0c7e 0x1b0438285070002 0x1a5434b806b009e 0x1c9c331808b11c2) (w 0x174c38e83b10dee 0x6400585ab0b26 0xd04237400188c2 0x2a0410f86c108e2))) (q (q (w 0x13e23080190b26 0x1ec43c780b50ef1 0x1f140408acd005e 0x404f804f1442) (w 0x157c39386bb0182 0x16ac2c985d30e3e 0xec401480450032 0x20401180930016)) (q (w 0x109c36286e48003 0x178424283610bce 0x184430a85b30ac6 0x1bdc28981d30556) (w 0x164c2e9871d103e 0xec400080190b56 0x8c04080930016 0x6441ba40018192)))) (q (q (q (w 0x1e3c1cf805b024e 0x1f143e587b10f8e 0x164c13c81430062 0x204049800b0902) (w 0x128c250849d0c16 0x27401180190002 0x16c10084fa8053 0xa43d887690f8e)) (q (w 0x24c3e287cb0c7e 0x128c250849d0102 0x601180190002 0x1d9c3db814d0f75) (w 0x6400084f68047 0xa603b80188003 0x1b2000c7cf0002 0x1c7c37987270cc6))) (q (q (w 0x116572894c805f 0x1f243d8804901b1 0x1e8c22387788093 0x1de2027c7b109ee) (w 0x29d4181812b008a 0x1f143e484c70f86 0x11604980810f62 0x3c23c856d0261)) (q (w 0x1de43e38a1909a6 0x1c5c22f87b10f86 0x5cc00880030752 0x1a440d4816b0d06) (w 0x1c9410681d7091e 0x198c1f586ad005e 0x176c2ba84150e4e 0xe7426f84dd103e))))))))) (q (q (q (q (q (q (q (q (w 0x164c2e9871d0a0e 0xac00c84a30b56 0x4600c80770f8a 0xbe3e5804f0f89) (w 0xac2008c0190022 0x1c9c356820d03a2 0x239c015871d103e 0x26404f85db0a0e)) (q (w 0x20400080930022 0x128c2e9871f0de6 0x6402285ab0b26 0x20400c8077005e) (w 0x4600c83d90126 0x15ac34c800300d1 0x1a5c34884630d06 0x174c04780670952))) (q (q (w 0x1bcc38e874111ce 0x1ab420f842510e2 0x77c06f86a90c12 0x164c10682b513ea) (w 0xe2ed80190b52 0x6426f84a90679 0x1f2418180d6805f 0x131c057404581b2)) (q (w 0x14143e487c30f1e 0x11426f84a9073a 0x400180b70032 0xe04080110126) (w 0x1163d18209112d 0x127428287b1073e 0x1d042e988470f8a 0x27d430486ad0e3a)))) (q (q (q (w 0x642d48593056a 0x20400187cb0092 0x4404980010032 0x239c0f685748007) (w 0x1c7429c86f3103e 0x128c35085d30e3e 0x642d485930a0e 0x141402240498bb6)) (q (w 0x27d43568741108e 0x136400c85a9056a 0x1f143d8802b073e 0x20400180490f96) (w 0x1dc00880930002 0xe00c83d90032 0xca008c3d90031 0xae379841f084a))) (q (q (w 0x288415686b30206 0x27413d8593027a 0xce2ed80190b52 0x54c06e857b023d) (w 0x4ac3bc878f0b9e 0x11600487690f86 0x44019809d0032 0x1ec400080930006)) (q (w 0x1f1400c80770102 0xac35940338126 0x642c98a210ac2 0x1143d8402b84f6) (w 0xd9a015c0190056 0x1bcc11086b908d6 0x21420f881f10e2 0x22b435886b30686))))) (q (q (q (q (w 0x6241568561020a 0x16a413d85931442 0x1160a185db0032 0xc9c01784d90f95) (w 0x841ca82eb0f8e 0x3741de800f023e 0x2b42e783391096 0x1e3c3e1812b0ef2)) (q (w 0x164c0a18031021a 0xac022801904f6 0xcc04080110126 0x2043d880010006) (w 0x1d5c01480930f8a 0x1f409a89728003 0xe2001c4d900c2 0x4600c85a9012a))) (q (q (w 0x1940f583ad0211 0x91c00040218b96 0x1f0c1b687c48057 0xbe0008063093a) (w 0xc0c53a8ae51339 0x18c01787d90fca 0x2972017c49d0002 0x2341f240338416)) (q (w 0x1ab433186f3051a 0x105440287410e76 0x15c04480cd079e 0x83400085930592) (w 0xe62ed80190b5e 0x1f2400c802f0959 0x402387c2805f 0x1261298000808b)))) (q (q (q (w 0xbc022844f0031 0x29cc16480f4809f 0x15e00080d102ae 0x9ec000804b0071) (w 0x28c0bf4039854e 0x1de43a4803b027e 0xe4019800101ca 0x22e404b8057006a)) (q (w 0x9ec1538357044a 0x83400085cb0b26 0x94c53687a30032 0xce0008019002e) (w 0x127417f878f0fa2 0x6400b846508d2 0xbc02287c50f96 0x1f3a01ac02b009e))) (q (q (w 0x1414157401f803e 0xa340c081cb0926 0x1f2a01cc0950cbe 0xd43e2801f803e) (w 0xbe3e4802f008a 0x1f843ea806301b5 0x14c424e8001122a 0xc9201ac0190952)) (q (w 0xfa01dc8a10716 0x3c18383c11062 0x2c402c89dd014a 0x18c32f8a310302) (w 0x11d40d2403f8002 0x63c1e081bb149e 0x402387b0808b 0xd43e18019095e)))))) (q (q (q (q (q (w 0x1e3a017c7c9005e 0x6400082470346 0x12e03d8000806b 0x39408280070435) (w 0xa3410686630002 0x174c39386ad054e 0x2b7a027c0190b26 0x1f3c1728a6704da)) (q (w 0x2c41848873066a 0xd40258a3101da 0x1ab435d84c10b96 0x29b42c985d30e4e) (w 0x6400b8001048e 0xa3414b82d680b7 0x15c3c3890b0e5e 0x22e404b800502de))) (q (q (w 0x29b42c9827b020e 0x64106816d002e 0x9b40f98a5e800b 0xe6c1728a6708ba) (w 0x3dc03c83351552 0x20c0028087158e 0x1ab4331805b01c2 0x164c2e987270d76)) (q (w 0x91c53684c1005e 0x1600c80170002 0x1f2c00280490f45 0x163e287c90f86) (w 0x176c26f89bd0335 0xec01f40578002 0x18c263815f0077 0x38c02787b30ed6)))) (q (q (q (w 0x15c02f802b0f22 0x1c9c38f86ad0de6 0x164c30585a90ba6 0x6400087c50a62) (w 0x1f5c00c80fd0faa 0x1da201fc005005e 0xbc00c85a9009e 0x22c11d804280af)) (q (w 0x1740698097082a 0x28c4058800100a2 0x1c43bc8a770e92 0x12c04a805702be) (w 0x1aec3568663103e 0x1f242e987270e3a 0x4002802f0b26 0x1d400c85a9007e))) (q (q (w 0x163e280290002 0x174a01fc0490f49 0x642d48593006a 0x1e2c17f8032806b) (w 0x11c25d84690f56 0xd412984650002 0x40158047003e 0x1f443e18005005e)) (q (w 0x7e00c80170f92 0x182c18a80630075 0x1dac227800102be 0x1c9c35684bb009e) (w 0x642c985a90ba6 0x1f5c0158791005e 0x3f4002801f0a62 0xe2019c019007e))))) (q (q (q (q (w 0x198c40f804b054e 0x1c9c38e86bb0d5a 0x16a400b85930ba6 0x11942e584bb0032) (w 0x7c29880330f46 0x4129802f000a 0x6400b87d10f92 0xf744ee40058f8a)) (q (w 0x55c440809708d6 0x1de42e98a1b1172 0x1c340d1827b06ae 0x16b400085930bb6) (w 0x1de200fc2a70032 0x14c52980c302ae 0x1ec4031839f1222 0x7c3e783110c7e))) (q (q (w 0x1400087c50ba2 0x220200fc4c10032 0x1f1c00f87a30a02 0x43e2804b0f96) (w 0x8ea00fc019000a 0xa9c51880bd0766 0x1ab440f802b0f1e 0x164c2e987270e3a)) (q (w 0x1d400c80050b5a 0x7c29887c7122e 0x6403b80190002 0x1da40618778803f) (w 0xae000815f02ae 0x32c083809713b9 0x18fc3e7870d06ae 0x18c374891114a6)))) (q (q (q (w 0x5c3e882a70976 0x6400f804b0056 0x220400280010f8a 0x29a017c019000a) (w 0x12ec3e7870d06ae 0xac00b87d1054e 0xbc00c801f0096 0x400287c5062a)) (q (w 0x182440f880a8067 0x193402240358032 0x31c0c783c1060e 0x123c3b4816b149a) (w 0x2b4c01a869d0436 0x12ec2c989dd012e 0x12c015820d0fa2 0x18c01787cb003e))) (q (q (w 0x5c01980010f8a 0x201ac0050032 0x9b408d403981e2 0x14d41e08a2b001e) (w 0x18543b48acd0a0a 0x28a406584230186 0x1c743a085d30072 0x28c430486ad0d62)) (q (w 0xcc2d080350162 0xa9c25d85ad0b26 0x12c01580170fa2 0x1f1401787cb003e) (w 0x220400c80050002 0x403a80050032 0x16bc01e800f8f92 0xb8c112401f8032))))))) (q (q (q (q (q (q (w 0x39400c85930446 0x1824003402f8002 0x22ac01886b1004e 0x9e41d180730276) (w 0x40728593028e 0xa9c00c85af041a 0x9e1e88018800f 0x6424080b9001d)) (q (w 0x9b408e87688067 0x1de43d180250746 0x254406886b507de 0x2844bd83ab1086) (w 0x267c00e80170896 0x18c4ce801b10de 0x41818323008e 0x3c01983db098e))) (q (q (w 0x6e01480190902 0x1e8c48b80ed0ba5 0x131c18180290036 0x401983db008e) (w 0x16bc240800f0b26 0x1ec00082530032 0x44c1da401b8002 0x1c6c1a18421083a)) (q (w 0x164c1a685150e16 0x76153827b0032 0x1062019c8810031 0x182440f88df0906) (w 0x277404b81070d3a 0x29043e382ed0196 0x12cc24e84a10f96 0x834386801d0056)))) (q (q (q (w 0x3c3e2878f0f46 0x6c47685db004e 0xa4000803300c6 0xee441a400f8032) (w 0x1da40ed87cb06c6 0x2c44ee80970436 0x1c7435686631462 0x8342c985d30e4e)) (q (w 0x1f140158001054e 0x763d18019004e 0xe7c520889b0709 0x127425187cb0c7e) (w 0x9c3e2802b003a 0x1f3c3e4878f0f46 0x6400d88ed001e 0xa4000803300c6))) (q (q (w 0x1f0c00082470092 0x1f1c41286de801f 0x694381816b08e2 0x9b426c80a1002a) (w 0x1da43e581f301f6 0x9410b80bb0f9e 0xae44fd841b0282 0x1c7c2af867d003e)) (q (w 0x2541d8804f00c6 0x222414686630d76 0x2c4166865f0302 0xa9c39386ad1462) (w 0x164c2e9871d103e 0xf6c00d801706fe 0x5600780010032 0x9a419a833711d1))))) (q (q (q (q (w 0xbc3bc88bb04de 0x75c00880010ed2 0xf6c18a86f70e4a 0x2541d8804f041a) (w 0xa3451886630d76 0xa9c44487270d5a 0x164c2e9871d103e 0x6c007801706fe)) (q (w 0x543e787c90032 0x5c3e8878f0036 0x2a43c740118032 0x1f4400ac00101ca) (w 0x1c9c33186ad0022 0x164c2e9871f0de6 0x6400d801706fe 0x76c3e540118f46))) (q (q (w 0x3dc480401d8ed2 0x1f3c01787cb0c7e 0x1f14048876902be 0x14331871d0002) (w 0xec4027820d0022 0x1ab4153828d1462 0xdfc2c985d30e4e 0x6400d800f002e)) (q (w 0x7600e87c4803f 0x14a436c82a90e89 0x56c18586cf082a 0x1e642838aad106a) (w 0xab43b2840d03b6 0x1c9c35d8001020a 0x164c2e9871d103e 0x6400d801706fe)))) (q (q (q (w 0xdf40fd8862804f 0x3422a874513c6 0x55c21983fb1582 0xa3c01387730cf6) (w 0xdfc2c985d30e4a 0x1400c801b002e 0x400787930762 0x1e644f180e6801b)) (q (w 0xdf412e40278f26 0x1b3c20a852908aa 0x2ab441a815b0616 0x10340af80270a0e) (w 0x1aec08282ad0eca 0x1c7440f80050e4e 0x5c1bf85930ba6 0x1e4c00c83b10036))) (q (q (w 0x132013c001001e 0xf5c4f1802981ee 0x55c2198037053a 0x34013877301a2) (w 0x400f879d0f26 0xdfc2c985d30e3a 0x1400c801b002e 0x1e8c00783b10022)) (q (w 0x3600c80170fa2 0x1c9c33186ad0029 0x164c2e9871f0de6 0x6400d801706fe) (w 0x5c3e8800d0f46 0x2ad419a400d8032 0x1f2c2d081350142 0x1f3c3b487c7104a)))))) (q (q (q (q (q (w 0x1284007800100c6 0x1f2402a80190946 0x4600d802504da 0x22ec13481350669) (w 0x1f3c3b487c70f96 0x128c02a80630ef2 0x4400c80010942 0x5600783b1000e)) (q (w 0xcd4052886710dd 0x18c134805913ba 0x3440a788bb07b6 0x543fb87810ede) (w 0x6c00080070022 0x127400c800f0762 0x743e74011801a 0x6400680050946))) (q (q (w 0x4008800f0762 0x1efc01187b4802b 0x128c25384a1002a 0x3c1d88011000a) (w 0xf8a00ac019001a 0x2ec018801307da 0x100409c88c7030a 0x164c00a827902e2)) (q (w 0x5c1bf800101ca 0x129c153820d0036 0x3c1d88011000a 0x33a009c019001a) (w 0x1de43e5812b02ae 0x43e787c50762 0x3c1d880050946 0x18fc01440158032)))) (q (q (q (w 0x1efc3f987b50eee 0x142538013002a 0x6c00080190022 0x1e3c006800f0762) (w 0x199401740118f46 0x61424180c5108e 0x1f24153820d04f6 0xdfc1d8844d000e)) (q (w 0x6400d800f002e 0x1d22003c011001a 0x1da43e3813f0006 0x407287cb017e) (w 0x128c25087c5001e 0x3c1d88019000a 0x6400284a70f62 0x2ca001c00f0762))) (q (q (w 0x296c0b886b10906 0x6c00b837f0006 0x14153827b0032 0x1fa001c00f0762) (w 0x1da43e582691146 0x1425187610ef2 0x400783b10032 0xfcc04d40138f8a)) (q (w 0x1de43e5815700fe 0x407287c50026 0x3c1d880050946 0x129c00187b10032) (w 0x3c1d88007000a 0x1e3c008800d0032 0x6400b87d10f46 0x4123800104a6))))) (q (q (q (q (w 0xf5a001c24d0003 0xa9c38e81150162 0x25dc24240058a0e 0x1cf435686fb0ab6) (w 0x90a003c5590e82 0x4333400d8002 0x18fc2668040801f 0x592008c00102f6)) (q (w 0x199c53d8001032e 0x401640138002 0x5e000822c802b 0x35200cc0010521) (w 0x4c3e240018002 0x2aa41c880008037 0x6c3e7863f0022 0x5400487cc8003))) (q (q (w 0x6000801b06a6 0x4008c0770f99 0x52000c01b06a6 0x6000801d89ee) (w 0x400fc00f0f99 0x8e00187a28003 0x1fea000c7cb0002 0x43c74025801e)) (q (w 0x24ec09580068003 0x128c00283cd0ba6 0xa9c1d885b50a0e 0x6c00580058f92) (w 0x1e00a80130002 0x5400380090045 0x2aa003c00f0f9a 0x39400380210242)))) (q (q (q (w 0x4298800f002a 0x7c00e801b0c16 0x343c7800f0022 0x16a42da879a8003) (w 0x2e0c5826a800f 0x208a009c0010f8d 0x18fc1cf84d900de 0x5c50f401f8002)) (q (w 0x8600f82da802f 0xc0c0058a330031 0x843e7400b873e 0x1ab4072835b082a) (w 0x6c38e881f0e4e 0x4ac00f87ce8033 0xb6c00a80190036 0xb6a00cc01501ca))) (q (q (w 0x1f3c3e4863f0016 0x64345849d0942 0x5407280130036 0x52000c0010b52) (w 0x1e3a000c0010012 0x740118001001a 0x3c3ed40018f96 0x5c00087cc8013)) (q (w 0x2600080090036 0xf6400480010049 0x600787cd002a 0x400d80f30009) (w 0x1600082dd0e92 0x1aec00281210029 0x4c254868b0e4e 0x1e3c0008007002a)))))))) (q (w 0x1f0c007800d0f9a 0x52000c0030f46 0x3c3e6800107b2 0xf0022) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h42 h44 h64 h92 h106
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3995 u42 42) u106 106)
  have u81 := (R (R Z3996 u42 42) u106 106)
  have u84 := (R (R (R Z4023 u20 20) u42 42) u106 106)
  have u33 := (R (R Z4081 u42 42) u106 106)
  have u97 := (R (R Z4082 u42 42) u106 106)
  have u53 := (R (R Z4118 u42 42) u106 106)
  have u117 := (R (R Z4119 u42 42) u106 106)
  have good : Claims4 f s2712254 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u84 Z1215 84),(R Z2351 u42 42),Z3206⟩,⟨Z401,Z1518,Z2594,Z3489⟩,⟨Z648,Z1798,(R Z2803 u117 117),Z3797⟩,⟨Z936,Z2022,(R u121 Z2940 121),Z3974⟩⟩,⟨⟨Z87,(R Z1309 u28 28),Z2399,Z3261⟩,⟨Z476,Z1557,Z2649,Z3566⟩,⟨Z747,(R Z1866 u108 108),Z2842,Z3860⟩,⟨(R u92 (R u84 Z1032 84) 92),Z2055,(R u121 Z2977 121),Z4067⟩⟩,⟨⟨Z141,(R u92 Z1375 92),Z2425,Z3306⟩,⟨Z530,Z1595,(R u84 Z2680 84),Z3639⟩,⟨Z787,(R u37 Z1911 37),(R Z2885 u64 64),Z3886⟩,⟨(R u85 Z1104 85),Z2214,(R u121 Z3028 121),Z4113⟩⟩,⟨⟨(R u84 Z186 84),Z1470,(R u57 Z2490 57),Z3331⟩,⟨Z559,(R u92 Z1638 92),Z2767,Z3742⟩,⟨Z818,(R u37 Z1969 37),(R u57 Z2922 57),Z3940⟩,⟨(R u85 Z1156 85),(R u44 Z2243 44),(R u57 Z3117 57),Z4133⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u84 Z1226 84),Z2369,Z3210⟩,⟨Z406,Z1536,Z2618,Z3501⟩,⟨(R Z665 u69 69),Z1808,Z2812,Z3820⟩,⟨(R (R Z959 u17 17) u20 20),Z2031,(R u121 Z2944 121),(R (R Z4039 u42 42) u106 106)⟩⟩,⟨⟨(R u1 Z103 1),(R Z1314 u28 28),Z2409,Z3292⟩,⟨Z496,Z1561,Z2658,Z3574⟩,⟨Z756,(R u37 Z1873 37),(R Z2853 u117 117),Z3866⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z2086 u33 33) u42 42),(R u57 Z3000 57),Z4072⟩⟩,⟨⟨Z174,(R u92 (R u84 Z1429 84) 92),Z2432,Z3314⟩,⟨Z538,Z1600,Z2684,Z3661⟩,⟨Z794,(R u101 Z1934 101),Z2897,(R (R Z3907 u42 42) u106 106)⟩,⟨(R u85 Z1112 85),(R Z2220 u108 108),(R u121 Z3038 121),(R (R Z4117 u42 42) u106 106)⟩⟩,⟨⟨Z287,(R u85 Z1487 85),Z2541,Z3427⟩,⟨(R u44 Z569 44),Z1750,(R Z2776 u53 53),Z3756⟩,⟨Z824,(R u37 Z1974 37),(R u57 Z2927 57),(R (R Z3950 u42 42) u106 106)⟩,⟨(R u85 Z1167 85),(R u37 Z2278 37),(R u121 Z3138 121),Z4140⟩⟩⟩,⟨⟨⟨Z35,(R u57 Z1245 57),(R Z2377 u106 106),(R Z3233 u64 64)⟩,⟨(R u65 Z437 65),Z1544,Z2641,Z3521⟩,⟨Z684,(R Z1814 u97 97),Z2823,Z3829⟩,⟨Z980,Z2045,(R u57 Z2948 57),Z4055⟩⟩,⟨⟨(R u65 Z118 65),Z1358,Z2414,Z3296⟩,⟨Z512,Z1569,(R Z2672 u20 20),Z3614⟩,⟨Z772,(R u101 Z1891 101),Z2859,Z3875⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2170,(R u57 Z3010 57),(R (R Z4103 u42 42) u106 106)⟩⟩,⟨⟨Z178,(R u92 (R u84 Z1435 84) 92),Z2465,Z3319⟩,⟨Z545,Z1608,(R u84 Z2688 84),Z3670⟩,⟨Z805,(R u101 Z1938 101),Z2910,Z3924⟩,⟨(R u21 Z1132 21),(R u44 Z2229 44),Z3052,(R (R Z4123 u42 42) u106 106)⟩⟩,⟨⟨(R Z298 u69 69),Z1504,Z2565,Z3439⟩,⟨(R u92 Z594 92),(R (R Z1763 u97 97) u106 106),Z2792,Z3774⟩,⟨(R (R Z904 u17 17) u20 20),(R u101 Z1995 101),(R u121 Z2932 121),Z3957⟩,⟨(R u85 Z1171 85),Z2325,(R Z3179 u64 64),Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u121 Z1268 121),Z2390,Z3245⟩,⟨Z462,Z1549,Z2645,Z3540⟩,⟨Z719,Z1848,Z2838,Z3835⟩,⟨(R u92 (R u84 Z1020 84) 92),Z2050,(R u57 Z2955 57),Z4061⟩⟩,⟨⟨(R u65 Z128 65),(R Z1365 u28 28),Z2418,Z3301⟩,⟨Z522,Z1583,Z2676,Z3618⟩,⟨Z780,(R u37 Z1906 37),(R Z2880 u64 64),Z3881⟩,⟨(R u21 Z1080 21),Z2188,(R u57 Z3014 57),Z4107⟩⟩,⟨⟨Z182,(R u92 Z1443 92),Z2485,Z3325⟩,⟨Z554,(R (R Z1629 u28 28) u64 64),(R u84 Z2692 84),Z3725⟩,⟨Z812,Z1957,(R u57 Z2916 57),Z3930⟩,⟨(R u21 Z1142 21),(R u44 Z2233 44),Z3105,Z4129⟩⟩,⟨⟨(R Z347 u69 69),Z1512,Z2589,Z3463⟩,⟨(R Z640 u5 5),Z1784,Z2796,Z3786⟩,⟨(R u84 Z923 84),(R u101 Z2000 101),(R u121 Z2936 121),(R (R Z3970 u42 42) u106 106)⟩,⟨Z1197,Z2343,(R Z3184 u64 64),Z4153⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u84 Z1220 84),Z2358,Z3207⟩,⟨Z402,Z1519,Z2601,Z3491⟩,⟨Z651,Z1799,(R Z2804 u117 117),Z3816⟩,⟨Z954,Z2025,(R u121 Z2941 121),Z3977⟩⟩,⟨⟨Z88,(R Z1310 u28 28),Z2401,Z3262⟩,⟨(R Z481 u42 42),Z1558,Z2652,Z3569⟩,⟨Z748,(R Z1868 u108 108),Z2849,Z3861⟩,⟨(R u92 (R u84 Z1035 84) 92),Z2057,(R u121 Z2979 121),(R (R Z4068 u42 42) u106 106)⟩⟩,⟨⟨Z146,(R u92 (R u84 Z1422 84) 92),Z2426,Z3307⟩,⟨Z531,Z1596,Z2681,Z3644⟩,⟨Z789,(R u37 Z1913 37),Z2887,Z3897⟩,⟨(R u85 Z1106 85),(R Z2217 u108 108),(R u121 Z3029 121),(R (R Z4114 u42 42) u106 106)⟩⟩,⟨⟨(R u84 Z187 84),(R u85 Z1475 85),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3339⟩,⟨Z563,(R u92 Z1644 92),Z2768,Z3752⟩,⟨Z819,(R u37 Z1970 37),(R u57 Z2923 57),Z3944⟩,⟨(R u85 Z1157 85),(R u44 (R Z2245 u42 42) 44),(R u57 Z3118 57),Z4134⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u84 Z1227 84),Z2370,Z3211⟩,⟨(R u1 Z408 1),Z1539,Z2626,Z3505⟩,⟨(R Z668 u69 69),Z1809,Z2813,Z3821⟩,⟨(R u84 Z969 84),Z2042,(R u121 Z2945 121),Z4050⟩⟩,⟨⟨(R u1 Z104 1),(R u92 Z1325 92),Z2411,Z3293⟩,⟨Z502,Z1562,Z2659,Z3575⟩,⟨Z757,(R u37 Z1875 37),(R Z2855 u117 117),Z3868⟩,⟨(R u85 Z1060 85),(R u121 Z2102 121),(R u57 Z3001 57),Z4075⟩⟩,⟨⟨(R u84 Z175 84),(R u92 Z1430 92),Z2435,Z3315⟩,⟨Z539,Z1602,Z2685,Z3663⟩,⟨Z796,(R u101 Z1935 101),Z2906,Z3908⟩,⟨Z1129,(R Z2221 u108 108),(R u121 Z3039 121),(R (R Z4120 u42 42) u106 106)⟩⟩,⟨⟨Z288,Z1496,Z2554,Z3428⟩,⟨(R u44 Z574 44),Z1751,(R Z2777 u53 53),Z3757⟩,⟨Z883,(R u101 Z1985 101),(R u57 Z2929 57),Z3951⟩,⟨(R u85 Z1168 85),(R u37 Z2287 37),(R u121 Z3143 121),Z4141⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u57 Z1248 57),(R Z2380 u106 106),(R Z3234 u64 64)⟩,⟨(R u65 Z443 65),Z1545,Z2642,Z3522⟩,⟨Z687,(R Z1817 u97 97),Z2824,Z3830⟩,⟨Z981,Z2046,(R u57 Z2950 57),Z4056⟩⟩,⟨⟨(R u65 Z125 65),(R Z1362 u28 28),Z2415,Z3298⟩,⟨Z515,Z1571,(R Z2673 u20 20),Z3615⟩,⟨Z773,(R u101 Z1895 101),Z2863,Z3876⟩,⟨Z1076,(R u44 Z2177 44),(R u57 Z3011 57),Z4104⟩⟩,⟨⟨(R u84 Z179 84),(R u92 (R u84 Z1437 84) 92),(R Z2482 u108 108),Z3321⟩,⟨Z547,Z1614,(R u84 Z2689 84),Z3701⟩,⟨Z807,(R u101 Z1939 101),Z2911,Z3925⟩,⟨(R u21 Z1133 21),(R u44 Z2230 44),(R (R Z3074 u28 28) u64 64),Z4124⟩⟩,⟨⟨Z331,Z1506,Z2579,Z3441⟩,⟨(R u92 Z597 92),Z1765,Z2793,Z3776⟩,⟨(R (R Z906 u17 17) u20 20),(R u101 Z1996 101),(R u121 Z2933 121),Z3965⟩,⟨Z1182,Z2329,(R Z3180 u64 64),Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u121 Z1271 121),Z2392,Z3258⟩,⟨Z465,Z1552,Z2646,Z3545⟩,⟨Z720,Z1850,Z2839,Z3854⟩,⟨(R u92 (R u84 Z1023 84) 92),Z2051,(R u121 Z2973 121),Z4062⟩⟩,⟨⟨(R u65 Z129 65),(R Z1366 u28 28),Z2420,Z3302⟩,⟨Z524,Z1588,(R u84 Z2677 84),Z3619⟩,⟨Z782,(R u37 Z1907 37),(R Z2881 u64 64),Z3882⟩,⟨(R u21 Z1081 21),Z2196,(R u57 Z3015 57),Z4110⟩⟩,⟨⟨(R u84 Z183 84),(R u21 Z1449 21),(R Z2486 u108 108),Z3326⟩,⟨Z556,(R Z1630 u64 64),(R u84 Z2693 84),Z3726⟩,⟨Z813,(R u37 Z1959 37),(R u57 Z2918 57),Z3933⟩,⟨(R u21 Z1143 21),(R u44 Z2240 44),(R u57 Z3106 57),Z4130⟩⟩,⟨⟨(R Z349 u69 69),Z1513,Z2590,Z3465⟩,⟨(R Z643 u5 5),(R Z1787 u33 33),Z2797,Z3787⟩,⟨(R u84 Z924 84),Z2009,(R u121 Z2937 121),Z3971⟩,⟨Z1202,Z2344,Z3200,Z4162⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u84 Z1221 84),Z2359,Z3208⟩,⟨Z404,Z1532,Z2615,Z3495⟩,⟨Z654,Z1800,Z2806,Z3817⟩,⟨Z956,Z2028,(R u121 Z2942 121),Z3978⟩⟩,⟨⟨(R u1 Z99 1),(R Z1311 u28 28),Z2402,Z3263⟩,⟨Z486,Z1559,Z2653,Z3570⟩,⟨Z749,(R Z1869 u108 108),Z2850,Z3862⟩,⟨(R u84 Z1038 84),Z2060,(R u121 Z2981 121),Z4069⟩⟩,⟨⟨Z152,(R u92 (R u84 Z1425 84) 92),Z2427,Z3310⟩,⟨Z532,Z1597,(R u84 Z2682 84),Z3645⟩,⟨Z791,(R u101 Z1932 101),Z2888,Z3902⟩,⟨(R u85 Z1109 85),(R Z2218 u108 108),(R u121 Z3036 121),(R (R Z4115 u42 42) u106 106)⟩⟩,⟨⟨Z284,(R u85 Z1481 85),(R u121 Z2516 121),Z3341⟩,⟨Z565,Z1712,Z2770,Z3753⟩,⟨Z821,(R u37 Z1971 37),(R u57 Z2924 57),Z3945⟩,⟨(R u85 Z1158 85),(R u44 (R Z2247 u42 42) 44),(R u121 Z3132 121),Z4137⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 Z1239 57),Z2371,Z3231⟩,⟨(R u1 Z411 1),Z1541,Z2630,Z3517⟩,⟨Z671,Z1811,Z2814,Z3823⟩,⟨(R u84 Z971 84),Z2043,Z2946,Z4053⟩⟩,⟨⟨(R u65 Z116 65),Z1339,Z2412,Z3294⟩,⟨(R Z508 u106 106),Z1563,Z2661,Z3579⟩,⟨Z763,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2856 u117 117),Z3873⟩,⟨(R u85 Z1062 85),(R u121 Z2106 121),(R u57 Z3002 57),Z4076⟩⟩,⟨⟨Z176,(R u92 (R u84 Z1431 84) 92),(R u44 Z2448 44),Z3317⟩,⟨Z542,Z1604,(R u84 Z2686 84),Z3665⟩,⟨Z797,(R u101 Z1936 101),Z2907,Z3914⟩,⟨(R u21 Z1130 21),Z2222,(R u121 Z3040 121),(R (R Z4121 u42 42) u106 106)⟩⟩,⟨⟨Z291,Z1500,Z2562,Z3432⟩,⟨(R u44 Z578 44),Z1754,Z2790,Z3762⟩,⟨Z901,(R u101 Z1986 101),(R u121 Z2930 121),Z3952⟩,⟨(R u85 Z1169 85),(R u101 Z2304 101),(R u121 Z3144 121),Z4144⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u57 Z1251 57),Z2382,(R Z3235 u64 64)⟩,⟨Z455,Z1546,Z2643,Z3524⟩,⟨Z698,Z1818,(R Z2829 u53 53),Z3832⟩,⟨(R Z988 u81 81),Z2048,(R u57 Z2951 57),Z4057⟩⟩,⟨⟨(R u65 Z126 65),(R Z1363 u28 28),Z2416,Z3299⟩,⟨Z518,Z1572,Z2674,Z3616⟩,⟨Z775,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2866,Z3879⟩,⟨(R u21 Z1077 21),(R u44 Z2179 44),(R u57 Z3012 57),Z4105⟩⟩,⟨⟨Z180,(R u92 (R u84 Z1438 84) 92),(R Z2483 u108 108),Z3322⟩,⟨Z548,(R Z1627 u28 28),Z2690,Z3703⟩,⟨Z808,(R u101 Z1940 101),(R u57 Z2914 57),Z3928⟩,⟨(R u21 Z1140 21),(R u44 Z2231 44),(R u92 Z3096 92),Z4125⟩⟩,⟨⟨Z334,Z1507,Z2586,Z3445⟩,⟨(R Z613 u108 108),Z1771,Z2794,Z3780⟩,⟨(R u84 Z921 84),(R u101 Z1997 101),(R u121 Z2934 121),Z3966⟩,⟨Z1190,Z2332,(R Z3181 u64 64),Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1288,Z2394,Z3259⟩,⟨Z471,Z1553,Z2647,Z3563⟩,⟨Z722,Z1851,Z2840,Z3858⟩,⟨(R u92 (R u84 Z1026 84) 92),Z2052,(R u121 Z2974 121),Z4063⟩⟩,⟨⟨(R u65 Z130 65),(R u92 Z1372 92),Z2421,Z3303⟩,⟨Z528,Z1591,Z2678,Z3620⟩,⟨Z783,(R u37 Z1908 37),(R Z2883 u64 64),Z3883⟩,⟨(R u21 Z1083 21),Z2207,(R u121 Z3026 121),Z4111⟩⟩,⟨⟨(R u84 Z184 84),(R u21 Z1452 21),(R Z2487 u108 108),Z3327⟩,⟨Z557,(R (R Z1631 u28 28) u64 64),Z2753,Z3727⟩,⟨Z814,(R u37 Z1960 37),(R u57 Z2919 57),Z3936⟩,⟨(R u21 Z1144 21),(R u44 Z2241 44),(R u57 Z3111 57),Z4131⟩⟩,⟨⟨(R Z352 u69 69),Z1515,Z2591,Z3467⟩,⟨Z645,Z1796,Z2799,Z3792⟩,⟨(R u84 Z925 84),Z2011,(R u121 Z2938 121),Z3972⟩,⟨(R Z1205 u20 20),Z2345,Z3204,Z4164⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1223,Z2365,Z3209⟩,⟨Z405,Z1533,Z2616,Z3500⟩,⟨Z657,Z1801,Z2811,Z3818⟩,⟨(R (R Z957 u17 17) u20 20),Z2030,(R u121 Z2943 121),Z3980⟩⟩,⟨⟨(R u1 Z102 1),(R Z1312 u28 28),Z2404,Z3291⟩,⟨Z491,Z1560,Z2655,Z3572⟩,⟨Z751,(R Z1870 u108 108),Z2852,Z3864⟩,⟨(R u21 Z1044 21),Z2064,Z2999,Z4071⟩⟩,⟨⟨(R u84 Z173 84),(R u92 (R u84 Z1428 84) 92),Z2428,Z3312⟩,⟨Z534,Z1599,(R u84 Z2683 84),Z3649⟩,⟨Z793,(R u101 Z1933 101),Z2893,Z3903⟩,⟨(R u85 Z1111 85),(R Z2219 u108 108),(R u121 Z3037 121),(R (R Z4116 u42 42) u106 106)⟩⟩,⟨⟨Z285,(R u85 Z1482 85),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3412⟩,⟨Z566,(R (R Z1734 u33 33) u42 42),Z2771,Z3755⟩,⟨Z822,(R u37 Z1972 37),(R u57 Z2925 57),Z3949⟩,⟨(R u85 Z1159 85),Z2276,(R u121 Z3137 121),Z4138⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u57 Z1242 57),Z2375,(R Z3232 u64 64)⟩,⟨(R u65 Z434 65),Z1543,Z2639,Z3519⟩,⟨Z678,(R Z1813 u97 97),Z2815,Z3826⟩,⟨(R u84 Z972 84),Z2044,(R u57 Z2947 57),(R (R Z4054 u42 42) u106 106)⟩⟩,⟨⟨(R u65 Z117 65),Z1341,Z2413,Z3295⟩,⟨(R Z511 u106 106),Z1566,Z2664,Z3589⟩,⟨Z767,(R u101 Z1889 101),(R Z2858 u117 117),Z3874⟩,⟨(R u85 Z1066 85),(R u121 Z2109 121),(R u57 Z3003 57),Z4078⟩⟩,⟨⟨(R u84 Z177 84),(R u92 (R u84 Z1434 84) 92),(R Z2459 u64 64),Z3318⟩,⟨Z543,Z1606,Z2687,Z3668⟩,⟨Z804,(R u101 Z1937 101),Z2909,Z3919⟩,⟨(R u21 Z1131 21),(R u44 Z2228 44),(R u121 Z3041 121),(R (R Z4122 u42 42) u106 106)⟩⟩,⟨⟨(R Z297 u69 69),Z1501,Z2563,Z3437⟩,⟨(R Z586 u28 28),(R (R Z1760 u97 97) u106 106),Z2791,Z3763⟩,⟨Z903,(R u101 Z1987 101),(R u121 Z2931 121),Z3954⟩,⟨(R u85 Z1170 85),(R u101 Z2317 101),Z3158,Z4145⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u121 Z1265 121),Z2385,(R Z3236 u64 64)⟩,⟨Z459,Z1547,Z2644,Z3525⟩,⟨Z700,Z1845,Z2837,Z3833⟩,⟨(R u92 (R u84 Z1017 84) 92),Z2049,(R u57 Z2953 57),Z4058⟩⟩,⟨⟨(R u65 Z127 65),(R Z1364 u28 28),Z2417,Z3300⟩,⟨Z520,Z1573,Z2675,Z3617⟩,⟨Z777,Z1905,Z2872,Z3880⟩,⟨(R u21 Z1078 21),Z2185,(R u57 Z3013 57),Z4106⟩⟩,⟨⟨(R u84 Z181 84),(R u92 (R u84 Z1440 84) 92),(R Z2484 u108 108),Z3323⟩,⟨Z551,(R (R Z1628 u28 28) u64 64),(R u84 Z2691 84),Z3719⟩,⟨Z810,(R u101 Z1941 101),(R u57 Z2915 57),(R (R Z3929 u42 42) u106 106)⟩,⟨(R u21 Z1141 21),(R u44 Z2232 44),(R Z3099 u108 108),Z4126⟩⟩,⟨⟨Z335,Z1511,Z2588,Z3460⟩,⟨Z618,Z1773,Z2795,Z3784⟩,⟨(R u84 Z922 84),(R u101 Z1998 101),(R u121 Z2935 121),Z3969⟩,⟨Z1191,Z2339,(R Z3182 u64 64),Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1305,Z2398,Z3260⟩,⟨Z473,Z1554,Z2648,Z3564⟩,⟨Z724,(R Z1865 u108 108),Z2841,Z3859⟩,⟨(R u92 (R u84 Z1029 84) 92),Z2054,(R u121 Z2976 121),Z4064⟩⟩,⟨⟨Z139,(R u92 Z1373 92),Z2424,Z3304⟩,⟨Z529,Z1592,Z2679,Z3632⟩,⟨Z785,(R u37 Z1910 37),(R Z2884 u64 64),Z3885⟩,⟨(R u21 Z1085 21),Z2211,(R u121 Z3027 121),Z4112⟩⟩,⟨⟨Z185,(R u21 Z1456 21),Z2488,Z3328⟩,⟨Z558,(R (R Z1632 u28 28) u64 64),Z2764,Z3729⟩,⟨Z816,(R u37 Z1961 37),(R u57 Z2921 57),Z3937⟩,⟨Z1154,(R u44 Z2242 44),(R u57 Z3112 57),Z4132⟩⟩,⟨⟨Z400,Z1516,Z2593,Z3488⟩,⟨Z647,Z1797,(R Z2802 u117 117),Z3793⟩,⟨Z929,Z2019,(R u121 Z2939 121),Z3973⟩,⟨(R u84 Z1214 84),Z2349,Z3205,Z4167⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
