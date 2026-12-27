import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s2712254 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 106114751766673) (lf 48934106603593) (lf 139105000063164)) (node (lf 10403094675) (lf 35738221977645) (lf 12913148743045081579550) (lf 3178821)) (node (lf 10404369013426501156891) (lf 1630279) (lf 66527500738633) (lf 3383707)) (node (lf 15369347237) (lf 14966972559) (lf 679987) (lf 116561118134336))) (node (node (lf 13221666949) (lf 1482805) (lf 66526963769369) (lf 3227907)) (node (lf 46732801155093) (lf 139100905971869) (lf 106389051217826615441096736) (lf 3424597)) (node (lf 103914654638229) (lf 1646665) (lf 15638241481) (lf 116558433779736)) (node (lf 11208532105) (lf 132506252353737) (lf 2007157) (lf 117661971955796))) (node (node (lf 40133852209159) (lf 11437512784544503480342) (lf 136904298930377) (lf 3522841)) (node (lf 47830433718291) (lf 1581121) (lf 107598678058756990325784612) (lf 3514795)) (node (lf 1318945) (lf 7969930299079227113608) (lf 139104127393965) (lf 1277980)) (node (lf 4094009381) (lf 1744981) (lf 16443547861) (lf 126459138850916))) (node (node (lf 87420906365063) (lf 2039961) (lf 68725718605909) (lf 3375413)) (node (lf 100615985488007) (lf 55530236715013) (lf 131407143297191) (lf 3342703)) (node (lf 123705863954585) (lf 15906513101) (lf 1085498367919587504) (lf 125356405981236)) (node (lf 7449600047) (lf 103366625961301253300994070) (lf 2039929) (lf 7449600047)))) (node (node (node (lf 9798992004) (lf 16174817457) (lf 53332287348761) (lf 8389599329)) (node (lf 12013756563) (lf 68723570810925) (lf 123710025162911) (lf 3342663)) (node (lf 120407060603027) (lf 56630687948871) (lf 15638257893) (lf 86871082516496)) (node (lf 1026919682631049348) (lf 53331750363153) (lf 2007267) (lf 126456722931776))) (node (node (lf 2617319431) (lf 11363716799950764785684) (lf 136903762043093) (lf 3350935)) (node (lf 117108525670547) (lf 35738356244535) (lf 1013431976446263456) (lf 3359063)) (node (lf 846764701413179532) (lf 57729259970569) (lf 16712016073) (lf 131951596797976)) (node (lf 15637815461) (lf 8855378520966094717072) (lf 8121131061) (lf 138552693194836))) (node (node (lf 84122371432583) (lf 1581239) (lf 9150562459341049888920) (lf 3178789)) (node (lf 30238247673863) (lf 4362575905) (lf 9003074085041039229124) (lf 3506533)) (node (lf 35736342749209) (lf 8560262142083443753096) (lf 62129856897103) (lf 116558836432926)) (node (lf 11879686309) (lf 102762974726248130400632852) (lf 8121147495) (lf 1867876))) (node (node (lf 113811198828687) (lf 8254890043) (lf 53332555767837) (lf 3506485)) (node (lf 6715326495144419672198) (lf 117111747322053) (lf 9076843046387410583718) (lf 3252619)) (node (lf 123705863938201) (lf 1695823) (lf 1085497268139327664) (lf 1474612)) (node (lf 11745419407) (lf 122610110881991) (lf 2056315) (lf 11745419407)))) (node (node (node (lf 4630814725) (lf 1466419) (lf 53332287332425) (lf 8121098337)) (node (lf 29138736029715) (lf 139101174472891) (lf 1004422578034032798) (lf 3162443)) (node (lf 837756402579759250) (lf 127007486189767) (lf 136904835915977) (lf 125353990062096)) (node (lf 1324114368627269638) (lf 132506252353743) (lf 2023651) (lf 116561655005256))) (node (node (lf 4765048839) (lf 12685058197) (lf 123709622509721) (lf 3383707)) (node (lf 117110136316053) (lf 34638307647519) (lf 194620404039779) (lf 3178845)) (node (lf 88521357615247) (lf 99135754527527676485861384) (lf 139104396091621) (lf 86871887822876)) (node (lf 1450121) (lf 5704933395) (lf 7852564533) (lf 126458199326806))) (node (node (lf 13490004101) (lf 2039991) (lf 6376104027) (lf 3211559)) (node (lf 47832447049751) (lf 12953559217) (lf 9003074083391570215076) (lf 3457383)) (node (lf 53328528777241) (lf 1695949) (lf 132507191861423) (lf 138549069316126)) (node (lf 11611185293) (lf 1098997070630109380) (lf 7986798647) (lf 1884262))) (node (node (lf 114910844690577) (lf 16845873339) (lf 105181121531399715726917660) (lf 3506487)) (node (lf 10330573011789929414664) (lf 117111478853765) (lf 62129454243941) (lf 3473785)) (node (lf 123708011454617) (lf 7449862223) (lf 958515) (lf 117659958689846)) (node (lf 1450033) (lf 9076798002144061571270) (lf 2072701) (lf 1450033)))) (node (node (node (lf 10000375941) (lf 3691405331) (lf 48933972287513) (lf 1729450434148171840)) (node (lf 29139004497941) (lf 106115557073053) (lf 6510338129) (lf 3293515)) (node (lf 51131384602653) (lf 127008023044231) (lf 132506789388489) (lf 98966247473176)) (node (lf 127005875364007) (lf 132505178579145) (lf 2056371) (lf 131954818023496))) (node (node (lf 13355901063) (lf 11437260579116744491030) (lf 136904298930389) (lf 3375385)) (node (lf 6641530511650192507012) (lf 105015911309471) (lf 55531981545509) (lf 3211615)) (node (lf 105014032031887) (lf 128107132035271) (lf 139104396091565) (lf 109961632350236)) (node (lf 1532077) (lf 14295916691) (lf 16712114389) (lf 1753174))) (node (node (lf 112710479126669) (lf 2039989) (lf 14967070875) (lf 3244331)) (node (lf 118209782161559) (lf 1613893) (lf 108203214782563847118798886) (lf 3162479)) (node (lf 88521357631641) (lf 1679437) (lf 132507192107217) (lf 109963242962996)) (node (lf 8707709976289488437388) (lf 1098995421161226388) (lf 16712130743) (lf 2031736))) (node (node (lf 7674638256168252833928) (lf 16845856923) (lf 53332690001951) (lf 3350935)) (node (lf 88520954929289) (lf 1026937276964864197) (lf 62129454243913) (lf 3219847)) (node (lf 55528894341157) (lf 14027448463) (lf 1007699) (lf 136351656640566)) (node (lf 132504104607919) (lf 9076798002144061472918) (lf 139105067180221) (lf 132504104607919))))) (node (node (node (node (lf 1106053) (lf 132504104607917) (lf 66526426882133) (lf 1139548161054703804)) (node (lf 12013707411) (lf 35738221977629) (lf 123710025195735) (lf 3227973)) (node (lf 10404369013426501148690) (lf 56630151028807) (lf 66528037642313) (lf 3178881)) (node (lf 15369412773) (lf 8781650092566125265038) (lf 111830139851395718072385586) (lf 117660629778496))) (node (node (lf 13221798021) (lf 33538661720085) (lf 66526426767385) (lf 3252619)) (node (lf 46732801187861) (lf 139100905906333) (lf 123709958062288) (lf 3473749)) (node (lf 846764701413228692) (lf 40136939708425) (lf 136905372803273) (lf 117657945423896)) (node (lf 1450151) (lf 123709085524113) (lf 8389599349) (lf 123159530176596))) (node (node (lf 40133852209157) (lf 12282290327) (lf 123709622395033) (lf 3244315)) (node (lf 17044108140551) (lf 35738356260897) (lf 107598678076773038304034852) (lf 3342691)) (node (lf 18144022470681) (lf 8560226109437932765320) (lf 1080994217999302828) (lf 100066161770526)) (node (lf 3020201997) (lf 51132995510293) (lf 16443547829) (lf 131956697071716))) (node (node (lf 96216999387271) (lf 1116998272919437464) (lf 51133398294557) (lf 3391797)) (node (lf 118208171532423) (lf 55531042086981) (lf 9076870068535266394310) (lf 3482023)) (node (lf 106113677910161) (lf 15906480325) (lf 8892402629997261095088) (lf 126455917625396)) (node (lf 11879702695) (lf 103367511432038939215151126) (lf 13872496543863466164312) (lf 11879702695)))) (node (node (node (lf 1409359877) (lf 16174686353) (lf 66526426882121) (lf 8389599297)) (node (lf 7748434236364146507923) (lf 68723570810909) (lf 123710025097375) (lf 3408201)) (node (lf 120409073885339) (lf 56630687883271) (lf 136905372803303) (lf 100065222246416)) (node (lf 1368103) (lf 62127843385361) (lf 2007251) (lf 131954281152576))) (node (node (lf 4764803079) (lf 11363716796102272647188) (lf 119311441764505) (lf 3416479)) (node (lf 117110136283283) (lf 35738356211759) (lf 123709555343520) (lf 3408215)) (node (lf 1302559) (lf 99135754527527676485877828) (lf 1941613) (lf 136349643374616)) (node (lf 1351817) (lf 1728595) (lf 8389566549) (lf 1736788))) (node (node (lf 9731907719) (lf 12953510041) (lf 9150593986187843141784) (lf 3309861)) (node (lf 47830433718279) (lf 11806208975238779502624) (lf 9003074085041039229092) (lf 3539301)) (node (lf 53328528793625) (lf 647245) (lf 1648379043718479918) (lf 117658348077086)) (node (lf 12685025453) (lf 102762974708232082422267924) (lf 8121147479) (lf 131956831289446))) (node (node (lf 927837191354310790) (lf 4228341787) (lf 68725718556749) (lf 3522869)) (node (lf 1253401) (lf 125907840344261) (lf 9076870068535266164902) (lf 3375481)) (node (lf 123705863938193) (lf 5436465223) (lf 974965) (lf 105565330604086)) (node (lf 16040452263) (lf 119311441649815) (lf 1702428837122097210) (lf 16040452263)))) (node (node (node (lf 10000343173) (lf 3691421747) (lf 66526963769429) (lf 8121098305)) (node (lf 46730922074131) (lf 139100906021045) (lf 1843297) (lf 3195211)) (node (lf 981886983952629915) (lf 127008023060679) (lf 16712016103) (lf 131951059927056)) (node (lf 15503581351) (lf 123709085573265) (lf 2023635) (lf 117661166649416))) (node (node (lf 10134560903) (lf 12148056213) (lf 136903762043081) (lf 3326217)) (node (lf 117108525670533) (lf 11732417495893935505438) (lf 15504023779) (lf 3244381)) (node (lf 105014166282395) (lf 114912455614661) (lf 132507057823949) (lf 98966515908636)) (node (lf 1044931881714614408) (lf 5839151123) (lf 7852433461) (lf 131955757547606))) (node (node (lf 13490069641) (lf 1581237) (lf 8255152219) (lf 3227943)) (node (lf 47832446984199) (lf 12953559201) (lf 9003074085041038983332) (lf 3539303)) (node (lf 35736342700049) (lf 1794253) (lf 131957436039342) (lf 1294366)) (node (lf 15906218149) (lf 972894631594852500) (lf 7986667575) (lf 136355548954736))) (node (node (lf 6493974569610265067656) (lf 12819325083) (lf 105181121517887267174711324) (lf 3522871)) (node (lf 10330573015638421454856) (lf 125907571875973) (lf 66527500755045) (lf 3506553)) (node (lf 123708011454609) (lf 14027448519) (lf 974947) (lf 125356540198966)) (node (lf 12953460911) (lf 8191327264458147414166) (lf 8389615677) (lf 12953460911)))) (node (node (node (lf 11074117765) (lf 12148170899) (lf 66526426865689) (lf 3162371)) (node (lf 46731190542357) (lf 139101174472877) (lf 6510338081) (lf 3342667)) (node (lf 85835946946058649289785356) (lf 963883583378350214) (lf 16175145189) (lf 100065759117336)) (node (lf 127005338427527) (lf 132506252353741) (lf 1859795) (lf 136352864600136))) (node (node (lf 13356032135) (lf 11437512784544503578662) (lf 123709622493337) (lf 3408153)) (node (lf 1237015) (lf 105015642808479) (lf 57731139018789) (lf 3318163)) (node (lf 8191210140627843104910) (lf 114912455614601) (lf 132507057627309) (lf 116558702215196)) (node (lf 1532079) (lf 14698602707) (lf 16980549861) (lf 131956428636256))) (node (node (lf 918828891648401540) (lf 1581209) (lf 16846119067) (lf 3260715)) (node (lf 100615985488019) (lf 55530505183301) (lf 108203214755541699262988326) (lf 3211631)) (node (lf 88521357631633) (lf 6241755205) (lf 132507057856721) (lf 116560312827956)) (node (lf 1433647) (lf 1098997070629994644) (lf 16577781975) (lf 2064508))) (node (node (lf 1204243) (lf 1548349) (lf 52232909938719) (lf 3408193)) (node (lf 10805780631) (lf 954875284611965060) (lf 66527500755017) (lf 3342715)) (node (lf 55528894275589) (lf 14966972615) (lf 1007667) (lf 138550679928886)) (node (lf 132503030849681) (lf 9076798001593970114710) (lf 139105000128748) (lf 132503030849681))))) (node (node (node (node (lf 1204357) (lf 132503030833297) (lf 48934106603545) (lf 139104597409980)) (node (lf 14161191059) (lf 68723839311925) (lf 123710025195679) (lf 3342661)) (node (lf 102815008792731) (lf 56630687899719) (lf 132506789404901) (lf 3309953)) (node (lf 15369281669) (lf 1712209) (lf 2023669) (lf 123158187999296))) (node (node (lf 7231862348606289805445) (lf 11363464594523139899412) (lf 123709622509781) (lf 3293443)) (node (lf 46732801122309) (lf 7084401006900703232156) (lf 123709958062240) (lf 3490133)) (node (lf 846764701413228684) (lf 57729259986953) (lf 16712081641) (lf 125354526933016)) (node (lf 1368201) (lf 132505178546321) (lf 8121131109) (lf 131955623329876))) (node (node (lf 40133852274697) (lf 9076653868811560468630) (lf 8265118743802991411352) (lf 3326235)) (node (lf 30238650343447) (lf 4362592317) (lf 130307766132933) (lf 3391845)) (node (lf 53328528793629) (lf 8560262138234951729288) (lf 1135037413527748780) (lf 105563719991326)) (node (lf 7315234853) (lf 102762974726248130400632900) (lf 16443416757) (lf 136354743648356))) (node (node (lf 96217938927759) (lf 4228358203) (lf 53332555767885) (lf 3424565)) (node (lf 118209782210711) (lf 55531042021381) (lf 9076870068535266394278) (lf 3359091)) (node (lf 123705863954577) (lf 13758931085) (lf 1085498367919390896) (lf 131953475846196)) (node (lf 16040468655) (lf 103367511405016791359471638) (lf 16712130777) (lf 16040468655)))) (node (node (node (lf 4630585349) (lf 132504104607889) (lf 48934106505241) (lf 8389533761)) (node (lf 1220629) (lf 95509714830349899919622172) (lf 122610245099679) (lf 3457353)) (node (lf 120407194820755) (lf 12027736546106405347334) (lf 132506789404873) (lf 105562780467216)) (node (lf 56628540203047) (lf 123709085573321) (lf 2007219) (lf 138551351017536))) (node (node (lf 2617434119) (lf 11363716799950764670996) (lf 123709622509769) (lf 3514795)) (node (lf 117108525703317) (lf 35738356211743) (lf 1859683) (lf 3490135)) (node (lf 52231030448159) (lf 99135754527523827993837576) (lf 62129722662989) (lf 138548666662936)) (node (lf 1908901) (lf 5839167571) (lf 8389566517) (lf 123159664394326))) (node (node (lf 13490004103) (lf 16711688375) (lf 9150593986187708924056) (lf 3326245)) (node (lf 47832447000599) (lf 12953575613) (lf 8707908163813707907236) (lf 3359079)) (node (lf 18143888220177) (lf 745551) (lf 132507192058063) (lf 125354929586206)) (node (lf 15906250925) (lf 102762974726248130400518164) (lf 8121147447) (lf 136354877866086))) (node (node (lf 26939175837705) (lf 12819341499) (lf 51132995575837) (lf 3359031)) (node (lf 10330320810210796666888) (lf 112713432342661) (lf 9076870067985174806694) (lf 3408249)) (node (lf 123708011454621) (lf 7449747535) (lf 958563) (lf 109963377180726)) (node (lf 16040452239) (lf 135804250415255) (lf 16980599003) (lf 16040452239)))) (node (node (node (lf 11074084997) (lf 3959857203) (lf 53332287332377) (lf 8120967233)) (node (lf 46732801122323) (lf 139100906021021) (lf 6510338141) (lf 3244363)) (node (lf 981886983818403986) (lf 118210990497927) (lf 15638257865) (lf 1179664)) (node (lf 15503646887) (lf 132505178595473) (lf 2056419) (lf 125357748158536))) (node (node (lf 13355786375) (lf 9002857884217955877012) (lf 136903762043033) (lf 3244301)) (node (lf 117110136348821) (lf 106115691405471) (lf 15436906723) (lf 3277149)) (node (lf 122606352326799) (lf 119310502125765) (lf 132507057823917) (lf 100066027552796)) (node (lf 163831125229612) (lf 14430150867) (lf 16980582645) (lf 136353804124246))) (node (node (lf 13490135177) (lf 16711688373) (lf 6376087635) (lf 3309863)) (node (lf 118207768879251) (lf 106115557105825) (lf 1892455) (lf 3178861)) (node (lf 53328528744465) (lf 1794255) (lf 131407076245678) (lf 100067638165556)) (node (lf 15906349229) (lf 1098997070630109332) (lf 16712130791) (lf 1966192))) (node (node (lf 7674638247921714299016) (lf 16845889723) (lf 1826911) (lf 3277117)) (node (lf 10330573015638421438472) (lf 125908377247941) (lf 57731273498697) (lf 3539321)) (node (lf 7084274890716363292816) (lf 14966989007) (lf 974931) (lf 126456051843126)) (node (lf 16174686383) (lf 9076798002144061571222) (lf 8389369917) (lf 16174686383)))) (node (node (node (lf 13221601413) (lf 12550856883) (lf 66526963769417) (lf 3187075)) (node (lf 29138736029701) (lf 139101174472861) (lf 6510321753) (lf 3375445)) (node (lf 88521223397525) (lf 1035941177416278150) (lf 136904835899593) (lf 105563317338136)) (node (lf 1035927981531652230) (lf 123709085556881) (lf 1859763) (lf 138551887888456))) (node (node (lf 7305658333200028598407) (lf 11437512784544503578646) (lf 136903762026697) (lf 3473689)) (node (lf 17044108140563) (lf 864796144299262110) (lf 59930162274341) (lf 3342687)) (node (lf 8191210140627843072142) (lf 119311039013061) (lf 139104127590605) (lf 117658213859356)) (node (lf 12483674284) (lf 14430134419) (lf 16980549845) (lf 138553498501216))) (node (node (lf 918828892453732493) (lf 2040001) (lf 1126021967331868826) (lf 3309867)) (node (lf 118208171532435) (lf 55531042054213) (lf 128108608413863) (lf 3244399)) (node (lf 106113677910173) (lf 7315628109) (lf 132507057660081) (lf 117659824472116)) (node (lf 4228243495) (lf 1761367) (lf 16577781943) (lf 4228243495))) (node (node (lf 82814444134824463330082835) (lf 35738222026805) (lf 52232641437727) (lf 3522881)) (node (lf 10805780629) (lf 1026932878649892996) (lf 66528037642341) (lf 3416479)) (node (lf 1315079681447600132) (lf 16040714439) (lf 811091) (lf 1490998)) (node (lf 12953460909) (lf 1777753) (lf 1139548161054703804) (lf 12953460909))))) (node (node (node (node (lf 1204359) (lf 12953460881) (lf 66526963769431) (lf 8389599345)) (node (lf 10403111059) (lf 33538661785629) (lf 123710025162959) (lf 3293511)) (node (lf 120407194837147) (lf 47833655336967) (lf 136904835916005) (lf 85771570872336)) (node (lf 125906229436549) (lf 62128917192777) (lf 2056437) (lf 125357211287616))) (node (node (lf 1105927) (lf 11363716799950764785700) (lf 119311441764553) (lf 3326211)) (node (lf 117108257235091) (lf 1564735) (lf 123709957996704) (lf 3539285)) (node (lf 846763051944411276) (lf 44535120437257) (lf 16175145161) (lf 126454038577176)) (node (lf 1450149) (lf 132506252353681) (lf 8121131093) (lf 136353669906516))) (node (node (lf 9740205138888510980100) (lf 1499317) (lf 9150593986187843240088) (lf 3522845)) (node (lf 47830836387863) (lf 4362592289) (lf 130307497435301) (lf 3457381)) (node (lf 18144022437905) (lf 8560262142083443769480) (lf 1957999) (lf 109961766567966)) (node (lf 7315365933) (lf 102762089264516544363790356) (lf 2023543) (lf 138553766936676))) (node (node (lf 113810124972175) (lf 4094124083) (lf 68725987057749) (lf 3473717)) (node (lf 118209782145159) (lf 11953940561512800755716) (lf 8781695141208057757862) (lf 3506547)) (node (lf 123708011454623) (lf 15906480269) (lf 1085498367650955440) (lf 138550545711156)) (node (lf 12819226791) (lf 103367511432038939215052822) (lf 1121531563521933528) (lf 12819226791)))) (node (node (node (lf 4630683653) (lf 8855301943827497320592) (lf 66526426882073) (lf 8389402689)) (node (lf 15944596496403) (lf 106115557187741) (lf 1008928926708908190) (lf 3490121)) (node (lf 120409073901723) (lf 118211393167559) (lf 16175145191) (lf 117657408552976)) (node (lf 56628540137479) (lf 132505178595529) (lf 2056439) (lf 1572928))) (node (node (lf 4764917767) (lf 12685058213) (lf 136904298930391) (lf 3547567)) (node (lf 117108257235077) (lf 34638576148511) (lf 6913040483) (lf 3539287)) (node (lf 88521357615255) (lf 99135754527527676485877768) (lf 13429788193594314162220) (lf 1245208)) (node (lf 15637717129) (lf 6107603027) (lf 7852564565) (lf 125358687682646))) (node (node (lf 9731907717) (lf 1499289) (lf 1794139) (lf 3162407)) (node (lf 47832446984211) (lf 12953575601) (lf 9003056068993060733092) (lf 3408231)) (node (lf 35736342732825) (lf 181425459019852) (lf 132507192058031) (lf 131951999451166)) (node (lf 12684992677) (lf 119311307415701) (lf 7986798679) (lf 138553901154406))) (node (node (lf 97317584773257) (lf 12685107355) (lf 68725718556701) (lf 3408183)) (node (lf 10330573015638421454868) (lf 125908377215173) (lf 1908841) (lf 3449251)) (node (lf 123705863905425) (lf 6375989319) (lf 958547) (lf 116560447045686)) (node (lf 8781505959783715618958) (lf 135804653068439) (lf 16980598971) (lf 8781505959783715618958)))) (node (node (node (lf 13221568645) (lf 3557187603) (lf 66526426865737) (lf 7584096321)) (node (lf 15944596496389) (lf 139101174472885) (lf 53332690051105) (lf 3260747)) (node (lf 981886983952621714) (lf 127008023109831) (lf 136905372803301) (lf 85772107743256)) (node (lf 15503515783) (lf 123709085556937) (lf 2056403) (lf 126457259802696))) (node (node (lf 13355835527) (lf 1499191) (lf 123709622493385) (lf 3490067)) (node (lf 117110136283269) (lf 106115691307167) (lf 1876069) (lf 3342685)) (node (lf 105014032031895) (lf 119311039013063) (lf 139104396091597) (lf 105563585773596)) (node (lf 1433773) (lf 14698586323) (lf 16712114405) (lf 138552827412566))) (node (node (lf 9887797121270329483268) (lf 1482905) (lf 16846151899) (lf 3326247)) (node (lf 118207768879239) (lf 869299194305052832) (lf 108203214782563847118798918) (lf 3342701)) (node (lf 53330676293657) (lf 14631420108) (lf 1974385) (lf 105565196386356)) (node (lf 15906218125) (lf 9002984002601856041108) (lf 16712130775) (lf 138555109113976))) (node (node (lf 7674638256168252850312) (lf 12550824091) (lf 53332690001999) (lf 3277119)) (node (lf 88520954929301) (lf 125908377182341) (lf 66528037642343) (lf 3187075)) (node (lf 1351717) (lf 16040730831) (lf 974899) (lf 131953610063926)) (node (lf 106114751783057) (lf 9076770979996205891734) (lf 114852565098911132447113276) (lf 106114751783057)))) (node (node (node (lf 11074183301) (lf 837769598330101906) (lf 53332287234073) (lf 3195139)) (node (lf 46730922074117) (lf 139100905971885) (lf 6510321697) (lf 3391829)) (node (lf 103914654638235) (lf 1035945575865442438) (lf 16712016101) (lf 109961363914776)) (node (lf 1368229) (lf 132505178579089) (lf 9224480056518695862450) (lf 1638472))) (node (node (lf 1122313) (lf 11437512780695877238806) (lf 119311307448473) (lf 3490073)) (node (lf 30238247673875) (lf 860289795624386718) (lf 107598678076773038304280644) (lf 3408225)) (node (lf 8191210140077751713934) (lf 8560262142083443769540) (lf 139104127590573) (lf 131951865233436)) (node (lf 1417261) (lf 14698569875) (lf 16980549813) (lf 1835104))) (node (node (lf 918828892453707908) (lf 16711688345) (lf 53332555817045) (lf 3326251)) (node (lf 118209782145171) (lf 46734143692805) (lf 127008828350631) (lf 3285391)) (node (lf 123705863954589) (lf 14027432133) (lf 1085498367919587536) (lf 123157382692916)) (node (lf 7449468967) (lf 103367511432038939215151174) (lf 16577650871) (lf 7449468967))) (node (node (lf 10134659219) (lf 68723570860085) (lf 12913153249393756454942) (lf 3547567)) (node (lf 7969714099905612644488) (lf 1026937276964839556) (lf 62129454227529) (lf 3441021)) (node (lf 1315106069726666756) (lf 16040845519) (lf 811059) (lf 109964048269376)) (node (lf 16174686381) (lf 53332287348821) (lf 139105000128700) (lf 16174686381))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f763ba84f70eed 0x1b123efc3ad07c5 0x15d41f046c58dfa 0x18c435483e187ce) (w 0x1f8607983e78c72 0x180630285870c01 0x181623c840907c1 0x84c2d980a10451)) (q (w 0x1f9638086a88fc7 0x18e4336c7010cd9 0x84c077823d0fcf 0x134a3f5c0a10fd3) (w 0x3ba266c4cd0b12 0xbf2269c0cd080a 0xf441ea85310042 0xedc2de85ed0bf6))) (q (q (w 0x47404081108fdb 0x1fbe3f28638823b 0x16041f147f187c6 0x162c1e947f38aee) (w 0x165c1ea43d387b6 0x8f21edc5bd0bf6 0x1fde06887f58426 0xfe23fcc1ab0469)) (q (w 0xc3c1f9c3f30b26 0x26411443f9890e 0x16042b782830ff7 0x181606386048ffb) (w 0x1d943b385310ec1 0x20062c785fa8fff 0x1ef43c681670ea1 0xad415b81bc8f7b)))) (q (q (q (w 0x200e25784d6856b 0x1a72402c0b107a9 0xf2c354c6a90e02 0x169c201880787be) (w 0x1b942c14809875a 0x16d42f346318c62 0x202e2dc85e68dcb 0x20362ea85110bcd)) (q (w 0x1982332c6ef0cc9 0x15f4260480f8cda 0x1a7e37e869e9023 0x204e31586630455) (w 0x1a8240ac31307ed 0xba41e846a18dde 0x20162e288048ddf 0x202240bc31507e5))) (q (q (w 0x65c01e48098b96 0x7f60fe81bc807b 0x12aa40cc2e907a5 0x84c115481b8742) (w 0x8b42b88224903b 0x8b62eb87b8844b 0x1e9a2b8c5310c01 0x1d6a40fc5b50b7a)) (q (w 0x2c43d5475b8b7a 0x16fc3ad48218ed2 0x197435d86988eb7 0x17fa411c1b5069e) (w 0xa5c2ff48258b7a 0x15bc1e648278b7e 0x18a432f43c7878e 0x162c1fb43cd836a))))) (q (q (q (q (w 0x198c37e86ec8cbf 0x20ae1da83d49053 0x20b615085bf0bfd 0xf52417c5ef0379) (w 0x1bf433148318b7a 0x20d629b86009067 0x1a9441bc6c10cd1 0x20ee1e5822b1073)) (q (w 0x20ea41ec6c10d49 0x5c43c1483b8b66 0x14ac30047ad8f5a 0x210634f86ec907f) (w 0x157a366c7010d99 0x17b422e47018a62 0x21162c083ca9087 0x155232ec65d0369))) (q (q (w 0xd8c2af484786fa 0x212e2c685fa9093 0x4261df810908b9 0x15a21dfc6130e51) (w 0x19ba426c53903fe 0x84c331823d0c56 0x18ae2e685a9103a 0x1e42332c6650dfd)) (q (w 0x213e26e85d51016 0xc4c3d085d51015 0x137420f8415109e 0x984391484f87fa) (w 0x1ea2428c84f0626 0x1c823cec79d0822 0x1e02429c71f0822 0x183c3bf48558c1e)))) (q (q (q (w 0x214c12f88550822 0x179c2da85b90f3a 0x13742ea884f10a2 0x21543d4479d87fa) (w 0xff42f3825f0b6a 0x1e741ff84090e42 0x175440585d509ba 0x133a12fc3fd09ba)) (q (w 0x160411443ff85de 0x213e21e85e68f3b 0x1964428c6e90c41 0xa7c0de48558002) (w 0x214434a48578526 0x89a428c34f0002 0x1ba434a48598426 0x2176083845c90b7))) (q (q (w 0x6f242fc2130475 0x189a151c2950546 0x86c04546278c52 0x18a62be84be8437) (w 0x19c4356c6c10d59 0x218e2f6859e90c3 0x17bc1ab85410379 0xa8c30085ff0bda)) (q (w 0x1e1c16e877e8a83 0x219e2db85e690cb 0x157a434c27b05ad 0x179a435c567039a) (w 0xf82436c5b90852 0x174c3fb486f90c2 0x157c43585448fef 0xcdc2b387a490d7)))))) (q (q (q (q (q (w 0x218411f4871887a 0x1a3e360868e90c3 0xf12320c62f0c81 0x26c399487385ba) (w 0x1a8635086fe90eb 0x1bfe12e860f0f1d 0x188631186210001 0xb5a311c5b70991)) (q (w 0x15120f3c1e703c6 0x21de2b0856706c2 0x21e63b982dd0ed9 0x6f2339c62f0ce5) (w 0x28440e487b8326 0x18be317866a90fb 0x6d2335c8550369 0x6543b646598cb2))) (q (q (w 0x1a5634a834e90ab 0x1d042da81930a81 0x21fe18b84690fb6 0x1da43c782830fc5) (w 0x65412c825d0efa 0xf1c352862d0cd2 0x64c2a087410136 0x97c2da87c905ba)) (q (w 0x1e7c43f87db062e 0x185c3ea45418626 0x1e3c26585310c5b 0x67e2db825d033e) (w 0x198e33186fd0c75 0x13742a0819f0fb5 0x1b14345419f89be 0x16cc050822a89bf)))) (q (q (q (w 0x1a36371868c8a83 0x28443a46a58c7a 0x226044821e8dfb 0x132a10fc6a501e9) (w 0x1bfc0cf48758a7e 0x1a7c31d419f8e5e 0x187430d800090ff 0x187612e878c8c37)) (q (w 0xf923c6c1950ef5 0x174c06684d30fde 0xc040ab878d075a 0x9643b380a104be) (w 0x1874397819f0f6e 0x84c43083e48c3b 0x3ba3c6c5d3019a 0x18723dbc3c910fe))) (q (q (w 0x15dc11c461d8dfe 0x159c31642398482 0x111419b84e10346 0x175430e85b50bce) (w 0x124c1e0819f09ba 0x1da412a878e8483 0x62c3dc83ad0f1a 0x1e3c126877c84ab)) (q (w 0x31c3a1424d84aa 0xa740ae81e684ab 0x67c120824c866f 0x67e397825f0602) (w 0xc6a120c43d0635 0x155c2b3887106e6 0x179c1ee87d5049b 0x185c3c7425f8b6a))))) (q (q (q (q (w 0x138401d81a304be 0x97e26e85d5033e 0x11160cf86170f01 0x111421486170f05) (w 0x13742ea85e704be 0x9343d944458b6a 0x93443687aa849b 0x138401d81a3088a)) (q (w 0x13742ea85e7033e 0x67e12e825f0b6a 0x3d20d1c2f7099d 0x20dc114424d813a) (w 0x11162b5825f8c7e 0xf6226ec6a501e5 0x1bfc3ed44e1811a 0x21b4120419f833e))) (q (q (w 0xfd2120c5b90bce 0x9840cf456b876a 0x185e4078228833f 0x18762b383610ac1) (w 0xaf237fc46f0791 0xfc23a1c1b70372 0x120c1f8478d890e 0xef41fb48378776)) (q (w 0xf22430c5df01be 0x6f2354c7df0d52 0xf2a147c28f0532 0x1e1c43288718b5e) (w 0x220e1cb84aa9103 0x1b22350c6a10bed 0x1b8c36846c98d82 0x221624484a88da3)))) (q (q (q (w 0x221e1c884870951 0x1b1a444c4830949 0x1f9437546c78dc6 0x222e212856a8dc7) (w 0xf22446c1050245 0x14c42fe48419082 0xe2e1c58330911f 0xfca313c6270001)) (q (w 0xe442b348918906 0x225625784d89127 0x136a33ec67f0cf9 0x22661828897895e) (w 0x22622f4c5e90bf9 0x1b2431f48998b9e 0x226e206879a8d93 0x168c20183ad0dfd))) (q (q (w 0xa6c14881bc913b 0x16cc05186fe913f 0x228625984e28dff 0x1f62354c3ad0d51) (w 0x216c34148a38b96 0x1f52341c2e7069e 0x1654268485b8c26 0x1f6a452c5fb09a3)) (q (w 0x10b41fc46078c0e 0x21b62eb886c87f3 0x2072044c2770111 0x16cc43e42778b52) (w 0xffe2e083fe903b 0x68a43ac5bb10e9 0x13d444c41a38b82 0x22662dd88a490fb))))))) (q (q (q (q (q (q (w 0x2312c6250001 0x18dc03e40018c3e 0x6d632d81b480fb 0xd3a30fc691069d) (w 0x1a5c1a746378d26 0x1a4634c834e8cb7 0x12c21a7c69b069d 0x1b9c2c144b18d86)) (q (w 0x17ae37d85ea8b07 0x1f231fc6c10c7d 0x19fc323407d8d82 0x193e37b864e8c8f) (w 0x187a33fc6f70db1 0x1be4000461f8dee 0x18de37c86368003 0x6d2329c6e90ca5))) (q (q (w 0x1b7c32d41b58dbe 0x1a1e35d86868cb7 0x1a42312c6bb0c49 0x19e432646918d76) (w 0x191633c86448c9b 0x18ca32bc6790cad 0xd4c3f646338cf2 0x85c10a866a8cf3)) (q (w 0x14641778348842f 0x34411e466b8742 0x17742744693855a 0x19cc11e4697832a) (w 0x17bc0ff82a48d33 0x14c430085fb0ad2 0x17fa34dc51b0b76 0x165c35dc54303aa)))) (q (q (q (w 0x16f41ea83d306c6 0x20a411446c187b6 0x1b6629383468d87 0x102c3c846df8742) (w 0xc1c31046e78806 0x1ba61f183e10766 0x1a4623e847b0d21 0x1bde3e482dd0f3d)) (q (w 0x1f5237cc2ad0ef9 0x1f2237dc7c909fa 0x1e523f6c79f0a02 0x1db2452c4fd0a06) (w 0x1f6a453c7730a02 0x100c3ef48a98c16 0x1aec2fd48ab8b96 0x168c2d287c68d77))) (q (q (w 0x22be1c884a2915b 0x22c63a382ad0ed9 0x22ce2d285a90ec1 0x1d863ac85010ec1) (w 0x1fda45ac2d9097d 0x22de15682130c2e 0x22e61d883af10a1 0xf1a10fc21f0661)) (q (w 0x211411448bb90fe 0x20ba45ec8330d3e 0x20be30085ff039a 0x7de10081f70379) (w 0xfda100c0bf0c41 0xeec42e48bf8b2e 0x1c42460c5ed091a 0x8f2461c74d02c6))))) (q (q (q (q (w 0x231e05f88c58432 0x3ba464c011078d 0x17fa465c093017a 0xd9402f48cd8bde) (w 0x8060648200919f 0x205a468c0c50479 0x6d433b481781c6 0xf52159c2650566)) (q (w 0xa9c16b4677811a 0x235604683d691a7 0x235e30f86d50a5d 0x136a46cc2b505ad) (w 0x1b1c37844db805e 0x136e01684da91b7 0x3cc46ec6410de9 0x58c46c48df8bc6))) (q (q (w 0x12fa470c7150ea6 0xd7446b48e3895e 0x24c047847291cb 0x1a5432d86210d6a) (w 0x239e29c82b488e7 0x23a611a85990bfd 0x23a2475c35d097d 0xed41ec48e98b7e)) (q (w 0x23be1d2834291db 0xcc244bc5c9112d 0x109c40a43898712 0x57408b4815876a) (w 0x23ce0bb84c291e3 0x1bc247ac0c5047d 0x15a2368c5e30da2 0x1392378c2d711ce)))) (q (q (q (w 0x1d20ccc54f0332 0x39c1fb48e780d6 0xf1247bc5df062a 0x1a3419848f9875e) (w 0x58c378463d8c7a 0x6f2106c20d074a 0x17bc27484e303d6 0x18042ff85390b2a)) (q (w 0x1a361898346874b 0x2ac1ea48fb8a1a 0x23fe2f785fc91fb 0x1b4a480c54f09d5) (w 0x1a7c1e546d38ce6 0xed421483d49207 0x80c0fc81bc920b 0x241e18c83f68407))) (q (q (w 0x22484c30f06ad 0x5c19f490b8156 0xbfc19f4017868e 0x243e05583d6921b) (w 0x22488c0330681 0x8c41ea4913877a 0x3143a549158bfe 0xe2602283888e97)) (q (w 0x245e06282ad0479 0x8ea48cc36305f9 0x8ee2e882ab031a 0x80448dc18f047d) (w 0x247632e86590c4a 0xdae1b6836b09ad 0x24720bec1c502f9 0x169c354436d8ba2)))))) (q (q (q (q (q (w 0x247604381168d53 0xc7a48fc38d0951 0x14c42fd492186f6 0xfd41bd831c9247) (w 0x175c1de83f7124b 0x152418184d6924f 0x186c34082e68a93 0x138c0cf84e48d03)) (q (w 0x21ce2d78872833f 0x188a494c4b30995 0xfda495c5070966 0x173c3ef492d876a) (w 0x24c618283e0925f 0x175428384b3033d 0x235e0e288d6833f 0x1ca499c3b507a1))) (q (q (w 0xbbc1e8401b8036 0x1141c54935886e 0x24de1d085688717 0x24e620882dd078d) (w 0x24ee243838d0945 0xf2249ec3a10951 0xf9249fc45108aa 0x19b43754941819a)) (q (w 0xf4401083d49287 0x3ba4a3c5b9128b 0x5c425248bb9176 0x252e04c80ee9293) (w 0xf1a4a6c15701dd 0x8a24a7c09b08d2 0x10ec40248399072 0xe8421684a2900b)))) (q (q (q (w 0x2cc17883d292a3 0xfd42c283d492a7 0x255e1d384a692ab 0x4f24acc31109c5) (w 0x1224252413d80d2 0x247e243891e92b7 0x13024aec0a30451 0xfda46dc5e311b6)) (q (w 0xa74300495f8bb6 0x258e14e85fe92c3 0x4f24b2c4c707b1 0x5c486413d8916) (w 0xe842168537121b 0x1a643574967926e 0x25a621288308d33 0xfda4b5c62f0d95))) (q (q (w 0xfd24b6c3f506f6 0x23424b7c5d70852 0x17542f349718426 0x253e20a894e92e7) (w 0x25d62da843907a9 0x25de2ea850b0bcd 0x129a283c50712e5 0x16e4482497982da)) (q (w 0xfc401c83f4920b 0x25ee1b185428073 0x179a4bec2850fc5 0x179a4bfc5b50bae) (w 0x132a4c0c5d7085e 0x57c25249838a62 0x164c26285e6930b 0xbf24c3c3db07a6))))) (q (q (q (q (w 0x8a24c4c5310a6e 0x1bba4c5c2130b5a 0xed4213898d8b7a 0x248e2dd8922931f) (w 0x26462c785970071 0x8a240bc489102d 0x8242b449938426 0x265e2e685e2932b)) (q (w 0x23fa4ccc3b907a9 0x100c2f148ff8a62 0x12cc267499b8b4e 0x267e2418842933b) (w 0xf2a447c5bb111d 0xe6c25549a19072 0x269602a83469347 0xf444d3c5970bf5))) (q (q (w 0x16f41af83611353 0x26b60b084909357 0x1661cf805900f1 0x15824d7c2a10ae1) (w 0xcfa4d8c56906ee 0x15442b049b385de 0x26de18e83f0936b 0x26e6058842b1055)) (q (w 0xfd2499c2ef1265 0xe841a449bb8776 0x26fe2ef8244937b 0xf420efc1df0a95) (w 0x177c2b549c18b7a 0x5c1b182fe8ad7 0x28426949c3867e 0xfd418c8912938b)))) (q (q (q (w 0xf2489c5db07e6 0x7f201ec31900c2 0x7d42b0406183e6 0x7f630082a30a9e) (w 0xd241be8035063d 0x176c18d49c7867e 0x20524e4c4e509ce 0x10e440548158bb6)) (q (w 0x272e15087369017 0x15224e6c4b30d2d 0x294313454989f2 0x2ac10d49cf812a) (w 0xeec4cf421b8772 0xe341cb8356933f 0x13ec28187ca93a3 0x27562d485e293a7))) (q (q (w 0x3342e987f30479 0x252a4ebc7e50cda 0x85c11449d98286 0x24ce2e08932842f) (w 0xf924e6c5091399 0x19cc3f2823f0062 0x34e06986f50dd6 0x276e07788dd0bc5)) (q (w 0x3d24eec2dd0981 0x16fc4dc48dd91ba 0x2341d583d49373 0xf6025803c8757) (w 0x2402025c36305f5 0xdcc4e449018326 0x53407a49c989ce 0x13941be831a93bf)))))))) (q (q (q (q (q (q (q (w 0x5b4255431b8d2e 0x179a34bc3a1086e 0x110c40d49e18882 0xd9c0eb85429037) (w 0x27962cb83d893c7 0x12aa07fc05501fd 0x5c44a489e786ea 0x27ae21b84aa93d3)) (q (w 0xddc2aa49ed8742 0xbea4f7c5610ad2 0xe6c2b449f18046 0xed44b449f38a6e) (w 0x27d614e883492d3 0x205a4b7c3b512dd 0x109c4994817885a 0x19ae21b866a9267))) (q (q (w 0x266a44bc4f3112d 0x170449a499b8b96 0x23fe2dd88fe926b 0x240201ec0e30079) (w 0x174c34949018a1e 0x23f62e288fc8d27 0x249a1c4c41f0711 0x174c4a04927800e)) (q (w 0x27de216893a9283 0x1aa245ec5b31179 0x174c06946a98b96 0x7f628781fc81a7) (w 0x139e273859109d5 0x1aa2275c3b911f9 0x13400446a98806 0x117c232834e91fb)))) (q (q (q (w 0x23a42cb896493f3 0x2d415085ff0c02 0x159c2a8835692cb 0xbf40d681a7067a) (w 0x6f401183630a86 0x17b40e983d507b2 0x23a430085970bde 0x16f405a82a1105a)) (q (w 0x69e4f18128816b 0x22f4376433d8c02 0x1b0c4ea49fb93aa 0x5ec11546c38b52) (w 0x27fe1b1860093fb 0xf92500c7ef1281 0xc1420683b30182 0x25ac2604a038b9e))) (q (q (w 0x11224b5c5b10456 0x281625284a70742 0x1fbe07787ef0fbd 0x281e257830509ad) (w 0x1f52504c0cd01e1 0xa7c30046078c0e 0x10dc251429f8a72 0x3540044a0b8742)) (q (w 0x18243ed40d581ae 0x283e30887d4941b 0xf7c060830910a1 0x1ae423f4851925e) (w 0xc141f246b98c6e 0x14b425f492f8b9e 0x21f4369823e8a5b 0x2dc48546d38ba6))))) (q (q (q (q (w 0xf6419a83d4816f 0x1b8c4cd4335816e 0x1ee243ec8ab0dc7 0x1df223cc75308f2) (w 0x14043cc490b8b9a 0x1dc2452c8a50f86 0x1ed2508c5cb0b9a 0x1de650887790ba6)) (q (w 0x129a4f3c9e70949 0x10944e04a118736 0x122406e89129427 0xc4c41b4a15800a) (w 0x1a241864a178bb6 0xe741c983569433 0x1aec29f85fa873b 0x16242cd83d89437))) (q (q (w 0x31c0a480f2943b 0x189432a8190943f 0x74c0e485629443 0x288e2ea87d08ac7) (w 0x28962e980cd0fdd 0x15a2513c62d0f7d 0x16644254a298a62 0x51c0a687309097)) (q (w 0x108c20c87a68e63 0x28b62e487d09457 0x26439d4a2f8d86 0x3642b54a318142) (w 0x28ce20287de8ad7 0x28d6489831d07e5 0x7360ea81cd05ad 0x1fbe0a480c70fdd)))) (q (q (q (w 0x28de0db81bb0549 0x176c0cb831909d1 0x1760eb805c832f 0x28e62d9828312b9) (w 0x1b9c3c984170f41 0x2bc21f83d28dcf 0x4c1a040af85e2 0x8f2009c2f107a6)) (q (w 0x10fe10985d3019a 0x3c251dc0a101e1 0x18fc4ec4a3d8c82 0x5cc2554a3f8cd2) (w 0x290e04c82249483 0x250250cc6271431 0x22522c23f0b02 0x284a010c0210102))) (q (q (w 0xed44a24a13876a 0x88c1e34a478b7a 0x26de01c89b68447 0xc72524c4370dbd) (w 0x5dc112403b8076 0x293636384be9497 0x293e20c80a11179 0x137e25f84df0655)) (q (w 0xdb2528c91d024d 0x2fc0774a538122 0x13040be84be94ab 0x28416e88bc82fb) (w 0x27ee05089fa94af 0x296606080cb0c4d 0x291252dc27b0c01 0x2916066802b0052)))))) (q (q (q (q (q (w 0x1362080c26b0201 0x20420f0c1dd03c2 0x31c4ed426b85ba 0xf9226cc5cb0292) (w 0xc2e52c86270616 0x196e32d86b508e1 0x296449f86b708e1 0x1bac3f283e507be)) (q (w 0xeb41e483cb06b6 0x111a35ac6ed0d3e 0x111e1a283430742 0xc32408c34d08e1) (w 0x1a2435b8471069a 0x3d40658a59029e 0xc04223803f01e2 0x272a1a6c0eb07ba))) (q (q (w 0xdbc30f4689852e 0x24fc23886b50d62 0xeb41e483cb06b6 0x27e2238c6ed0d3e) (w 0x125c23b89db14b2 0x100c2d383c90b96 0x266c376869f075a 0x51c080807c8c3f)) (q (w 0x11c4638219029a 0xd3c32286330c4e 0xd6c16e82e5148a 0xf2c2698a09127e) (w 0x25041b785a70792 0x3345198403075a 0x281419e40478b96 0x26bc3ea414782da)))) (q (q (q (w 0xc8c34142198f92 0xf94078836f001a 0x125c00680f4867b 0xf2437a86410c3e) (w 0x1bb434f83ad0796 0x187e2d384031336 0xd6c519893f0679 0xcf61d683c90796)) (q (w 0x6d614681b50ce9 0xd5a0a3c29d028d 0x14f42f68449071a 0x16ec2ff84a7094a) (w 0xa360b68961053a 0x112614081790449 0x18ce28683a1067d 0x19d629885190ad1))) (q (q (w 0x1804474852b11e5 0x8663a082190542 0x1daa341c1691035 0x1a52358c735053a) (w 0x2042230c46b08c2 0xd6c340434b8696 0x17aa340c3c90796 0xb5a134c45304d2)) (q (w 0x12141ab4453853a 0x9ec52588988bd7 0x24f235ac5310ae2 0x17b41ab47358886) (w 0x129c2fd83911023 0x1f244cc1691422 0x16ec267407d819e 0x23ce0b0873491d3))))) (q (q (q (q (w 0x132249ec5950991 0x1414264493f8b22 0x33e06788c4935f 0x1f52462c4b3135d) (w 0x23ce3a9879f11e6 0x159a4d7c2490eed 0x21044ea49cb8a8e 0x1da439788418142)) (q (w 0x84c0694a118b4e 0x1e3a52ec9cf1497 0x149c4de4a5f84b6 0x51c37e4a6180aa) (w 0x298e04683c10ebe 0x23404d81470e81 0x28420a3c72f0782 0x100c2e583ad04a6))) (q (q (w 0x1c6a532c78f04b6 0x2972533c7550142 0xf9252ec403075a 0x3cc015c6270056) (w 0xeb40ab809314b2 0x2992534c4030b96 0xac50f4a6b8c2a 0x172c1d68093018e)) (q (w 0x14c1a1402b8806 0x2676284899c94db 0x3fa537c8a914c9 0x15436f40ff8886) (w 0x54c3834a718886 0xd0c2cc87f88e0f 0xe84150882d0602 0x1e7c3a089410a4e)))) (q (q (q (w 0x185442d877d0f7e 0x21cc046809b05b2 0x1a7c3f283c9078a 0x1cbc4cd86ed0dd6) (w 0x299420185a7075a 0x13321a1ca6f0b7e 0xb641df851b0a62 0x266c376869f078a)) (q (w 0x169c1d687250306 0xd0c5378a650806 0x644497879e877f 0x189415585210caa) (w 0x34c11e823f099e 0xa8411a82110b3a 0x1f243a080cd0306 0x1bd433985bf0efa))) (q (q (w 0x24c16c86eb0fca 0xf14046800f0136 0x266c376869f0792 0x169c1d68343077e) (w 0x29bc53284030b96 0x2982007c257048e 0x12bc26040d38886 0x1c5c0518718846b)) (q (w 0x172c50843438dfa 0xefe1d68403001e 0x11d4439861311e5 0x22623fcc7bf0d3e) (w 0x16ec30987d50a62 0x29ac3df87f90f92 0x84c05186930e82 0xf241df877d0ed2))))))) (q (q (q (q (q (q (w 0x1bd437686730d3e 0x100c2d383ad1336 0x3c5378a6508ea 0x1fe62938936877f) (w 0x3c1df824f1421 0x3e20185cb075a 0x27c0798a4508e5 0x11ce04f8a68877f)) (q (w 0x2502416c495001d 0x1b8e20183ad0dc6 0x232c04f8a450c4d 0x100c2e584d301e6) (w 0x11c19e487381a2 0x8e40188621013e 0x1f94439812d019e 0x1bcc33986410d3e))) (q (q (w 0x266c37a86ed0dd6 0x100c2e585a70dc6 0x60c4ce423981a2 0x8e435c48738b86) (w 0x119c2358461069e 0x1b8c1b7800f08a2 0x11941df861e8473 0x114420185cb092e)) (q (w 0x19cc371836f019a 0x1bac3f286f50c82 0x11cc30f43bf9336 0x136404f802a88c3) (w 0x100c2d3834f0d72 0x6f2015c00f08a2 0x1f20ffc1f503fe 0x4431080cf0202)))) (q (q (q (w 0x84c52e822b0796 0x172c2d383ad1496 0x18bc33986f30806 0x1914376869f0dea) (w 0x11c066833c80fb 0x11e20185cb0b4e 0x33e07a82c90449 0x6f2080c0c713b1)) (q (w 0x273c1e54105820a 0x1ae423f835b0d7a 0x1f4359434f88a2 0x169c1a7834b0d6e) (w 0xeb42018a4b08a2 0x276a03ec6ed0d3e 0xd2e2e580c70286 0xd3e0b881690e6d))) (q (q (w 0xae615d82b90379 0x1df2233c60b0f1d 0x27343e8446b8492 0x11fe235846688e7) (w 0x8e424bca5f0e5d 0x1e3a11cc60b08fe 0x187e3be847f8492 0x190423b846113f1)) (q (w 0x266c37587e50dea 0x1916123877c88c3 0x11c40068011019d 0x18bc32082390b96) (w 0xf2c00784610dea 0x1bb434f83ad0142 0x33e2d384031336 0xb2c0e1806d00ad))))) (q (q (q (q (w 0x91408182a70236 0x17740ca86350c86 0x135c00687d10c42 0x15fc10a80f5044a) (w 0x28e40a782830422 0x2ec06580c1019e 0xac1b7837107ca 0x28426c83cb06b6)) (q (w 0x1b3423086450ed2 0x18bc323869f0fca 0x1bb4375867d0c82 0x1cbc30f899b0dea) (w 0x100c2e585a7075a 0x93c3be800f08a2 0xa340a3402b8efa 0x1cbc04d87410782))) (q (q (w 0x15c309878e80af 0x26c05087690432 0x1f94023808d0786 0x19cc320869f0d8a) (w 0x1bd437686eb0de6 0x1cbc1df87bf1336 0x11d42d385e107ba 0xac11c87db001e)) (q (w 0x297a036c25700af 0x297a067c2130d26 0x18bc067807d1472 0x265c10986f50ce6) (w 0x15c416806d0ed2 0x169c00782390056 0x169c420400f8806 0x15e00888508057)))) (q (q (q (w 0x18c2036c0cd10f9 0x27f431384b904d2 0x1f61e5822b0452 0x33e1d085270acd) (w 0x8ac03e80110d01 0x89a008c3cb0792 0x217a03ec28102f2 0x40e0c8865d0552)) (q (w 0x11aa08dc09b1139 0x1e3c007872f00da 0x70e2348740828f 0x51e3c7825b028d) (w 0xd6c231800d10a1 0x26c1e583c901ea 0xeb40a0815f0e82 0x86620185cb0b4e))) (q (q (w 0x1df4113c2470ed1 0x1efa11cc00f00da 0x29b438a42478c2a 0x3d43e481530a42) (w 0x9a616c800d05ca 0xc8418284730ded 0x20d41ab43bf8602 0x129c151848b0787)) (q (w 0x112432e885b03b6 0x274413486810c4a 0xc043a0865b089e 0x1e7c24987db06b6) (w 0xf2c1df8011042a 0x304050806d0efa 0x8641ef83090b4e 0x100c015860b048e)))))) (q (q (q (q (q (w 0x18bc11c83ad0b96 0x1bac3f280c70ea6 0x1bd432086ed0d3e 0x51c43e80cb1336) (w 0x89210cc00f0e5e 0x864141846300ae 0x18bc007887d0196 0xd6c37587e50dea)) (q (w 0x2841e585cb0056 0x1bb434f83ad0472 0x100c0a3872f1336 0xda42a940578b4e) (w 0xaec1728a19069a 0x145412287c909ce 0x1f442ee89cd032a 0x1e7c008821100ae))) (q (q (w 0xb641238493077e 0xac30583cb06b6 0xf7c18082390142 0x18bc34f87e50ea6) (w 0x31c06580c10c82 0x1bd437686eb0176 0x1b43be899b10fa 0x17841d683c10e5e)) (q (w 0x3c20185cb0b4e 0x29c442d4011828e 0x15e12b80108057 0x23405d80ff048d) (w 0x21f4068875302b2 0x1d04008800f028e 0x1b602b87690146 0x6f2060c615028d)))) (q (q (q (w 0x40c0ed82a3111a 0x14e429887c900fa 0x216c3e8821303fa 0x1e7c182860b0fb6) (w 0x3443a9815900da 0x18bc33980110b4e 0x28c3a0808d0dea 0x29400086510c4a)) (q (w 0x1bac3f283df005e 0xeb42e584031336 0x254007814710fa 0x1df2000c0570ed2) (w 0x44000802f849e 0x30401587be8003 0x1f941ef83010022 0x100c0a3899b0dd6))) (q (q (w 0x1e7c00783ad0b96 0x5dc47487da8023 0x142425982770c16 0xefc37b87d10efa) (w 0xb640088321060a 0x1f941ef80010796 0x1bb4375862f0d3e 0x15c3b4899b0dea)) (q (w 0x169c1d6800f028e 0x642000c4030b96 0xa34531400f83ba 0x1c643af83c10686) (w 0x24c04f86268023 0xf2c16e833c8057 0x1b61c884a680af 0x146c29885bb1279))))) (q (q (q (q (w 0x7040bf40959246 0x3fe10182d68183 0x1bfc237828b0d41 0x1d0404d872e8207) (w 0x5661ad865a828f 0x13920bfc18110e9 0xe9c25542118a9e 0xf2c43f84d28433)) (q (w 0xd842534239875a 0x18fc356833c84d3 0xa3633786710d3e 0xaee298851b0995) (w 0x132a184c53f0379 0x26b4251404b8096 0xd441a983610956 0x1aba1a6c6bb0bf6))) (q (q (w 0x154c27143bf947a 0xa743ab43df8326 0x204435d444f8e66 0x118631e80f288a3) (w 0x8e2238c18505f5 0x11419744738282 0x6f443d821089a7 0x3c2290c5950bde)) (q (w 0x20f419e461f8082 0x198433487e50c7e 0x18d606687e3067b 0x18f62c28591099d) (w 0x10fa11dc6730475 0x12e41e546438ce6 0x191e0ee82b28973 0x1eda328c5b31341)))) (q (q (q (w 0x1f8a32dc46f0286 0xe642b4465d84f6 0x194416e833c8cdf 0x2842d983ad0fc6) (w 0x194606682130ba6 0x1cba338c14901dd 0x18343ea467d84c2 0x173c2e987748d03)) (q (w 0x2842d986348d43 0x1ace340878e8c6b 0x8e435382c30c85 0xeb416e86510796) (w 0x1faa321c0a10b66 0xaca35bc149055a 0x1ae611f81dd0382 0x1b8e18082d9100d))) (q (q (w 0xaea34cc6990fbd 0x1cce2dd89230b2a 0x26d239bc1f3105d 0xa5614a82a303fe) (w 0xa5447f81ff1361 0x28a214ac51b0a62 0x8440de47578412 0xae4122859d043a)) (q (w 0xe6c1ab421d8bba 0x1a6c2f683910573 0x24f42fd459d9246 0x1a6e2dd853d05d6) (w 0xb0c357862f0fc5 0x2845128a330d32 0x1a6606682130ba6 0x53c51c86631389))))))))) (q (q (q (q (q (q (q (q (w 0xa043f1475f8426 0xaa41558833079a 0x1fac3db863b13f2 0xaae0ab894d08ee) (w 0x6d21e6c2a710d1 0x56448141b58382 0x56607787b70c76 0x11de48082a30749)) (q (w 0xbfa403c5ed0bfd 0x6ac0d882bb13e6 0xe8436f8017067e 0x20b6128877c8dbf) (w 0x1d02338c0c70ce1 0xb6411c48418146 0xb0c2ca84cf0473 0x207421f85ff02ee))) (q (q (w 0xcf4146827b0a3e 0x1e7c32186510f92 0x16d42d989850882 0x1d0434c84750142) (w 0x174c35b87530ebe 0xeb415542c3819a 0x1a6405085d30b66 0xb0c3df42ab819a)) (q (w 0x18bc32e42ab8556 0x190e12e878e8587 0x12c21dfc3bf0fbd 0x14444f044b18cae) (w 0x195e31782248ca3 0x139a32ec51d13c1 0x12ec1e546998a9a 0x1aac317869f103a)))) (q (q (q (w 0xeb406687df0d5e 0x3c23afc0a10b66 0x15342b347df8cc6 0xbcc0c384ce90a3) (w 0x21a64ff82fa85e7 0x15a239bc73705ad 0x80c1758357071e 0x260a43ac4c90bda)) (q (w 0x165443a487b8b76 0x14c42dd888f11fe 0x21f612d872e90eb 0x14c40c288690991) (w 0xaee2dd84b30576 0x1f62434c4ef0fda 0x146443a487f8c86 0x19d61d086748a33))) (q (q (w 0xb5a07fc2b501fd 0x1d7c23548758282 0x223600085cb0ed2 0x14663e485190f3d) (w 0x146244cc14111a5 0x22363ea8253111a 0x1f8a44ec0a10ed1 0x1da4060c81d0182)) (q (w 0xd6c17386850c9a 0xefc35483cb001a 0x1aac317869f113a 0xeb406688ab0d5e) (w 0x223427e85a70b96 0x36129846b0002 0x4607580a10021 0x28424a849b0f6d))))) (q (q (q (q (w 0x3342d383ad0ed2 0xe840b386f085cf 0x8243cf87bf0ea6 0x2814171847286b7) (w 0xf741e087bf0d22 0x441ad847501d6 0x1c143ea83dd08ea 0x169c2f882e70c32)) (q (w 0x190c43e800d09de 0x11ac43f800109fa 0x21fc173800c86b7 0xd6c28c42e790fa) (w 0x207435c843e88e7 0x172c19e828d0c6a 0x1da410980cd0b4e 0x4b411c899c892b))) (q (q (w 0x207421f85bb02ee 0x43b486fb0fa2 0xcf414684950b4e 0x21f406685a70b96) (w 0x8e427b87d48473 0xf74173801108e6 0x21fc00684750002 0x11ac1ad864310fa)) (q (w 0x153c067400d84a6 0xb9e32b86f48023 0x1f9431f883d008d 0x1f8c33086690cda) (w 0xa7437e8769008f 0x34235827b052e 0x2022006c87d10fe 0x41df8329064a)))) (q (q (q (w 0x153c44f433d819a 0xaee15d835b8ac2 0x1d943b187ff0412 0xefe27785f10ec2) (w 0x1dcc3ba85310575 0xaee4d782490412 0x1f42101c8ff0405 0x172c19e823910d2)) (q (w 0x140427d83bf0142 0xc8443f80010a06 0x11ac43e83c1001a 0x11e05080468473) (w 0xefc11c827b0576 0x140427d84ef10fa 0x400683210a06 0x3612983c110fe))) (q (q (w 0x89211cc3110d31 0x18bc45e82bb8976 0x1e3a188c6af0d56 0xe3c428400d801a) (w 0xefe29b8568867b 0x6f2239c54d06ad 0x15344ac44958a72 0x78e0f185608937)) (q (w 0x78a27ec53706ad 0x58440d41e383d6 0x14ac18084de83d7 0x6640de4635870a) (w 0x27c2326c5950bde 0x165431184cb13fe 0x145c29885b5111e 0x188e28289288997)))))) (q (q (q (q (q (w 0x128a328c5d50ca1 0xc221c6c38d0916 0xd8435d43098bde 0x17fc18486008caf) (w 0x9b415243098546 0x195e32b85fa84db 0x18e2342c2131471 0x116408b469193ae)) (q (w 0x1a6600e88ce822f 0x285a02ec36700b9 0x10ac2b546b9885a 0x1bc62128a468ad7) (w 0x141a11cc50d0471 0x170c4b245078b6e 0x1c162d489968dfb 0xbca32ec5b70cb9))) (q (q (w 0x16a44c942f38b86 0x6662ee81988ec3 0x27f224dc50d0935 0x173c50347ff8b62) (w 0x21462078a089013 0xc2203ec5b100f9 0x171419a43098b76 0x21a620d89fa866b)) (q (w 0x1362446c41914ad 0x16b408144d9881e 0x1ade06286b68207 0x1fba44ec67512cd) (w 0x174c52247ef880a 0xd2e04c834a917b 0x11da185c5cf0615 0x1bf405a44778a1e)))) (q (q (q (w 0x173e27a8808816b 0x1b7a1a5c40f0695 0x16d432846df8a4e 0x1bf616e88708ca3) (w 0x1da2404c4850945 0x1cbc416800d0556 0x17bc24a42ab84c2 0xa8c438c5ff0c02)) (q (w 0xe3c2a885669197 0xaae12c82aa919f 0x234e0a9804501e9 0xd32474c9c70abd) (w 0x1014397434d8bda 0x912155c2610556 0x34a2ccc58f0b32 0x1b8e1d68a710dc6))) (q (q (w 0x129a155c2ab0fb1 0x28c3ac48ff82be 0x21043b447398e72 0x17b424d83569083) (w 0x216c006449b8b1e 0x163c10849038806 0x284341872e9253 0x32341c7691082)) (q (w 0x91e1558403048e 0xc4432082c901dd 0x43c22e43118d5e 0x6f42cd82ed06ae) (w 0xc0448084e9088e 0xc441f183e508ea 0x384397800900a2 0x193411c80bb01b6))))) (q (q (q (q (w 0x17740ca821d049e 0x17841d683c107ba 0x2134201800d0b96 0xaac00084ef0742) (w 0x1b8c3af872e81b7 0xb1416487ea81c3 0x23cc39780cd008e 0x36c3be80e108ea)) (q (w 0x342d385cb0256 0x428085570806 0x1fbc39740db8556 0xaec1e540e18dc6) (w 0x564419869f0506 0x31c33881490c76 0x110c2514149875a 0x11f423d81490e5e))) (q (q (w 0x36c3a980e108ea 0x1fb43b483a10d06 0x42e585f10f92 0x100c00686150b4e) (w 0x1f4206dc2470556 0x36c070c7c909e6 0x7f206dc2ab0002 0xb04123859d0a62)) (q (w 0x36c1558403001a 0x7d4184859c8293 0x34160879f0cea 0x91c3e884fb0806) (w 0xaac00080db0292 0x215c46681bc801b 0x13cc3cb40db8b7e 0x13ec3e041498a02)))) (q (q (q (w 0x420a4c1490f2a 0xe8442680db03ea 0xaac00084ef0fda 0x40708247001a) (w 0x60c39941598556 0x17fa006c00d02b2 0x240a0acc5950b12 0x1d8a006c2ab001a)) (q (w 0x1e5a10ec76509ee 0x1fc211cc79909ee 0x3ba123c671018e 0x5ec10b42ab87ce) (w 0x85e2d88449044a 0x17ea15dc5ed0d75 0x153c2b342c58bda 0xbb600f83d28593))) (q (q (w 0xc6a17bc2f70346 0x68a188c1950bba 0xb220d1c4b3030a 0xb26465820b074e) (w 0x263218dc35f05f9 0x8a21f3c537134e 0xe8c1a44215842a 0xee44b180b8888f)) (q (w 0x10dc49a83d30b2e 0x1754405444985de 0x7bc082813a88f7 0x226a082c37706ea) (w 0x5ac4ab4375881e 0xbd617a835688fb 0x16262f683b710b9 0xdcc17e80030481))))))) (q (q (q (q (q (q (w 0x14dc2988567143a 0x11dc0c981f50422 0x10f428585d503fa 0x16d4465854f12ee) (w 0x1c5428782c883fb 0x84c48b4241808a 0x95606682548593 0xae2031c06300e5)) (q (w 0xae625589e70cf2 0xf4a2cdc43b1036 0x14e407f459d811a 0x3fe2ff86010bde) (w 0x188a2eec2fd1381 0x101c3ec464d8b76 0x3f41db83d4880f 0x101c204867c81fb))) (q (q (w 0x10261db83d0880f 0x283c3ec46838b7a 0x1cce14382b28dc7 0x10fc11f82870c8d) (w 0x18e4419866d0ec2 0x33410980ef0c76 0x1ff2143c0990b96 0x404123863b1066)) (q (w 0x198c3b042478132 0x8a23afc0ef0c8f 0x1f941f187f30ade 0x3bc31d86391066) (w 0x16f40ae80fe8ec7 0x31c04c876281ff 0x1d040a2887d02bb 0x11e40a2c27b053a)))) (q (q (q (w 0x14623b2c75307ba 0x21f228cc4f309f6 0x14643a985a90696 0x276c04688308f2b) (w 0x1cbc2cb82550296 0x146412d85ff0492 0x1d4c2d485bd0eca 0xf8c1d582288a33)) (q (w 0x14643e843ab8fe6 0x101c0a243e3880e 0x14663a983dd08f2 0xc042ff858f0749) (w 0x40431c87e50c0a 0x406287887d0b7a 0x17fc0ac81931251 0x143c08087411196))) (q (q (w 0xf8c28c81018b7a 0x11aa1d2c4070ea6 0xa1e3a08151050e 0xf8e09582c1053a) (w 0x1cbc1f180ff050d 0xa1e09582c104b6 0x1b8c20387d9074a 0x18543c743a59146)) (q (w 0xe961d283e38fb2 0x232c2ff88cf1021 0x14662de829d13ea 0x1d043ca827b02b9) (w 0x112c0a585270a32 0x1d4c104825b0e5e 0x228c24983dd08f2 0xe9420382870fa2))))) (q (q (q (q (w 0x514080415d8dc6 0x101c1ee84790ea6 0xa1c0ae86e31146 0x4063ec86e3080e) (w 0x84c068886f0d25 0x40608083e2828b 0x4040aec2530ed1 0x1448c410187c6)) (q (w 0x3bc2bb8444800b 0x14f41ab42878ec6 0x251c48c83d0874b 0x213a222c5bd0bf6) (w 0x334369444b8a46 0x1df4397879f0426 0x15de2de89628a33 0x253403e82a914a5))) (q (q (w 0x19cc320862f087e 0xf843f086af0086 0xc1406681570426 0x85c331894c80fb) (w 0x111210bc2830132 0xaa62c785930bca 0x6a197c4dd065d 0x1c540c4815b00ca)) (q (w 0xcbc01f80450366 0x1d0446581b703ea 0x1f424c8479042e 0xc140c5818f031a) (w 0xf743cf851909ea 0x1e3c0ab87c90a4a 0x1df4130872f019a 0x404128840704ba)))) (q (q (q (w 0x9ec143401b8b7a 0x16f441885ff011a 0x2532032c0cd02ae 0x84c141809904be) (w 0x7d4467835680fb 0x1f43a088cb0b12 0x2634032847508f2 0x10f4225858f0b26)) (q (w 0x1e3c39780cd0036 0x9443be852507ba 0x1f242d882610b7a 0x6e203810104ba) (w 0xddc032c8111245 0x82c2b08569073e 0x14c43f080450e2a 0x28020c7c0cd02ae))) (q (q (w 0x26403e894d0ade 0xbd404a4217819a 0x85c3a082950b12 0xc140c7847508f2) (w 0x24fc225418f87ba 0x63c3cf421785de 0xbd20c7c78f0e5e 0x25649180950bda)) (q (w 0x6c2988217031d 0x101c12e877d0a4a 0x40413085bd04a2 0x62401a81b28037) (w 0x6dc0fa81930012 0x232c23b80b30152 0x16c403e874103fa 0x9443be85250f92)))))) (q (q (q (q (q (w 0x1cbc3c785d50b7a 0x17b4491407d84c2 0x67c495854d05ea 0x33403e40b38a62) (w 0x984128877d0e5e 0x97400d87d10166 0x6e3b48101080e 0x124c51386430201)) (q (w 0x289c3c7401b8036 0x40412c801a80fb 0x2ce0b8859a8037 0x40616989ed0571) (w 0x15920c7c59707a1 0x227c438419f86fe 0x10fc44c89da83fb 0x275437a8673019a))) (q (q (w 0x1efa10bc5cb081e 0x26d40de42958036 0x16542f7817f03fe 0x227a15cc51b0a62) (w 0x1b0a197c209136a 0x17fc3a0827b0132 0x28ba222c5bd0aee 0x143c04c834b0e66)) (q (w 0xd5c4fa89f30e82 0x19cc21f84450bda 0x82416085e30dea 0x2cc397840f0b96) (w 0x443f6444b8426 0x112c235401181c2 0x112e2de81fd03b6 0x209c30085ed09f9)))) (q (q (q (w 0x442258769052e 0x7f410487c90b4a 0x1b442e7444b8b7a 0x1e7c3e885a5081e) (w 0x13bc28787c90e5e 0x15442a580cf0ace 0x19fc22583690722 0x6c2f886190e06)) (q (w 0x2cc10482c10aae 0x16f40fe81db0b96 0x2ce04c87608037 0x1c7a00dc01b0529) (w 0x1f62225c40f0816 0x13f41ed401b8036 0x1fb42f143db8cf2 0x2343b088330dda))) (q (q (w 0x19e41e1827b07b6 0x172c39788b30876 0x1e3c0a287528787 0x11d40f58a710602) (w 0x5161e1872f1416 0xedc1418677116d 0x1e3c1ab87410ea6 0x5a40b080d305d2)) (q (w 0x1e7c39785bd0b36 0x22cc0a283fd0816 0xe6c25140d38ed2 0x34c017872e828b) (w 0xf0e1f3835681a7 0x1f421f3c045143d 0xf841208477860a 0x31c120ca1f0e82))))) (q (q (q (q (w 0x11d424287530696 0x1bac3f286f50c82 0x11e62e5840f0bc6 0x11f43a983e70e29) (w 0x117413782a5020e 0x17ec2ff853908f2 0x1e3c2de85ed076e 0x178c37a86410ed2)) (q (w 0x1f42083c5cb081e 0x159428785470b9e 0x17bc0ff83e793e6 0xd5c29b839b0bf6) (w 0x178c37586cd020e 0x16f43e4879f0fda 0x34c20788b30b96 0x2340638286820f))) (q (q (w 0x17fc1ea875304f6 0x16f42f683b71012 0x50423a87690786 0x10dc1d089ed1416) (w 0x16f4069840f020e 0x10ec05883da81a7 0x12bc510823e8163 0xf6416c84bf0afe)) (q (w 0x23404b808f117a 0x19cc06689db01e6 0x1bb436286f50c82 0x172c2f186eb0fca) (w 0x17ec29586450b4a 0x76c2de85ed076e 0x102c3f680b50e82 0xf9a047c7c90f3e)))) (q (q (q (w 0x23c1ab85370736 0x53c2f186eb0d9a 0x169420580b10e5e 0x1e3c3cf87ed0e82) (w 0x7d405a85cb0f92 0x1362047c29f01b6 0xf543a9872f011a 0xedc40485a5100a)) (q (w 0xd5c3e4878f0022 0x10dc1d0852713e6 0x16f406d81f5011e 0x1242008c0d3053e) (w 0x23e21b816101fa 0x1f941d580d1005d 0x178c37a86eb0c5e 0x1da423a82830816))) (q (q (w 0x1d043c7879f0fda 0x5840b484a30ea6 0x172c2de843b0b36 0x902017c8b30722) (w 0x122c3a980c7048e 0x11f438a409788ea 0xd2c50f8741008a 0x172c2f186f50c82)) (q (w 0x1c5404c88d28163 0x1d4c0af81650e82 0x1f9404b806d0162 0x178c37a86eb0c82) (w 0x1e3c3cf87ed0ed2 0x1cbc45985cb0b7a 0x1ba2017c02f0896 0x18dc52c830b08aa)))))))) (q (q (q (q (q (q (q (w 0x152c36d86e10dba 0x280c40182e105b6 0x1b143f286cd097e 0xc142f186ed0dd6) (w 0x1cbc3e885a5095e 0x13bc28787c90f3e 0x15442b285670a56 0x155c06d81db03ea)) (q (w 0xa7c1c883690b96 0xbe01782570896 0x20bc04bc2a302e9 0x33c53881f50416) (w 0x282c1c6837f06f6 0x16f4017843713da 0x16f44a285dc805f 0x1f6401780108163))) (q (q (w 0x239a008c01b052a 0x5d4003820b00a6 0xe840478a370172 0xae404a401b8242) (w 0x46008802f9246 0xd5a047c5151349 0x5c4255834d1356 0x1e3a05ac5bd0876)) (q (w 0x12403140d390b6 0xea405381f70012 0xf5434c8291113e 0x15dc50d8935128a) (w 0x17b41db86830bfe 0x12ac4d585bd06ae 0x126069843b02e2 0x12aa031c43b13d1)))) (q (q (q (w 0x274c11c40fd85a6 0x12602480b4820f 0xa7436180990e81 0x138410b40b584f6) (w 0x17bc03080b513fe 0x16f422884450b2e 0x84c2d4840f0b96 0xa541ee80490e5e)) (q (w 0x1bec235815d0022 0xe9430042398022 0x84c22280b50bda 0x103c2e5876908d6) (w 0x441ee80490e5e 0x90614a823904a6 0x1e7c3e881a30891 0x16f43ea850309ee))) (q (q (w 0x94c12081a389de 0x441ee80490472 0x5b43a04049852a 0xa9c10b87370132) (w 0x19cc2f7843f00c2 0x84c37a8445016a 0x1da42d489d508d6 0x18c397840f0b96)) (q (w 0x16f414a82530092 0x1bec12981a2816b 0x440248063016a 0x4600880d3052a) (w 0x10fa024c07f0171 0x443ec40b58c2e 0x68e47881268023 0x2c210bc5bd1229))))) (q (q (q (q (w 0x17fc29b82398b2e 0x4062de81010c02 0x9062ff865701f9 0xf444d580fd13fd) (w 0x40412085970162 0x165c4e040fd8b7a 0x9061c080748203 0x16f432b89ab0471)) (q (w 0x103423b82aa848f 0x1cbc3be80cd0f3e 0x128c25584750282 0x144c360808d048e) (w 0x179c12882610a4a 0xa5421c85bd0552 0x163c40542578022 0xa8e28b8923050f))) (q (q (w 0x10e42de898712e9 0x17fc26281008557 0x26a2080c5bd0c02 0xae62de82f5074a) (w 0x16f42ff8101050d 0x1a4433841018872 0x121417a4287855a 0x11d414387530916)) (q (w 0x6cc038820e850f 0x1184003803f033a 0x4841c28a370172 0xa1c25284a30282) (w 0x1df43cf80cd081a 0xb64263878f0e5e 0x17ec17b817f07a2 0x202c2c785910b26)))) (q (q (q (w 0x147c128826104ba 0xaac04681010462 0x16f412b85070546 0x1c600882950872) (w 0x1e2c3bf84f90f11 0xde409f8174833b 0x1fc42182b90726 0x48405c826d0102)) (q (w 0x103414384a50946 0x674397877d0f3e 0xf44046826104ba 0xbdc0bf8975042e) (w 0x176415489230bfe 0x202c2c785910b26 0x16f403884ef08f6 0x1c600882950872))) (q (q (w 0x6c10580530481 0x6e09083a102ea 0x17c00d838d0bd5 0x1aec4f68a0b0242) (w 0x25d44c6894703aa 0x163c2c985ff0bf6 0x14a412c825d1016 0x10e42de83dd04c2)) (q (w 0x6e0388011052a 0x6c49a85930cb9 0x1eac008829500e2 0xa7c06d4011801a) (w 0x17e16283568037 0x26f2038c1711035 0x157c0d8852b116a 0x12bc4018547019e)))))) (q (q (q (q (q (w 0x272c44a40db8742 0x3fe14e80fe827f 0x6f20cec50d0679 0x7342a141fb83f6) (w 0x85e344844e841f 0x63e2de818f0bfd 0x1e3a118c0cd1295 0x1a1c32a424182ba)) (q (w 0xd841af84c884af 0x1f4427d879e84db 0x20604080b8850f 0x276a14ac8210e5d) (w 0x6ec00d429f8132 0xc4c28a84e88547 0xed421283f08553 0xb1646e85e2855b))) (q (q (w 0x129216dc54d1141 0x1e741e442e182da 0x105405080ee85ef 0xa0c17385e28617) (w 0x19942fb42e78b52 0x16b4051846f0452 0x1ab402b433d8516 0x10041d6863f107a)) (q (w 0x28c41c86fe80af 0x47c088434b8b56 0xd36097808704de 0x75c0e9811d0049) (w 0xccc19d80090372 0x16ec1f880390a86 0xd342ff86010b0a 0x220ebc087025e)))) (q (q (q (w 0x205c19c865705e6 0x19e41d442f38742 0x195a1b0c35306aa 0x17b41b083a1126a) (w 0x286c17982a4871b 0xfcc2c285910bfe 0x75c086810f1376 0x17b41a983bb133e)) (q (w 0xe84252816702be 0xedc1c642f38946 0xe963d3881f071b 0x13d4257852b09bd) (w 0x17ec3e685af05ba 0x16142ed83010f8a 0x26ec1f98a2b1246 0xbcc097879b0752))) (q (q (w 0xf0400687b5133e 0xd4c1aa872b074a 0x58425183850bda 0x234a179c4a502ca) (w 0xb7427a88e30d92 0x1ebc20c809b0b5e 0x1e4c38787230f62 0x156c4bf87830e7a)) (q (w 0xd541d489771246 0x16d42fd852b06a6 0x8b432e43a58bda 0x8b62da83a10cae) (w 0x156c4bf83610f41 0xd5411683a9074a 0x17b42da85fb06a6 0x57c25182f30022))))) (q (q (q (q (w 0x12940b2816102ce 0xbce2de838c82c3 0x221b0c6130f65 0xce44dd863d030e) (w 0x61e40b83f30666 0x61c1c6c3610f05 0x58400883a10cae 0xa94097810d0946)) (q (w 0x12940b3815f021e 0x17b42ff85fb03aa 0xec0f781bc82c3 0xd544dd83f30bb6) (w 0xea42ae85590f72 0x4bc099813102c2 0x441a98355021e 0x75425184a502ca))) (q (q (w 0x4ce2f685fb0bfe 0x44099899f0f71 0x4bc1fa87b88267 0x4cc2c2858b08ba) (w 0x4ce25285ed0022 0x11741b081d71375 0xd4c35d85850b16 0xd820b0c5ed001a)) (q (w 0x16ec2ff811f133e 0xe8400685ed02c2 0xb0425183a302ea 0xa920b0c133094a) (w 0x286c13784cf045e 0xccc19c85ff0cae 0xfd41f985850b22 0xd4c1dd899f03ae)))) (q (q (q (w 0x5a425183a10bda 0x341b04187894a 0xe841608161030e 0x61c3d641618946) (w 0x75625284931292 0x1ee2117c0c513b5 0x3143ee4361801a 0x1cbc20d89d501de)) (q (w 0x19a4419863f0dda 0x106c11743a5844a 0xe9438c821d0eaa 0x9ec0bb87530b4e) (w 0xce42ff8657099e 0x16442e385df0666 0xfd41f983430b0a 0x5040ba81d7104e))) (q (q (w 0x128c1d183a1094a 0x75c2c283f4843b 0x1ae410e811f0bfe 0x7541b083bb133e) (w 0x12942f6835302c2 0x128c1d0800d0266 0xfcc003831c82c3 0x756137834d0222)) (q (w 0x7542ff8585136d 0x1da43f682e683ab 0x75e3c787411082 0x215439c862b0eb1) (w 0x75a10ec77f1162 0x5dc10e84171216 0x156400489c9004a 0x1804151805d0ab6))))))) (q (q (q (q (q (q (w 0x3dc07c811102b2 0x2ec043834d01b2 0x7542ed89bb0072 0x252409983bb133e) (w 0xea449182f902d2 0xd5425184a502de 0x5841e083530bda 0x6f2012c00d0f72)) (q (w 0xe4074831d0332 0x14e42ad89bb07e2 0x5642ff86010b0a 0xeec4cf810b023e) (w 0x4cc25184a506aa 0xd8402ec5ed0212 0x58409984a502ea 0x36625183a7004a))) (q (q (w 0x3de20d84170e3d 0xe4043824901d1 0x267c0ea85db1376 0x4cc1aa87230776) (w 0x5b42f68161001a 0x42601284a501b2 0x156c2ac824309c9 0xd3407481590c02)) (q (w 0x176c4dd8039010e 0xd541dd899f03aa 0x4cc251811f8bda 0x87a0ccc4a502da) (w 0x1e4c022850105ba 0x4240cc870f0f5e 0x364413816d0686 0x5042f68923074e)))) (q (q (q (w 0x342518385094a 0x960b0802501ee 0x150a06cc00d0719 0x18040dc81098b76) (w 0x21c1a681110bfe 0x267c0ea85db1376 0x5cc0b580d90776 0xd540b080250752)) (q (w 0x129425185ed06a6 0x47c2a140258266 0x17fc30081b90b76 0x26ec043834d0222) (w 0xd4c1aa81d50bb6 0x4cc25184a50bda 0xea206cc99f0776 0xd5406c816b00ba))) (q (q (w 0x17625184a506a6 0x17fa06cc00d0f72 0x203c3f1411f85a6 0x36411687d882c3) (w 0x9400684a30bda 0x8b40c387b481b3 0x9400684a30bda 0x1ed20c3c0d91292)) (q (w 0x3ec4dd419984c2 0xeec4cf81d50bb6 0x3640b481870332 0x17b41aa800d004a) (w 0x1eaa012c133094a 0x1740b780d985e6 0x17601284a50946 0xbcc07dc0110f41))))) (q (q (q (q (w 0x128c252816f030f 0x4720b7c05d004a 0x20c43ae845d0526 0x3ec2f68011076e) (w 0x4cc2f6875b0bfe 0x666012805d094a 0x31c2e58503053d 0x1e4437387a50e76)) (q (w 0x16a43a487210f42 0x2514040845c818f 0x31c2de83b71062 0xe9c0b581990442) (w 0x128c2f6816f030e 0x9409984a50282 0x9bc08e408180ba 0x17b41db883108ba))) (q (q (w 0x20440f85ff01f6 0x4cc25285ed00ba 0xe8c06c405d804a 0x96251805d004a) (w 0x17600884250f71 0xb12040c0110f71 0xa6c30040c7829a 0xc3c1f840d98a72)) (q (w 0x1bc405c8830823b 0x238a099c3b5084a 0x114162416f85ba 0xdf42b241878a06) (w 0x121c216811c8333 0x48c00c805a823b 0x10b448f4019824a 0x75e4a1885e83ab)))) (q (q (q (w 0x9210ec5851001 0x106c4ed421f8906 0x87c49d8356845b 0xb4c4ff4243885a) (w 0x220c1cb80330682 0x22fa14dc315085a 0x197c2fd429f8b1e 0xd0214fc29f043a)) (q (w 0xa6c14f8363009a 0x242168397062a 0x106c2f1429b8486 0x10b410f835685e7) (w 0xa6c00180e885f3 0x39c06f80088537 0x2ce14580b281cf 0x2e079800b01dd))) (q (q (w 0x170419cc2f507a1 0xdf62878520869b 0x1f205ac2130169 0x14c4326438d8926) (w 0xdac181832a874b 0xdae1d883c88607 0x63a1d5c1671109 0x12ac09086011232)) (q (w 0x91e36082470172 0x20fc25f43b7884a 0x1bf41e1c27b0afa 0x24c04f862487b7) (w 0x27e1ef84e88127 0xf421efc5c507a1 0x121c01c43e7887a 0x102e241803887e3)))))) (q (q (q (q (w 0x10ee00685ab0fad 0x2112222c3a71481 0x1a7c4198a390146 0x1df4109896a8147) (w 0xd2e145834a8893 0x341d684010fb6 0x10e415586c08803 0x1b1413583c48557)) (q (w 0x902135c5af0d3e 0x9643b4424182ae 0xb6a227c7d9078b 0x74c4f742db862e) (w 0xbb20e4c1b70392 0x198c07942ed8046 0x1f6a228c0cd10b2 0x118600884558c1e))) (q (q (w 0x24ba23bc2610fb1 0x20cc3f2822b0ade 0x1034077863b0c72 0x72427887d48457) (w 0x1f240c484af12d6 0x8840bb82d905de 0x1ee4066822a8393 0x16e4427886d0f3e)) (q (w 0x8ae0bb81ad0426 0x1f6c31d85ad1025 0x1ee40668011129a 0x21b43c787bf07fa) (w 0x144c12e880b0bce 0x5dc109822b0fa2 0x190a115c72f0b72 0x54c32142ef82ae)))) (q (q (q (w 0x12ac242839d0e2a 0x1efc21c8141094a 0x8c0e442ef85de 0x1f6c3cf8681137a) (w 0x288c2f2840d0f7e 0x8c423080110baa 0x1df43dc82130456 0x6b412881ab10da)) (q (w 0xa0c11286690c7e 0x5dc04c825d0f1e 0x17aa112c72f05de 0x129425589e70736) (w 0x1f6c21c815f0d02 0x1ee423080110f7e 0x1d0432181ad10da 0x2445104225844a))) (q (w 0x3bc11f800b117a 0x84c06685d308a2 0x37407180088457 0x11dc11287d881c7) (w 0x21b2112c7ab089e 0x1f6404081ad835a 0x463 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(2,1067478469435760787),(5,10330573015638421454853),(6,16979255381),(7,1324114369768120326),(8,2072663),(9,7969952820925856006277),(11,8560262142083443769477),(12,61662153550824910076723344),(13,139104395632814),(16,108312298430598),(18,1139534415682822360),(21,1842018978516606982),(23,139104396026069),(28,9076798002144061571207),(29,1035941177416278183),(30,1040449722094067847),(35,36573216159650315363590169),(36,6641530511650326749316),(37,4949482416688578056022604863799428),(43,8701445908877896846757420702285844),(44,72845344589573134576918664),(46,139103322185941),(47,1139544861982703820),(48,12953534641),(49,1013427028039835801),(50,1139543212245500108),(54,1085491220154278048),(56,1085491218744877209),(62,16107962560),(64,2072790),(68,100067639189659),(71,8523368653936024666265),(73,1824004580007124998),(74,1139543212245557454),(75,626455695291396896018006212752),(79,74357793388417197140459718),(81,1032477054859785773840901513245),(87,117111478493317),(88,76472970778817538450620616),(89,93091900341310668878880793),(90,287228385538451353318900047892),(91,117110136283270),(96,762659319474357768217977626628),(99,20106967047813607907055886804843634696),(103,1085498367181136048),(105,16107700345),(106,118207768879236),(108,139104395731117),(109,32705068995995045133466094500360215320259977846854),(112,126459139006569),(113,118208171532420),(115,118209782145156),(123,900803496478711893),(125,139102583947348),(126,76472970819351584565690561),(127,9335137985918171078813),(128,9335174023513430991036),(129,309521886043736398337828888605),(130,34730280319139297086324911542025560206),(131,1080990367828877417),(132,9335156015163040694444),(139,1004404982089474194),(141,102763306898245296610058265),(142,9076811512392852299977),(143,1139548161054351521),(153,626465669888815059372287918226),(158,68009715161149554038136982),(159,59487841446556514229839341388693282854),(162,1085491220154351821),(163,85772108210197),(164,1035953272043544681),(172,16980402364),(174,1581108),(176,11474257652804707852313),(183,881448370804924730888380129353),(190,7221260810945623479514783197593604),(191,1139538264443338925),(195,20106967047816327990348181952717291537),(199,1139529467276329148),(203,1044962122311327879),(204,8892393607403165769904),(206,1085494517682479280),(207,8892393615649570152624),(209,4422043195277604745055464609431692),(211,72544293960492768682025108),(214,136903627808933),(218,37479061866046405432614940),(225,85768417288277),(228,315820256128160667444640779417528157224980),(230,1067459227310989472),(234,1013428127551529120),(235,13909376490421583519782),(239,1648379043718479911),(240,108203214755541699262930991),(241,1085497268139057319),(243,869298093920936096),(245,1085491218744598681),(251,106115355779217),(253,1085469776657350801),(254,1139544862318141614),(255,16174760113),(256,1787959290313760772),(257,9335137994714264338609),(262,626470506219228780348556173457),(263,72544293960501566989910176),(264,74357830281905344559308966),(266,11363716799951167463444),(267,1139514613868953628),(268,1085491219751239825),(269,959366236768223379),(270,16980566252),(271,1139534415481471191),(273,841827035254919523731119710245),(274,90720380584020),(275,1499188),(277,255943102419675946595158794326134942697756023226368025),(278,2454463750953809545457633442578452),(279,20106967047813607907172984244184227860),(280,139102516453496),(282,107598678058758090038738980),(284,76473819383089774087209160),(285,15975344274331910160431),(288,53329803878425),(289,1139534415212937417),(291,344405636788809800441234967700703164907652),(294,84628054238689389224984581),(298,819741999438700567),(299,2679079),(303,10367592619970448998420),(308,1067476821644779680),(309,8458022326779689468425633375223844),(310,9003056068993060839629),(315,11363739315200122454036),(323,126457259958377),(326,51676131947704150962962931621399019540),(327,106115557081245),(330,81919253839896),(333,42041399441233758642840394191246385298),(335,9335115469570778382486),(337,139104395681973),(340,9076838540038265970854),(341,9335174029560744943764),(342,9076811516241478590662),(345,2361467001749538963486),(346,106115691282591),(348,9335083945472965648590),(349,9335151511562809467084),(353,15975731594894980325401),(354,2454463750953809558968432324673544),(356,93696104744499372399779865),(365,74357830281905344760963279),(368,1013431976446140573),(371,2454463747326441700742940275744788),(374,118761551339653),(377,113643491687329514818019353),(378,1031444175731146949),(379,6896781871368011104488712401494036),(380,9335065929424517562569),(385,59489605733910268203474826212166672452),(388,139103590269085),(389,84628386424209449414762518),(392,70126220951341722898980998),(397,1026935627428962436),(407,76473450484245892605419709),(410,7859258841836291530886),(411,9334921792243591536797),(412,73752924587181618950193358),(414,37783433354946639397535773),(417,810733705034899477),(421,37782178872765186451062813),(422,8449590689239293116622),(423,1013398437112578076),(429,626470506366942365417737789616),(432,16980295765),(437,102762974726248130400124947),(438,51509674068472335329081600336944316420),(442,1117002664724062233),(446,9335183040059608457388),(452,99135754568056224505602065),(453,812122821762932697843544301585),(454,16107700321),(462,123709689569425),(466,1139543212379906212),(469,8302007728900270465183),(475,344405636788809800139003512797045871231108),(479,9335137996364538552496),(481,881489776809394436016246915133),(482,2039860),(483,12544200349672429617172),(486,869291495843684413),(489,118761551593620),(493,3969995471396651779237712911663761358972231700),(495,972894631594852533),(496,12617996333166656798742),(497,16644571233),(499,9187577544128517972164),(504,74357239914028594649227399),(505,999917878962077846),(508,1013428127551529110),(511,8560320698775009566884),(512,3210116314929520066589),(515,6510288983),(516,1098998720098902212),(517,74357239927539943622721671),(541,1116958686137999445),(543,11437373172956055117849),(546,1085491219751510161),(547,70125999545369695016329352),(548,450641610097872093461587722260),(549,900803496478711895),(551,983092),(553,9334921800490532733085),(554,16912228417),(560,6510272577),(563,12885926009),(565,1581110),(568,8449563661043586605221),(569,1085498917339742412),(571,1253496),(574,1085491220153868433),(575,1499200),(586,1139543212782207150),(587,524312),(589,76473819441644816452649161),(600,162184811020387),(604,6896306497859711949325325142630420),(613,76473745654667421163258044),(614,1062977070777794724),(616,9261364533069014925476),(617,812120101089506725772310814737),(621,108203214755541699262603271),(624,1098995421161226261),(627,1071984270166769830),(629,118761551470739),(662,881448370989392170525762625604),(672,11363577184513824161817),(676,108203214796074095909396553),(689,8892402627796626940069),(693,999917329071923353),(696,139104396026044),(699,1139548158973976733),(705,129359564235807841105625138),(716,1130507972356915350),(718,118761551593493),(756,1139544861982556283),(768,16980476092),(771,16913399929),(781,213856219611140),(782,1085498367650930864),(783,84628054328757533280468999),(784,218254266122244),(785,9003096605238333579428),(787,224851335888900),(788,107598678076773038304157764),(789,36572293687334791498874900),(790,16106922049),(791,3547445),(792,124826092412252981700476978),(793,72846304040972138493558980),(794,39382618891470494255621747568169001028),(799,3514649),(800,3547417),(801,2039872),(803,10367615137968720093204),(807,3186983),(808,1139547610426384585),(809,3252519),(812,217707194990636),(813,20771540411556473721190558071649386516),(817,2531609),(821,8892362091552025682056),(822,3383607),(823,8892393620597171101872),(825,3547447),(826,9335137994716411928752),(830,2039832),(832,16107151425),(833,1139531116745236676),(834,11363577191111229612061),(838,70126220906306276918108296),(839,3514697),(842,217709342736460),(843,8892344070555641061533),(845,1139538264443166921),(847,3416405),(848,126456051982423),(850,2695449),(852,36573474445607390108893204),(856,9334903781686459678748),(857,16107700349),(858,93096623248321160916934676),(859,292180448775620523464566497305),(860,1040455223679312073),(865,299617156656059775173943246868),(866,3416421),(867,3481957),(870,3383655),(876,8892303535410215698568),(879,5132053817309163456364207484248262),(881,16644964449),(882,1139547611433074904),(887,9002984002601856114889),(888,1139534415213011077),(891,125357748035653),(892,100059920719903),(893,131956697145449),(894,102762421305909871135760404),(896,9335137999664684245200),(898,13872496536165005320245),(899,5756032705080064180249),(920,711654505246302225),(922,8892344075503443116185),(929,105565935476894),(933,7895918079571503816727),(939,9335137996365947863233),(943,2454389457624683023001919437324308),(944,11363739317949035880468),(956,136353804632183),(966,74357239914028594649227462),(987,2352987321590326626475598363672596),(990,9297884160865784561694),(1007,11400484168065083408392),(1009,11363577188362450542617),(1010,3383639),(1011,2547993),(1012,2393542229418190921537392270819348),(1014,125357748330601),(1018,11437512784544503603222),(1019,11437373172956055117855),(1020,1085497267669508272),(1021,93091568025196665124397081),(1023,11363649242107861958661),(1025,108203214782563847118823494),(1027,139104597270716),(1029,1121531562716569813),(1030,1121530463137759433),(1031,2548021),(1034,1040449725718405270),(1035,1013428127148531847),(1036,972894631259349140),(1038,11363577185613537116185),(1040,84122639433780),(1041,3320765255823988736044),(1042,139104999874748),(1043,139104999710901),(1044,3088693),(1045,1098997070764351636),(1046,2039862),(1048,1139529467276443796),(1049,3416373),(1050,139104395829436),(1051,9076811514592278274246),(1053,217903139613466041255649902612),(1054,3514709),(1059,131407076188334),(1060,8892402627796627202245),(1061,16980476083),(1063,9187586568371679437001),(1064,84629271876933285769805832),(1065,7822320290747717984280),(1068,11363716799950899028004),(1069,16107118657),(1072,972895730301067411),(1073,76473634987712128990462130),(1074,8412616123095850721344),(1075,1121531562716602584),(1076,299617156656046268773577433113),(1077,76171219038349435975893196),(1078,136904768676053),(1081,127008962543797),(1082,869299194305052705),(1083,76171219038349435975631020),(1084,8412616117598292582454),(1085,9335137996365948010660),(1086,1581080),(1087,983104),(1088,6896583826352857004366684597256212),(1089,1013428677173125280),(1091,8892344072205848141984),(1092,1013430327178879136),(1093,9076811516241478590614),(1094,126034243319974085320417305),(1095,1139548160853319868),(1096,8302021240249378193558),(1097,8892402627797768069296),(1099,13208413748962578186278),(1102,5132046386948807711423298992128176),(1103,139101174472878),(1104,9076870068535266418886),(1106,1080989268317249641),(1107,8412616117600708796470),(1108,16912425025),(1109,12618117933655130808342),(1110,138553766912117),(1111,1085491220154351823),(1116,3136320334185749331972),(1117,227807566732794247322431307796),(1118,846844681869239042170750574599),(1120,1139531116677685405),(1121,8412584580857035210768),(1122,9003096605238333579460),(1123,11437512784544503373843),(1124,102762089264516541343498245),(1125,1139544862317985949),(1127,8892375592454497632431),(1128,93696104730988573316341785),(1129,84628054328779523714351121),(1130,9002984002601856040981),(1131,37480832969667857997201445),(1132,7121289985950399856799),(1133,2454463750953809617551515592458276),(1135,2454463750953809558968432324689928),(1136,7121289985950398791696),(1137,107598678076773038438522948),(1138,37480832969669508069965868),(1140,4888645092304779284478619689754820),(1141,881448370657337264750505599044),(1142,1098996520874180756),(1143,72846340826363998915141768),(1146,93696104699460626340372505),(1147,7969961829224622252167),(1148,102762974726249779869425732),(1149,72846304000439192561197192),(1150,110510717608068),(1151,1013431975908991133),(1154,136903627808916),(1155,74357461274957479163379847),(1156,981902929958609095),(1157,12214804599),(1158,574473094970082798742581878982),(1159,73752444949314404689027219),(1160,65289669010057028514799751),(1161,8523395679932774531204),(1163,93696104744499372198453273),(1164,1067478469435760772),(1165,93696104915636158038458375),(1166,981886983952621719),(1168,1035950524204638342),(1169,139105000104165),(1170,4990042280206309504225034221305990),(1171,75264118746180302954217619),(1174,9076770979996407218326),(1176,103366958029716727928528918),(1177,125908511531209),(1178,1031448024021876937),(1179,8892393620598513279152),(1180,102762421346446116274118676),(1184,103366404595866019574505497),(1185,3088695),(1186,1098997070630109317),(1187,1121515068766961797),(1190,84628386437726844896854036),(1191,12544222866020157857817),(1192,1085491220154343625),(1193,972894630990553221),(1194,67103352950442793689596052),(1197,1013428677843878047),(1198,93091568137790504300855325),(1199,8523368657784919343254),(1200,139104060186781),(1204,1139534415213011092),(1205,257522057164172478927826354196),(1206,9076770979996205965462),(1207,1121518367436087446),(1208,93696104730988573517668377),(1209,1121530463204991192),(1211,1121530463808970968),(1212,1013431975909269661),(1213,1080994217999245484),(1214,93091900179186579986096153),(1215,1139547610493419735),(1216,1121530463204942039),(1218,1013431976445862045),(1220,9335137999112780685444),(1221,11363757332347545362452),(1222,9335025395928628043977),(1223,1139528917520589001),(1224,1130525566757953671),(1226,1085497268139327681),(1228,1098997070629601427),(1231,1139534415481462938),(1233,1085491219751608480),(1241,70126147119328882568274118),(1244,1139528917520392345),(1245,9076798003793396162710),(1246,72846340934460285912645768),(1247,7932955736241568268438),(1248,1139529467276443844),(1249,586853704731496090487578239174),(1250,84628017489329076144701465),(1251,591805464962424588981524570308),(1252,589329584920792349826102902918),(1256,123709689569481),(1258,13872496543862660726837),(1261,2454463750953809558968432324689940),(1262,881448370657337264749968695332),(1263,84628054130599149541924872),(1265,131957302001805),(1266,1130537661184376980),(1267,123709555335328),(1269,1013427028107010208),(1270,1085491219550249120),(1271,8892393620598848618670),(1272,954875284611965093),(1273,9335137996365679403184),(1274,1139543210634780829),(1275,123709488226505),(1276,1837521980522930254),(1279,139101979844796),(1285,1085491220154327241),(1286,16912425057),(1287,16107118689),(1289,1139534415213011140),(1290,8523409190731656716435),(1294,124808865546388),(1296,3763342978061292322820),(1299,16107962433),(1301,1117009261793714201),(1302,15436030071),(1304,954848886466486293),(1306,549710667369995835210221011076),(1307,864795044384989340),(1309,84628054382816122173046792),(1311,93392766430894901254365206),(1313,11363464594522200317977),(1316,8892344070555641102472),(1318,128452648465125391567962180),(1319,126033652970117782307250201),(1320,539798683504848137910104522892),(1322,84628054247696588479823891),(1325,16980475965),(1327,1253440),(1331,6715425574331791884309),(1336,1085491218744918169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2712254,get4 s2712254 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2712254 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1be442c880f0fed 0x6b412887b90efa 0x16b412e878f050a 0x1f640bb82310fb6) (w 0x1eac22782250ea6 0x9dc0628a3e835b 0x108423582258132 0x90a118c75302ee)) (q (w 0x1f42121c3b5131a 0x26f447d80230392 0x90c30385270742 0x1ee43cf80ed007e) (w 0xff420784230c7e 0x9dc06282250cd2 0x1efc124877d0426 0x2640bb87530462))) (q (q (w 0xa1c25981968393 0x241c516419789de 0x120c19c42318b8e 0x90e2e083b5090e) (w 0x65e0cb81850011 0x22a2177c9330f55 0xce63c780d30ae2 0x182437185710fb5)) (q (w 0xe4451a444f8bc2 0x2e40248607000e 0x128c263816d0c02 0x109412183d1094a) (w 0xed419c844f0f7e 0x28d219cc01f0b82 0x12400383f306e6 0x129425181210172)))) (q (q (q (w 0xcba228c4250486 0x1f6c29880950a36 0x1efc1f186090dc6 0x7c19c85e108a2) (w 0xbbc0d687ab0306 0xb9c125878e8673 0x15ac12187bf083a 0x92e1da842b0462)) (q (w 0x1e3c06989231151 0x90c4c884a502e2 0x1bb4382841d0f7e 0x92c3be82771066) (w 0x2b40cb80090e82 0x10ac05380d51042 0x1eac046801f0672 0xbbc3cf81ad02ee))) (q (q (w 0x2b630487be803f 0x7c3d585c11055 0x113c1978094832f 0x90e2f083e30dc6) (w 0xa743b48a430e81 0x1f6a125c27b052e 0x6b426386090486 0x1eac0cb84250f7e)) (q (w 0x10401680f28487 0x7c2e088ec805b 0x1b8a00fc7ab0486 0x1efc0d685e10a36) (w 0x1eac00f8197084a 0x176c18b878c803f 0xed42418954832f 0x4a40b684668487))))) (q (q (q (q (w 0x22e004808b0226 0x1df2089c42313a9 0x44c397824f10b2 0x1b2c362862f0dda) (w 0x12bc3a084c10516 0xc6408b87d1024e 0x1fb404580070462 0x7441ab82e90f3e)) (q (w 0xdec24481b9039e 0xfdc1fa87690312 0x5dc2c2858d0b8a 0x8c16c87c90b4a) (w 0x90c1da88310fb6 0x2832045c3b507aa 0x22c3df83d50b7a 0x29443a0408b876a))) (q (q (w 0x62411281b9039e 0x17141a983650ed2 0x1e7c1ea82fd0846 0x45e3a9802302ee) (w 0x1efc3a084210449 0x247408e81270463 0x39c3be817706ae 0x38c3a980d50e5e)) (q (w 0xe400442438046 0x8c201cc08708b2 0xe422e81270906 0x6e40e781d10486) (w 0x161c2e287690312 0xba43a981770b0a 0x1df406a872f022e 0xed401180e301ce)))) (q (q (q (w 0xe61da808b07aa 0x143c03a81ed0aa5 0x1e3c27684e9040e 0x23d448b87d10316) (w 0x1c542bf84ad095e 0x1b1401f80450982 0x1bd437688df0ce6 0x242c3a985e30296)) (q (w 0x38c1f683eb0efa 0xb642d280bb01ce 0x1ec004408b87fa 0xb40ee83191442) (w 0x23d446883fb0016 0x1d4c247814b018a 0x2e3e885db0f7e 0x4c40b1821b04c5))) (q (q (w 0x1f54105807500f2 0xcb4195803f070e 0x1cbc1c487150602 0x1d409a807880f7) (w 0x6a4105809e80f3 0x6bc0d084e8822f 0x1ec1fd811700f2 0x176c005803d0012)) (q (w 0x12b425787150fa2 0x1a3c26083890afe 0x1bcc33986410d8a 0x17342f186f50dda) (w 0xed42f08177046e 0x1cbc01182d90b4a 0x12bc46d400b8f7e 0xf62d287d1145a)))))) (q (q (q (q (q (w 0x1e62f0824907c5 0x1ee4df82490579 0x22c00580790ef9 0xd441a9836506be) (w 0x1e7c3f682fd0f7e 0x10ac21384250e5e 0x1f240bb803907fa 0x65403d400b8046)) (q (w 0x6dc0dc82250efa 0x1da40c4872f0e82 0x2dc05380a90106 0x176c1fb83190012) (w 0xf3c01183b502ee 0xf201cc7530016 0x5dc01c803d81c2 0x242201cc2d90f92))) (q (q (w 0x1e7c3df82e90906 0x1cba03dc4230842 0xfdc1fa807b049e 0x2c1e783b50bbe) (w 0x22e0d6801f0f56 0x2de1fc889106ad 0x1e7c3df82e9062a 0x2ac21184210012)) (q (w 0xf3c0118769052a 0x1eac0d6801f0016 0x22c25784488157 0xb643e481770fa2) (w 0x6b400f800b011a 0x1cba045c0ab0f56 0xc6403d8009014e 0xed42ed891307ee)))) (q (q (q (w 0x384045407b879e 0x8c01c807b80f6 0x1eac0d6801f0016 0xf601e87c88073) (w 0xd7c507850f1329 0x205450a82fd0f7e 0x2a045c2d9007a 0x8c3d5801f00f6)) (q (w 0x22c1f1407b835a 0x122418c87bf0012 0x205448983f71232 0xe403d803d0bb6) (w 0xb641da85e102ee 0x7c00583cf0046 0x25aa01cc7ab035a 0x23d40c884f3095e))) (q (q (w 0x6fc32c866d0ca6 0x62415782b10cc2 0x88431582770426 0x8cc3b4403d82ee) (w 0x1d4c0048027007a 0x1fc3be890b0e5e 0x2ec07380d501c6 0x8c005808d0072)) (q (w 0x1f240d687ab05b2 0x1fc50e400b803e 0xcc0d080090552 0x20541898345002a) (w 0x1fb407084270bb6 0x1674162402389de 0x242c3df842102aa 0xe619f88610742))))) (q (q (q (q (w 0xf60db88470ac5 0xf40c485c5121d 0x2401c83130676 0x14c026872f0e2a) (w 0xed401f801500aa 0x149c01187c90b4a 0xd5c3418a0c802b 0x26f418783990f7e)) (q (w 0x149c00a83450692 0x1eac0d6801f0016 0x284c37187be802b 0x178400a80398c0e) (w 0x563d581ad0016 0x235201cc5e10071 0x1143b482c50b8a 0x1d0438a84230392))) (q (q (w 0x59c0b681730e5e 0xd5a01ec14102e2 0xf444389a31112 0x182c304878f0f7e) (w 0x1e7c01c85a5076a 0x1f240058023002a 0xe63d581ad003e 0x9243be827702b9)) (q (w 0x1bd4317808d02ee 0x8c3e485a50bc6 0x1eac0d6801f0016 0xf5c3df841d07c6) (w 0xe43ed85bd1426 0x543cf83b50bc2 0x563d581ad0016 0x1e3a01cc3b51381)))) (q (q (q (w 0x92401c803d9152 0x6b400580151216 0x1e448540158f56 0x1efa01cc4250f7e) (w 0x6b400a842500f2 0xa9c3fa40798f56 0x1ee0a0824105ae 0x19cc03d84e101dd)) (q (w 0x92c2de82090c82 0x5dc2f186f50c5e 0x1da404c827680f7 0x1d4c07f82530e82) (w 0xf8c3ed807b018a 0x1e43be86090dc6 0xe42f186f50c5e 0x10ac212872f0f7e))) (q (q (w 0x17840bb801507fa 0x8c3e485a5076a 0x1eac0d6801f0016 0x1d0434b80ac8017) (w 0x5600887db0516 0x18243df843705d9 0x1efa00fc0110fb6 0x6240e986090ff2)) (q (w 0x1fb437d8209003e 0xb200fc0110fb6 0x54510879f10ea 0x9ec144827f06da) (w 0xa9c0ee8091013a 0x10fc11f827710b2 0x172c33986410c5e 0x103c00887db0b46))))))) (q (q (q (q (q (q (w 0x561048213019a 0x159c30e83a700b5 0x48c13981bd0a9e 0xa9c315808d0252) (w 0xa2c3a0816d05ae 0x27242b3402384f6 0xa3c013854f005b 0x24404e87411442)) (q (w 0x2502013c18b0132 0x10c1928a210766 0xb5c01380f1117a 0xa9c0ee822b0282) (w 0x19b431f843f047e 0x8c42c86610cd2 0x1e7c14384fb0966 0x443ed85a30b96))) (q (q (w 0x13bc10980cd081e 0x8c0d5866a8047 0x5435786090f7e 0x443ed81770412) (w 0x7c3038181030a 0xf8200ac7690022 0x22f401888df025a 0x9fc159836d1442)) (q (w 0x774048809d0512 0x10fc11f827710b2 0x1bac339862f0fca 0x84c00a89d50dea) (w 0x172c0bb82530ed2 0x1eac00887db0b46 0x1ee406682c1081e 0x6b4124877d0016)))) (q (q (q (w 0x2c3dc8011007a 0x444544015835a 0x297c0d6800b0f72 0x91a005c0150e5e) (w 0x21b42928513124e 0x91200ac6f104c6 0x1c0358075034a 0x28dc0ba81cb0e86)) (q (w 0x17bc09082a50266 0x17ec300884b0956 0x1bc448c88310b7a 0x2c41b2835f06a2) (w 0x177c1fa84891426 0x561da80fd002a 0x1b1452783c30795 0x231200fc5b30d3e))) (q (q (w 0x8e2dd83a508e2 0x1f62013c4831375 0xc4c31940398c16 0x1ae246875280b7) (w 0x105403cc67d0fb1 0x9841f1407b8826 0x21b43ec408b84b6 0x149c045872f0842)) (q (w 0x1ec3d584070f72 0x107420f807880f7 0x40a03cc07b0f3e 0xcf203dc57b0b02) (w 0x106c03d834b0af2 0x10cc291897e80f7 0x24628d85688117 0x14744d940ab8a66))))) (q (q (q (q (w 0x3562dc8408815b 0x2e2073c39f077d 0x268c1ab40f18006 0x12208bc8870207) (w 0x5415583b70152 0x222a00ac42f0de2 0xb5a072c5df01ca 0x153c43b4131851e)) (q (w 0x80a099c28f0532 0x167a09ac1f9113e 0x1fc04183f508ae 0x58e2ed82da8107) (w 0x246a0c2c5db1141 0x14140b1418989b6 0x64618c895e82c7 0x3c20cac1c10985))) (q (q (w 0x8422e40f1800e 0x161c22e402187a2 0x6962dc83e68343 0x5fe259850902fd) (w 0x6a600e836505f5 0x18820d5ca2b0e41 0x25aa05ec0bd0186 0x181c3ec40c38afa)) (q (w 0x6be1dd8862835b 0x1ed422584230f25 0x95c00741bf86ea 0x2644ef41c1861a) (w 0x225c0ef88028393 0x3c11f41cb8b92 0xec437e400f847a 0x1924325861b0126)))) (q (q (q (w 0x10ea049c0410086 0x16d44bb41cf8b4e 0x39624480e483a3 0x213a0dfc0eb037d) (w 0x10dc37741d38b72 0x7e61dd840a83bf 0x16a056c43d0159 0x16bc0b7405b885a)) (q (w 0x80e2d382f282df 0xdf2103c5af13b9 0xc40e0421b8b1e 0x70620d8a3a8063) (w 0x8a112c5950935 0xb7413540238a62 0x8b62d3822c8457 0x4120c4c5d10311))) (q (q (w 0x108c0c3410586f2 0x8c6202828c830f 0x36a00fc0a1003d 0x13ec3ba40db8a4e) (w 0x3430342338eda 0x22ac1b780308483 0x2843b340319282 0x1aac01842438e5a)) (q (w 0xc60668403075a 0x1a7c3f185f50791 0x8fc11e80311066 0x172c05082130462) (w 0x100c1d685e1039e 0x94c01e4031819a 0x1c401e4245801a 0x91e120800d0e5e)))))) (q (q (q (q (q (w 0x1da43ed80310ef9 0xe423f4031801a 0xc400687db0073 0x135425b83210bc2) (w 0x1cd2018c247048a 0x121447f424582e2 0x2842fa86a88497 0x25e43b48475008e)) (q (w 0x1f6c12083a104a6 0x51c32d4257801a 0x22a43c782570e82 0xeb42f081cf01d6) (w 0x34400687db0806 0x1c423340d18efa 0x1f6c12080d10e5e 0x2cc0ae4071801a))) (q (q (w 0x1a9c0a7862f0f1e 0x334237811b0f6e 0x92c3978741028e 0xeb42f081cf03d6) (w 0x1f6c12083a10806 0x1df40388753001a 0x34454847e80e3 0x1f6a038c07101a3)) (q (w 0x634159411b801a 0x1aa421f823f025a 0x17d414482310f6e 0x1da410980470142) (w 0x1f443c780cd04a6 0x172c397860b0efa 0x100c1d685e1039e 0x34408d8031096e)))) (q (q (q (w 0x4b6122878e81a3 0x7ae175853311d1 0x7ac538837b06ad 0x13bc1ee860b025a) (w 0xc412083a10002 0x344221811b00e2 0x1c600080e10063 0x3462a281b70aa9)) (q (w 0x73208dc84910d5 0x92c0b68249057e 0x1ec0ae412d8372 0x15140968741039b) (w 0x15a429587db08e6 0x1f6a096c54f0412 0xb5a0e6c00d039a 0x5b4099812504e6))) (q (q (w 0xd9c0de81cd0e82 0x14ac2a7812d0a76 0x341048569019e 0x9041d0800109de) (w 0xf403882470062 0x60c0254031801a 0x12e25985c310e6 0x343ed80390ef9)) (q (w 0xf3421f40398bc2 0x33402380a10462 0x8240b6825b0e5e 0x73c00685cb007a) (w 0x10043a082410bc2 0xe410980310f3e 0xf040258769096e 0xc018800109de))))) (q (q (q (q (w 0xe601880010fda 0x12e01887ed0001 0x34038c8a9092d 0x19040508850824b) (w 0x94c357877d0ed2 0xc1c02083e50622 0xf74454878f0f3e 0x100c1d6800d0b96)) (q (w 0x32c259800109de 0x12c01c8031024a 0x3c25885828197 0x84c11880570be6) (w 0x1da406680a1008e 0x1e7c18882530efa 0x172c1ee88a90f1e 0xeb42f081cf001a))) (q (q (w 0x1354018800109de 0x12c25984b70072 0x1f6c00680710196 0x40188287001a) (w 0xc610488a48003 0x58c35c82eb06ad 0x324015403980b6 0x2952023c0f501e6)) (q (w 0x10c02086270056 0xa2c3fd402b808e 0x99411e40418b5a 0x1344447404784ce) (w 0x178a025c5bb0a62 0x266202bc5a7082e 0x145c4c040718152 0x3ce1ce84aa8197)))) (q (q (q (w 0x26542b083770129 0x8240a484ef0a62 0xdfc0684095820e 0x2b40d8886b0ff2) (w 0xe8421c89771492 0x202c2c985b903be 0x148c4c040ad8a4a 0x49605086fc81a3)) (q (w 0x7ba096c5251301 0x14140cd84e7006e 0x58e10281fa806f 0x32a0afc15f0955) (w 0x170431140cb8b6e 0x24c2be817c8307 0x53c07a86fd0086 0x2ae1cd80aa8127))) (q (q (w 0x19d20bec0c90c3d 0x75c382419b826a 0x16f44f28576839b 0x75e14b8768839f) (w 0x7ae0fc83f106ad 0xbf20fdc4251111 0x16e41ea83d9087a 0x64606b8190840b)) (q (w 0xad415b853513dd 0xb440994231859e 0x10433181c88267 0x11c0ee81b48483) (w 0x1eaa023c23f047a 0x2422000c7b90002 0x10b406f8861004e 0x120c4a840df8bbe)))))))) (q (q (q (q (q (q (q (w 0x77621b8818836b 0x9e41ec80050345 0x49c2c3859708b6 0x49e00887ae800b) (w 0x5fe0bf821b1245 0xf2a0d1c42f043d 0x16c453388790832 0x86e3b687730ed2)) (q (w 0x16d411ec60d0fb5 0x21e4314821a848b 0x86e3b987690b62 0x2612122c24512e5) (w 0x18fc4e242478912 0x2d43f18669058e 0xa14130872f0142 0x16ac416825d0f1e))) (q (q (w 0x1ee43b4800d0fb6 0x9143c7424b84b2 0x144c125842f04ba 0x91412e807c848b) (w 0x64c10842458aae 0x1d04465815904a7 0xd5a12bc27b0506 0x39c3a983691182)) (q (w 0x3144fc87410416 0xac49c894f0e2a 0x18ec41e88d3129a 0x95c3f1888d0cd2) (w 0x16d40bf87c90dee 0x28430781570fb6 0x1044289824b0baa 0x9143ea825d0f1e)))) (q (q (q (w 0x5fe33e882d0f3e 0x11bc10c816b0e81 0x20f446983c70e2a 0x1f8c44686690c76) (w 0x1e3c0508419050a 0x1bdc39781d10fb6 0x984217825d0f92 0x1f540bf87bf0196)) (q (w 0x1e7c125882d048a 0x16d422a416b878a 0x10cc12e880d0f1e 0x3b20bfc24b02d6) (w 0x54c31f8753018a 0x2438a8669142a 0x13402987e30142 0xd1c142872f007e))) (q (q (w 0x1e3c3ed808f002e 0x1ae412e865113a2 0x9643b4817f0f7e 0xc4c2198511105a) (w 0xf42047c24b02d6 0x5ae2dc83b50852 0x202c0bfc4610f7d 0x1ee412e878f0baa)) (q (w 0x23c3d5850b10da 0x144c405807c83a3 0x97404787ab0baa 0x274400b407d83a2) (w 0x23e066874a802f 0x1e420e8c6810fb5 0x1e0a122c415083e 0x1e12125c785085e))))) (q (q (q (q (w 0x198c3ff4257944e 0x20ea126c043049a 0x932061c17b0186 0x5cc079409d813a) (w 0x9360b3895a81e7 0x98e07786631315 0x99604c87df0081 0x98a133c14304c5)) (q (w 0x33414280b5058e 0x343ed85b30142 0x974359400d880a 0x1f8c33e40b58fb6) (w 0x1d4c24487b884d7 0x203c1098917001a 0x1f43e885d104d6 0x179c2eb808084d7))) (q (q (w 0x16d43cf85290882 0x122c2aa4279816a 0x14c0d88175019e 0x3c451b89211492) (w 0xf542ff89ed0242 0x26f429b82fe819f 0xc02685fb1246 0x33c36f837b063e)) (q (w 0x179c2c785910b26 0x98403e85b512fe 0xe22082590a4a 0x9843be826b0e5d) (w 0x9643b4828504a2 0x9e412e80030fb6 0x151449b40cf8f56 0x211c0dbc1e5036e)))) (q (q (q (w 0x9ae1d0890d10d6 0x33e12e80cf0f1d 0x159c08d81b11379 0x6dc2aa411b8742) (w 0x77c026866b0236 0x2b42c9892106f6 0x33c2dc81d310da 0x149403e84410006)) (q (w 0xe3cf827904ba 0x1e3c33e800d0789 0x68c0e840ad84ba 0x3543d580ad0f72) (w 0x14a44de834913a2 0x1e7c12e878f0882 0x27441998836819f 0x35622085d70946))) (q (q (w 0x354056c0ad0f71 0x33c3cf80030f56 0x35622084a2819f 0x11044e8802503a1) (w 0xc0678a0b01aa 0x963cf825d0f1e 0x1d4c07687e7122d 0x2ec07180a10426)) (q (w 0x9641de83f50ed2 0x1f43e885d10bae 0xfc2208003015a 0x54c028804d0012) (w 0x19f401280530e2a 0x2b63cf825d0f1e 0x2ec066896f0f71 0x16c449a87c8819f)))))) (q (q (q (q (q (w 0x3b431d88330452 0x1d041418099019e 0x9643b4821300e2 0x2b43d585b90772) (w 0x13438a800902a6 0x9401f805100a6 0x1e3c33e84410006 0xe416879f04ba)) (q (w 0x20da012c14f0e0d 0x4242ff404d8bae 0xd4c15d40ad8c02 0xb940bd896a819f) (w 0x4262e6822e81ab 0x150208dc42d0955 0x18bc2bf857d0972 0x284376869f0dea))) (q (q (w 0x6c624388ae8347 0x1da205cc2210171 0xa4c3b441b78b7e 0x8be150876883a7) (w 0x1da2044c2210111 0x209c3b4425989d6 0xa364dc876884f3 0x28da149c3350ed1)) (q (w 0x8841a142958442 0xa661518768852f 0x12200dc01b0ed1 0xf7c3b440498442) (w 0x5611080148543 0x3c2121c2210485 0x88410d40f18442 0x886109895c8437)))) (q (q (q (w 0x1a320e4c0450391 0x24cc3e442a3885a 0x4c41b89d0854b 0x22a43ec42a9885a) (w 0x263c174878f034a 0x37e12483b501be 0x1e3c305898f0fb5 0xba40d287d90492)) (q (w 0x5d425242ab876a 0xd5c24184a30746 0x10b40728953015e 0x9241da85df023a) (w 0xed447b80090556 0x1f4206fc0df085a 0x3964fb83570d72 0x1fc1a080330011))) (q (q (w 0x1f4440a83130552 0xba40ee81df0b0a 0xed421680e5072e 0xc54488892c81cb) (w 0x6944c781ac8553 0x36a155c2e9076a 0x198433386cd0d8e 0x1f6c39787410166)) (q (w 0x36e3be84f30b92 0x2bc157c0a70011 0x254c05480088563 0x77c2c282a903ba) (w 0x10b41cb82e9076a 0x24b400980488577 0x4c18080da8027 0x1684150898f01be))))) (q (q (q (q (w 0xaa415882ab054a 0xba41da81df0b0a 0x3940ee842d072e 0xed40d287d90576) (w 0x6841ab401385d2 0x222c024812f128a 0x4c1da842d023a 0xfe4010835681b7)) (q (w 0x16142c789450092 0x8600983b5085a 0xfda06dc0db0949 0x7ac07480271212) (w 0x10b405b4027885a 0x180c0d640b7862a 0x4440dc826f12f6 0x11744fb835681cb))) (q (q (w 0x2dc1f78a0b01ca 0x175c4a283d10012 0x10b401385850b1e 0x4c06f8933076a) (w 0x120c01089ba804f 0x96403f83f906ae 0x1e009842d000e 0x10b42c289450011)) (q (w 0x1c0138817076a 0xed440b82928043 0x8406d8489055a 0x10b400380270912) (w 0x860f58008800f 0x29c00480d7016d 0x34a013c013015e 0x2dc1f787d905c2)))) (q (q (q (w 0x9c00385d70026 0x2dc1f78a0b085a 0x10b44a980090026 0x8401380070152) (w 0x9c00389530152 0x1e00983b5085a 0x7ac1e982f10011 0xed400383d50b0a)) (q (w 0x1172010c42d0026 0xd5c24189bb010e 0x16142c3811d0042 0x10b4009800707aa) (w 0xe841d54007876a 0xef414d4013885a 0x10b412d819707f2 0x9e109823e8043))) (q (q (w 0x180437889891425 0x97c077407f800e 0x20cc34f82f6810f 0x82405540a78b66) (w 0x2ae45c81248153 0x1dc2057ca0d0f7d 0x98a047c255011e 0x443da40b7819a)) (q (w 0x36e05088d281af 0x10bc02681f90639 0x13603e83550bae 0x8aa06fc1c70329) (w 0x1802072c69f0446 0x26c04940e9845e 0x20a413b40938b5e 0x19cc023409b8e0a))))))) (q (q (q (q (q (q (w 0x42436186f50286 0x84c06287050136 0x824189889c8223 0x1f6400384ef01c2) (w 0xd5a092c19b0116 0x10b410f81d51106 0x5b40a380ee825f 0x1bd4320812f0282)) (q (w 0x106c06281250406 0x1f643a9890b0f56 0x22c00380eb046e 0x13dc08440138026) (w 0x1f62092c41b0b4e 0x50419081250006 0x1c3d5816d028e 0x1a6c37d400381d6))) (q (q (w 0x106c2d3810909de 0x1f401087d906ae 0x5b40a380030fa2 0x1d4c3d5812f0282) (w 0x4c3ea89d10756 0x8dc003842d043e 0xe43e808101d6 0x14dc49b82d513fd)) (q (w 0x7ba009c50d00b6 0x19b411f818b03e6 0x3bc3f48639054e 0x17bc3bc81bf037a) (w 0x18042ff81010a7e 0xdfc04782d30043 0xc11b84870702 0x59c0a085bd0426)))) (q (q (q (w 0x8dc010405b93ce 0xb4c2de82130006 0x59c0a08237011e 0x3ae02483f28043) (w 0xddc1b980210de2 0x18c02d84a306f2 0x8604689e702da 0x2c402dc597023d)) (q (w 0x16f41a880030042 0x16c1ea402193ce 0x1742de89e70042 0xf541b980ea8043) (w 0xed421282e10946 0x4439184870de2 0x862de80630042 0x1c5c14b83db0441))) (q (q (w 0x9743ec405b85ba 0x4ec06e811480bb 0xa4444f8069027a 0x121c1aa82d708a6) (w 0x8601087aa80c7 0xadc19b80610209 0xc24253853f0376 0x184031406992c2)) (q (w 0x17fc29f85ef056a 0x140c361827b0c02 0xd8421185cd0426 0x21f401080a100ba) (w 0x61408340618b76 0x1140a682c509de 0xe4c1bb83730e26 0x108c03684a70e7e))))) (q (q (q (q (w 0xc0348061090e 0x21f405085a90b9a 0x1740108361090e 0xe443ab40618ea6) (w 0xb143a784ef00c7 0x59c3848045030e 0x1734030814102e6 0x28402e84230b52)) (q (w 0x2aa030c87d0042 0x68c0bd80e511d6 0x1bb4362869f05ba 0x19040be87c900d3) (w 0x80c361809b0dea 0x108c2d485cd0426 0xda443e80610142 0x224a036c05d0042))) (q (q (w 0x52445280310a9a 0x18403680ab89de 0x1f52030c05d0006 0x13bc28180ab00c6) (w 0x184088805d0006 0x17c421180210142 0x16a42e6887d0582 0x86001879f00ba)) (q (w 0x27ca030c0030f3d 0xd341ab88a50062 0xc61da8425043e 0xb4c25583e9094d) (w 0x9b429e8601013e 0x18e2ed84b30b76 0x1b64cf8089035d 0x176c036806306ad)))) (q (q (q (w 0x41c2dd80638966 0x840018237114a 0x8c3f6406d89de 0x13bc10489f30006) (w 0x1940a4402380da 0x1b410489f30046 0x20427780210006 0x49c01787b28047)) (q (w 0x140c01180310022 0x13bc01080030a02 0x1343ec402380c2 0xc010802306ae) (w 0xbe277820913e6 0x1f4c27c80630f99 0x18401184ef046e 0xc62dd802f0042))) (q (q (w 0x1f4c01884ff0f89 0x8c030802f04ba 0xc612e80d6805f 0x4b2011c023005e) (w 0xc43ec802f8b6a 0x178420b81aa80c3 0x18c07b879080c7 0x28c414b872080c7)) (q (w 0x27d4300827b0ec2 0x178c37a862f0a6e 0x16a42e6800300c6 0x12fa032c0610046) (w 0x1d1c3a682dd0346 0x1b608886ed0d8a 0x17c430085710a56 0x9ec05080030582)))))) (q (q (q (q (q (w 0x178c37a862f0fc6 0x18401185a90b9a 0x129c2ae88d88113 0x59c24480d90c02) (w 0x18bc3f1827b0112 0x16a42e685e30dea 0x1c9a044c0610046 0x5bc2c281e70422)) (q (w 0x5642ff855b037a 0xa744bc810b0a56 0x1c9402d816d12c2 0x267c2f680d91246) (w 0x22438f83570906 0x1bd431780210006 0x178c37686c50d3e 0x18401185a90b9a))) (q (q (w 0x18c03287ab06c2 0x18612d80610006 0x1094032c1fb0205 0x443dc807f05a6) (w 0x1e7a030c02100c2 0x9ec39786c30846 0x87c046835713fe 0x284c1da84251062)) (q (w 0x8c01082130006 0xc601880810b9a 0x109410f82b901f9 0xc601080030062) (w 0x1cc01a804f0011 0x83c09b813907f6 0x43c0fb83bb13c6 0x88438b404f821a)))) (q (q (q (w 0x1bf2039c27b053a 0x15f40b681a7011a 0x1c9416e805b097e 0x1804295853d00b7) (w 0x1bb4362869f00c2 0x18bc39080730e3e 0xc403185e30dea 0x16a401185cd0006)) (q (w 0x14ac29f805a8113 0xd5c2f68601015a 0x1c7c39080730112 0x1bd431780610042) (w 0x178c37686c50d3e 0x1734001803100c6 0x1f2202dc0230b52 0x14ac25f80738a7a))) (q (q (w 0x18bc3f1827b0c02 0x2841e5857d0dea 0x178c37686c50d3e 0x22601185a90b9a) (w 0x1d3438888c3009d 0x16143e181110716 0x17b405685ff0a7e 0x2241ab8483133e)) (q (w 0x15f4300852b097e 0x8416085f10796 0x1bb4362869f00c2 0x1f8c13d86f30d1e) (w 0x1bd402d80a10c5e 0xc01880630bc6 0x17401185a90b9a 0x13e02783a88113))))) (q (q (q (q (w 0x4443a68167094e 0x2b42ff853f0b0a 0x120c4cf85ed0c02 0x8416085f106ae) (w 0x1f8c13d80a100c2 0x178c37a862f00b6 0x1734001803100c6 0x27e02e80230b52)) (q (w 0x9ec04f80730c01 0x1bd4317805b0fc6 0xc01880630bc6 0x17401185a90b9a) (w 0x27e134860080e7 0x18042538585009d 0x27c1ab899f019e 0x1b2027c1670912))) (q (q (w 0x17342f184b70142 0x2243a3406d8b52 0x13c03684bd0222 0x1f8c13d8073096e) (w 0xb042f880a1103a 0x1bd431780610042 0xc01880630bc6 0x16c01185a90b9a)) (q (w 0xe01887ab00ba 0xc400180fb06c2 0x1a2001c15d04b6 0xb74446881d0606) (w 0x1bcc347862f0dda 0x12bc37a86730312 0x8637586cd0426 0x63c2ff89ff0471)))) (q (q (q (w 0x13d40b740238b7a 0x2fc064861a8063 0x704014800e809f 0x1924327804f004e) (w 0x21a007c5cd0182 0x44a014c5b30142 0x39a02dc9711286 0x14944bf40618a1e)) (q (w 0x1b6292886c80d3 0x214a039c14b0211 0x17340134089848a 0xde2a78036804f) (w 0x28a04fc5b30441 0x21404140a38b66 0x2162e681cc8107 0x68a055c21f01e5))) (q (q (w 0x29406a40ad8ada 0x2fe20c80da814b 0x72a015c4190055 0x1c00a40c189e6) (w 0x160028128802b 0x7a064c21b0e35 0x1064049401f8832 0x149c02988ee8127)) (q (w 0x3562d3836a819f 0x35206bc3a10545 0x186c07780470232 0x13e20d817d009e) (w 0x1b6206ac2851315 0x10bc0d8405580aa 0x246104809081b7 0x24b206ec1e909d9))))))))) (q (q (q (q (q (q (q (q (w 0x24b2072c3b5124a 0x852019c033006a 0xdcc0cc40eb84fe 0x3ce0cf83fa81df) (w 0xc411a830311ad 0x9cc22e40f7895e 0x14c41ad857081f7 0x1f2416c804a81fb)) (q (w 0x29c49c83c704f6 0x1c140bb86ed0d3e 0x1e4143879f0136 0xa7404f87408097) (w 0x141407e409f84f6 0x185452f40fd826a 0x7400241018f7e 0x25840e785311232))) (q (q (w 0x2643a08577053a 0x3fc3a94005811a 0x760a8814b0e82 0x92427787050ef9) (w 0x92448540ff8366 0x2bc41287aa820b 0x1b0c109846a820f 0x14c4070410b8132)) (q (w 0x43627781e30326 0xfc3be864701e9 0x13bc08681b30492 0x9ec44f81050216) (w 0x15dc3a08099020e 0x574104801d00f2 0x1e3c057800b0f56 0x1efc080872f0c2a)))) (q (q (q (w 0x3844c782248133 0x1654277887b0fda 0x11cc18b84e2820f 0x153c0fe410d86ae) (w 0x43e2de810d0c3a 0x1e7c3a081c90e29 0x39e4c789f501ce 0x1c540c58395027d)) (q (w 0xb1401f80450366 0x1b34104879f000a 0x4462d485e30dd6 0xe3c46784950ad1) (w 0x190407383570222 0x1f4451685e30dea 0x1e443d87c9021e 0x5742d48209003a))) (q (q (w 0x16542c781010e5e 0x26408385ef0bda 0x1e3c040800b0f56 0x39e3df80af0c2a) (w 0x302077c0ef01e5 0x238419180bd0dba 0x14ac29c85f911c6 0x163c1b4839501de)) (q (w 0x11438a80bb0086 0x1d0413d810a8087 0xd5c29b89f50c02 0x1bac36286cd0086) (w 0x178c16289db0dda 0x1f44516879f000a 0x146c28785270f92 0x2642f6810701ce))))) (q (q (q (q (w 0x74104815d0b52 0x184400587ab076a 0x18543c7808100f2 0x1efc080872f015e) (w 0xec2cc877c800b 0x143c129401d8096 0xad400e815c8077 0x11341fa83f7091e)) (q (w 0xd4c1a883c10bc2 0x27d43a08469028e 0x17bc0de803b0b2e 0x19ba00ec58f0b2a) (w 0xa1c4ed40438a4e 0x6f405d803b145a 0x163c2ca85ef003a 0x5440a385a700f2))) (q (q (w 0x10c39789f50e82 0x17f200ec5370412 0xa1a025c1b703ae 0x1f2204cc7ed01fa) (w 0x9ec34f888f1272 0x4144ea810b0dda 0x20403c801d0096 0x11a4080872f028e)) (q (w 0x2643cf89f50e82 0x1429b82090086 0x1efc30a878f015e 0x1efc30a878f01b2) (w 0xddc02f401d815e 0x16ec28d85610ad2 0xaca025c2090a62 0x6cc0c5808503c2)))) (q (q (q (w 0x1c540aa82c5007e 0x1e3c1048753041a 0x1d8429386eb0d9a 0x5dc4ea86f50c5e) (w 0x5e403980790136 0x9243be809b013e 0x12bc2d3878f0f3e 0x275437a862f0142)) (q (w 0xd7407b405f80f2 0xb7449c8031075e 0x1b34347805f0dfa 0x1bac379869f0d8a) (w 0x1e405089d50dda 0x1f24070815d0b4e 0x18443e88a2d0096 0x40439780af0c12))) (q (q (w 0x18543c7801d000a 0xd74297404b8f7e 0x13c49c84bf0daa 0x19cc320869f0d8a) (w 0x1bb4056817902f6 0x1c1404d88690dea 0x9243be890b0426 0x1e3c03c82dd0a02)) (q (w 0x2582027c0a10b4e 0x253c25f87410a56 0x2ec24683fa80bf 0x554084822d0ea6) (w 0x17c16c80cf0e2a 0x1bb4056869f0d8a 0x2842d380790e0a 0x1ac1fd405f8776)))))) (q (q (q (q (q (w 0x1ae1dd80bb018a 0x9dc25d894f008d 0x18e4419869f0cda 0x28418580290c76) (w 0x23043a940298426 0xa40a8814b0e82 0x242c1ab805f00d6 0x9240ce83130efa)) (q (w 0x1f240ae804f0f3e 0x82402585db01fa 0x4043978005003a 0x1e43c780af0102) (w 0x1efc30486110c2a 0x163df86110faa 0x132443d89f313e1 0x248c138859503fe))) (q (q (w 0x146c2dd85310ae2 0xa642d8005003b 0x5c02a80e302e9 0x1554423830907f2) (w 0x87c380820b03ea 0xe8401c8675025e 0x1428d8029085a 0x216c16080110f72)) (q (w 0x3dc23188f8802f 0x1a7c36286cd0d1e 0x15c37686eb0de6 0x12ac0b487410053) (w 0x87c1ab83590736 0x1ee42f880050862 0x105c2d386130022 0x3a201cca2d0fa2)))) (q (q (q (w 0x24c01887410a56 0x190434f86c5003e 0x1f4410186f50dda 0x6c401c4047945a) (w 0x14023872f0862 0x1bdc3e480110f72 0x1be201cc79f0fda 0x28c33d82cb049e)) (q (w 0x5a43a981d30e82 0x12240f881ff0282 0x5144f9827b0956 0x87c1ab88350736) (w 0x443dc80050862 0x14ac52640478a1e 0x82c37e85690d46 0x1c542b98575074e))) (q (q (w 0x18ec37688d30406 0x169c00280a1003e 0x18d42b3404b882e 0x7d427384ad0ac2) (w 0x143c0c9854f0076 0x10c40d88046809f 0x13c00d804b0e5e 0x105c2d380050a1e)) (q (w 0x1e7c00887b90bb6 0x1f2437b87ed0072 0x157c0fa85548073 0x14dc021c5270086) (w 0xe844fb8357008f 0x1eac01c842d043e 0x1400887b910b6 0x3e404b404b802e))))) (q (q (q (q (w 0x51414f854f0912 0x243403786010abe 0xc4c06b89c30ad2 0xe84097804b0a1a) (w 0x1eac00b8039085a 0x1ee400282c110b6 0x9243ba40178022 0xe62e485cd0f12)) (q (w 0x1e0400182490edd 0x34c001846a8097 0x1400e804f800a 0xd5c1ac8028803b) (w 0x219408b834f0362 0x105c27d801d0f0e 0x96c10f877f0f12 0x443dc85f10862))) (q (q (w 0x1400b804b0b4e 0xa6516804f0aae 0x1ad413d82d910d1 0x239202ac0a10ae2) (w 0xf1c1d7830301be 0x2204257888d0062 0x1a3c02a878710ca 0x18bc34f86c50d9a)) (q (w 0x1bd437686eb0de6 0x169c2f880a113aa 0x17e3bf84fb0aae 0x212c1ac81af06ad) (w 0x14ac0e2852f043a 0xac01882070dae 0x1bd437686410d8a 0x169c2f8876b0bc6)))) (q (q (q (w 0x1ee411384af09f6 0x1400b804b0022 0x1ae02781b70aae 0xd5c0a182171069) (w 0x129c24484830e8a 0x1ee4002806b0282 0x1ae02780170022 0x14ac34586c50061)) (q (w 0x17b402285fb0662 0xe6c1d383570e1a 0x5c025806b070a 0x6dc27d804f000a) (w 0x1be0ff856480d7 0xc436286ed0405 0xe442a8806f0a56 0x12d43c3886500d6))) (q (q (w 0x17c00d8299003a 0x1dfc3c4871d09f6 0x13c00280170096 0x760148063145a) (w 0x1dcc2958a5b1119 0x1a7c36280550192 0x275437a86ed0c5e 0x57402ac76d0e36)) (q (w 0x7400182490466 0x5c025802900c6 0x76516804f000a 0xe0a014c0170f1d) (w 0x121c1c8831701ba 0x17b42a7883506ae 0x9e400d81d70b2a 0x18c48588a700aa))))))) (q (q (q (q (q (q (w 0xc12d824901fa 0x1400b804b0052 0x1ee400e85db009e 0x4c02340178022) (w 0x27dc255802905f2 0xe8400887b9085a 0x4e0278005002e 0x5d4004803300e9)) (q (w 0xa540f2828d04b2 0x17bc037855503da 0x8742fd84890242 0xc6c0a289a306ca) (w 0x6c417a80b11232 0xed42de80d300fe 0x284c378800712d2 0x1ee40098425043e))) (q (q (w 0xaba004c0050022 0x5e21283b50322 0x5c0ba816300c1 0x17ec2f7804f0162) (w 0x12ac09085bd1232 0x128c24489690046 0x240cb82f50636 0x1bc4003821f076a)) (q (w 0x1ee400984251426 0x31a004c0050022 0x1fc0eb86b10b52 0x23404a8039009e) (w 0x11421182c112d2 0x1db421280ab0e16 0x92438d8013000e 0x1ee4004825b0006)))) (q (q (q (w 0xb1200bc0050022 0x9344fa85a50e62 0x13c48588a70ee6 0x5c0cb82f506ae) (w 0x1db43858423008a 0x96c12480ab0e36 0x23410f80090006 0x25a421280071426)) (q (w 0x443dc8013076a 0x2601e8003800a 0xb5c0a081090f79 0x90c10986c304f6) (w 0x1ea4396877b0b92 0xc00284930f9e 0x462d480090582 0x1f1c2e480210405))) (q (q (w 0x1f3c3d4872d0ef6 0x172402d4013915a 0x1f3c396877b0ea2 0x6e0ae8008802f) (w 0x2200ec0030c0d 0x924004402184b6 0xa60b681308047 0x1cbc3a0862f0165)) (q (w 0x442f186f50efa 0xb5a008c5a9145a 0x1df43d5872f0586 0x442f1816d0dea) (w 0x28b4004800500c6 0x12008c5a9050e 0x96c00840018002 0x7400482090012))))) (q (q (q (q (w 0x5c28d82308023 0x23241b640138026 0x63407582890bea 0x231c050881d0fc6) (w 0x1f443978213010a 0x4c2d48a2d0efa 0x1bb4339862f0d3e 0xc01080570dea)) (q (w 0xa1c516801d0012 0xa9c3cf87ab082e 0xc3ed40118022 0x1cbc05987408027) (w 0x1bd431780130efa 0x28b414385a90bc6 0x1c5418284d2802f 0xe143dc87d10e5e))) (q (q (w 0xb844bc847d084a 0x178c379868f002e 0x1e7c00e8009000a 0x442d48287145a) (w 0x121c24181028067 0x3344984039884a 0xe43dc877d0fa2 0x1bac0b684750fca)) (q (w 0x108c4ea80170066 0x1e7c002825b0e5e 0x740088287145a 0x46011801b0012) (w 0x5e212888700c9 0x76200dc0210e5d 0x14d426681a9059a 0xb2010c2b50302)))) (q (q (q (w 0x143c2a78193006e 0xb7c00740238966 0x18bc34f83c705ba 0x1bb42fa86730c82) (w 0x135438286c30dea 0x4c3cf84230022 0x2843be82131216 0x99c3a0400f8036)) (q (w 0x31416b802904f6 0xafc13a80fa805b 0x24002812b005a 0xe9c38a402d8efa) (w 0x14ac31f80910392 0x1d043f1807b0cd2 0x1416b802904f6 0x4c00d879f0846))) (q (q (w 0x84004801d0412 0x120c1dd802d0ea6 0x2a4259810d0076 0x176c050800f0fda) (w 0x108c00280010f56 0x143c009879f0036 0x2400e82090022 0x8c099400f8efa)) (q (w 0xa9c3a082d70052 0x19cc317843f0082 0x8610982090a1e 0x19b40d9818b004d) (w 0x2cc1328661007e 0x8c01440278426 0xd407f40238412 0x64c2b389c909ce)))))) (q (q (q (q (q (w 0x1e7c00d84230a9e 0x7410480110a1e 0xf3c22240298012 0xa3c13981230032) (w 0x1d040118029037a 0x60c2678535004e 0x1fb405485c10966 0x33401086f513aa)) (q (w 0xf0400b800b0f72 0x108c0018005001e 0x143c009801b0f3e 0x2400e82090022) (w 0x902007c77d1216 0x5cc3a08715008a 0x1df4109800f02da 0x1e7c2118009000a))) (q (q (w 0x2412480130036 0x2007c00902ba 0x181c1d0811b13d6 0x600780050006) (w 0x1d04062828b0ebd 0x28c420d87db0ea6 0x59c0b681410f56 0x1df400081710e5e)) (q (w 0x2400280030492 0x149c10480268023 0x2c3a0808f0c0e 0x1c3dc840f0fb6) (w 0x1cbc00782490efa 0x40b6816702e2 0xf040018009000a 0x6004815d0022)))) (q (q (q (w 0x14b2001c06706ad 0xb7400f400585c6 0x261b48356800f 0x1da007c1c30f55) (w 0xe0ad80590006 0x164001839506ad 0x2441140038416 0x2613d8281106a)) (q (w 0xe01f815b0005 0x9ec13e88070011 0x1c52004c8cb03b6 0x18fc46980f50006) (w 0xe3a986691182 0xa008c2e50185 0x174405082290d6e 0x1f4439782130012))) (q (q (w 0x10d4128877d0f3e 0x14942da897f0116 0x127c1f185b300fa 0x117c160862d093a) (w 0xb041f1400388ca 0x149443687aa8013 0x18b400480030027 0x12d40414003801e)) (q (w 0x1a4316400f86ae 0x115400480030852 0x21b44c087a28007 0x1b92004c5b50a4a) (w 0x5e21485d70a3e 0x1eac00b8015144d 0x26001800904c2 0x74200bc1b50099))))) (q (q (q (q (w 0x1efa004c0090026 0xc3df4013805e 0x174420c86b68033 0x1d3c3bb87990037) (w 0x6c3cf401d8e52 0x14a4397877d0ea6 0x1b94123826104a2 0x1f43e88019085e)) (q (w 0xb2200dc0090bae 0x1d4c3be85d102c2 0xe6c0af872f0fa2 0x36c00b835704a2) (w 0x5e217828500fa 0x1f6c00c82610d02 0x3a004c0090036 0x3944b6893305d2))) (q (q (w 0x16e407880490172 0x5ac2148905128e 0x1eac2eb807d076a 0x8041818694801f) (w 0x294043868b0d9e 0x174425780070832 0x11b4141814f0426 0x1f2437b879f08c6)) (q (w 0x1d0439787d10efa 0x944277851f0a52 0x175c03e87db0dca 0x1efc21782970b66) (w 0x1c2378740800f 0x9840048003001e 0x2fc352838a8007 0x190c00187d8800f)))) (q (q (q (w 0xe3412540038fb2 0x10bc51383dd04ba 0x1741c640098fb2 0x175c28f8866801f) (w 0x13e427f87c08033 0x6400a82568037 0x1f43e8401584ba 0x14ac2f48630803f)) (q (w 0x1401888b904f6 0x1b1c0be87e30a92 0x1a8c320862f0d9a 0xf1c00886a70d3a) (w 0x16cc0508419095e 0x16d43c0878710ca 0x1744109807d0036 0x5941ce84a8800b))) (q (q (w 0x1c3a987150912 0x13420c86f70d6e 0x174400287bf0f56 0x9743be807d0036) (w 0x94400a8019003e 0x2400780030e5e 0x18bc34240058fb2 0x91c1e3873f0d4e)) (q (w 0x1f0c3bb801d05ba 0x28420c851f04a2 0x1eec3c587a50dca 0x97403e87290f96) (w 0xc00280150bae 0x1600780090fb2 0x1e7c00280b50fb1 0x14c223400588ee)))))))) (q (q (q (q (q (w 0x190c372823c800f 0x1f6429484330bae 0x21b2002c7d5000a 0x1adc24040098a2e) (w 0xebc25084d706e2 0xc9c19183290afa 0x3d41e383c90d7a 0x1afc367883d0056)) (q (w 0x1f8c05386690c76 0x17440ab87ab0b66 0x3c05087aa801f 0x132c14287da801f) (w 0x20b400f800f04f6 0x2243cf83dd0012 0x1cbc06587bf0012 0x1a9c11d86588013))) (q (q (w 0x27449c88bb0402 0x28437b828104fa 0x1eac3e4800f0426 0x9443e8879f0efa) (w 0x2240ab807d07ba 0x3e009800900da 0x1a9c3be862f12f9 0x28437b83c704a2)) (q (w 0x1f6c3cf87ab0832 0x1cbc004806d001e 0x21fc00287d90006 0x183c04587da8007) (w 0xe8424484a28013 0x1c0ba400f8866 0x10c08d8363002e 0x3c2c5826b023a)))) (q (q (q (w 0x1efc1d080d10196 0x243ed806d0f56 0x148c04585d700fa 0xc43f825d0866) (w 0x1f6413087d9000a 0x1f6c002c0810007 0x2602888fc800f 0x1f54003860d10fd)) (q (w 0x4600187b8801f 0x1c52009c87f02fe 0x2dc0a081530432 0x202c2c983d5011a) (w 0x3c29285b90872 0x21fc14280110fb2 0x4c00287db0f56 0x560468204800b))) (q (q (w 0xd1c0d981f5108d 0x3b40388024802f 0x5c01f80530012 0x19b431f823f0316) (w 0x5406a86610cd2 0x77c43589c705e2 0x2c3cf83ff0742 0x16e440585910b26)) (q (w 0x21fc00785250006 0x4c3ec807d0d42 0x10341fe80cd0426 0x1c2f88011000a) (w 0x1f64128877d0f56 0x44006877c8007 0x1f64128800310fe 0xf1400087d90cfa))))) (w 0xc00087d88007 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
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
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h63 h64 h92 h110 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4015 u63 63) u127 127)
  have u81 := (R (R Z4016 u63 63) u127 127)
  have u84 := (R (R (R Z4033 u20 20) u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u53 := (R (R Z4160 u63 63) u127 127)
  have u117 := (R (R Z4161 u63 63) u127 127)
  have good : Claims4 f s2712254 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1222,Z2225,(R (R Z3208 u110 110) u128 128)⟩,⟨(R u65 Z437 65),Z1511,(R Z2408 u63 63),Z3632⟩,⟨(R Z642 u5 5),Z1765,Z2661,Z3881⟩,⟨(R u84 Z922 84),(R u101 Z1999 101),(R u57 Z2928 57),Z4068⟩⟩,⟨⟨(R u65 Z70 65),Z1288,Z2242,Z3321⟩,⟨Z475,Z1545,Z2457,Z3710⟩,⟨Z709,Z1818,(R u84 Z2689 84),Z3929⟩,⟨(R u84 Z1018 84),Z2054,Z2946,Z4114⟩⟩,⟨⟨Z150,(R Z1366 u28 28),Z2266,Z3439⟩,⟨Z516,Z1606,Z2565,Z3763⟩,⟨Z777,Z1866,Z2799,(R (R Z3960 u63 63) u127 127)⟩,⟨(R u21 Z1081 21),Z2117,(R u121 Z2980 121),Z4141⟩⟩,⟨⟨Z331,(R u92 (R u84 Z1440 84) 92),Z2335,Z3563⟩,⟨Z555,Z1728,Z2639,Z3825⟩,⟨Z810,(R u101 Z1934 101),(R Z2907 u128 128),Z4042⟩,⟨(R u21 Z1144 21),Z2192,Z3052,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u84 Z1226 84),Z2230,(R u64 Z3276 64)⟩,⟨(R u65 Z449 65),Z1518,Z2415,Z3651⟩,⟨Z651,Z1782,(R u84 Z2677 84),Z3897⟩,⟨(R Z934 u81 81),Z2029,(R u121 Z2932 121),Z4072⟩⟩,⟨⟨(R u1 Z91 1),(R Z1311 u28 28),Z2252,Z3328⟩,⟨Z492,Z1554,(R Z2486 u128 128),Z3716⟩,⟨(R Z723 u110 110),Z1834,(R u84 Z2693 84),Z3936⟩,⟨(R u84 Z1028 84),Z2060,(R u57 Z2950 57),Z4122⟩⟩,⟨⟨Z172,(R u92 (R u84 Z1425 84) 92),Z2273,Z3488⟩,⟨Z520,(R u64 Z1622 64),Z2588,Z3782⟩,⟨Z783,Z1870,Z2812,Z3970⟩,⟨(R u85 Z1103 85),Z2140,(R u57 Z3001 57),(R (R Z4147 u63 63) u127 127)⟩⟩,⟨⟨Z346,(R u21 Z1456 21),Z2342,Z3569⟩,⟨Z559,Z1749,Z2644,Z3854⟩,⟨Z816,Z1958,(R Z2911 u128 128),(R (R Z4049 u63 63) u127 127)⟩,⟨(R u85 Z1167 85),Z2201,Z3105,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1235,Z2234,(R u64 Z3281 64)⟩,⟨Z462,Z1530,(R Z2434 u127 127),Z3661⟩,⟨(R Z665 u69 69),Z1797,Z2681,Z3910⟩,⟨(R (R Z959 u17 17) u20 20),Z2045,(R u121 Z2936 121),Z4103⟩⟩,⟨⟨(R u1 Z104 1),(R u92 Z1326 92),Z2256,Z3341⟩,⟨Z501,Z1570,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3742⟩,⟨Z752,Z1844,Z2790,Z3940⟩,⟨(R u92 (R u84 Z1032 84) 92),(R u57 Z2074 57),(R u57 Z2955 57),Z4126⟩⟩,⟨⟨(R u84 Z183 84),(R u92 (R u84 Z1429 84) 92),(R u37 Z2278 37),Z3500⟩,⟨Z531,(R u92 Z1643 92),Z2592,Z3789⟩,⟨Z790,(R u101 Z1889 101),Z2842,Z3979⟩,⟨(R u85 Z1108 85),(R Z2164 u110 110),(R u57 Z3014 57),(R (R Z4153 u63 63) u127 127)⟩⟩,⟨⟨Z399,(R u85 Z1482 85),Z2353,Z3578⟩,⟨(R Z589 u28 28),Z1753,Z2648,Z3862⟩,⟨Z822,(R u37 Z1972 37),(R u57 Z2918 57),Z4055⟩,⟨Z1182,Z2217,Z3158,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u57 Z1251 57),Z2238,(R u64 (R Z3288 u63 63) 64)⟩,⟨Z471,Z1540,(R u64 Z2443 64),Z3668⟩,⟨Z687,Z1811,Z2685,Z3923⟩,⟨Z980,Z2049,(R u121 Z2941 121),Z4110⟩⟩,⟨⟨(R u65 Z129 65),(R Z1362 u28 28),Z2261,Z3432⟩,⟨Z506,Z1591,Z2551,Z3752⟩,⟨Z764,Z1850,Z2794,Z3949⟩,⟨(R u85 Z1062 85),(R u121 Z2100 121),(R u121 Z2975 121),(R (R Z4132 u63 63) u127 127)⟩⟩,⟨⟨Z288,(R u92 (R u84 Z1435 84) 92),(R u101 Z2317 101),Z3521⟩,⟨Z548,Z1712,Z2616,Z3818⟩,⟨Z804,Z1905,Z2888,Z4038⟩,⟨Z1128,(R Z2168 u110 110),(R u121 Z3029 121),(R (R Z4166 u63 63) u127 127)⟩⟩,⟨⟨Z405,(R u85 Z1493 85),Z2389,Z3613⟩,⟨Z596,(R Z1759 u97 97),Z2653,Z3868⟩,⟨Z901,(R u101 Z1988 101),(R u57 Z2924 57),Z4062⟩,⟨Z1217,Z2221,Z3193,Z1217⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1223,Z2226,(R Z3209 u110 110)⟩,⟨(R u65 Z440 65),Z1512,Z2409,Z3635⟩,⟨(R Z644 u5 5),Z1771,Z2664,Z3887⟩,⟨(R u84 Z924 84),Z2009,(R u57 Z2929 57),Z4069⟩⟩,⟨⟨(R u65 Z71 65),Z1305,Z2243,Z3322⟩,⟨Z478,Z1546,(R (R Z2482 u110 110) u128 128),Z3712⟩,⟨(R Z720 u110 110),Z1822,Z2690,Z3930⟩,⟨(R u92 (R u84 Z1020 84) 92),Z2055,(R u57 Z2947 57),Z4115⟩⟩,⟨⟨Z156,(R u92 Z1375 92),Z2267,Z3445⟩,⟨Z517,Z1609,Z2567,Z3774⟩,⟨Z778,Z1867,(R Z2802 u117 117),Z3965⟩,⟨(R u21 Z1082 21),Z2135,(R u121 Z2981 121),Z4144⟩⟩,⟨⟨Z332,(R u92 Z1443 92),Z2336,Z3564⟩,⟨Z556,Z1729,Z2641,Z3830⟩,⟨Z811,(R u101 Z1937 101),Z2908,Z4043⟩,⟨(R u85 Z1156 85),Z2193,(R Z3076 u28 28),(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u84 Z1227 84),Z2231,(R u64 Z3277 64)⟩,⟨Z455,Z1519,Z2417,Z3653⟩,⟨Z654,Z1785,Z2678,Z3902⟩,⟨Z936,Z2030,(R u121 Z2933 121),Z4075⟩⟩,⟨⟨(R u1 Z92 1),(R Z1312 u28 28),Z2253,Z3331⟩,⟨Z495,Z1558,(R (R Z2487 u110 110) u128 128),Z3718⟩,⟨Z724,Z1839,Z2753,Z3937⟩,⟨(R u92 (R u84 Z1029 84) 92),Z2064,(R u57 Z2952 57),(R (R Z4123 u63 63) u127 127)⟩⟩,⟨⟨(R u84 Z173 84),(R u92 Z1426 92),Z2274,Z3495⟩,⟨Z521,(R Z1627 u28 28),Z2589,Z3783⟩,⟨Z784,(R u37 Z1873 37),(R (R Z2830 u53 53) u63 63),Z3971⟩,⟨(R u85 Z1104 85),Z2141,(R u57 Z3002 57),Z4150⟩⟩,⟨⟨(R Z352 u69 69),(R u21 Z1461 21),Z2346,Z3570⟩,⟨Z565,Z1750,Z2645,Z3858⟩,⟨Z818,(R u37 Z1959 37),(R u57 Z2914 57),Z4050⟩,⟨(R u85 Z1168 85),Z2205,(R (R Z3129 u53 53) u63 63),(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u57 Z1239 57),Z2235,(R u64 Z3282 64)⟩,⟨Z463,Z1533,Z2435,Z3663⟩,⟨(R Z668 u69 69),Z1799,(R u84 Z2682 84),Z3914⟩,⟨(R u84 Z969 84),Z2046,(R u121 Z2937 121),Z4104⟩⟩,⟨⟨(R u65 Z116 65),(R u92 Z1328 92),Z2257,Z3359⟩,⟨Z503,(R Z1577 u63 63),(R u121 Z2516 121),Z3745⟩,⟨Z753,Z1845,Z2791,Z3944⟩,⟨(R u84 Z1038 84),(R u57 Z2080 57),(R u57 Z2956 57),Z4129⟩⟩,⟨⟨(R u84 Z186 84),(R u92 (R u84 Z1431 84) 92),(R u37 Z2284 37),Z3501⟩,⟨Z532,(R u92 Z1644 92),Z2593,Z3792⟩,⟨Z794,(R u101 Z1891 101),(R (R Z2856 u117 117) u127 127),(R (R Z3980 u63 63) u127 127)⟩,⟨(R u85 Z1109 85),(R Z2165 u110 110),(R u57 Z3015 57),Z4162⟩⟩,⟨⟨Z400,(R u85 Z1487 85),Z2354,Z3579⟩,⟨(R Z590 u28 28),Z1754,Z2649,Z3863⟩,⟨Z823,(R u101 Z1985 101),(R u57 Z2920 57),Z4057⟩,⟨(R u84 Z1213 84),Z2218,(R u64 Z3162 64),(R u84 Z1213 84)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u121 Z1271 121),Z2239,Z3317⟩,⟨Z472,Z1541,(R u64 Z2445 64),Z3670⟩,⟨Z692,(R Z1813 u97 97),(R u84 Z2686 84),Z3924⟩,⟨Z981,Z2051,(R u121 Z2942 121),Z4111⟩⟩,⟨⟨(R u65 Z130 65),(R Z1363 u28 28),Z2262,Z3433⟩,⟨Z512,Z1596,Z2557,Z3756⟩,⟨Z774,Z1851,Z2795,Z3950⟩,⟨(R u85 Z1066 85),(R u121 Z2102 121),(R u121 Z2977 121),Z4137⟩⟩,⟨⟨(R Z296 u69 69),(R u92 (R u84 Z1437 84) 92),(R u101 Z2322 101),Z3522⟩,⟨Z550,Z1724,Z2618,Z3820⟩,⟨Z805,(R u37 Z1910 37),Z2897,Z4039⟩,⟨Z1129,(R Z2169 u110 110),(R u121 Z3039 121),(R (R Z4167 u63 63) u127 127)⟩⟩,⟨⟨Z406,Z1500,Z2395,Z3615⟩,⟨(R u92 Z597 92),(R Z1760 u97 97),Z2655,Z3872⟩,⟨Z903,(R u101 Z1995 101),(R u57 Z2925 57),Z4063⟩,⟨Z1218,Z2222,(R (R Z3205 u110 110) u128 128),Z1218⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1224,Z2227,(R (R Z3210 u110 110) u128 128)⟩,⟨(R u65 Z441 65),Z1513,Z2412,Z3641⟩,⟨Z647,Z1773,Z2674,Z3891⟩,⟨(R u84 Z925 84),Z2011,(R u121 Z2930 121),Z4070⟩⟩,⟨⟨Z87,(R Z1309 u28 28),Z2250,Z3325⟩,⟨Z479,Z1547,(R (R Z2484 u110 110) u128 128),Z3713⟩,⟨(R Z721 u110 110),Z1828,(R u84 Z2691 84),Z3932⟩,⟨(R u92 (R u84 Z1023 84) 92),Z2056,(R u57 Z2948 57),Z4120⟩⟩,⟨⟨Z159,Z1393,Z2271,Z3449⟩,⟨Z518,(R u64 Z1610 64),Z2579,Z3776⟩,⟨Z781,Z1868,(R Z2804 u117 117),Z3966⟩,⟨(R u21 Z1083 21),Z2138,(R u121 Z2982 121),Z4145⟩⟩,⟨⟨Z334,(R u21 Z1449 21),Z2340,Z3566⟩,⟨Z557,Z1732,Z2642,Z3833⟩,⟨Z812,(R u101 Z1938 101),(R Z2909 u128 128),Z4046⟩,⟨(R u85 Z1159 85),Z2194,(R u92 Z3088 92),(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1228,Z2232,(R u64 Z3279 64)⟩,⟨Z459,Z1524,Z2421,Z3656⟩,⟨Z657,(R Z1788 u33 33),Z2679,Z3903⟩,⟨Z954,Z2042,(R u121 Z2934 121),Z4077⟩⟩,⟨⟨(R u1 Z102 1),(R Z1314 u28 28),Z2254,Z3337⟩,⟨Z498,Z1559,Z2488,Z3722⟩,⟨Z734,Z1842,Z2765,Z3938⟩,⟨(R u92 (R u84 Z1030 84) 92),(R u57 Z2067 57),(R u57 Z2953 57),Z4124⟩⟩,⟨⟨(R u84 Z177 84),(R u92 Z1427 92),Z2275,Z3496⟩,⟨Z522,(R u92 Z1633 92),Z2590,Z3784⟩,⟨Z788,(R u37 Z1879 37),Z2838,Z3973⟩,⟨(R u85 Z1106 85),Z2143,(R u57 Z3003 57),Z4151⟩⟩,⟨⟨Z365,(R u85 Z1475 85),Z2347,Z3572⟩,⟨(R Z586 u28 28),Z1751,Z2646,Z3859⟩,⟨Z819,(R u37 Z1961 37),(R u57 Z2916 57),Z4053⟩,⟨(R u85 Z1171 85),Z2206,(R u121 Z3137 121),(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u57 Z1242 57),Z2236,(R u64 Z3283 64)⟩,⟨Z469,Z1536,(R u64 Z2438 64),Z3665⟩,⟨(R Z669 u69 69),Z1800,(R u84 Z2683 84),(R (R Z3917 u63 63) u127 127)⟩,⟨(R u84 Z971 84),Z2047,(R u121 Z2939 121),Z4106⟩⟩,⟨⟨(R u65 Z118 65),Z1339,Z2259,Z3375⟩,⟨Z504,Z1582,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3746⟩,⟨Z759,Z1846,Z2792,Z3945⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u121 Z2093 121),(R u121 Z2973 121),Z4130⟩⟩,⟨⟨(R u84 Z187 84),(R u92 Z1433 92),(R u37 Z2287 37),Z3505⟩,⟨Z542,Z1646,Z2594,Z3810⟩,⟨Z795,(R u101 Z1895 101),(R (R Z2858 u117 117) u127 127),Z4034⟩,⟨(R u85 Z1111 85),(R Z2166 u110 110),(R u121 Z3027 121),(R (R Z4164 u63 63) u127 127)⟩⟩,⟨⟨Z402,(R u85 Z1488 85),Z2382,Z3602⟩,⟨(R Z591 u28 28),Z1755,Z2650,Z3864⟩,⟨Z824,(R u101 Z1986 101),(R u57 Z2921 57),Z4058⟩,⟨(R u84 Z1215 84),Z2219,(R u64 Z3174 64),(R u84 Z1215 84)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u121 Z1274 121),Z2240,Z3318⟩,⟨Z473,Z1542,(R u64 Z2447 64),Z3707⟩,⟨Z698,(R Z1814 u97 97),Z2687,Z3925⟩,⟨(R Z988 u81 81),Z2052,(R u121 Z2943 121),Z4112⟩⟩,⟨⟨Z139,(R Z1364 u28 28),Z2263,Z3436⟩,⟨Z513,(R Z1603 u127 127),Z2560,Z3757⟩,⟨Z775,Z1855,Z2796,Z3951⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u121 Z2106 121),(R u121 Z2978 121),Z4139⟩⟩,⟨⟨(R Z297 u69 69),(R u92 (R u84 Z1438 84) 92),(R Z2325 u110 110),Z3524⟩,⟨Z551,Z1726,Z2630,Z3821⟩,⟨Z806,(R u37 Z1913 37),Z2901,Z4040⟩,⟨(R u21 Z1140 21),Z2170,(R u121 Z3040 121),(R u21 Z1140 21)⟩⟩,⟨⟨Z429,Z1501,Z2400,Z3619⟩,⟨(R u92 Z603 92),(R Z1761 u97 97),Z2658,Z3875⟩,⟨(R (R Z904 u17 17) u20 20),(R u101 Z1996 101),(R u57 Z2926 57),(R (R Z4064 u63 63) u127 127)⟩,⟨(R u84 Z1219 84),Z2223,(R Z3206 u128 128),(R u84 Z1219 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u84 Z1225 84),Z2229,(R u64 Z3275 64)⟩,⟨(R u65 Z443 65),Z1517,Z2413,Z3649⟩,⟨Z648,Z1774,Z2675,Z3896⟩,⟨Z929,Z2028,(R u121 Z2931 121),Z4071⟩⟩,⟨⟨Z88,(R Z1310 u28 28),Z2251,Z3327⟩,⟨Z489,Z1553,(R (R Z2485 u110 110) u128 128),Z3715⟩,⟨(R Z722 u110 110),Z1831,(R u84 Z2692 84),Z3933⟩,⟨(R u92 (R u84 Z1026 84) 92),Z2057,(R u57 Z2949 57),Z4121⟩⟩,⟨⟨(R Z164 u20 20),(R u92 (R u84 Z1422 84) 92),Z2272,Z3458⟩,⟨Z519,(R u64 Z1616 64),Z2586,Z3780⟩,⟨Z782,Z1869,Z2806,Z3969⟩,⟨(R u21 Z1085 21),Z2139,Z2999,Z4146⟩⟩,⟨⟨Z335,(R u21 Z1452 21),Z2341,Z3568⟩,⟨Z558,(R Z1735 u33 33),Z2643,Z3840⟩,⟨Z813,(R u101 Z1941 101),(R Z2910 u128 128),Z4048⟩,⟨(R u85 Z1166 85),Z2195,(R Z3099 u128 128),(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1232,Z2233,(R u64 Z3280 64)⟩,⟨Z460,Z1529,(R Z2432 u127 127),Z3658⟩,⟨Z660,Z1796,(R u84 Z2680 84),Z3908⟩,⟨Z956,Z2043,(R u121 Z2935 121),(R (R Z4078 u63 63) u127 127)⟩⟩,⟨⟨(R u1 Z103 1),(R u92 Z1325 92),Z2255,Z3339⟩,⟨Z500,Z1565,(R u57 Z2490 57),Z3724⟩,⟨Z751,Z1843,(R Z2777 u53 53),(R (R Z3939 u63 63) u127 127)⟩,⟨(R u84 Z1031 84),(R u57 Z2070 57),(R u57 Z2954 57),Z4125⟩⟩,⟨⟨(R u84 Z179 84),(R u92 (R u84 Z1428 84) 92),Z2276,Z3498⟩,⟨Z528,(R u92 Z1637 92),Z2591,Z3786⟩,⟨Z789,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2839,Z3977⟩,⟨(R u85 Z1107 85),Z2158,(R u57 Z3013 57),Z4152⟩⟩,⟨⟨Z396,(R u85 Z1481 85),Z2348,Z3574⟩,⟨(R Z588 u28 28),Z1752,Z2647,Z3861⟩,⟨Z821,(R u37 Z1969 37),(R u57 Z2917 57),Z4054⟩,⟨Z1180,Z2215,(R u121 Z3138 121),Z1180⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u57 Z1245 57),Z2237,(R u64 Z3284 64)⟩,⟨Z470,Z1539,Z2439,Z3666⟩,⟨(R Z670 u69 69),Z1808,Z2684,Z3918⟩,⟨(R u84 Z972 84),Z2048,(R u121 Z2940 121),Z4107⟩⟩,⟨⟨(R u65 Z127 65),Z1341,Z2260,Z3408⟩,⟨Z505,Z1587,Z2541,Z3749⟩,⟨Z762,Z1849,Z2793,Z3946⟩,⟨(R u85 Z1060 85),(R u121 Z2096 121),(R u121 Z2974 121),Z4131⟩⟩,⟨⟨(R Z270 u5 5),(R u92 (R u84 Z1434 84) 92),(R u101 Z2316 101),Z3506⟩,⟨Z547,(R Z1656 u128 128),Z2615,Z3817⟩,⟨Z796,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2859,Z4035⟩,⟨(R u85 Z1112 85),Z2167,(R u121 Z3028 121),Z4165⟩⟩,⟨⟨Z404,(R u85 Z1490 85),Z2387,Z3610⟩,⟨Z592,Z1758,Z2652,Z3866⟩,⟨Z883,(R u101 Z1987 101),(R u57 Z2922 57),Z4061⟩,⟨Z1216,Z2220,Z3183,Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z1282 u81 81),Z2241,Z3319⟩,⟨Z474,Z1544,(R u64 Z2451 64),Z3708⟩,⟨Z700,(R Z1817 u97 97),(R u84 Z2688 84),Z3928⟩,⟨(R u92 (R u84 Z1017 84) 92),Z2053,(R u121 Z2945 121),(R (R Z4113 u63 63) u127 127)⟩⟩,⟨⟨Z141,(R Z1365 u28 28),Z2264,Z3437⟩,⟨Z515,(R Z1605 u127 127),Z2562,Z3759⟩,⟨Z776,Z1865,Z2797,Z3957⟩,⟨Z1076,(R u121 Z2109 121),(R u121 Z2979 121),(R (R Z4140 u63 63) u127 127)⟩⟩,⟨⟨(R Z298 u69 69),(R u92 Z1439 92),Z2330,Z3525⟩,⟨Z554,Z1727,Z2636,Z3823⟩,⟨Z807,(R u101 Z1932 101),(R Z2906 u128 128),Z4041⟩,⟨(R u21 Z1142 21),Z2191,(R u121 Z3041 121),(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z434 65),Z1507,(R Z2406 u63 63),Z3620⟩,⟨Z613,(R Z1763 u97 97),Z2659,Z3876⟩,⟨(R (R Z906 u17 17) u20 20),(R u101 Z1998 101),(R u57 Z2927 57),Z4067⟩,⟨(R u84 Z1221 84),Z2224,(R (R Z3207 u110 110) u128 128),(R u84 Z1221 84)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
