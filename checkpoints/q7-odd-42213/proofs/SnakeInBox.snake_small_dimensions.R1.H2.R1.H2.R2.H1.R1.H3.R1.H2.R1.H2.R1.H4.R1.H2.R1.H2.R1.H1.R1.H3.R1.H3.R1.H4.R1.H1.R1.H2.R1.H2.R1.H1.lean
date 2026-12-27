import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s2290230 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 1384489) (lf 132505178546321) (lf 3293467)) (node (lf 42333143965709) (lf 132503030833297) (lf 1008927827197264028) (lf 3539297)) (node (lf 87421443301511) (lf 140200686117039) (lf 108203214755541699262988326) (lf 1835104)) (node (lf 122606352326807) (lf 181425459019852) (lf 9445818463007429755056) (lf 122606352326807))) (node (node (lf 13221601413) (lf 4094009381) (lf 103367511432038939215151126) (lf 3244337)) (node (lf 927837190414786694) (lf 4228309015) (lf 123710025195735) (lf 3342703)) (node (lf 1253401) (lf 141300197744801) (lf 7584161833) (lf 1253401)) (node (lf 53330676293663) (lf 15906480325) (lf 7986667575) (lf 53330676293663))) (node (node (lf 13355835527) (lf 4228243495) (lf 15101272279) (lf 3211591)) (node (lf 1812111379) (lf 94905178124558541550665754) (lf 8265145767599913156766) (lf 3473789)) (node (lf 10404224882845128286226) (lf 47834058006599) (lf 15906472108) (lf 10404224882845128286226)) (node (lf 106113677893785) (lf 16040730831) (lf 14093884496544365527102) (lf 106113677893785))) (node (node (lf 110512261111943) (lf 35737416605713) (lf 14832853147) (lf 3408215)) (node (lf 10268876933) (lf 1564735) (lf 9445746397716005191888) (lf 100066161770526)) (node (lf 88521223348365) (lf 1035945575865442438) (lf 140203773452495) (lf 88521223348365)) (node (lf 11275640964) (lf 53331750363153) (lf 3162371) (lf 11275640964)))) (node (node (node (lf 9798992004) (lf 1044928033423917192) (lf 6107619411) (lf 3522847)) (node (lf 95118293082253) (lf 132504104607889) (lf 53332690001999) (lf 3457381)) (node (lf 118207768879239) (lf 140200551866527) (lf 130857454854310) (lf 118207768879239)) (node (lf 7010483411371519295630) (lf 14631420108) (lf 1007715) (lf 7010483411371519295630))) (node (node (lf 1105927) (lf 15906250925) (lf 122610110881943) (lf 3473717)) (node (lf 82209907356971112272592904) (lf 12752183462) (lf 140202833862871) (lf 3457393)) (node (lf 119307280507017) (lf 1153027620231053472) (lf 128108608430249) (lf 119307280507017)) (node (lf 53330676293661) (lf 8707854109071898083468) (lf 8523833435) (lf 53330676293661))) (node (node (lf 1122313) (lf 11879702695) (lf 123709622509721) (lf 3457353)) (node (lf 1220629) (lf 104466222637210) (lf 53332690051161) (lf 3383707)) (node (lf 102814874558611) (lf 56629748359175) (lf 62129856897071) (lf 102814874558611)) (node (lf 106113677861009) (lf 13893165199) (lf 140754603065566) (lf 106113677861009))) (node (node (lf 92919001325701) (lf 91880723694654925561987088) (lf 6510321755) (lf 3539287)) (node (lf 17044108140563) (lf 34638307647519) (lf 9445746397715736690848) (lf 1294366)) (node (lf 8117414157133615939732) (lf 48933703852101) (lf 1974385) (lf 8117414157133615939732)) (node (lf 56628540203047) (lf 123709085573321) (lf 3293443) (lf 56628540203047)))) (node (node (node (lf 4630814725) (lf 1433773) (lf 1810649) (lf 3424553)) (node (lf 918828892453707908) (lf 499763) (lf 53332689936415) (lf 3424615)) (node (lf 118209782145171) (lf 140200551768223) (lf 1908841) (lf 118209782145171)) (node (lf 1318945) (lf 7315529805) (lf 811059) (lf 1318945))) (node (node (lf 4765048839) (lf 12684992653) (lf 122060287959190) (lf 3391803)) (node (lf 6493974569610265067656) (lf 532535) (lf 140202833862815) (lf 3252619)) (node (lf 972861642219094152) (lf 4899512325) (lf 1941613) (lf 972861642219094152)) (node (lf 88521357631633) (lf 5436465167) (lf 208915397443644) (lf 88521357631633))) (node (node (lf 40133852209157) (lf 11745419407) (lf 14564270233) (lf 3260747)) (node (lf 1677893637) (lf 532541) (lf 106389051217826615441096736) (lf 3506559)) (node (lf 981886983952629915) (lf 12027736546106405347334) (lf 69826438291503) (lf 981886983952629915)) (node (lf 8264866511433774596240) (lf 1712209) (lf 140203706269886) (lf 8264866511433774596240))) (node (node (lf 110511187435657) (lf 132503030849705) (lf 6241755165) (lf 3211615)) (node (lf 47830433718279) (lf 96111964126363120197550110) (lf 1603340847951921220) (lf 1490998)) (node (lf 1302559) (lf 99135754527527676485861384) (lf 13577312605488242360368) (lf 1302559)) (node (lf 127005338443943) (lf 123709085573265) (lf 3416479) (lf 127005338443943)))) (node (node (node (lf 11074084997) (lf 1417261) (lf 120960776175764) (lf 3309867)) (node (lf 87420906365063) (lf 303125) (lf 69825364418639) (lf 3211631)) (node (lf 118209782145159) (lf 11806208975238779502624) (lf 62129454243913) (lf 118209782145159)) (node (lf 53328528793629) (lf 14027432133) (lf 8523800663) (lf 53328528793629))) (node (node (lf 11208302727) (lf 1433647) (lf 53332287348809) (lf 3522881)) (node (lf 7674638256168252850312) (lf 532505) (lf 140202699579599) (lf 3375485)) (node (lf 17044376608787) (lf 13490495621) (lf 7584194605) (lf 17044376608787)) (node (lf 123705863954585) (lf 7449862223) (lf 2089087) (lf 123705863954585))) (node (node (lf 84122371432583) (lf 1450033) (lf 6376104027) (lf 3440975)) (node (lf 10268876947) (lf 106115557187741) (lf 12986944727638820388896) (lf 1179664)) (node (lf 85837127663781805736280076) (lf 118210990497927) (lf 132507192058063) (lf 85837127663781805736280076)) (node (lf 368677) (lf 53331750395977) (lf 141303419248833) (lf 368677))) (node (node (lf 7379454313395251101828) (lf 97318390276241) (lf 15101305037) (lf 3440993)) (node (lf 47832447049751) (lf 106115691372719) (lf 1892455) (lf 139650862661696)) (node (lf 86441664369572614550798350) (lf 8560262138234951729288) (lf 9445818464107210014896) (lf 86441664369572614550798350)) (node (lf 127005875364007) (lf 132506252353741) (lf 3178773) (lf 127005875364007))))) (node (node (node (node (lf 1106053) (lf 89464347790445215167578120) (lf 132506252353681) (lf 3440925)) (node (lf 86321394720901) (lf 106114751733905) (lf 1826911) (lf 3375461)) (node (lf 100615985504407) (lf 140200686117023) (lf 108203214782563847118569510) (lf 1884262)) (node (lf 87421577519247) (lf 1695949) (lf 1007735) (lf 87421577519247))) (node (node (lf 11074183301) (lf 7315365933) (lf 103367511405016791359471638) (lf 3326257)) (node (lf 927837191354310790) (lf 93696104730988573316399126) (lf 140202833862875) (lf 3375473)) (node (lf 84628054144109948558278664) (lf 869299194305052832) (lf 62129453998121) (lf 84628054144109948558278664)) (node (lf 18143888220177) (lf 13758931085) (lf 1040507) (lf 18143888220177))) (node (node (lf 11208417415) (lf 7449468967) (lf 14564384969) (lf 3227975)) (node (lf 10134659219) (lf 12819341499) (lf 9371954918371161129118) (lf 3506557)) (node (lf 87421711769747) (lf 56630151028807) (lf 1957999) (lf 87421711769747)) (node (lf 123705863938201) (lf 14027448463) (lf 14093884494345342271550) (lf 123705863938201))) (node (node (lf 84122371432581) (lf 62126769446953) (lf 14967070875) (lf 3424599)) (node (lf 10537312389) (lf 69823350956063) (lf 8302034753247350751392) (lf 105563719991326)) (node (lf 121508719730829) (lf 1646665) (lf 140203773452463) (lf 121508719730829)) (node (lf 11544076420) (lf 62127843385361) (lf 3187075) (lf 11544076420)))) (node (node (node (lf 1089541) (lf 1044931881915957384) (lf 5839151123) (lf 3227943)) (node (lf 112710479126669) (lf 8855234388183685070992) (lf 69825498701911) (lf 3539301)) (node (lf 118209782161559) (lf 105015642808479) (lf 1071984270166769830) (lf 118209782161559)) (node (lf 8191210140627843104918) (lf 1679437) (lf 1007699) (lf 8191210140627843104918))) (node (node (lf 2617368583) (lf 12684992677) (lf 122609976533143) (lf 3506485)) (node (lf 82209907429036952849072136) (lf 12752183446) (lf 123710025162911) (lf 3482023)) (node (lf 720660063086346376) (lf 1153027620096835744) (lf 132506789159081) (lf 720660063086346376)) (node (lf 53328528744465) (lf 1695823) (lf 8523833403) (lf 53328528744465))) (node (node (lf 40133852209159) (lf 12819243183) (lf 119311441666201) (lf 3162443)) (node (lf 1677893651) (lf 1548349) (lf 53332690051153) (lf 3408255)) (node (lf 120407060603027) (lf 56630687948871) (lf 69826572574799) (lf 120407060603027)) (node (lf 123705863905425) (lf 16040845519) (lf 140754603065534) (lf 123705863905425))) (node (node (lf 110511187370117) (lf 91882494582086001678942224) (lf 6241869853) (lf 3359067)) (node (lf 47830433718291) (lf 69823216672815) (lf 9445746396616225063072) (lf 139648580960286)) (node (lf 8117414157133615939724) (lf 48933166948361) (lf 62129722499121) (lf 8117414157133615939724)) (node (lf 56628540137479) (lf 132505178595529) (lf 3326211) (lf 56628540137479)))) (node (node (node (lf 78582687194285503361908741) (lf 1532077) (lf 1777813) (lf 3162411)) (node (lf 17043571204103) (lf 417829) (lf 69825498701855) (lf 3457383)) (node (lf 100615985488007) (lf 7084410014100092207262) (lf 7584161895) (lf 100615985488007)) (node (lf 18144022470681) (lf 5436448781) (lf 679987) (lf 18144022470681))) (node (node (lf 79187223900077411688054791) (lf 15906349229) (lf 118761685827734) (lf 3211583)) (node (lf 7674566190327676371080) (lf 450601) (lf 140202699612375) (lf 3449251)) (node (lf 972865490711134344) (lf 1459208065542299652) (lf 925805) (lf 972865490711134344)) (node (lf 106113677910173) (lf 6375989319) (lf 208915397312572) (lf 106113677910173))) (node (node (lf 40133852274697) (lf 12819226767) (lf 123709622395033) (lf 3293515)) (node (lf 1946329093) (lf 4362575901) (lf 12986944728738600517664) (lf 3539327)) (node (lf 981886983952621714) (lf 118211393167559) (lf 13503521126143398363182) (lf 981886983952621714)) (node (lf 8265006124671624773776) (lf 53331750412361) (lf 141304358904033) (lf 8265006124671624773776))) (node (node (lf 110512261177481) (lf 106114751783057) (lf 12839366271999406604316) (lf 3318163)) (node (lf 47832447000599) (lf 106115691405495) (lf 1603340847951921188) (lf 139650191573046)) (node (lf 34636696838159) (lf 114912455598217) (lf 13577312604388730732592) (lf 34636696838159)) (node (lf 100616656707719) (lf 132505178595473) (lf 3547567) (lf 100616656707719)))) (node (node (node (lf 13221568645) (lf 3288703013) (lf 1761367) (lf 3326251)) (node (lf 96217938927759) (lf 1387141673934684180) (lf 69825364418591) (lf 3244399)) (node (lf 6715326495144419672198) (lf 106115691421873) (lf 62129454243881) (lf 6715326495144419672198)) (node (lf 53328528793625) (lf 14832771277) (lf 8523800631) (lf 53328528793625))) (node (node (lf 13355786375) (lf 3288719399) (lf 53332287348761) (lf 3547567)) (node (lf 7674638256168252833928) (lf 335897) (lf 122609976598687) (lf 3391869)) (node (lf 32437673631771) (lf 13758931077) (lf 893005) (lf 32437673631771)) (node (lf 106113677910161) (lf 7449731087) (lf 14093884496544902529118) (lf 106113677910161))) (node (node (lf 92918464454791) (lf 62125695688745) (lf 6241869907) (lf 3178833)) (node (lf 10537312403) (lf 106115557073053) (lf 123710025179297) (lf 1245208)) (node (lf 85837127663781805736230924) (lf 127008023109831) (lf 132507192058031) (lf 85837127663781805736230924)) (node (lf 303109) (lf 62127843418185) (lf 141304291786976) (lf 303109))) (node (node (lf 1155085) (lf 132503030833321) (lf 15101304989) (lf 3473761)) (node (lf 87421443301523) (lf 106115691372703) (lf 61029942616103) (lf 1638472)) (node (lf 86441664369572614550765582) (lf 8560262142083443769480) (lf 8892402629997261095088) (lf 86441664369572614550765582)) (node (lf 127005875298439) (lf 123709085556881) (lf 3375385) (lf 127005875298439))))) (node (node (node (node (lf 1204357) (lf 792726454291169416) (lf 8855446076609906966728) (lf 3522845)) (node (lf 95117487743109) (lf 132504104607913) (lf 53332690034775) (lf 3391845)) (node (lf 118208171548823) (lf 105015911309471) (lf 108203214782563297027211302) (lf 1966192)) (node (lf 105014032031895) (lf 1794253) (lf 974931) (lf 105014032031895))) (node (node (lf 13221798021) (lf 12685025453) (lf 103367511432038939215052822) (lf 3375413)) (node (lf 1187857) (lf 105015642742935) (lf 123710025195679) (lf 3408241)) (node (lf 88520954929301) (lf 1153027620231151792) (lf 132506789404873) (lf 88520954929301)) (node (lf 53328528777241) (lf 15906611405) (lf 1007707) (lf 53328528777241))) (node (node (lf 13355901063) (lf 7449600047) (lf 14564384921) (lf 3375433)) (node (lf 10403111059) (lf 12685107355) (lf 9371950412022486253726) (lf 3539325)) (node (lf 102815008792731) (lf 56630687899719) (lf 69826572574823) (lf 102815008792731)) (node (lf 106113677893777) (lf 14966972615) (lf 115457101795695841518534718) (lf 106113677893777))) (node (node (lf 92918464454789) (lf 62125695639569) (lf 122060556427418) (lf 3473751)) (node (lf 702645114753925252) (lf 69823216705591) (lf 9445746397716005191840) (lf 117658348077086)) (node (lf 6936696433977169445004) (lf 44535120453701) (lf 1144046262788145326) (lf 6936696433977169445004)) (node (lf 1368103) (lf 62128917192721) (lf 3227907) (lf 1368103)))) (node (node (node (lf 2483101701) (lf 1044931881915941000) (lf 1522266157846519826) (lf 3309863)) (node (lf 112711552868493) (lf 450611) (lf 53332690001951) (lf 3359079)) (node (lf 100615985488019) (lf 140200551833775) (lf 127558852591782) (lf 100615985488019)) (node (lf 8191210140627843104910) (lf 5436448837) (lf 1007667) (lf 8191210140627843104910))) (node (node (lf 2617434119) (lf 11611185293) (lf 122060287959238) (lf 3522869)) (node (lf 82209907429036952849055752) (lf 12282282134) (lf 140202833862863) (lf 3539313)) (node (lf 7969714099905612644488) (lf 1613893) (lf 131957033582792) (lf 7969714099905612644488)) (node (lf 53330676293649) (lf 5436465223) (lf 7315628093) (lf 53330676293649))) (node (node (lf 13745036271621) (lf 11879702671) (lf 15101272265) (lf 3195211)) (node (lf 1946329107) (lf 499771) (lf 53332555800657) (lf 3441023)) (node (lf 120409073885339) (lf 56630687883271) (lf 69826572574767) (lf 120409073885339)) (node (lf 123708011454617) (lf 14966972559) (lf 140754602934462) (lf 123708011454617))) (node (node (lf 110512261111941) (lf 106114751783081) (lf 6510321741) (lf 3490139)) (node (lf 17044108140551) (lf 69823216672799) (lf 843875) (lf 1376296)) (node (lf 8117414155484147122316) (lf 99135164195684672269221896) (lf 13577312605488510992464) (lf 8117414155484147122316)) (node (lf 10846928735012546469894) (lf 114912858284177) (lf 3350935) (lf 10846928735012546469894)))) (node (node (node (lf 9463472261) (lf 1532079) (lf 1810629) (lf 3195179)) (node (lf 25840603766799) (lf 499749) (lf 69825364451415) (lf 3506535)) (node (lf 118208171532423) (lf 9371806279240076607646) (lf 7047274569) (lf 118208171532423)) (node (lf 18144022470673) (lf 6241755205) (lf 13651140118577370775602) (lf 18144022470673))) (node (node (lf 9597689991) (lf 15906218125) (lf 999917878962077846) (lf 3350935)) (node (lf 7674638247921714299016) (lf 450585) (lf 122610245099679) (lf 3187075)) (node (lf 972865490711117960) (lf 13758963909) (lf 7584194637) (lf 972865490711117960)) (node (lf 88521357598865) (lf 7449731143) (lf 1711434935858593852) (lf 88521357598865))) (node (node (lf 40134926016521) (lf 16040452239) (lf 1008925627905540248) (lf 3342667)) (node (lf 10182728842672787832836) (lf 499757) (lf 12986944728738600452128) (lf 85771570872336)) (node (lf 51131384602653) (lf 127007486189767) (lf 13503584176538181550126) (lf 51131384602653)) (node (lf 1351717) (lf 62127843434569) (lf 141304358904001) (lf 1351717))) (node (node (lf 110512261243017) (lf 132504104607919) (lf 15101305051) (lf 3375457)) (node (lf 47830836371475) (lf 106115691405471) (lf 1603338648525766692) (lf 123158187999296)) (node (lf 86441664234464075638292494) (lf 8560262142083443769540) (lf 141303419314385) (lf 86441664234464075638292494)) (node (lf 127005875314855) (lf 123709085556937) (lf 3522823) (lf 127005875314855)))) (node (node (node (lf 10000375941) (lf 4094042157) (lf 103367511432038939215151174) (lf 3178801)) (node (lf 113810124972175) (lf 1499191) (lf 69825364353055) (lf 3285391)) (node (lf 7895918115861830975622) (lf 141300197744829) (lf 57731273269289) (lf 7895918115861830975622)) (node (lf 35736342749201) (lf 15906513101) (lf 7986798679) (lf 35736342749201))) (node (node (lf 10134610055) (lf 4228259887) (lf 48934106505241) (lf 3178821)) (node (lf 1204243) (lf 1531963) (lf 140202699579551) (lf 3416479)) (node (lf 50029859676187) (lf 112163609419908) (lf 892973) (lf 50029859676187)) (node (lf 123708011454623) (lf 100949364644900102929432590) (lf 14093884496544902529086) (lf 123708011454623))) (node (node (lf 92919001325703) (lf 35737416622097) (lf 104576584825608357357961242) (lf 3277139)) (node (lf 86321931657349) (lf 105565801365676) (lf 123710025113761) (lf 86871887822876)) (node (lf 103914654638235) (lf 127008023044231) (lf 140203907735759) (lf 103914654638235)) (node (lf 95119098552453) (lf 62128917192781) (lf 141304291655872) (lf 95119098552453))) (node (node (lf 15944059559941) (lf 106114751766673) (lf 123709890863261) (lf 3490145)) (node (lf 100615582834835) (lf 140200686117047) (lf 108203214782563847118798918) (lf 1753174)) (node (lf 88521357615255) (lf 8560262142083443753096) (lf 9445818464107209818288) (lf 88521357615255)) (node (lf 1035923583082487942) (lf 132505178579089) (lf 3408153) (lf 1035923583082487942))))) (node (node (node (node (lf 1204359) (lf 1044931881915957412) (lf 8855378520966094717072) (lf 3359007)) (node (lf 112709673787525) (lf 132503030800529) (lf 69825498701915) (lf 3424613)) (node (lf 100615582834823) (lf 140200551866551) (lf 130857454854342) (lf 2080894)) (node (lf 122606218043535) (lf 1794255) (lf 974899) (lf 122606218043535))) (node (node (lf 7231862348606289805445) (lf 11879686285) (lf 103367511432038389123694614) (lf 3391797)) (node (lf 26940249612297) (lf 104465886920854) (lf 123710025162959) (lf 3441009)) (node (lf 119307817394327) (lf 1153027620231151776) (lf 132506789404841) (lf 119307817394327)) (node (lf 53328528777233) (lf 15906480269) (lf 1007675) (lf 53328528777233))) (node (node (lf 13356032135) (lf 7449468943) (lf 123709622509769) (lf 3424585)) (node (lf 84672462880915) (lf 12819325083) (lf 1843297) (lf 3359103)) (node (lf 120407194837147) (lf 47833655336967) (lf 62129856897103) (lf 120407194837147)) (node (lf 123708011454621) (lf 16040714439) (lf 140203773386943) (lf 123708011454621))) (node (node (lf 110510650499205) (lf 62126769446929) (lf 1810525) (lf 3490135)) (node (lf 1237015) (lf 69823216705567) (lf 9445746397716005126304) (lf 123155906297886)) (node (lf 8117288054694580748428) (lf 48933166964805) (lf 1144045712428351662) (lf 8117288054694580748428)) (node (lf 56628540153895) (lf 101553901283135817486237712) (lf 3252619) (lf 56628540153895)))) (node (node (node (lf 4630585349) (lf 163831125229612) (lf 14832836805) (lf 3375401)) (node (lf 112710479093893) (lf 483379) (lf 69825498701903) (lf 3408231)) (node (lf 118208171532435) (lf 140200551833759) (lf 130857387475110) (lf 118208171532435)) (node (lf 8191210140627843072142) (lf 6241787981) (lf 811091) (lf 8191210140627843072142))) (node (node (lf 4764917767) (lf 15906218149) (lf 999917878962077846) (lf 3522871)) (node (lf 97316511015053) (lf 104465886920854) (lf 123710025097375) (lf 3391859)) (node (lf 972865490711134356) (lf 5167980613) (lf 131957033337000) (lf 972865490711134356)) (node (lf 88521357631641) (lf 7449747535) (lf 208915397443676) (lf 88521357631641))) (node (node (lf 40133315338245) (lf 12819226791) (lf 15101272217) (lf 3244363)) (node (lf 1946361877) (lf 4362575901) (lf 12986944728738600517712) (lf 3473791)) (node (lf 837756402579759250) (lf 12027664488512367419398) (lf 69826438291535) (lf 837756402579759250)) (node (lf 123708011454609) (lf 16040714383) (lf 1153061708313116862) (lf 123708011454609))) (node (node (lf 92919001391241) (lf 97318524493969) (lf 6510321693) (lf 3178845)) (node (lf 47830836387863) (lf 69823216607263) (lf 7315431461) (lf 105565330604086)) (node (lf 8117414157133615890572) (lf 99135754527527676485877768) (lf 13577312605488510992432) (lf 8117414157133615890572)) (node (lf 100617059377319) (lf 132506252353743) (lf 3391749) (lf 100617059377319)))) (node (node (node (lf 10000343173) (lf 12483674284) (lf 14832672917) (lf 3244331)) (node (lf 43432789811215) (lf 499733) (lf 52232909938719) (lf 3539303)) (node (lf 118209782210711) (lf 1581121) (lf 7047274537) (lf 118209782210711)) (node (lf 35736342749213) (lf 5167947789) (lf 8523800679) (lf 35736342749213))) (node (node (lf 10134560903) (lf 8707709976289488437388) (lf 1777753) (lf 3408193)) (node (lf 7674638256168252850316) (lf 532521) (lf 140202699612319) (lf 3219847)) (node (lf 1269787) (lf 112713432342661) (lf 7584194637) (lf 1269787)) (node (lf 106113677910169) (lf 5302181903) (lf 208914457788476) (lf 106113677910169))) (node (node (lf 40134926082057) (lf 8781505959783715618958) (lf 1794139) (lf 3359055)) (node (lf 86321931657363) (lf 499741) (lf 12986944728738332016672) (lf 86871082516496)) (node (lf 85837127663781805736280084) (lf 127008023060679) (lf 140203907735783) (lf 85837127663781805736280084)) (node (lf 335909) (lf 62128917192783) (lf 141304358772929) (lf 335909))) (node (node (lf 7379382255801213173892) (lf 106114751766697) (lf 14832853149) (lf 3408225)) (node (lf 47830836371463) (lf 140200686117051) (lf 1603340847951675428) (lf 1572928)) (node (lf 86441664369572614550798358) (lf 7969930299079227113608) (lf 9445818464107210014928) (lf 86441664369572614550798358)) (node (lf 127004935774343) (lf 132505178579145) (lf 3522833) (lf 127004935774343)))) (node (node (node (lf 11074117765) (lf 7315267629) (lf 103366625961301253300994070) (lf 3211569)) (node (lf 113811198828687) (lf 4228309031) (lf 105785658223678075989245982) (lf 3309935)) (node (lf 7896026205551422750854) (lf 141300197744817) (lf 7584161865) (lf 7896026205551422750854)) (node (lf 53328528793617) (lf 14027432077) (lf 7986798647) (lf 53328528793617))) (node (node (lf 11208351879) (lf 7449485359) (lf 53332287234073) (lf 3227973)) (node (lf 1543675923) (lf 4228341787) (lf 140202699514015) (lf 3441021)) (node (lf 32437673615379) (lf 1630279) (lf 132507057627309) (lf 32437673615379)) (node (lf 88521223381137) (lf 14027448519) (lf 14093884496544902398014) (lf 88521223381137))) (node (node (lf 110511187370119) (lf 62125695672361) (lf 14967087323) (lf 3359063)) (node (lf 10537345173) (lf 103916332482716) (lf 141302345474209) (lf 1277980)) (node (lf 121508719730843) (lf 1035941177416278150) (lf 140203907735727) (lf 121508719730843)) (node (lf 11544101029) (lf 62128917192777) (lf 141303352131776) (lf 11544101029))) (node (node (lf 24740957921293) (lf 132504104607917) (lf 14832738461) (lf 3514795)) (node (lf 118207768879251) (lf 106115691307167) (lf 108203214782563847118798886) (lf 139652339056726)) (node (lf 88521357582479) (lf 745551) (lf 9445818464106941382832) (lf 88521357582479)) (node (lf 1035927981531652230) (lf 132506252353737) (lf 3522841) (lf 1035927981531652230))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c261a284390839 0xbb4385c5a30b7d 0x8b40b2470d8b36 0xc0410b470f8456) (w 0x162c2df42f785ee 0x1af434247118b0a 0x107a389c6a50d0b 0x10ec20fc4250b0a)) (q (w 0x12e42164425891a 0x1c56364865e8b0b 0x1aea38bc4930e19 0x1c6e33b87198d7a) (w 0x1c7e269871d8b5e 0x282390c53b08da 0x15142de472384aa 0x5bc16281528e4b))) (q (q (w 0x164c210472782ce 0x41421847298b0e 0x1cb636486c68e57 0x16cc2df872f8d72) (w 0x1cc62d185990936 0x16bc399c7190d49 0x3bc21247358ada 0xbd417f8216884b)) (q (w 0x1cde0db813285ff 0x1bea39cc4ed09f9 0x1cf636d873b88a2 0x1c0437481bd0ded) (w 0x18de35e86368e7f 0x1b9a3a0c6b70c99 0x1b9e09981cd036e 0x19d23a1c3030311)))) (q (q (q (w 0x1d1e36387458d92 0x175c272474989ae 0x1d360de84b10e97 0x1b8a373c6e70de9) (w 0x4cc37381cd0372 0x1a4c35586648dcf 0x1d3e18782a68deb 0x197a3a8c30f0555)) (q (w 0x1d1620e865f8e8a 0x135433ec67f0cf9 0x1be43a886ee8ea7 0x1be61ab84328ddf) (w 0x16ea3aac4ab0861 0x1d6620e87578b16 0x10d23a1c1b70e85 0x1d6e25e843586b2))) (q (q (w 0x6223aec6c90d71 0xcd420c475f835e 0x1d8e36486a28ec3 0x120c26a47658d1a) (w 0x186433986528ecf 0x1dae10783810ed3 0xede1db83bb0eb1 0x221ddc2850649)) (q (w 0xb84155475986b2 0x6dc18183288edb 0x83c2f6861a8edf 0x1dc617e82aa8c37) (w 0x1caa3b9c5990e0d 0xe641bd472b897a 0x1af4313477586f2 0x14162cb85048c4f))))) (q (q (q (q (w 0x1dde37d844b0df9 0xcd423f80db0831 0x1dee18382168ef3 0x1a323bec4ab085d) (w 0x1864107477f8d92 0x1d8e3b186c68c33 0x11923c0c1f50559 0x11bc0ad47838296)) (q (w 0x1e1e11785788f0b 0x1e2608380fd0011 0x16ca3c5c6b30d7d 0x11fc3b0478d88de) (w 0x1e460d384d48f1f 0x1aea3c9c0710265 0x37409a46378c6e 0xe043a086988f2b))) (q (q (w 0x1acc33147978aa6 0x10743ccc6cd0cc7 0x1e7635986468f37 0x135c33cc36f0cf2) (w 0xb9c177820e8f3f 0x185c35885e48f43 0x1c7426747a38002 0x17c435d85b28e3b)) (q (w 0x1aee38d85b28be3 0x162427947a589b2 0x1664245841c8f4f 0x1eae3a385be8f53) (w 0x133a2f5c5ed0bd5 0x1c5c24986d10cfa 0x199e33f86668bdb 0x13623d6c5a30b65)))) (q (q (q (w 0xbcc19347af8e36 0x1d163a284d28f63 0x134a3d9c3df09b1 0x8a42bb47b58d76) (w 0x197c26947b78afe 0x15dc3db85408f73 0x17fe2f985fe8aef 0xbfa3dbc5310af1)) (q (w 0x6cc195832905b6 0x1ef61f284d68f77 0x17962f385e50001 0x179e12782490649) (w 0x15e42bf839d0a81 0x1f060a2818a8f7f 0xdba317c5f30c5d 0x1f0e02b83df0a46))) (q (q (w 0x18b23e2c14502d5 0x1e8c10745f38be6 0x185e30b820e8c5b 0xe023d1c58909e1) (w 0x18dc2db464f8c9e 0x1aa635586a88c6f 0x51c23247c78cf6 0x1aac32447c9896e)) (q (w 0x1f2e041816e8c93 0x23e6c58d0b7d 0x134a2f0c5e30bc2 0x39c20f45e3834a) (w 0x1f4618785d08f9f 0x135a3e9c27d016d 0x31a3eac41f0cbe 0x1f6606d87d78286)))))) (q (q (q (q (q (w 0x10123edc3090ba1 0xe7e05c80b1073e 0x1ed23eec14702d1 0x16ba3efc2d70332) (w 0xb542d847e18a66 0xf6426747e38a72 0x1f9e32f84ce8fcb 0x127c1c087410ce1)) (q (w 0xb7616282dc893f 0xc62338c2510141 0x40c3a8474184ce 0x16ec3b1856e8fd3) (w 0x96e2a6825b0fd7 0x1a0a3f6c32d0831 0xb8c2df47ef8d92 0xe742bc47f18936))) (q (q (w 0x944051439d8afe 0xd1424d841e8fe7 0x163c27e47f5887a 0x9f417b44238846) (w 0xdba3fbc3270656 0x27c0c647f987c6 0x1fee2a285ba813f 0x1ff609d813d0ed5)) (q (w 0x15c2363c7ef0d8d 0x1e823f7c5bb0ec6 0x20403f83810ed2 0x1e8635986cc8ed3) (w 0x1a1a3ffc08902dd 0x20062d8878b8f16 0x10b2401c4a70859 0x44421948058942)))) (q (q (q (w 0x20260888008900f 0x202e17e84a90b99 0x203616c82db042d 0x1a32371c6ef0dc5) (w 0x13fc2d8868d8eba 0x1b8a377c4ed0a66 0xab2371c0e701de 0x15923aec045008e)) (q (w 0x15443b54565878e 0x163c28045518a9e 0x1a9e35986a6901f 0x1bba408c0390265) (w 0x1c32377c5a30a8a 0xbe440648138936 0x1ec240ac3290656 0x9fc13a8217101a))) (q (q (w 0xfd427547b1902a 0x206609e845c902f 0x1a42343c6b30d0d 0x168c3f747a18f42) (w 0xcac13f82fe8fdf 0x1aac349481b864e 0x20761f784e88d27 0x13a240fc4ab09d1)) (q (w 0x1e52410c3ef094e 0x2543fe479580d6 0x24c04a862c9047 0x5dc0bd813b0272) (w 0x14cc2d8462d832a 0x1a263558688904b 0x1aae0998017025d 0x191a413c01b0831))))) (q (q (q (q (w 0x92419446478d4e 0x20a604d82568d4f 0xbcc17c827f042d 0xaa2415c3270656) (w 0xbcc10b482d83f2 0x20c60a282c8905f 0x10c2419c2fd0551 0x175c40548358882)) (q (w 0x20de0a281689017 0x15ca41cc03b0a19 0xdc241dc5af0e66 0x17ac000437187c6) (w 0x56c03f87fc8bd7 0x20ea41ec19502ae 0x1a9c154483b8b46 0x7ec15646a785f2))) (q (q (w 0x20fe39886e883f7 0x7f2420c3450a05 0x172c154855f0aae 0xb8c3984843860e) (w 0x1dee186877a908b 0x47a423c4ed09fd 0xa9a424c0050006 0x1742425c1e505c2)) (q (w 0x18ec31c484d8a86 0x213e36983190c73 0x63a428c2e10551 0x94618582a704a2) (w 0x15ca124c249054d 0x7c0b7485387c6 0xd142768500803f 0xfc05848558b3a)))) (q (q (q (w 0x10f437d48578072 0x1a46359869090b3 0x85c42181070555 0x210e11282fd04ea) (w 0x4cc35580390011 0x2341fd87d290b7 0xe243f9835700f2 0x129c10b880703fa)) (q (w 0xbe442d80390942 0xab421882fb05e6 0x42c09986ab0556 0x85416f47d38892) (w 0x8cc10b42158422 0x2176194857d05e6 0x183e30781d70405 0x5643b484091031))) (q (q (w 0x14ec31682ef0ffa 0x1afc30185b50a7a 0x19ac10186110d66 0x183c36481d70c0e) (w 0xaa40f285770a22 0xf2c42e82590636 0xadc37b83ef09d2 0xeac36f819505ae)) (q (w 0x56610a85a30936 0x9941f185331075 0x56441542038a46 0x1c142ec82b70dee) (w 0x56615b86f70406 0xca411288430515 0x175c17e86a7064e 0x11d41c481590e0e))))))) (q (q (q (q (q (q (w 0x1064233847b08f2 0x18c00d86fb0db2 0x38409a804900d6 0x1e24374800b089e) (w 0x73410080e70206 0xca200dc2b70dee 0xab20acc2f90492 0x6c09780d910b6)) (q (w 0x113c15b86f7039a 0x6c3e986fc8037 0x80415b86f7039a 0x14cc31b83188037) (w 0x168c42787f08407 0x1822112c59905c6 0xacc37842498c76 0x1b6a00dc01b0517))) (q (q (w 0x6e00d831b8576 0x17322bbc5a30fe1 0xc242e6460385c2 0xf3c3914309842e) (w 0x182601f87f28c0f 0x1d6a01fc03f0ce1 0x145442a460f822a 0x18b62ce87088c23)) (q (w 0x1fd231bc43f0f85 0x16642bb467181de 0x1a9e07986e28aef 0xeda359c5130ddd) (w 0x11bc3ef43b78932 0x62f480008dc7 0xca009c5ef0025 0x184c10740338bea)))) (q (q (q (w 0x83e30a820e8bd3 0xe02160c6310581 0x19341c045ef8c96 0x184e32883808beb) (w 0xe0230ac6530701 0x195c1de43818caa 0xef632c83bc8c63 0x1172206c65d0819)) (q (w 0x19b422e464b8cd6 0x1656357859488bb 0x192a318c6c90c61 0x1af4009464b8d92) (w 0xb0635e82c08027 0x11722cac6bd0b29 0x18ec302445d8cfe 0x17de31d85f68c0b))) (q (q (w 0x17a2019c63b0065 0x1ad42f745e98d6a 0x83e35b820e8bdf 0x182a2fac6b70be9) (w 0x1ac431f460b8d62 0x18fe35886428c77 0x1802309c69d0c25 0x19cc00046018ce6)) (q (w 0x185633986148003 0x1aca311c6350c45 0x16641db46358b2e 0x190e0eb84f6876f) (w 0x214a326c77b0555 0x1792328c2670a66 0x108420f840b068e 0x194e1f784e0868f))))) (q (q (q (q (w 0x25c0bb882302f5 0xc04194465582f6 0x9cc13e882e8caf 0x1eca32cc32b064e) (w 0xf4405d465d887e 0x13cc2c485ae8cd7 0x85a336c6850e32 0x31a339c27d04e6)) (q (w 0x1d1c269467f821e 0x1bcc18186e08d3b 0xbec17e86ea8d5f 0x12cc1c446af8d5e) (w 0x1ace2a288468d63 0x2ea35ac3530b09 0x13f235bc08300ce 0x16fa35ec4ed0a8a))) (q (q (w 0x45421a46c985ce 0x1b8639685fa886b 0x1bbe369824902ed 0x2092379c53309e1) (w 0x8419e47098b46 0x12ec21740218746 0x1d6e19c837c8e47 0x1da608781150011)) (q (w 0x16f23d9c1191011 0x196a11ec23d047e 0x10b21f3c3e70bde 0x110c218465b86ae) (w 0x1f4e18588288f87 0x14023efc1170f85 0x8ec423402f805e 0xb401747f1847e)))) (q (q (q (w 0xbe2ab857e805b 0x87629e821d0b61 0x8723d1c7a30b61 0x177a10ec53d0f4e) (w 0x177e2e685d10aae 0x1f7a3f9c4430df1 0x45c15747df897a 0x1a6e34d85528feb)) (q (w 0x202604e83f3016d 0x160240cc6a10aa5 0x1ecc21848238a62 0x20ae08c84329053) (w 0xcd41bb482f86b2 0x12cc01b838907ee 0xd6435a842d0866 0x19e633c84d89087))) (q (q (w 0x17062e185830b81 0x17542e1c2f70b99 0x9fc17b85ca909f 0x1e2c27848538baa) (w 0xe3629d838d0b5e 0x5fe05d817f0169 0xe2229dc33f085d 0x2ca3c5c3eb07ee)) (q (w 0x2741f984810362 0x1a7438543f3870e 0x21562d187b48d3b 0x18bc34b485b8926) (w 0x217e18885cc90bb 0x218624784870c9d 0x85a431c5330ae5 0xe22432c27f04ea)))))) (q (q (q (q (q (w 0xcdc1be486786a6 0xd4c25d842c866f 0x21a601b83768977 0x21ae26987470b75) (w 0x16ea436c5450b2e 0x10fc37d486f8b46 0xc6018834e90e3 0x21ce1d783ad09f9)) (q (w 0x21d605c8015016d 0x141a43bc4b30859 0x54a43cc5570a4a 0xf8426b487b818a) (w 0x39c153487d8356 0x2206070813490ff 0x12be25783e909d1 0x220e2a285a30e69))) (q (q (w 0x165c2a285a30fd5 0x221606c812e8fd7 0x221e1e6803d0145 0x4ba444c4670e61) (w 0x155c429488b8216 0x223601d835e90a7 0x223e2188433094e 0x1d5622481050ea9)) (q (w 0x135241cc0391071 0x162c21048918e36 0x134c32f84209127 0x225608584308cbf) (w 0x1b8a44bc0c90535 0x1b2a371c4930b46 0xb5c38585a30be2 0x42c219489988de)))) (q (q (q (w 0x22761f285729137 0x10c444fc3c506bd 0x40409948a18866 0x151c1a184fc9147) (w 0x22962a285c08687 0x229e09780370269 0x1ed4454c58b0cbd 0x1dbe2ea876e9157)) (q (w 0x17323d7c7af0b6d 0x203c31648ad8906 0x68424684d6901f 0x374031812a915f) (w 0x22ce2cc870a9163 0x221c08e80370169 0x6060c0842903a2 0x7f2214c345083d))) (q (q (w 0x1eac26948b58086 0xd041db86308f57 0xede39687150a96 0x1fea318c6f509f9) (w 0x13b437946f58b2e 0x1d8e3b1856c8de7 0xdc23fdc5450dea 0x1dfc211437180a6)) (q (w 0x19141b744238e2a 0x22e61ff8580916f 0x22ee276851309e5 0x11a424284090cbd) (w 0x197438d85b6890b 0x1ef232fc46d0a6e 0xce420c48bd833e 0x155c2e448bf81c6))))) (q (q (q (q (w 0x1cae222872a9183 0x4ba461c08f0e4d 0x12fc2e748c5836e 0xfc427448c78aba) (w 0x10c41e284329193 0x232e1ad8584878b 0x10c2466c47b09c9 0x10ca022c42d008a)) (q (w 0x1c4c2b648cf8086 0x6ac3de471389e2 0x23460cd84d28f7b 0x139a469c44109c9) (w 0x73427444e78962 0xff404580ba91ab 0x23661f5857e91af 0x4c246dc35f0859))) (q (q (w 0x237e03588dd81c2 0x226a470c2fd054d 0xe1426148e38076 0x52e0a580c691cb) (w 0xd82473c06706ed 0xdd41be83c70076 0xb94175876a91d3 0xbae28c834285cb)) (q (w 0xd0e2d182d70f19 0x1e361f0819f09ad 0x23ae23782d30f69 0x58605c81610169) (w 0x4ca3abc7570841 0x73419448ed91c6 0x168c24585ba91df 0x17542ab87be91e3)))) (q (q (q (w 0x23662ae88d891e7 0x1fb247ac1dd0419 0x72419447ed8192 0xffc22684ea91ef) (w 0x23ee07f86f891f3 0x1be23c0c10b0f01 0x8420c48fd8896 0x42c155402182de)) (q (w 0x1e8437a48ff85fa 0x61e0c388868f43 0x1af2443c44b11f5 0x147c32846bd8a26) (w 0x21f621f887c8ca3 0x210a1c6c38f0719 0x167421148438886 0x87610d821c8847))) (q (q (w 0xeda1f9c38307e5 0x16643ab43b78932 0x60626d81808eaf 0x23c235ec5970d79) (w 0xf541db48f18b32 0x49e0938180876f 0x60637680730db1 0x23ee37680610011)) (q (w 0xcca480c0c30865 0x1eba481c64f0c76 0x1c0a482c3df0a66 0xd1427e49078b3a) (w 0xffc22684e09213 0x243607584209217 0x163c197853509e1 0x113c0e681348a6b)))))))) (q (q (q (q (q (q (q (w 0x124c24686fe921f 0x1b9424586ea8dff 0x158c2e846e58dfe 0x1bc42d086fc8dd7) (w 0x1bfe3d388248b43 0x1b723d3c5331105 0x1b5236bc6d7034e 0x1b5636b8199033e)) (q (w 0x8ee11d82430ae1 0x27a121c7490de9 0xce4473409f8622 0x16a424a85ba8daf) (w 0x3bc24b84208dbb 0x135c1c784d2892f 0x130622f84c08e93 0x1bf22c3c5870f99))) (q (q (w 0x82a3e6c6db088a 0x13c2473c05d03e6 0x22488c76b065e 0x74c489c0d701ba) (w 0x1ddc08581310266 0x124c38549158dfa 0xadc376491785c6 0x117e22f84c29233)) (q (w 0x130e000860d03d9 0x130a016c0bf005a 0x5dc0bd80c10056 0xab2015c4fb005a) (w 0x1e0436d402d8216 0x2fe37e87030de2 0x165c2cc82b91232 0xa6a060c9170b36)))) (q (q (q (w 0x1e2409844c3851e 0x183603a833909f7 0x4c427c803b113d 0x42c05f84330862) (w 0x183437d84390dfa 0x1b7c23380df0832 0x1b6c37883430f5a 0x8b404840bf886e)) (q (w 0x2d401181610746 0x112c48a813106fa 0x2461b1841b0216 0x2441b0873d06f5) (w 0xd8c36d84c70146 0x1d4228837a8123 0x225c09841618db6 0x1ea439d80e70b26))) (q (q (w 0xcfc1a986fd083e 0x7d40f7809102c2 0x1d4106820b03aa 0x24636d88e706c6) (w 0x17742d188230b61 0xd9428041618b72 0x1a1428a84ed09ea 0xe8e36686910d96)) (q (w 0x1bec1ef81610e09 0x2fc26b83d10122 0x124c2638171062e 0x198c36587190be6) (w 0x964368867d0d9a 0xac437889190632 0x30436986390572 0x83a048c1a105c6))))) (q (q (q (q (w 0x13f430f802b0986 0x87c198836504d6 0xe8c3f884f309ea 0x149c381859709da) (w 0x124c1ef83e10e0a 0x1a1436985f30492 0x144436686910d96 0x1c142b588ba8057)) (q (w 0x1bec294852b0e06 0xae36586850056 0x1c142cb81e50d65 0x1d42958703040a) (w 0xb020b0c5110a52 0x179410785a7027e 0x9ac1a4861f0c42 0x13b40f287f10a02))) (q (q (w 0x1bc38182050b2e 0xf8438286d90a4e 0x76c0b086fb07be 0xac0ea82930436) (w 0x96436686910d96 0x2fc26b402b8a22 0x246436d80910056 0xc6415882b9056e)) (q (w 0x1b4431c87190cfa 0xb8c06086d30d96 0xe02015c1a10926 0x44421840918bd6) (w 0x82c00c8206817f 0x17bc33784728183 0x19cc04280b0827f 0x114420c416180c6)))) (q (q (q (w 0xdda10dc33901c2 0x87e19c8419002e 0x4d2135c0fd1109 0x1c9218cc1330186) (w 0x14ec28143498b46 0x130e29c876a88e7 0x140615488b50555 0x4aa29dc0e1121d)) (q (w 0x119c3f6456b81be 0x18360e784ea8bbb 0xabe157833f0f9d 0x204230fc01b0dd9) (w 0x36409846218086 0x42c099466f81fe 0x88411184f28d67 0x5ac00e81688443))) (q (q (w 0x88e1a2880e82d7 0x1c96219888d0259 0x233a39ec2e110fd 0x1dfc1114781808e) (w 0x186c35042238e2a 0x1f3e023835e8f5b 0x15422a4c5490ed5 0x122c26747ed88d2)) (q (w 0x20461ef8439101f 0x1bd2411c0df025d 0x24223cdc5970f36 0x1e6c366858f0d22) (w 0xd142a285970dea 0x21fe02c81328b1f 0x16ea446c04106bd 0x1f622a7c48f0a9e)))))) (q (q (q (q (q (w 0xb342d847d9821a 0x168c37a48978b4e 0x178e23785e2916b 0x2ea160c28f0581) (w 0xbec19448cf80f6 0x2426201857c91cf 0x1bd448ac58909fd 0x1541b749178a8a)) (q (w 0x246e23381689233 0x3562f085f901a9 0x906120824509fd 0x133a2f0c445025d) (w 0x70441145f987be 0x247629e85b09047 0x85a48fc1450311 0xaac490c2f305f2))) (q (q (w 0xeb41da856c9247 0x16ae2d586c8875b 0x139a364c2fb064d 0xbf42e644e78bae) (w 0x79e0f38502924b 0x239a281c113054d 0x20c01348e7850a 0x249e16885b6804f)) (q (w 0x1baa27ac4ed09e9 0x1bc09a46eb8622 0x24ae29984f69253 0x2c2496c0c502d1) (w 0xc1410b492f8136 0x4f41c043058616 0x24c61e385c88617 0x39c35386af0555)))) (q (q (q (w 0x17643d846a781de 0xc143e082168d5f 0x15be2a6856e8f83 0x24ce08181b9025d) (w 0x44e089810d0011 0x15c22b2c5650a11 0x40400449358f8e 0x156c284493781f6)) (q (w 0xfc41fd83888a13 0xfee21186a287e3 0x22da2adc4b70711 0x80a49cc3b70682) (w 0x714191420384ce 0x8f611e856e9277 0x12241eb834b0fa9 0x130e29b84c28adf))) (q (q (w 0xe2242fc85f0611 0x156a49ec4a3095a 0x157c3df455b897e 0xd822afc80d05b6) (w 0x24fe1bc837d077e 0x1ed24a0c3450d79 0x1d7400449438b06 0x6160c28168928b)) (q (w 0x18b24a3c29909e5 0x18c2316c3df0fce 0xf9426c46318b12 0xfe427544d98356) (w 0x25261fb85808fcf 0xcaa4a5c14702cd 0x2424a6c1c1101a 0x15b24a7c34d0696))))) (q (q (q (q (w 0x99c44e46478c8e 0x1e6c318841c913b 0x18c62cc8545068a 0x1e6e2b687c709ad) (w 0x140615485e70a01 0x161a2f3c5590a15 0x15642bf47c790a2 0x1b260db86c88ab3)) (q (w 0x224a8c51f0e09 0x1cb448b495380be 0x40c0ac49558efe 0x20441e4957836e) (w 0x1594286483d82b6 0xd561aa85e68acb 0x1bea1f5c3eb0ab1 0x1ac4a945598a4a))) (q (q (w 0x5360a684648bcf 0x1522182c3050555 0x3743e545478a8e 0x1f2e23181528a93) (w 0xd524acc4451129 0x12fc04f43558a4a 0x1b762cc86dc813f 0x19ba29ac51f0a69)) (q (w 0x102424b466f888a 0xd262cb8348892f 0x153a0f3c59f03cd 0x71c357454f8b2e) (w 0x256e24988bc8d5f 0x2552111c59d0445 0x165c48b49558b2e 0x163e28c858e922f)))) (q (q (q (w 0x18b2353c29d0d4d 0x1464318462d8872 0xf561ea89388c63 0x19522afc5d50abd) (w 0x7240b04655832a 0x1eb63d6855482c3 0x14320a3c1470315 0x143638a87a9067e)) (q (w 0x135a3d4c77b0551 0x8c20c4935926a 0x20c071816e8047 0x257604e818e9273) (w 0x85a4afc22f03c5 0xae437b424b8496 0x150c157850a92c3 0x162c38885bb05c2))) (q (q (w 0x1cb438a848b0a1a 0x102429a864e855f 0xcf2285c421068e 0x150c287450d8732) (w 0x1cb420f8757067e 0x36c00445358e2a 0xd1c1da869a92c7 0x1a6e2cc841f0eae)) (q (w 0x1d5c21082450e21 0x1c5439685990d36 0x1c462a187d08d37 0x1f4624a84090841) (w 0x1bc24b2c0990165 0x186c40c49678562 0x206615a86f08c37 0x14c37d49698db6))))))) (q (q (q (q (q (q (w 0x84c18a40538db2 0x128c46043158422 0x231e18188c692d7 0xfaa4b6c0c301c9) (w 0x1c41be43eb8a4a 0x162c318496f88a2 0x164095458f8b1e 0x16ec12285528c63)) (q (w 0x25c617d82aa8b77 0x170236ec5450db9 0xd04285497385de 0x34406585ea8a17) (w 0x3400784f68197 0x13de06f8020801b 0x108a205c40b1219 0xb22078c0f1069a))) (q (q (w 0x142c20f42c985e6 0x1c0421c86fa8a17 0x25d6245858e921b 0x4a4bbc5e90c39) (w 0xcc4069807d009e 0x42c47e401383b6 0x17542ab85ca809f 0x12a441a407d85fa)) (q (w 0x23f6220842c81a7 0x10c417084830b81 0xd4c47e45c1854e 0x25ee08b883492f3) (w 0x1ed623782d70f69 0x124426a497d834a 0x239e2ec88e692ff 0x16d24c0c46f1209)))) (q (q (q (w 0x5740a745b58f6e 0x5760be80c5058a 0x187a0bec04506bd 0x128c49240c18182) (w 0x25e625389788f6f 0x46a464c4a71191 0x11dc3e449838006 0x15841ad85068f93)) (q (w 0x100414080ba8ac3 0x261e08880c6930b 0xaa4c4c2cf0055 0xf843cf498b85a2) (w 0x263e1118674931b 0x25d24c8c8af091a 0x203419349758872 0x4724cac1c71327))) (q (q (w 0x6f447340c38186 0xf7c21c87d4823b 0x112427448e7868a 0x106423385b6932f) (w 0x256444f84329333 0x266244fc4450216 0x1daa196c32d09de 0xefc1af44ef8766)) (q (w 0x205e23c881686bf 0x15141a4873d0845 0x12a44cb473d8e5a 0x25dc13449978bae) (w 0x188e311826892ef 0xc627f803109f9 0x139227ec39b09c9 0x266e250899988ea))))) (q (q (q (q (w 0x1df24bdc4ab12f5 0x1daa3bec449020a 0x7d4297499d847a 0x112287c50f0a0e) (w 0x1284022452f894e 0x1d2e0e6874a933f 0x18362ec84030c19 0x2c2011c0250045)) (q (w 0x714012c0bb0786 0x268e139880c9343 0x239a25ac4b50861 0x1d4c31549a5891a) (w 0x12241e987d48ea7 0x16362c68824934f 0x26a623f84770711 0x10c21adc35b1005))) (q (q (w 0x11e43f349ab8942 0x54e23081528fcf 0xb760b382dd02dd 0x17cc360858d0535) (w 0x14cc45d868b0d12 0x26b62e9802e8b1b 0x12024a4c53f1291 0x2152240c383070e)) (q (w 0x11f446148558916 0x954051447d870a 0x21842d486f484ab 0x16a6320863f0bea) (w 0x78a072c00301c9 0x17d6105820904ee 0x133a320c35d1055 0x195c4a646bb8d76)))) (q (q (q (w 0x16a401846578382 0x16a63bf872d0063 0x6cc40d82751019 0x97c2b948618f76) (w 0x268c32c425f8a46 0x160c2f848c3902a 0x268e0be8876929b 0xcf212ac3cf04a9)) (q (w 0xdce20c839906e6 0x17221e7c44b1129 0xefc2c248958782 0x16164a68676877f) (w 0x135a3c8c3e50f21 0x10ba4a6c4930336 0x121c17249af90ce 0x23961c188e4890f))) (q (q (w 0x25922ddc5bb0b7d 0xf4c267405980b2 0x17542b3448f891e 0x10ca4b2c57b0b02) (w 0x444156435d86ba 0x26ce49082a89363 0x242614485d91211 0x10ca413c0e1104d)) (q (w 0x70409a49b58076 0xa2405d49b781c2 0x1d942b649b98392 0x1fd617087f48ecb) (w 0x392468c49311a1 0x11dc4a540e5800e 0x25c608b89709297 0x212e452884b122d)))))) (q (q (q (q (q (w 0x1f12452c80d0645 0x1f161398673101a 0x92a3dac5a30f69 0x1c643d1424b858e) (w 0x3140b347a38d0a 0x26ee0828736922f 0x6c433982f5123d 0x23ae0d488ea85eb)) (q (w 0x1792007c00f0665 0x1bf2074c0e901da 0x4640fd45e590b2 0x7ee17e83228233) (w 0x36448fc0e10011 0x237e22888de937b 0x26fe19a83f706f9 0x18c2464c1cf1191))) (q (q (w 0x91443741018202 0x11e41c446319166 0x5140c649c188ea 0x231e2ea88c6831b) (w 0x15220b0c21302c1 0x7344cb4549837e 0x11f6002847c932f 0x269a476c10711d9)) (q (w 0x7143e249a78682 0x1c961e287248f8b 0x2642157c599055d 0x65441e49918872) (w 0x20f606d8760832b 0x2ec059824d0145 0x270e2a5886e849b 0x17324b5c5d312d5)))) (q (q (q (w 0x214c4d6477b8ef6 0x27162d187e0935b 0x207a4e3c4a90089 0x51a27ec4ab09fa) (w 0x26620a3c4b7035e 0x5f421644a5894a 0x207e0e5892882fb 0x23d2494c47b117d)) (q (w 0x12dc2e648f580da 0xbe2ea802e896f 0x134a080c1b50201 0x37c09a44d38dca) (w 0x8d41d385408dcb 0x1e4e0e48792846b 0xcda4ccc33b0831 0xb4c4c049c980da))) (q (q (w 0x162c2f842d38352 0xf4c1a0879e8be3 0x260607789a48683 0x23e62ec81bd11f1) (w 0x1eda4d2c56304ad 0xf8448c47b78bae 0x133c1c885ae9233 0x3bc20f439188da)) (q (w 0x97e29c825e9397 0x20721e4c3c91119 0x128c3a5481d895a 0xffc29289ac911b) (w 0x267c2978388935b 0x266e220899a8a5f 0x267e34287150a15 0x24be40687c5125d))))) (q (q (q (q (w 0x6323eec4770fb9 0x636339827d05fe 0x22358c4b90d61 0x11e44cc49cd86ba) (w 0x2746084835c939f 0x258a451c05f1145 0x43c3e149d381c6 0x22fc25d89a88f87)) (q (w 0x110c21a87c30012 0x12cc3c18758886b 0x1e0e0e388cc8977 0x1d823e1c4b30861) (w 0xf340c4476188f2 0x23d42a041898316 0xa1429588b91392 0xf361ff85d90c3e))) (q (q (w 0xa9a466c27f1291 0x219a01cc039006e 0x111c08888071356 0x15f44058566900f) (w 0x9fc4a4853f0a4a 0xffc2ec89230422 0x1d82292c7b30706 0x47430f4761889a)) (q (w 0x187e0718836823b 0x23d617e85d50651 0x20da4d5c8970ed5 0x6cc13a8865101a) (w 0x2726177876a906f 0x1fb24eac2750649 0x18cc17847ed88da 0xf0420242f1841e)))) (q (q (q (w 0x18ce25185cc8783 0x1daa3dcc7b9083d 0x4541ae425b84b6 0xbe617c882c822b) (w 0x221aec7b31399 0x4d445380fd00c6 0xbec281482d825e 0x229e0d387b48a07)) (q (w 0x14cc34287190dfd 0x27361b384268dff 0xd020a9c15302c9 0x1e1c3df41658872) (w 0x916122861a8683 0x1a8a3c3c2330a81 0x26623dfc6a5133e 0x1aea4ccc3891352))) (q (q (w 0x26aa35dc4690b4a 0x424004499f8fc6 0x88611089109357 0x10c2488c9ab0861) (w 0x22488c91101fe 0x41439149d781b2 0x27664eb812e8e47 0x41408a89db8d56)) (q (w 0x6643d54115836e 0x27762cd849305da 0x14cc3d1832d0dfd 0x6d402c432d8e32) (w 0x1bfe035875a80b3 0x5f23adc3f50711 0x1c220bec42d1262 0x277e45a89318e5e))))))))) (q (q (q (q (q (q (q (q (w 0x16a2087c10f0861 0x1f8439a86b907ba 0x165c2a285330a26 0xc21eec5a309da) (w 0xf7423684cb0eca 0x13b42cb88b50a9e 0x151429985a30a26 0x6c408188b08063)) (q (w 0x132e19c893e87bb 0x27122d4c5130de5 0xc601886f38e5e 0x20f239ac1051189) (w 0x2c23b2c47f0886 0x37c2f0483d84aa 0x231625f895c8bc3 0x1c8a1e0c3c10ba1))) (q (q (w 0x12f442f472386a6 0xe1c25989a290bf 0x113c07089ce927f 0x268e18784b692bb) (w 0x24fa1dfc3bf132d 0x5644c9493f8892 0x264e4b086da82b3 0x24f42eb89251031)) (q (w 0x278636d89930ec2 0x2aa1f4c3e90eb5 0x50c00440ab8bee 0x44c0c7818b0132) (w 0x11840a84099861e 0x1186498870a8317 0xd0a3adc5831229 0x258a48ac46f1122)))) (q (q (q (w 0x110c35a49e3917e 0x23ae2c588ea8d6b 0x1c0c4ef85250e09 0x2fc241800505ae) (w 0x1d84223890106ae 0x1d9436f880b0e0e 0x2449486de8a4b 0x1c1a3b2c447105e)) (q (w 0x20141f449019016 0x1af210fc447043e 0x1c0c19f87090d1a 0xf34382468d86ae) (w 0x1d9416b89010d1a 0x87c223882f0012 0x87e223882f0012 0x87e10f8525100d))) (q (q (w 0x201c3b080d91325 0x86c4c943cd843e 0x87c223882f0012 0x21a4219421f879a) (w 0x86c4eb43cd86b2 0x87e10f89688a4b 0xfd419a83cd0a4a 0x22d21e6c761088e)) (q (w 0x221fac92b0d8e 0x86c1e684470a5e 0x2210fc21f01b2 0x87c29784190672) (w 0x119210fc447079a 0xe242508431018a 0x111c1e68979043e 0xe244338802843f))))) (q (q (q (q (w 0x87c23c8475088e 0x172419085d0843f 0xf3625985c88643 0x5ba223c9130255) (w 0x54e10982db02a6 0x12a44cb839b0e95 0x14be2ea89d48a4b 0xd222e4c32d0d49)) (q (w 0x1014126468d9262 0x20c3938387070a 0x1400180dd07ba 0xeec28040dd837e) (w 0x24f42eb84e8849b 0x1c5424587568777 0x124c2d543dd8e5a 0x10f621e858e880b))) (q (q (w 0x260a11dc23b0eb5 0x10a437e4501800a 0x12841c444298df6 0x1c9e15a86da8d8f) (w 0x1b621fdc3fb0ad9 0x98c13386ed103e 0x1d5e3d086bc84c7 0x1cbe384872f0aed)) (q (w 0x1eba0a1c1430cfd 0xfc3af467f834e 0x16f201fc1af0312 0x25c0bc41898ec6) (w 0x1bbc2df449d893a 0xdde3c583768b7f 0xa8a106c20d0dd9 0x1d6421946ef90ba)))) (q (q (q (w 0x2408486fb0eee 0x1d7e07f89aa8eb7 0x27723b0c1c910fd 0x1bc437486df08de) (w 0x14cc2db47638b46 0x228a3b2c6770e32 0x17437647a1836e 0x200e249891480bb)) (q (w 0x58405d83c30145 0x18c0e4821104fa 0xf0e476889e82c3 0x201616b846f0b6d) (w 0x42421989450de1 0xa6a403c66f0012 0xa1410281d50ea6 0xacc37685f50a5a))) (q (q (w 0x1c0416b846f07c2 0x1d6436f875b0db2 0x1143c084330906 0x201c146866f0836) (w 0x6443b0882313a2 0x4c40648133039a 0xd9c26841098212 0x82610486ec8beb)) (q (w 0x220a1dfc449077d 0x1c0a3a9c53708da 0x129418a475b8a32 0x11d422781cd111a) (w 0x139e0de84e68ec3 0x1c8a295c52b0dd9 0x6fc45847238896 0x207e0718998900f)))))) (q (q (q (q (q (w 0x196a40bc44d102d 0x1124292465b8972 0x14be180852e8a4b 0x269a42ec1c51185) (w 0x166431844398872 0x58600181608c63 0x5920c6c1b30319 0x111408a41658912)) (q (w 0x21a60dd892e822b 0x1bb213bc2770dd9 0x9ec376427984f2 0x7760ee86ec84f7) (w 0x1bb2136c26d0dd9 0xa1437642838506 0x149e29386ec850b 0x1bb2294c5290dd9))) (q (q (w 0x9c43764287850e 0x9be13786ec84e3 0x1bb2037c06f0dd9 0x1d4376407380e6) (w 0x1a603486ec80eb 0x1bb2032c0650dd9 0x184376405b80b6 0x7be0f786ec80c3)) (q (w 0x1bb20f8c1f10dd9 0x7d437641f783ee 0x1b603686ec83eb 0x1bb20f9c1f30dd9) (w 0x8143764207840e 0x82e10586ec840b 0x7820fec20103f9 0x8040ef41e18402)))) (q (q (q (w 0x1e6100807883bf 0x82a100c3171325 0x14ac1bc46ed850a 0x2484452437980ea) (w 0x220e17e824c90ff 0x19fe16b846f0cfd 0xde2458c1e30419 0x7d4153437988a2)) (q (w 0xc8c0f7880c9187 0x240608b82fb054e 0x2602494c2850651 0x26c4004492f8336) (w 0x77449049458032 0x224bcc2090552 0x1ddc217498183e6 0x9c410b442f820a))) (q (q (w 0x1ddc4d7498384f6 0xe1c1c1841b0df6 0x244c1ac889a8eef 0x1d4225810b0262) (w 0xf5e1eb897e86b3 0x144438181f50415 0x164414984f30b1a 0x114426542938a66)) (q (w 0x14ac1bd44cb8006 0xd144e5437b80ea 0x164637d86fd0bca 0x20ca363c4a70d8d) (w 0x14c3fc489b83ea 0x1bc23fcc6fb0db2 0xd405b497f854e 0x11ec27b40358176))))) (q (q (q (q (w 0x1c2416582d70dbe 0x175c38385d90e0a 0x1b2c38c844f039a 0x1bc437487071026) (w 0x20642eb86fd0db6 0x221621b888489ef 0x2229dc0690a75 0x264e18c8133020e)) (q (w 0x2ec0f7808910fd 0xab243fc283040a 0x14d60fa853501ce 0x26664c9805d0011) (w 0x1aac47680d70011 0x222e08581c11116 0x42c15387811141 0x237603488dc91db))) (q (q (w 0x4ca4d3c05d0211 0x258c20c49ab80de 0x22fa4b1c443105e 0x11dc25d49af9352) (w 0x11de35a89af10ee 0x26c4155830d03f9 0x1d402f8009110e 0xc36085813100d6)) (q (w 0x15ea0a4c149018d 0x2429381491306 0x74a0a4c55713a2 0x12ee098812f00de) (w 0x23824e5c3fd0169 0xaaa4eac10703e6 0x1b9a4eec2fd0f66 0x79423946e780ba)))) (q (q (q (w 0x1cb442585c10906 0x422239c5450efe 0x63a084c00311c6 0xc4d343c98792) (w 0x9dc4bc81e28b83 0x14a40fa820b0412 0x212e44089928413 0x26d2377c6ef108d)) (q (w 0x93c0fe4037806e 0x7f608889b10556 0x3f40e480790261 0x82a03cc00904d6) (w 0x22060fa824f8a4e 0x1dc2042c08502c1 0x7d4156416181fa 0x25e60f982ac91c7))) (q (q (w 0x1ce4437824109dd 0x165c27685510b7a 0x76427942418b46 0x14f440081d98a7a) (w 0x75410244ef85aa 0x14ac0f986ec89e7 0x7bc15445bd80c2 0x14be10a852e9003)) (q (w 0x142629381f10a11 0x20f2329c4a70ca5 0x236a001c00300ca 0x106241ec4a9138e) (w 0xc0c042450d8a1a 0xe2420386330b86 0x11244cb85251222 0x20f2203c4a9077e))))))) (q (q (q (q (q (q (w 0x110447e85cf078e 0x73419543c78952 0xefc49f83888b87 0x20741c443bf8a4a) (w 0x1f9c16182df0ec2 0x73432b85c311de 0xe22292c285089e 0xa14017839d07de)) (q (w 0xbe2ab896b0a4e 0xfbe1fc853f0af9 0xe222e7c44f11a9 0x20841c446338fce) (w 0x11040de84fd094a 0x9ac29d8998894b 0x18ca27ec44f039a 0x18ce22088211336))) (q (q (w 0x13a4272847507d1 0xfa640b893d089a 0x11d602e80690011 0x8a6114822f0419) (w 0x13a615681dd1301 0x1d860f9805b0409 0xe223f3c1e51081 0x20c3354817813a)) (q (w 0x1934274820c8cd7 0x220c400880c903b 0x1f0c1c4480185fa 0x20862258723020a) (w 0x70c03a87951325 0x23141c4483d88a6 0x24ea0a3c1b5028e 0x9b44ca48d58506)))) (q (q (q (w 0xe2246dc1c70652 0xc0c42f84b71292 0x207242fc5d511b2 0x207603a81610216) (w 0x1cc05a82350b01 0x217c05181d10802 0x1754295828511b2 0x196c3ba83888147)) (q (w 0x14a403a844b10ee 0x260c440423586ae 0xaa407e830708ea 0x2302183c1f5055a) (w 0xe22200c5d30952 0x155c2ea83cd0ac2 0xbc11a8406879b 0x7c4105402f8bae))) (q (q (w 0xf32138c52704e2 0x17542ab8527073a 0x123445e439d850a 0x26c1378256879b) (w 0x26e2b181f10622 0x19cc0c1880d0591 0x6cc0bf80b304e6 0x95e17e88f682ff)) (q (w 0x1d620a3c103028d 0x194004426f8cde 0x9bc219405b80b6 0x110c085807511be) (w 0x9ce190813484df 0x812164c1c5073d 0x1de4433431183c6 0x110c4d784770eb2))))) (q (q (q (q (w 0x174c0be439f8d6a 0x1006220821f0802 0x4d2203c5d70f05 0x1b54037866f123e) (w 0x26fa2b0c4450322 0x141a2b1c52b00ea 0xe641d081490856 0x11fc40f80df0832)) (q (w 0x111425c84b30712 0xb20a4c5570a4e 0x205c05c442b83ea 0x1bc14381b111ae) (w 0x6c60a2803e8173 0x1daa222c1c10645 0x1daa23fc55112e6 0x12ce24984051386))) (q (q (w 0xf441f080b90db1 0x141e4ac89668173 0x20aa32dc5130e05 0xac4378889f0eba) (w 0x19ce20d87cd0db6 0xc4c3af814d103d 0x232c18385090862 0x1cac3e681490bbe)) (q (w 0x1bc20a4c41b0db6 0x19cc0a6c2b106b2 0x131c18b86db0292 0x11bc38382b90dbe) (w 0x6bc392414988ce 0x1b6c3e680df020a 0x262c37482b90836 0x207c0a180088627)))) (q (q (q (w 0x4144e883c5096a 0x106c36d87cd01be 0x262c37483130572 0xc4e3ec80088287) (w 0x22fc15886f1105e 0x262c37481430886 0x11bc36f84670292 0x6fc35989668287)) (q (w 0x1a9444e86d900de 0x37c4a88533065a 0xb4420d86db0f9a 0x52637d82b90e0a) (w 0xe7c21987b312cd 0xd66221802b0e0e 0x1fcc38389df0e05 0x10d43b48483097a))) (q (q (w 0x110c45f83590dd2 0x1b7c0a187050292 0xadc233846f05a2 0x5260e589aa8287) (w 0x6c21587cf0059 0x11243af8433043e 0x257415886f106b3 0x50c38084a70d8e)) (q (w 0x50e10085070402 0x6262cb85450311 0xbec08b81b302b1 0x7d44aa87028a0f) (w 0x1b447d450983ca 0x177e0fa82091362 0x1e6c19f85430a1d 0x1bec02989510f3e)))))) (q (q (q (q (q (w 0x90c38185df0a66 0x1b64249819b07ca 0x1bc4283885d0dd2 0x1b7c0a186f7056a) (w 0x90e38285a308de 0x177c381865b0ff5 0x132429982b50de2 0x1bdc1218871099a)) (q (w 0xc6c38285a30286 0x1c0436d85b90bb6 0x6cc48088188487 0x50c37b84930dd2) (w 0x21a2264c46f0dbe 0x6cc49c808300ca 0x141e0d98900899b 0xee0f9803b0dd9))) (q (q (w 0x1bec36c80531319 0x7bc2ba86ec8dab 0x20c032880d0176 0xa140e2885d1272) (w 0x16ac27782408aeb 0x168c2cb84ed0a2a 0x81a2d5c72d0efe 0x149c0fa88810032)) (q (w 0x21f433a85ab0e06 0x16ae14285750db2 0x16ac3d989790011 0x1bc428386e90df6) (w 0x222d5c285056a 0x16ac22188bf0b7a 0x16ae38082b50de2 0xa3c1a785510a09)))) (q (q (q (w 0x18fc0ed85950746 0x184c32785eb081a 0x5e44a683b10702 0x3b412486910cfa) (w 0x1b4c36586cd0da2 0x165c276870b0b7e 0x4dc10c82e10e06 0x248c15581e503ea)) (q (w 0x36c08889b1130e 0x1ba40cd85ab017a 0x106c15a86f10a0e 0x2f614287010b46) (w 0xcd41e2814b0711 0x258c3d9800913c6 0x22fc15a86f1105e 0x132405e843710e2))) (q (q (w 0x50c37b8467050a 0x11bc36f846908da 0x110c45f40bd8e02 0xb643e5816681db) (w 0x140e289390106 0xc6c05e400581c6 0x1fe205ec6db0486 0xee41d989510c8e)) (q (w 0x10d4266849f0df6 0x120c382841b02e2 0x20c00185d08297 0x48a001c1c50506) (w 0x1a942ff8685128e 0x21342b641798d5a 0xa5c412424385fa 0x17fc38c85890246))))) (q (q (q (q (w 0x90c35686a502f2 0x1bc41b1853300a6 0x1bc417e8003056a 0x1c1436d8951056a) (w 0x6ac426879a8007 0xc0c266814b0db2 0x1c141ef8707097a 0x52e07686fb12a2)) (q (w 0x124432780e90005 0x1bec1ef800b0906 0x1ba40cd870501da 0x29436a40038db6) (w 0x1dac30e83ad04d2 0x218c11f821d0bd2 0x1a1438c86a9112e 0x1e6c26b86770cf6))) (q (q (w 0x52c374819b0006 0x11b436d81430dee 0x14cc05e870708d2 0x1bec4a8870507be) (w 0x1c0423786df01da 0x119c076887108ce 0x1c0423786df0db6 0xc4ee88188007)) (q (w 0x1c1c36d81430dee 0x20043784003817a 0xc1ce85d5056a 0x1b7c36d81430dee) (w 0x2f4383870108de 0xbe440640038636 0x114071835f0042 0x138c10f882911fa)))) (q (q (q (w 0x223a010c1c70882 0xe22052c9b103ea 0x8142328017139e 0x24841798277029e) (w 0x1c0c0fa835b0552 0x2fc19f80230d7a 0x110423388fd1052 0x209435c877f12f6)) (q (w 0x1bdc2d186df05ae 0x81205ec0030286 0x273c490801704ee 0x190400481d50552) (w 0x1f1c38189b10536 0x120c36389df0a12 0x1ae42f9872d017a 0x1bec4a888250d8a))) (q (q (w 0x33c16b821f0882 0x1c1438385a30dbe 0x1bc400181430dee 0x8205ec6db056a) (w 0x50c37b86f108ce 0xa541b283f4817f 0x168c4ef87570ff6 0x38c23e40e98a66)) (q (w 0x11041ae40e3838e 0x1c0c0fa89b101c6 0x1bc4382895101d2 0x22ea071c6db056a) (w 0x1bd414a86cb0d0a 0x1bec2ef870313be 0x12ac363853301c6 0x1bc405e80bf0906)))))))) (q (q (q (q (q (q (q (w 0x1b6c38385a3056a 0x1c1400181430dee 0x14044b6850c817b 0x34c405874d09c2) (w 0x12a4233821f0882 0xc0a186f70bae 0x2fc0e388d2817f 0x119c05e84a90bae)) (q (w 0xc6c00181430dee 0x46c1798324817b 0x1194062814f02ba 0xfe41c48835008a) (w 0x129431984e10ca6 0xc2ec84670882 0x2f40a186f7050a 0x2fe0e38632808b))) (q (q (w 0x1bdc00185d9008a 0x762022c0bd0286 0xaf42fe85510d0a 0x22843ae843281c7) (w 0xb7c071812281d3 0x2484491832501ce 0xe2c2ec854307de 0x79442840e389da)) (q (w 0x1cb442385c501db 0x48c2cb85fb0efe 0x1542071c5a301c6 0x46e27685a309de) (w 0xbbc3b580970779 0x13c42e2836906ce 0x1a4434286cf03b2 0x46c423868f0d26)))) (q (q (q (w 0x7bc10b82bd01c6 0x814298853f03ca 0x273c00e80170752 0x39c3d980230676) (w 0x145415a86f101d2 0xa14381859709da 0xe2c24187070b46 0x11ac06786c707f2)) (q (w 0x11425586e90326 0x110430680530db2 0x2f40a186f70dbe 0x1b6c1b1800308ce) (w 0x20640fa89b2802f 0x5c29385810a7e 0x1bdc14285d90db6 0x11436383f90286))) (q (q (w 0x176405f8003017a 0xc0a186f7017a 0x8e2548400802f 0xc6c05e8003002e) (w 0xe001821f0df6 0x5e40a82771241 0xf1421884630711 0x2f607f8474808b)) (q (w 0x2fe0018135025e 0x37c0e0888b0516 0x1c0423786df0f9a 0x1bdc00181210836) (w 0x14ec4eb40e38286 0x112405f84490b82 0x1bdc00180e3039a 0x176431940038286))))) (q (q (q (q (w 0x38c00d8002817f 0x151c11d876a8007 0x14e43bf86a905d6 0x160c2c485a50b4e) (w 0x1e943d786750cf6 0x21c41ef865d0cbe 0x4f42f740e38df6 0x1f7c31e86e907ae)) (q (w 0x16a437883970666 0x19f415a878502ae 0x1afc36186050d0e 0x1c1c40281db0d8a) (w 0xd8c01885330b1a 0x106c381865b01c6 0xb5c06781a50006 0x1bec43889048237))) (q (q (w 0x46c15a86f10bbe 0xc36f81a505ae 0x46e38287010db6 0x141c08b82770609) (w 0x168c249886c822f 0x39c14b81228287 0x23542ff80530556 0x38c32e82cb0d02)) (q (w 0x1c1c17e865b0df6 0x1ba40cd87030286 0x52e0018705022e 0x110c35a8477103d) (w 0x50c38389dd0296 0x1ba40cd87050006 0x10b20a1c703022e 0x1e3c38386b1073e)))) (q (q (q (w 0x10fc41789d30062 0x106c0a1843710e2 0xc638187050006 0x168c24985330e3d) (w 0xc44d87050e0e 0x177c43841438336 0x45c37480310286 0x1b6c08d87270de2)) (q (w 0x21c05a40318e02 0x21e358818707fa 0xaac3d98065124a 0x23d417e852f03a2) (w 0x1ba437187070baa 0xad4378828512e2 0xc436d86df0e02 0xe4c0ca83e680cb))) (q (q (w 0x55c0ad854f027a 0x2264302872d05de 0x124c36286b9122a 0xb5c1a185a30b2e) (w 0x23d429780a2816b 0x25c437480b50e0e 0x194438843f0b7a 0xc38182b50de2)) (q (w 0x69401882850ad2 0x1b6c36f80cf0e02 0x81c08c894480cb 0xad437881f51102) (w 0xa1436d80650a4e 0xb5430b40658062 0x20241c440a3859a 0x165c4718702816b)))))) (q (q (q (q (q (w 0x39c15582e10d3a 0x135c34085ff0246 0x45c374819b0926 0x17541ce88008233) (w 0x14c1f081188237 0x1bec08d87070db2 0x7d43d982ac8233 0x165c11b870303ba)) (q (w 0xb84490869d0112 0x1ba4249828511aa 0x50e08d8707022e 0x150c22b878b0af5) (w 0x165c2a7886b08fe 0xa142ef87210e06 0x14c442d82d5059a 0x124c00185a30e3e))) (q (q (w 0x19d439681190a56 0x1c7c298814311a2 0x216c16584930b46 0x1ba40cd811b0e0e) (w 0x216c14b8003022e 0x45c374819b0006 0x20a208cc11b0e0e 0x50e1c188e5135e)) (q (w 0xce41c3835306ed 0x261a0a5c9af00da 0x1ecc004804501b6 0x21c42de81430296) (w 0x45c08d8119086e 0xc403287270de2 0x1b6c4b087010db6 0x2744d487c48063)))) (q (q (q (w 0xc2022c2f5015e 0xfc427540318636 0x1104464899b1382 0x152c0ca4065839e) (w 0x2be1f1856d0a9a 0x110402d81110149 0xa6c30484f2814b 0x29414980b1004a)) (q (w 0x2bc36c81cf0506 0x1aa435f86870df6 0x64c0ad807b0d82 0xad4378897b0dd2) (w 0x181436d80cf0be6 0x1c1429985b70d8a 0x96001803105ae 0x175c44d82fd078d))) (q (q (w 0xad437880250e0e 0x1b7c36d86fb12a2 0xd7438140258062 0x142445a881f1362) (w 0x8424184a70942 0x1cb423d84410e0a 0x25444e286b912d2 0xc437d87050006)) (q (w 0x12a42034021804a 0xc422080210e0e 0x87c18d86f7004a 0x8c38340218062) (w 0x149c0fa80c08047 0x1c0c28a8240804b 0x149c2c040a5804a 0x1b1c26e80e90a7e))))) (q (q (q (q (w 0x2943d988291246 0x19436c807f0102 0xa142ec84410c66 0x1ae4396877f0df6) (w 0x55c09e813b02b6 0x16cc36286050326 0x1b6c06782d70b46 0x1b7c08e86e90006)) (q (w 0x8439386f10d5e 0x2422032c0310dee 0x8cc01a80b704aa 0xca417d89210462) (w 0x176420181cf0cb2 0xc40328022806b 0xc6c018821f0042 0x36423a40218402))) (q (q (w 0x41439b87350047 0x11d407082728063 0x120c21880ff0ebe 0x19f42b684d50a86) (w 0x201436086c30d52 0x200c38389510a66 0x170401886e90ac2 0x484001841b0f9a)) (q (w 0x1bec1ef86df0042 0x19637b87050e02 0xd242a784870de1 0x1c0c1e187530dea) (w 0x1f342d186fb07be 0x6dc08a841b0242 0x1b7c1a186b90e5a 0x200a03fc0210e02)))) (q (q (q (w 0x148c03f40818332 0xd0c36086a904be 0x1bec1ef80810dd2 0x256203fc6df0e02) (w 0x19b414586770ece 0x1ba40cc81d70a66 0x1b7c01080030e56 0x1bec291870107be)) (q (w 0x1c14032807f0e0e 0x743af40658dee 0xa0c3c980bb026a 0xf441f286d90392) (w 0x1a8a00ec0750896 0x10bc374407f88e6 0x29620d84830926 0x6dc3d086ab0011))) (q (q (w 0xc82057c44b020a 0x13542b684830a86 0xcb409a86770d4a 0x19bc00480e10a66) (w 0x1d422585c10cb6 0x6640408707003a 0x1d400e89bb0dd2 0x8422586f70006)) (q (w 0x1bc205bc70505ae 0x29419f83cf03ce 0x1dfc39688b50906 0x841a185450d72) (w 0xc3205dc51b06c6 0x75c2c6828b0192 0x2ec38382d70896 0x8436f8703016e))))))) (q (q (q (q (q (q (w 0x20437440b78e0a 0x8d400e80af0e0e 0x8444386f70e0a 0x84027828a803b) (w 0x1b7c03280b7003a 0x106c3e6401d8e02 0x227a032c0210242 0xac4378810b12f2)) (q (w 0x7415b801d0042 0x2de158801c815f 0x2dc05dc42b0de1 0x7415b80af0042) (w 0x2de25c8776815f 0x2bc158826f0de1 0x7415b8021003a 0x1df408283c8803b))) (q (q (w 0x23b437882ed0dd2 0xd2445a82e10906 0x168c2d986b90e5a 0xc38183bf0e0e) (w 0x2be01081cd0892 0x1c34241853b1221 0x1cb43aa86e90892 0x1c1c2d185b30d72)) (q (w 0x8416b8003005e 0xbc27e86f0805f 0x1bdc16b8705015e 0xac4017c01b0042) (w 0x15c2057c6df003a 0x1fe2a2859700fe 0x1c0c03f80d30e0d 0xf8c01782670eb6)))) (q (q (q (w 0x112408581490db2 0x1bc438286fb0042 0x1fe36f801d015e 0x1fc2158967005d) (w 0x6c36f801d0042 0x7600e821f003a 0x106c09087cd0061 0x1c5c374828b005f)) (q (w 0x841a186b90e5a 0x1bc438086f70dbe 0x1ce42fa84f48063 0x18ac3bf86890cfa) (w 0x1fe28a86250c52 0xc2a057c59f0ddd 0x9240bd8177012e 0x17ac30c81d90d16))) (q (q (w 0x2bc0f581e90002 0xca04bc4ed051a 0x18641b380010126 0x13d40ec84d106d6) (w 0x1a3c34a86850cfa 0xba414f88470d2e 0x1fc14d80cd012e 0x85c2be82bd0a86)) (q (w 0x7741f0839b074a 0x81436c841903aa 0x384043838b0676 0x120c35884750016) (w 0x3fc3af84ed0a2a 0x22840ff817d01ce 0xc14285c10a5e 0x1c0c2cf828d0df6))))) (q (q (q (q (w 0x1f3437b85d50de2 0x7416b841b0242 0x8439586e90332 0x1b7c38080310e0e) (w 0xbc37440018516 0xd0c35c872d0e2e 0x1b7c010839d0e0e 0xa2c38086f7003a)) (q (w 0x227a000c6f10002 0x48420d87cd0212 0x1db42c340038042 0x4c422f8826805f) (w 0xa6c06480790e6a 0x1ae42f9872d005e 0x1c0438383430d8a 0x4843e683c50212))) (q (q (w 0x2564241810b0836 0x75c47f82d70042 0x84001842b0dbe 0x2fa000c6f70002) (w 0x8437b8001039a 0xe1588001803a 0x165c37487f51131 0x1e0400086df1312)) (q (w 0x106c09087cd0906 0x1bc4010889f12b2 0x272a017c7030006 0x19340e9827b011a) (w 0xadc018c10b0d66 0xbc383872b0d62 0x256421980370082 0x48420d87cd113e)))) (q (q (q (w 0x42c0008317003a 0x1c0401080030de2 0x23741e28358805f 0x1bc401084490216) (w 0x2ea017c02f0006 0xadc01780210006 0xbb444c40018002 0x165c36f86f10007)) (q (w 0x1ba438384930e06 0x422580751376 0x84000826f0042 0x14bc42181fe805f) (w 0x1d4105802f103a 0x400e852b050a 0xa2c017c6f70042 0x7f400440338e02))) (q (q (w 0x42c225810911be 0x1bdc01080010066 0x15ea017c701005e 0xc142b3853f04f6) (w 0x414295802d03de 0x1e2c1c482b70e46 0x1c8c15886f1096a 0x1c1c01586e9020a)) (q (w 0x84000844b003a 0x22015c6df059e 0x208408783f7066e 0x14ac22584bd0c1e) (w 0xc41c4403380ea 0xb405b87c30c12 0xcc15886f10216 0x112c1b1801d00ea)))))) (q (q (q (q (q (w 0xac18b80210002 0xbc15b8701005e 0x112c08286f88057 0x1bc42cd8002805b) (w 0x29401686e90dbe 0x1c041b183570e0e 0x13c01080010056 0x21e401080010056)) (q (w 0x400e802b06ae 0xc9a000c001043e 0x2f409a400385fe 0x70403280df0bc2) (w 0x7637b80210002 0x4cc09780d708e9 0x1d7c23a89b68057 0xa2a016c02b01fe))) (q (q (w 0x19401080011116 0x19ca017c6f7003a 0xb2018c0210242 0xb601080010382) (w 0x22019c5d50cad 0xba01bc101100e 0xb437b40318062 0x1bdc44586f10566)) (q (w 0xb6010844b0002 0xadc000814d0041 0x72000c031005a 0x8421586f10562) (w 0xadc01740018002 0x9dc00140018002 0x236a001c7bb0366 0x1e9a00ec1c7002e)))) (q (q (q (w 0x1f9c39e40218a26 0xb61a285450efe 0x209444b823d0441 0x1ae434186a30d9e) (w 0xb422c84990d26 0x168c21e894109da 0x68c091402d8a66 0xaa2017c6d900a6)) (q (w 0xcfc3fc403185f6 0xb842a188d50a1e 0x199c36888b310de 0x1b7c49583310a16) (w 0x209416582d7052a 0x14d435c86450d06 0xc437480ef0936 0x42f286fd0ee6))) (q (q (w 0x254438385a30db6 0xc60fa87050df6 0x1bc44a8802d0e06 0x1dcc38387050e4e) (w 0x179437d86f70dfa 0x96a016c6db0002 0x168c245846908da 0xb618d802c8083)) (q (w 0x82433a87bd0301 0x1c1c245843b0a6a 0x13fa027c0010dfa 0x1ae43bf80f103da) (w 0x196327860b133e 0x1f0410b861f0225 0xbec406832304ee 0xe541c7871280f3))))) (q (q (q (q (w 0xd2c24c875680ff 0x1c3c10340878b46 0x248418f80c3018a 0x18415482ad05f6) (w 0x74104806d11f6 0x71c294800103ea 0x1b3434887f0803b 0x122c47880650fd6)) (q (w 0x14cc2a285a30876 0x18604384ed0a26 0xb5c31a80ed0d19 0x1b6c15a86f1027e) (w 0x1fc00086fd010e 0x1514299851309da 0x1b6c15a877300c2 0x13b403f80010dfa))) (q (q (w 0x1c1c2a285330a26 0x1b2c148859480c3 0x125422d86dd13be 0x1bf43b984ed00c2) (w 0x18638385a30002 0x14a40fa82f90ac9 0xad437880610e06 0x1c1401686f70db6)) (q (w 0xb636d82b90636 0xad400d80310de1 0x1c0436d87030dee 0x16cc361867d1022) (w 0x1c1401687070b46 0xc600086fd0df6 0x1cb41db86a91339 0x14cc3f086b90d82)))) (q (q (q (w 0xb437e87730a3e 0x1bec38385a30e0a 0xb3436d80010bca 0x25da030c03105aa) (w 0x20ec11e83710c86 0x1a1c3548951065e 0x1afc360872d0f3a 0x14dc1ed85af0d72)) (q (w 0xb437e877300c2 0x1bec38385a30e0a 0xb3436d80010bca 0x1c02018c03105aa) (w 0x20fa00ec01d009e 0x7d415482e105f6 0x437e82b50de2 0x13e18d87070db6))) (q (q (w 0x1bc418d801d0db5 0x13c16b86df056a 0x1c0c382802d0db6 0xc1200ec6f70062) (w 0x1ba417886f10432 0x18c415f80e701e6 0x192c3e884971166 0x168c35c87150e5a)) (q (w 0x437e8409092a 0x1b6c2f289c50063 0x1c1c382802d0ee6 0x18600086fd003a) (w 0x502027c04f0ded 0xd4421380ef01d6 0x18fc30089e30052 0x11ec051861902d2)))))))))) (q (q (w 0x1c043188137038e 0x1cb432584370876 0x1f8435c80310e2a 0x12541bf86f70b46) (w 0xd8c00086fd0812 0x1b7c16a82cd0596 0x74030804f05ae 0x1bf43b986db0e06)) (q (w 0x1c14383802d0002 0x794170897e803b 0x21041a480e701e6 0x1ae43bf872d0846) (w 0x1d6c2a285a30b66 0x179437d834509f2 0x14c0010dfa 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,215),(1,9445602263832137539624),(2,67405731880189608730960005),(6,1603340847951192069),(7,1459208065542299657),(9,1878041178734206981),(11,77378373758836863948529704),(13,1843241),(14,1144046256948822080),(15,66497856797758229383905413),(16,572019281995989072),(17,84122639867944),(18,72846304040953994873446440),(19,59243416400319521383055493),(20,495214403462865439220316995609),(21,7969714102104837242920),(22,139654084100189),(23,693306873603852311342400847892),(25,9408924951216752140441),(26,8892344059559316684945),(27,48060594296453870786855057),(28,104465886683271),(29,72846340817354050008834088),(31,470467693448185180483509993616),(32,1416257952161417450662251962270945478732775465),(34,7121240437007643230353),(41,109960826658825),(44,7674561691126296838279),(45,80274080735272),(46,84121834545192),(52,84121834528808),(54,110510113595432),(55,84122371432488),(57,110510650499112),(58,110511187370024),(60,4503239683965379489888387539902504),(62,1148550411634352311),(64,572010484358963229),(66,7121222422059109458053),(72,3320765255821304053764),(76,631416522170761546457536405636),(77,9408879905323732836392),(79,9408771818932743168154),(85,130869171668525777130995720),(90,596752992919786593370915348620),(92,4888600504397775294395872809918504),(97,7895918115861831000198),(101,224851805773830),(106,1033125766064871882756),(110,39881383678052764490052708648612855941),(113,4056761726615084356890865585881113),(114,85772108734599),(137,100615985488004),(142,1085491218207924383),(147,37056632180424777868648959363538632844),(163,631411082262931280449613537425),(169,477897147109524877472645136524),(172,77378373754333264321159318),(176,1148524020133732499),(178,31435650370187261385113608),(181,8117414157133615939717),(191,4219219097728934624100028066660488),(192,110510112833552),(194,544751350430150354575589302420),(196,314473646385435442613838282814),(197,995397782834741403),(198,67102504229048926839382158),(216,470473738372440167657258533008),(238,95118829854760),(239,11544076329),(240,11074043945),(247,100617059360808),(248,127005338427432),(249,100616522227752),(250,127005875298344),(251,127004801294376),(253,9408708775686329204896),(257,34155548897790901409284113),(258,792724804889280552),(259,1044931881714614312),(261,1044931881714384936),(262,1044931881580167208),(263,216057927548972),(266,12685009052),(269,120959769190533),(273,1022569908321500267456127115302),(274,38386604799000266108305439),(276,1067480666646577192),(288,7748766872050298593676730391019564),(290,33854018585804027585839148),(292,3547423),(293,105015240130715),(294,77380144821913825104593079),(295,8892371071810090893352),(296,8191178623676855869590),(299,77380661164109204261380241),(303,13577312588993487282217),(305,68010047035894848035495985),(309,972878135564640403),(310,106114751782952),(312,1085494515534463016),(315,106114751766568),(316,97318390079528),(317,132503030833192),(321,106114751537192),(322,132504104607784),(323,132503030603816),(325,1490985),(329,7220990958152127206477313886978068),(343,8377209640308586640280944152084567),(352,15385134030717192724506),(356,39881383643390443759082513017571754120),(361,4169401058205624705053),(366,66498004403236016451911820),(370,38386715538020300621275180),(376,19345137664825822487609374),(379,140200686117036),(380,127006546518191),(387,9408924972107942797352),(388,9445881505701738938527),(392,6494028624350262886440),(393,824246153520398468),(394,1144019320927789214),(396,972865490711109768),(397,1245225),(406,15385557416364722683964),(416,9445818464106941120677),(417,208915732897821),(419,8052963399303364421297108674592772),(426,1085494517682479270),(441,8117540284860613075076),(444,8892235975917911089192),(445,72845750562080487002808360),(448,224306412503116),(454,549496335721177165),(456,114860939920710150283526221),(477,77077323008157661598851232),(480,631421963849862077000848048318),(486,106389641527145573938094097),(490,314470925970209835031416348680),(494,124826276843654475745517590),(500,1153061707440529568),(501,9445818460256972906672),(504,123709689569425),(505,596754806935844924858555269256),(509,18777576772944822745890672446355849238),(514,14093884494344469569567),(517,103367511432038939214684179),(527,12617996333166656798742),(529,1022571721747150195846537592854),(530,12618009843414641926169),(532,103371053684290898757353494),(540,3579060206902842753046),(546,7121298999746992775321),(547,5903665252851260653702),(558,129661795582611912733114394),(560,4686004481606971539516),(570,84122438541352),(575,63473212919793457863615164668113682463),(576,123160135065756),(578,35666890756857810747916310),(583,106390158035981836896297033),(587,103367511418528140332621849),(590,708140088780875086135868735505),(599,77379554463060768935116959),(601,63473212956937401698128202630324125727),(603,1153061707037786271),(605,4543794599349214674518097890803752),(608,8265145769249180598430),(609,4169455102501000265774),(613,70126184003803229971349637),(614,66498041238175718642327592),(617,871586562342371328102878609440),(620,106389641527147773028409361),(627,9408852908468268966047),(628,6752287544433007804456),(631,67077189419053),(634,1603338648861311012),(635,77681785908953378146664606),(637,7969817682696907849860),(638,1013416031312617512),(641,869295344537821319),(645,59157582688701210109642512751053160452),(658,633902378027459192917488508968),(659,132506789404712),(660,128108608430120),(661,132506789158952),(663,1148550409084067996),(666,1022608294667887191714840633384),(669,1013416029299187752),(676,8117414155484079988869),(679,14093884496543895789647),(680,38387490413869084560539692),(684,132506789404744),(685,140202699489439),(687,77077913376017366998450333),(689,8892303533760947888168),(693,720662262310944904),(695,279805582297415733729370046486),(698,596753596976899554611077095464),(699,1720444882482896927),(706,194071789011004),(711,38387564200847579227545673),(712,103371053684290898756886553),(720,14362787959),(724,195720653889604),(730,7707949547534311202693076124139580),(733,7748786679091591310113873104453710),(734,8892235973168259457064),(735,2576168112700127722386565512773654),(737,9445746381770938777753),(740,13614669985288605728828),(743,9445746397715199697049),(750,118753497489429),(753,12986944728738331598873),(754,117661166673945),(755,110511187443849),(758,38386973855494325548802079),(760,229254349086780),(761,3547445),(763,3547409),(764,106389641527148872808988745),(767,3547417),(769,140754602934335),(770,3547421),(771,131401304367238),(772,113260906135695),(776,1612345297286537254),(778,222657145061452),(781,33854018585804027250196524),(784,972869339471618183),(785,123615026459538941398024208),(787,3416373),(790,279805582297442758076450619465),(791,3547447),(792,1720444882952839215),(795,99136086609449551411879961),(796,3547457),(797,3252549),(804,3481929),(806,140200014872726),(807,217709342736460),(808,1657386790178791441),(810,5801001902343641559859117187842065),(811,9445881489758954430617),(813,15435964521),(817,3449175),(819,3514711),(821,53198639728292135961665617),(822,1878060425221472292),(824,103367843513964111937658905),(828,2109610786955935926285395525107720),(830,3514721),(831,3984933617468998656017),(834,3416421),(835,3449189),(841,3481959),(845,68623971425745345577512485867504189444),(846,314472436869256960633098190880),(851,6752075832363795554327),(852,3481969),(855,1085491218207924381),(859,62871559003799854209179781),(861,3579091738698311139388),(868,9445602263833748168857),(874,4056838478897298676026027582685209),(875,7969930299079226695813),(878,14093884491596093415511),(880,3137817),(881,572010484895834141),(882,972865490979594376),(883,534836343918515799165768106014),(885,1148544913472086175),(886,8892375584755567099944),(889,210565000470620),(895,8560262142083443400837),(900,208915733028924),(902,1720444882952577055),(904,1148539963052384367),(906,3383639),(907,1720444883153903647),(908,3416445),(909,3121505),(910,36876222431866958167867472),(911,36876222431866958167867424),(912,4501442454831938248736),(915,1245239),(916,12617996333166656643094),(918,3383679),(919,4685981949313237352479),(920,4685887373720861245471),(921,3121521),(923,7969862721992052097160),(925,14563876936),(927,88517129011230),(928,96718234826099057001496593),(929,77076142159802075190575246),(930,2393564522011669832017055712854048),(931,3137889),(932,12986944728738331992096),(933,77077323035185857238147225),(935,1148518521434792086),(936,140200014766230),(941,126451421356105),(944,6752301054681798467624),(945,6715326497341831913560),(946,194071386357820),(949,3320765255823988736044),(950,12282150975),(951,9408924951216752156825),(952,140200686051478),(953,17046626391),(957,1153061707239055532),(959,3383655),(962,85837312131222542831747084),(963,15906472125),(964,100615582834820),(965,132505782591689),(966,106389051217824415410806801),(968,106389641527148872808505361),(970,7969898751339095335045),(971,33854018585810625662386222),(972,3137879),(975,2109610787560398836092710112460808),(976,7969898769481171411079),(977,1878060425221275708),(978,36875816580976039080460320),(980,140200014872742),(981,2576168112700238546999185020272672),(982,38085258954455229361668140),(983,32644576212324836968988704),(984,9445818439364641030301),(986,4685909895569033396253),(987,1148541614736023735),(988,240188780772721991279255486486),(989,1153027619291390109),(990,106389641527148872540037137),(991,7484501331752360524545144362549252),(996,140202430685341),(1000,103367843581520306378563606),(1001,71937838568131166416920721),(1002,240188780625143531241661005846),(1003,716158662482231443),(1004,100615985537171),(1005,1148548761762881695),(1006,8080520668986331078804),(1008,208915397484636),(1009,208915397484589),(1010,106389051217826615441072201),(1012,140200014766233),(1014,38387490413872933992087596),(1015,314472437459624835183314337840),(1019,9445881489759759761553),(1022,23576857594774246954082331),(1023,66497856833787026402869393),(1026,208914457829405),(1030,106115557081245),(1031,106390158035981836896362576),(1032,106390158108042179981795401),(1033,1720444882482815007),(1034,9445602261084499345565),(1036,1490969),(1037,9445818439364976574623),(1039,981903479848280197),(1041,972883632921452694),(1042,208915397484604),(1043,990910675546087557),(1046,7969817686545534189713),(1048,855787295844065437),(1049,140200686051494),(1051,72845898068465885511917716),(1052,127558852092039),(1054,8301940157310250983464),(1058,4685887373721062572063),(1060,963870386419851397),(1061,972878135564640392),(1062,140202632265839),(1063,1148550411030372524),(1065,1148550411634352305),(1066,38386973855494326018605088),(1067,6494006103054195196039),(1068,109957136179225),(1070,1153027619761135761),(1072,1153054008711307421),(1073,1657386792259289136),(1074,132504104681649),(1076,544751954929949145337651363976),(1077,2576168112700718175857000131002400),(1079,1720444884563640414),(1081,108203214755541699263078479),(1082,7674638256168252850309),(1085,981886983952621719),(1086,12986944728737324933137),(1087,4219219097729119105054862579138600),(1088,8892371075659052679208),(1089,77380661380307826039554231),(1090,720660063086338137),(1092,8154032885565214916639),(1094,77077323026178108227592345),(1096,14056855885013754445856),(1097,103367696007569365969592342),(1098,1153061707239268559),(1100,4686004472810878517277),(1101,1148544911525994536),(1105,7969898751339229552775),(1106,7121298993149788815517),(1107,4685909895569033371665),(1108,2495028564418346339810553052266518),(1109,2393564522011669832017054236147734),(1110,140754602672223),(1111,106389051190802268360810527),(1112,8560081978302777032744),(1113,1720444882952839230),(1114,1720444884228038750),(1115,124523196739434889154707464),(1116,77380144848956865694474416),(1117,1603343596999467044),(1118,106389641527148872540086289),(1121,1040435979809374248),(1122,77076658808251026444042385),(1123,1148550410023739551),(1126,77380144830927622167339181),(1127,7674638256168252801037),(1130,7121298999745717608488),(1131,72845344589573134576918664),(1132,77380661380308926490812592),(1134,972861642218971176),(1135,110511187476613),(1136,1148524020133838998),(1137,127005875159080),(1139,279805582297442755326731616278),(1140,591805464962424588981524570308),(1141,3579091737048708030493),(1143,9445746381771072995481),(1144,1720444884026662999),(1145,77077913376038257987813548),(1146,9408924951217222058144),(1148,8892344074403931758751),(1149,905303798645293096),(1153,3320765255824928448516),(1154,34155733486843122967609376),(1155,15436013655),(1157,9445818456959444811977),(1158,123158724812887),(1159,1013416029299310728),(1161,86321931657350),(1163,66496823744056356223737996),(1164,812120101421584147896101838865),(1165,6936696433977169444957),(1166,208915397050413),(1168,106115691372716),(1169,106115154411670),(1170,1153061707239137463),(1171,208914457788481),(1172,9445818439365110792232),(1174,66497856775238581576958099),(1175,34155954870289455863029785),(1176,210565000470588),(1177,8302007711304795758740),(1178,2292184663456931943283924251574304),(1179,87421443301508),(1182,140202833862860),(1185,35969122225274466014298144),(1189,8080394567646874599564),(1191,31133160660864922755940356),(1192,16106987593),(1193,905307647540011140),(1195,9445602261084432228505),(1197,106390158108042179712901137),(1198,123708816695429),(1199,15906152580),(1202,4888645092304779248445423617441966),(1203,1491009),(1204,1491096),(1207,8560226109437798195345),(1210,4685981958111478079561),(1212,100615381377064),(1214,4501442454831937855513),(1218,72845197002109745213046920),(1220,572010483352330269),(1221,69825498456095),(1223,874017103607254634468232208422),(1224,2109625643747527731878833028382751),(1232,62569032400989367489888392),(1233,1153061707037728927),(1234,77077544251975361669415054),(1236,14832746653),(1238,9408924972110761763009),(1244,72845455346594921403482248),(1246,10268876934),(1248,15101305038),(1250,208915733028956),(1252,314463973687462302689687601183),(1254,6936876266711183307981994496401430),(1258,9408708772935536533544),(1260,7969714099905612529796),(1261,972865490711134342),(1264,1148541613527728276)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2290230,get4 s2290230 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2290230 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbc426183db0311 0x1e2018c5a30ed6 0x1c04241847b0636 0x163c24d86e912ea) (w 0xc411c80010dfa 0xb5436f82b50de2 0x1cfc01482d7059a 0x25d424a84990936)) (q (w 0x1bec2f2858f0eb6 0x1bdc36d80010dfa 0x44481402989f2 0x842d488bb071a) (w 0x168c32d853309da 0x22d424c836309f2 0x1ae435f872d0d0e 0xa44e280010dfa))) (q (q (w 0x1bf43b9802d003a 0x4638287070002 0x7400886f30db9 0x1c1c01680010dfa) (w 0x4636d82b90e0a 0x1bdc008831b1135 0x142a00ec70312d2 0x1ae435f87150d0e)) (q (w 0x11bc0d280e28043 0x262014c6fb0a32 0x1bec0298057099a 0x1c44211402d8366) (w 0x119c016836f0c8a 0x1bec1ef8519068a 0x123437484830e0a 0x6341e08874805b)))) (q (q (q (w 0x26440f8383013a 0xc63e481b305fa 0xaec073825100f1 0x6ac33c8467005a) (w 0x6cc01886d900a6 0xf7c28c83450bca 0x1ba424187050df6 0x437e8701091a)) (q (w 0xa616b8028805b 0x156c46a808b10d1 0x17e4018805b08ce 0x192433a86d90c6e) (w 0x239c33287150356 0x1bec1a285e50852 0x1c1437e870105fa 0x6ac36a404f8fb2))) (q (q (w 0x215c3a740578db2 0x11440f808b0012 0xc407384bf0ab6 0x443ec87c9009e) (w 0x1c0402b81c508aa 0x1bf41a287050a32 0x1b6c00085e50df6 0xc449786e88063)) (q (w 0x115401486df005a 0x1b6c00086fd0e02 0xa637d80110e0a 0x1bdc17e85d70b99) (w 0x1bdc008801d0052 0x794154402d92d2 0x164433286930c22 0xb424184b10dd2))))) (q (q (q (q (w 0x437e86db0052 0x25a417e86fb003a 0x233a014c6f70022 0x1e140dd828300e6) (w 0xf9430286d90576 0x20143d786c507a2 0x10ec06782d7034a 0x1c72016c0010dfa)) (q (w 0xc61f281ab1152 0x20ca022c8a90e3d 0x120c18d807903de 0x11bc36f86f70366) (w 0x4439386f108ce 0x13340898750809f 0x16e073875080af 0x48c2d4800d0665))) (q (q (w 0x17fc34280cb0c76 0x19dc1a683810c9e 0x1ef43ea856f0d02 0x16c36c83e50356) (w 0x1bdc027831b00ae 0x1bf4299865b06c6 0x1b7c23684690e0a 0x1c9c378846708de)) (q (w 0x44014801d09f2 0x16a2006c0010db6 0x17fc3428123001e 0x78a007c6810cee) (w 0x235435b887f05b6 0x6041e881c50506 0x13e3de84d70db2 0x3c34282991175)))) (q (q (q (w 0x18ec18d804f0cee 0x66c246856f0c9e 0x1b7c00686e901de 0x1bf4234846d08de) (w 0x14cc37b82fd06c6 0x7439386f10e0a 0x436d80110052 0x39406182aa801b)) (q (w 0xfa44f081bd038e 0x34007c7010bae 0x1c9c37886f705fa 0x3600080110052) (w 0x1bf4006843b001d 0x1c9c37886f705fa 0x436d80110052 0x19c041817e801b))) (q (q (w 0xbf404c83ed118a 0xb2c3d7404f8366 0x9b41f281ab0646 0xbf402b80790db2) (w 0xa54336405b8366 0x6ac26c87af0cee 0x26a402786d907ca 0xb436f831b00b6)) (q (w 0x1bdc241848d0dd2 0x1bc4299865b001a 0x4400e84f90e4e 0x1bf436d843b0052) (w 0x26a2016c7050002 0x15c406815f013e 0xa0c36f86e90646 0x1b640c881a50336)))))) (q (q (q (q (q (w 0x10ec17e8031008a 0x1d4437440318e0a 0xc6c01880e701de 0x1bf42ce86f7005a) (w 0x1c9c3788533001a 0x436d8011003a 0xa4000800f0e0a 0x1c9c37886f705fa)) (q (w 0x3636d82b90022 0xc8c40681ef0fa5 0xad437881b30636 0x1b642a182e10512) (w 0x1b4443e886f1166 0x1c5433386df0cea 0x34245842912fa 0x241c36d85e50dee))) (q (q (w 0x437e87030b46 0x474378400f8df6 0x3c008c7010e4e 0x3e38386f7001a) (w 0x11bc2ea88ad0f71 0x1bf41a285e5034a 0x3418186fb0002 0xfe4273401d8db6)) (q (w 0x1b7a014c8c71382 0xa4380801d10c2 0x1c9c37889a30712 0x1c0c00785d5118e) (w 0x22007c6f7001a 0x220428182070032 0xc6c14281f50a4e 0x122c4be86df0fb2)))) (q (q (q (w 0x179400687070b46 0x25a400086fd0db6 0x25a403e86f7001e 0x4400786f7001a) (w 0x2292007c6f7001a 0x215435340118366 0x1b7c16b846f034a 0xa1415381ef0022)) (q (w 0xbec07385e5001a 0x1b6c00780f30de2 0xc6c00086fd0dee 0x7408e8700803b) (w 0x3c07986f1001a 0x1bdc00086fd0db6 0x7bc03686ec801f 0xdd40868126803b))) (q (q (w 0xcd41d3864d0612 0x1e2c1c48965119a 0x1c1c46384b706c2 0xb2c10a846f10aa) (w 0x437e8929064a 0x16f4142852b05f6 0x1ed2014c6df0dee 0xa42ea87070916)) (q (w 0x1bdc00686df034a 0x1b6c21d8969001e 0x22014c0010dfa 0xa43ec8011003a) (w 0x16f4142852b05f6 0x25a400786f7001a 0x1b4089401d8636 0xbec14288c31102))))) (q (q (q (q (w 0x3c4b4801d0636 0x270200ec00d0dee 0x176447c844d095e 0x3c00e87010e7e) (w 0x3e37b800d02e2 0x4e41c983d30121 0x55c0ad84d1027a 0x12c02882d708de)) (q (w 0x10ec07780cf0246 0x1ba424686db0336 0x7600086fd001e 0x48c26885dd06d9) (w 0x1bec36c805307c2 0xb616a891c8053 0x21bc2d184050fda 0x71447a870709a6))) (q (q (w 0x7436f87270de2 0x10ec37b800d050a 0x1ba424686db0336 0xc6c00086fd001e) (w 0x192433a86d10052 0x199c2ff86050e32 0x19a433086650e2a 0x1c0c48383450b22)) (q (w 0x1b6c0cd843b01de 0x1bf400786e9091a 0x426384550df6 0xd1c3cc85ba803b) (w 0x185432780d10d3e 0x17ec33a83910246 0xabc21c84850d72 0x1c1c3b980490b46)))) (q (q (q (w 0x25a40fa889b1102 0x342b482850a4e 0x66c21d80ef0dee 0x3c374848d0db6) (w 0x1bf400e84f90df6 0x1c1a00ec31b0002 0x23c4165832505fa 0x15fc0ed85430536)) (q (w 0x135c3a483d1129e 0x11fa014c0010dfa 0x1c1c14d840505aa 0x76c1a580290baa) (w 0x1bf42468749129e 0x1d244a780d10002 0x109439484970816 0x189c38a872d0d02))) (q (q (w 0x3bc2fe85fb0bfe 0x123436d819b0876 0x1c0c142852b0dd2 0x1bc437b86fd120e) (w 0x34007801d0e4e 0x25f436f40298002 0x1ba424686db0876 0xc6000800f0dfa)) (q (w 0x78c0e2822d1309 0x124026820d0db2 0x253c00580d10246 0x10842c580310e42) (w 0x3bc21284970816 0x123436d819b0876 0x1c0c142852b0dd2 0x3c37b86fd120e))))))) (q (q (q (q (q (q (w 0x3400e80290002 0x10ec2f186de8053 0x1bf4374848d0db6 0x1542018c001001e) (w 0x168c4788405005a 0x17542af8882805b 0x12143a4802d0e0e 0x1c6433a86d10062)) (q (w 0xa433087150cce 0x1b6c0cd843b01de 0xa1429586e9091a 0x1bdc37e89070e06) (w 0x3c00e87270de2 0x5b2014c001001a 0x203449080c5045a 0xaa415680db1352))) (q (q (w 0x23ec37186df05f2 0xd54103870700da 0x25a40fa807d1102 0x3429582850052) (w 0x437e843b0dee 0x7400786e90db6 0x120c492401d8636 0x1c5433884290e0e)) (q (w 0x1b7c067802f0bf6 0x1c9c37886af006a 0x3c37480ef0e06 0x176436d80010dfa) (w 0xa1437d801d0e02 0x1da014c00d0dee 0xd410380191072 0xad437881f51102)))) (q (q (q (w 0x1b6c14280290a4e 0x1bdc00e8701001a 0x1b842e240198636 0xc9402482e10246) (w 0xcd42a087870452 0x168c24d844d11d2 0x437e890701de 0x14ac2bf85431172)) (q (w 0xa142ec801907fe 0x1abc36f8193019e 0x1bdc39386f1001a 0x3c374801d0e02) (w 0x136c1ba40298db6 0xe2411983a1109e 0x236447a888306c2 0x22e401487070f6e))) (q (q (w 0x429582850b7a 0x641ff86f70bb2 0x1bc4006801d0e02 0x81a014c31b0e4e) (w 0x1bc40fa802512be 0xa1445c86db056a 0x641b180290ab2 0x1bdc00e87010bb2)) (q (w 0x242a00cc31b001a 0xbf42b383cb082a 0x1e1c1088819064a 0x10dc47483350a82) (w 0xffc142857f1172 0x1bdc00e87010bb2 0x6442c800d0a56 0x9636d80010dfa))))) (q (q (q (q (w 0xad437881f5040d 0x13141c28541045e 0x26b41f589c11216 0x14ac14288b9004a) (w 0x216400685d9001e 0x1b6c00086fd0032 0xc6c37b801d0e02 0x4aa006c6db0572)) (q (w 0x38449b400f8f12 0x660db8737026a 0x760db81c10ec5 0x166400580210e11) (w 0xd0c38d85f88043 0xbb4230402588de 0x166409589370dd2 0x9436f80df0042))) (q (q (w 0xa7400e848b0df6 0x131c00086fd121a 0x9b44064029801a 0x1e32001c7bb0006) (w 0x1b64386802d8e8e 0x1bec006802900de 0x1bf424584c7121a 0x5c0ac40298002)) (q (w 0xa40e086f10f12 0x9436f80030dd2 0x16e424585db0042 0x437e890d001a) (w 0x8638286fb098e 0x17442a1853307f5 0x2434381865b068a 0x1c1437d83df098e)))) (q (q (q (w 0xa600086fd0906 0x85c35082190c45 0x150c11f87db0aaa 0x26c354856d10c6) (w 0x19fc40286d90d82 0x1c141ef89510a66 0x123437484890906 0x1c1c27c80010dfa)) (q (w 0x9b40f889a4805f 0x4413b82168063 0xc0c0c181450062 0x63c30385d08063) (w 0x11d402e806f01f6 0x20340b54035801a 0x4ac36f89370062 0x104420986eb005e))) (q (q (w 0x243401480350032 0x6dc24186fb098e 0x1bf424686e90606 0x3401087070002) (w 0x133449b40298dee 0xb6c29688b0805f 0xbda022c00d088a 0x2122025c31d0ffe)) (q (w 0xbc025804501ba 0x96405386570db2 0x1b7c06f812b10c6 0x133c024846708de) (w 0x1924354867506de 0x10a40c886650e2a 0x1c0c32d88e7068a 0x24340108707001a)))))) (q (q (q (q (q (w 0x1c1437d83df098e 0x16ca017c0010dfa 0x19d438c87151126 0xe22022c5f90cee) (w 0x59c406808f013e 0x6dc018893702d6 0x4ac3eb84748063 0x6dc3e480310097)) (q (w 0x2092018c00d01be 0x1c6438a84210b16 0x1363c686770cea 0x7c4188404f8e0a) (w 0xa0c46a880d05b6 0x13e02786d880a3 0x11423786df00a2 0x1bf4382889b0b42))) (q (q (w 0x22402740518002 0xc0417b880d02de 0x119c095884900a2 0x11bc36f81c101be) (w 0x1c1444d85a1008a 0x1ba400680010dfa 0x1bc02686d8809f 0x1b7c01886e9009e)) (q (w 0x1684022846708de 0x1c14006802f1136 0x437e890d0df6 0xa40108707098e) (w 0xf9444840218dee 0x1b7c36c846f100a 0x340c881c10392 0xf4405986d88053)))) (q (q (q (w 0x1e1426a879100f6 0x1b1436186050cfa 0xf42378199100a 0x32406f811f0dbe) (w 0x4d442581330632 0x1ba4299848d0052 0x1bf400684510032 0xbe03a80298002)) (q (w 0x3437b87050042 0xed43f287968043 0x10a420f87d10c62 0x1c5439683dd0cfa) (w 0x11bc1a186b90d86 0x1dcc263890d0df6 0x437e87070916 0x153c29e82e48063))) (q (q (w 0x1c6436885b11166 0x243421486610cce 0x437e848b098e 0x203400f403d8b46) (w 0x1c0c2938271041a 0x119c234846d007a 0x40c37889370e0e 0xc436f80df0256)) (q (w 0x6dc2b482850ede 0x10a434d401f801a 0x7c2d986b90e2a 0x1bec09589370016) (w 0x122c0db84c7121a 0x1c1c2d180010dfa 0x1dbc01886df01be 0x2e0068569050a))))) (q (q (q (q (w 0x2c23a80fb0fad 0x1dbc01886df01be 0x2e2b4800d050a 0x149c2ab83410419) (w 0xbda00fc5d5050a 0x1fdc4dc83290462 0xf441f086d90392 0x10a438a867509a2)) (q (w 0x1bec142801f0e06 0x175426386fd121a 0x149c2ab85b4803f 0x10a421087030b16) (w 0x19dc33a87190e2a 0x1b642d083e109a2 0x7c23a806f02c2 0x11bc0cc80310baa))) (q (q (w 0x1bec1428569001a 0x1ba424684c7121a 0x7e00086fd0016 0x1b6437885750f11) (w 0x19d4368878d0e2e 0x2201ec7150cce 0x212440681f7125a 0x149c44082710416)) (q (w 0xa1401e84290e06 0x1234263890d0df6 0x70406f812b0dd2 0x58c4d0403d8dfa) (w 0x67c17086d9088a 0x119c4d488550e62 0x1bf44868285007a 0xca01ec6e9098e)))) (q (q (q (w 0x18c43cb4033850a 0x11b41a2872d07ba 0x1e9421c87d50cea 0xf840cf878d0d76) (w 0xf2026c5a3091a 0x1c1c02686d900de 0x1ba400f86df0066 0x1bf437d890d0016)) (q (w 0x15a4263800d0002 0x7e39d80188017 0xec19c89bd09f5 0xbb41bd837d0de2) (w 0x20444c843707a2 0x3403a86df0dc6 0x1dcc383848d0a56 0x1b9201dc0010dfa))) (q (q (w 0xec0e0803d88a2 0xd8c03a801f0dd2 0x22aa027c00d0016 0x8a42bc40519286) (w 0x1754142855711e6 0xde420b846480a7 0x10c023814f0262 0xbf42e381ff000e)) (q (w 0x8a41158579064a 0x14c26581e30426 0x422885630712 0x236403a820d0416) (w 0x14bc2ea852b050a 0x7c027800d0066 0x84005836300ea 0x97a003c6f7001a)))))))) (q (q (q (q (q (q (q (w 0x2032005c7e30e66 0x12ca010c6c912ae 0x256c2a686750e5a 0x1ba412c86d90fde) (w 0xa2c010881510ba 0x2c36f846d0382 0x168c01280450d76 0x1c1c3b985db0916)) (q (w 0x437e890d001a 0x1bec29183df098e 0xacc003400b8e0a 0x13e0818770808f) (w 0x3402380538de2 0x11e37b80070016 0xf7c0228585099d 0x67c4268934808b))) (q (q (w 0x1e2406e86d904ca 0xf7c15986f105fa 0x70406f812b0a46 0x119c23786df001a) (w 0x131c486848d008a 0x437e87050df6 0x218a02bc00b0dd2 0x99445e867b0d52)) (q (w 0x1bc43c480050db2 0x148c09580570566 0x70406f846707be 0x1234022846f0dbe) (w 0x1bec263890d0dd2 0x3400086fd0e0a 0x54c0948922800b 0xe40048015104e)))) (q (q (q (w 0xacc378816105fa 0x1b7c06f81c1000a 0x1234022846708de 0x243400580470dd2) (w 0x1bdc263800d0df6 0x437e8705000e 0x2e00f800c800b 0x208c36f401586c6)) (q (w 0x122c45380398e76 0x3400086fd0e0e 0x1140b0828a808b 0x24442800d06c6) (w 0x1ac02f86d9126e 0x340db801500e2 0x208c03d8916802b 0x1b7c05680df0382))) (q (q (w 0x119c23785f70e76 0x123445e80510d02 0x218a023c19f07ca 0x10dc06c85210b92) (w 0x241f28265008e 0x1c4035805f0db2 0x5437480290092 0x1bf4382800506c6)) (q (w 0x1c37b800d0002 0x563f4828a800b 0x437e848b0e0e 0x40c1454047801a) (w 0xc436f80df0256 0x69c0284057801a 0xa2436f86d908de 0x16e2ea876f10c2))))) (q (q (q (q (w 0x340db856900ae 0x437e890d008e 0x18241544057898e 0x21405889a11242) (w 0xa2409587890106 0x1bc436c81c101be 0xc4159804d0dbe 0x1bec2b4800d0e0e)) (q (w 0x15c37484c7121a 0x95a02ec0010dfa 0x1e3436c805f8512 0xacc38a86f10cea) (w 0x243437d800d0852 0x437e848d098e 0x66402840618baa 0x214c32b86df08de))) (q (q (w 0x1742ea80610e06 0x1234263890d001a 0x437e80570dd2 0x17c48c86d880af) (w 0xacc33286f10c92 0x341a2851d0852 0x437e890d0df6 0x88c45b405d898e)) (q (w 0x1c0c032c3450a3a 0xf84432801103f2 0x79401f86d9028a 0xbec3ec82a7006e) (w 0x37c15986f10206 0x15a400680310dbe 0x243402380570092 0x1bec26380010dfa)))) (q (q (q (w 0x1744298702807f 0x11c01f85d50ede 0x22240b7403f801a 0xb6c04482e1008f) (w 0x18c3c489230556 0x1bc436c81c101be 0xc4159804d0dbe 0x243437d800d0e0e)) (q (w 0xc600086fd098e 0xacc381807d0de1 0xfc374803100c2 0x32018c0570ad2) (w 0x1c1c24686e9002a 0x5600086fd0916 0x1ac36c89370089 0xd8c006801f00e2))) (q (q (w 0x3400086fd00b6 0x208a00fc0150062 0x1b7c0e087950f12 0x1b8c39d86f1007f) (w 0xd8c00687070566 0x1b7c0e087b0808b 0x1b640cf805108de 0x175415986f100be)) (q (w 0x1bf400f86e9008a 0x54018800d0002 0x86c3c48770802b 0x172c2e6855d0982) (w 0x7e00682fd0002 0x1e84035893713b1 0x117200cc1b70032 0x21cc12087fd0812)))))) (q (q (q (q (q (w 0xbbc173877f0e5a 0x22641c686b90d86 0x123423780810686 0xfc2d184ed09de) (w 0x1ba428b82b30de2 0x1dcc00684370032 0x11600086fd0e0e 0x86449186ff0f11)) (q (w 0x1cb443783af0c36 0xf4435c82ef05ce 0x123404083431132 0x1bf400680190dd2) (w 0xacc378803f0002 0x1dcc02287030ab2 0x10dc1b185690e0e 0x1bf40068031002a))) (q (q (w 0x7c378403f8002 0x3421b80190566 0xc400a803f0baa 0x1bdc2638007000a) (w 0x1e4de812a800b 0x1b7a00ac4750255 0x176c24580250006 0x1bf438284c70e0e)) (q (w 0x11d42b540038002 0x18b42f886768033 0x12a00fc3df099e 0x6dc23786df01be) (w 0x104c39b4031801a 0x39c24180350256 0xc18181b7000a 0x131c00086fd121a)))) (q (q (q (w 0xd637b800d0df6 0xf7c01a8765099d 0x131c48686fb0e0a 0x1437b80e70062) (w 0x22ca01ac0010dfa 0x16cc35c872d0542 0x1dbc383848b0b46 0x437e8035050a)) (q (w 0x14073800d0062 0x1dc400140358dee 0x1b640378006807f 0x1c1c36f848b114e) (w 0xfc142876f0022 0xbec15381f303de 0x1bdc0db80350de2 0x1bec006800501ce))) (q (q (w 0x131c00086fd121a 0x5840e08018800f 0x25d423787070dbe 0x437e800d003e) (w 0x1dcc17084608033 0x1c0c44d88c30e0e 0x243437d87050032 0x6626380010dfa)) (q (w 0x67c00fc5150f3d 0x12403786d907c2 0x1b7c0e080df0256 0x3424680e70dc6) (w 0x437e8703068a 0x1344288898e806b 0x8ac23783e1041a 0x64423a81e50db2))))) (q (q (q (q (w 0x193412b824d0dbe 0x23d417e816111c2 0xd438385d50066 0x1234073800d0e06) (w 0x437e80f90de2 0x1bc400c88e3050a 0x1c374848d01f2 0x437e86fb121a)) (q (w 0x1407386f7098e 0x66017800c800f 0x1932017c1c1088d 0xbc01d816109d2) (w 0x1ba407c86f10b7a 0xa14295820d0016 0xd8c03a80190e0a 0x3400086fd000e))) (q (q (w 0x1e00280e70dee 0x89c023400b8566 0xb6c40a86e905c2 0x70406f802102b2) (w 0x122c01286df1246 0x243400687070bb6 0x1c1400086fd098e 0x2c37887710df6)) (q (w 0x6600280e70dee 0x861a2851d0f3d 0x1b6438183e100c9 0x4401b81e503f2) (w 0xbec3ec8837054e 0x70406f812b0092 0x22cc01686d88023 0xc8c0b782e10112)))) (q (q (q (w 0x1ba4491827f05b6 0x1b7c0e080df0022 0x1c1c245846708de 0x6437b82b30de2) (w 0x1c37d84c7121a 0x1bf4006800501ce 0x147411140258002 0x86415f820e805b)) (q (w 0x248c204845d0d32 0x79401687970aa6 0x123c17083d9054e 0x22cc4378631101e) (w 0x1ae4361872d0cfa 0x122c2d180250b66 0x1bec07387070ee6 0x131c00086fd121a))) (q (q (w 0x6415986f10ad2 0x1dc437b8005000e 0x39c37b82b30de2 0xe200cc007000a) (w 0x1db4459402588de 0x942d986b90e5a 0x342d1800b0de2 0xd8c00280e70dee)) (q (w 0x1bf4383848b0032 0x237c4a9400b8002 0x584382800d0052 0x1bdc00682b30de2) (w 0x64003800501ce 0x114445140078016 0x9d416287430142 0x231c40d828910ca))))))) (q (q (q (q (q (q (w 0x962ea81b70ede 0x1ba407c87710de1 0x640058007004a 0x437e800501ce) (w 0x102002c6f7001a 0xe1c16440078b5a 0xb1c10b887b04a6 0xa0c46a80890256)) (q (w 0x17b2005c1c100de 0xc5412580df1236 0xc9c19586df0dd2 0x176c16b801d0006) (w 0x1bdc006870507be 0x131c48680050596 0x437e86fb053a 0x61401840038e0e))) (q (q (w 0x1f7405c880f08ce 0x19f416b86df01be 0xc8c17088b30da2 0xa74263890d003a) (w 0xb2c37b8285001a 0x1bec001848b000a 0x6600086fd0e0e 0x794381806f049d)) (q (w 0x1e3415184290db2 0x19f400c86e901f2 0x1b34368862f0cc6 0xc8c17088b30da6) (w 0xa340018285003a 0xb2c37b800d053a 0x131c48686fb000a 0x1bf4383848b0ee6)))) (q (q (q (w 0x5c19340038002 0x6440aa86df0bb6 0x14d433a881109ae 0x1c141ef89750e06) (w 0x131c48686fb0596 0x5e37e87070916 0x1b640378085001d 0x1b4433e878d01be)) (q (w 0xbec49088b30dd2 0x1b7c0e0844505c2 0x1bc400b828505ae 0xb2c37b800d0006) (w 0x131c48686fb000a 0x437e87070916 0x1eaa00bc2b30007 0x67c17083d5000e))) (q (q (w 0x1b64374832700aa 0x1b7c42e86c90382 0xb5c16682d50bb6 0x3438285230b46) (w 0x1bec00282cb0dee 0x122c3b984c7121a 0xc00086fd0e0e 0x42003c0170de2)) (q (w 0x131c48686fb0206 0x22449083228023 0x27242df40198512 0x22ca00ec48b0872) (w 0x17dc39680a902e6 0x1e343408675003a 0x1b6402a83e1033e 0x1ec00886e90032))))) (q (q (q (q (w 0x37c0b4816f026e 0x1bec233846908da 0x168c24584c7121a 0x4437e401d8382) (w 0x10e412285be8023 0x5cc05440258916 0x1a04012869d0bee 0x67c3c6802110d6)) (q (w 0x6436c805507c2 0x5a40b7813700f6 0x1bec00886e901be 0x15a424584c7121a) (w 0x1b7c00e81c10b46 0x1c16682d505ae 0x1dcc00180170de2 0x1bdc00282cb0e0e))) (q (q (w 0x4600086fd001a 0xc8c14481b110c9 0x70417d8103054e 0x21ac122869c804b) (w 0x1541f0819f0042 0x8da014c5a30916 0x1c642d7853103c2 0x248403188b30d96)) (q (w 0x6419189a105c2 0xeac01486d90512 0x4401286e91352 0xb5436f81c1003a) (w 0x15a42d182d7059a 0xc00b86f1000e 0x3438387730916 0x1bec00282cb0dee)))) (q (q (q (w 0x131c00086fd121a 0x9dc41882168007 0xb2c181832304da 0xb5c36f81c10006) (w 0x1e00686f7000a 0x1dac124809502e9 0x67c1e684390d02 0x5bc09b800b0db2)) (q (w 0x11a423680df02d2 0x131c48686fb08ce 0x1ba424687050382 0x10842c587e08017) (w 0x19dc33a87190e2a 0x168407c800b0bf2 0x1bec16586f70de2 0xb5416684c7121a))) (q (q (w 0x3400282d70dbe 0x1c1400386e9091a 0x239a005c0010dfa 0x1c0c36c80e7033e) (w 0x226c23a88d5005e 0x2c0b082fd13aa 0x3400386e9091a 0xc37d82cb0dee)) (q (w 0x1c1400282d70dbe 0xacc003c0010dfa 0x123437480530017 0x1bdc00180010dfa) (w 0x91c0554011801a 0x8449a86810f5a 0x1ba40cf83cd02ca 0x131c4868055009e)))))) (q (q (q (q (q (w 0x148c1ef86fd0b72 0x9a00bc7050df6 0x18c416840f03be 0x10c3c489130a92) (w 0x1b6413e87a91246 0x1bc40fd8259002e 0x400380110016 0xb5416680030596)) (q (w 0x1416b86df0382 0xa2a003c00d0dee 0x1c2ea80330f62 0xc16b86df0382) (w 0xe00286f7001a 0x70400180750079 0x1bdc00282d70dbe 0x212a003c2b3001a))) (q (q (w 0x1bc4228826b0bce 0x1b7c0e08003000e 0x3437b800505ae 0x1ed2002c2b10007) (w 0x1c1c24580030352 0x131c00086fd121a 0x6bc3ec8014800f 0x1ba2005c0df0206)) (q (w 0xc00580119316 0x3400286f10e0e 0xc15b80070dbe 0x561f989a8800f) (w 0xb7414088d70169 0x5400680df1296 0x560018317098e 0x122c00588a70dbd)))) (q (q (q (w 0x3400086fd0e0e 0x4ca00bc0050de2 0x5c36c81b50e76 0x1437883630206) (w 0x44006800700ea 0xc15b87070006 0x37c2f3812c802f 0x40c1b1873b0fb2)) (q (w 0xb8444c4019835e 0x36400481f3054e 0x1dcc03a88dd0262 0x5c21b80070916) (w 0x1ba408180010dfa 0x3438380031312 0xc15b80050de2 0x1b7c00c80108013))) (q (q (w 0x1437880070012 0x16001800d0e0e 0x1fa4003c9670005 0x1bea004c005001a) (w 0xb4c382401192a2 0xc263890d0df6 0x1d1200bc0010dfa 0xd140d4846f11d6)) (q (w 0x5c1838703120e 0x243437d8005001a 0xac4378848d098e 0x1bf400180090dd2) (w 0x5e00182b70002 0x6fc03780dd001d 0x241436c846701be 0x22bc33d86a90ca2))))) (q (q (q (q (w 0xb443f486e90342 0xc002800d000e 0x131c00086fd121a 0x1c141ef80170dbe) (w 0x3e00182b70df6 0x3403180830029 0x1ba40d686d90322 0x1b7c00780030342)) (q (w 0x7944c84015802e 0x6610682050a22 0x35428a833109e9 0x3409081d50536) (w 0x64024801e803b 0x107413d8593003a 0x17cc34287150c9a 0x19d407380f501ee))) (q (q (w 0x1e343ea86810cee 0xb44263890d07c2 0x1c0c1a289070006 0x1bec002800f060e) (w 0x1b7c00586e9091a 0x1bf40068007002e 0x19ac3ea40198002 0xa1c09580e70f12)) (q (w 0x6436c81bf00de 0x1c0c3748345091a 0x1bec00283070016 0x131c00086fd121a) (w 0x1b7c06f8007001e 0xc15b800d002e 0x16400a83128017 0xc3c0a383fd0116)))) (q (q (q (w 0x1c0d086e9000a 0x1b6400780170dbe 0x34001800b035a 0x123400486e88017) (w 0x1d82004c0010dfa 0x9e4149829b03aa 0x12ec32680c9137a 0x212c3f481d305a2)) (q (w 0x1b142f9807508a2 0x1b7c40286bf0d0e 0xc5c00280070a66 0x2c00684c70006) (w 0x25bc2948360801f 0x86c19c86d70902 0xf440078789020e 0x2014361867d09aa))) (q (q (w 0x436f81d308de 0x212c0c887e90012 0x1c299807508a2 0x131c0018317000a) (w 0x3e0058705001a 0x86c2338891124d 0x4c436c878907ca 0x14cc00780df037e)) (q (w 0xc03a884b0322 0x11440048705000e 0xc15b800b001a 0x4c44bc89bc8013) (w 0x14ac2658789001f 0x1c0008075060e 0x2c2288009000a 0xe00182b7001a))))))))) (q (q (q (q (q (w 0x5c449b86e713b5 0x1c0429d844f039a 0x24c440940058dee 0x437e8707000f) (w 0x188410240098dd2 0x2e06c89bd08ea 0x1d2c2e788951381 0x13dc004844f0906)) (q (w 0xb5c00680050002 0x1bc437b80030e02 0x2c11582f6802b 0x113c0e688ef0b86) (w 0x1efc2c589cc8017 0x1e8c0098715104a 0x15cc35286a30e32 0x2c12c89510a66))) (q (q (w 0xfc41cc86d90832 0x139444683d1127a 0x73400086fd09d6 0x113c37b82d70e0a) (w 0x2e00680030e02 0x11e425688950775 0x2400a800b1382 0x7342d086fb09ee)) (q (w 0x113c37b82d70e0a 0x1437480f90e02 0x1bf4378800d0006 0x175c1f440098002) (w 0x1ba400480070e0e 0x1bc400086fd000a 0xb5c382800d039a 0x1b7c00187010dee)))) (q (q (q (w 0xdcc27b84ea800f 0x1406f890f00ea 0x734227847b0a76 0x1c004c7010dee) (w 0x1e00680030002 0xb0c16f80050629 0x176414285c311de 0xc380800d000e)) (q (w 0x1c2ec85250dee 0x1bdc0018701001a 0xc00680010012 0x212a002c6f10562) (w 0x113c0dc89330046 0xb840f982a6800f 0xcb43a089bd024a 0x194435686a50c72))) (q (q (w 0x212c0e586d90022 0xb3c22786fb0e0a 0x1c37486df032e 0x1400684fd0dee) (w 0xcf2004c0030e02 0x62c0a88419070a 0x894383864d0426 0x36407e8263018e)) (q (w 0x65c004847500d2 0x437e86df059e 0x13f437b844f0e0a 0x1c0400280070dd2) (w 0x11d2004c00d0006 0x70c015884b01fa 0xc380844f0012 0x1ba2004c00d000a))))) (q (q (q (q (w 0x1d4007400b8e5e 0x137c30182028023 0x257410d893d08ce 0x2c38380110f12) (w 0x6440e582cf0db2 0x13f4003884b0dee 0x114c38280010dfa 0x2441e86df00ea)) (q (w 0x3400280030e02 0x1c0427e800c8013 0x3a005c0050006 0xc3808005089e) (w 0x92432a400f801a 0x894369847104c2 0xb8c2bb849b108a 0x81415285cc8023))) (q (q (w 0x24f43bd827b03ba 0x257400887070ba6 0xb3c00780e70f12 0x72c0e186d90dbe) (w 0x437e884b0322 0x113c00586f70012 0x1c0400280070dd2 0x1daa007c00d0006)) (q (w 0x984124849d0582 0x1b2c235847104ba 0x21142d182250da6 0xb440ce82e30aee) (w 0x128c1b984e08023 0x193410981510316 0x1b7c00887070ba6 0x31c09781370386)))) (q (q (w 0x1bc06c80fd0db2 0x1ba4007847500d2 0x437e844f000e 0x3400280030e02) (w 0x6c00586f70012 0x30e02 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h60 h64 h106 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u26 := (R (R (R Z4047 u60 60) u90 90) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u50 := (R (R (R Z4145 u60 60) u114 114) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have u62 := (R (R (R Z4165 u60 60) u124 124) u126 126)
  have good : Claims4 f s2290230 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z989,Z2056,Z3447⟩,⟨Z262,Z1224,(R Z2379 u126 126),Z3764⟩,⟨Z543,Z1588,Z2618,(R (R Z4138 u60 60) u124 124)⟩,⟨Z757,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2911,Z757⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1081 21),Z2193,Z3547⟩,⟨(R Z349 u69 69),(R u28 Z1347 28),Z2409,Z3825⟩,⟨Z565,Z1642,(R u50 Z2660 50),Z565⟩,⟨Z787,(R u101 Z1937 101),(R u57 Z3015 57),Z787⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1140 21),(R u106 Z2250 106),Z3644⟩,⟨(R u1 Z411 1),Z1470,Z2430,Z3877⟩,⟨(R Z639 u5 5),Z1770,(R (R (R Z2804 u114 114) u117 117) u126 126),(R Z639 u5 5)⟩,⟨Z815,(R u101 Z1987 101),(R Z3235 u64 64),Z815⟩⟩,⟨⟨Z177,Z1196,(R u101 Z2311 101),Z3718⟩,⟨(R u106 Z500 106),Z1553,Z2482,Z3965⟩,⟨Z708,(R Z1817 u97 97),Z2849,Z708⟩,⟨(R (R (R Z933 u81 81) u90 90) u114 114),Z2029,Z3317,(R (R (R Z933 u81 81) u90 90) u114 114)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R Z1039 u92 92),(R u57 Z2076 57),Z3467⟩,⟨Z287,Z1228,Z2387,Z3780⟩,⟨Z547,Z1595,(R (R Z2642 u113 113) u123 123),Z547⟩,⟨Z771,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z2923 57),Z771⟩⟩,⟨⟨Z88,(R u85 Z1106 85),Z2203,Z3568⟩,⟨Z375,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2414,Z3829⟩,⟨Z600,(R Z1657 u92 92),Z2683,Z600⟩,⟨Z793,Z1957,(R u57 Z3117 57),Z793⟩⟩,⟨⟨Z141,(R u85 Z1156 85),Z2256,Z3656⟩,⟨Z459,(R (R Z1496 u89 89) u125 125),Z2436,Z3881⟩,⟨Z650,Z1775,Z2813,Z650⟩,⟨Z820,(R u101 Z1997 101),(R (R Z3258 u123 123) u125 125),Z820⟩⟩,⟨⟨Z181,Z1203,(R u62 Z2332 62),Z3724⟩,⟨Z513,Z1570,Z2486,(R (R Z3978 u60 60) u124 124)⟩,⟨Z720,Z1829,Z2859,Z720⟩,⟨Z954,Z2042,Z3325,Z954⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1060 85),(R u122 (R u106 Z2155 106) 122),Z3510⟩,⟨(R Z298 u69 69),(R u28 (R u26 Z1289 26) 28),Z2391,Z3787⟩,⟨Z554,Z1599,Z2647,Z554⟩,⟨Z777,(R u37 Z1908 37),(R u57 Z2927 57),Z777⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1110 85),(R (R Z2219 u105 105) u123 123),Z3591⟩,⟨Z400,(R u28 (R u26 Z1395 26) 28),Z2418,Z3854⟩,⟨(R Z615 u92 92),(R u50 Z1728 50),Z2753,(R Z615 u92 92)⟩,⟨Z805,(R u37 Z1962 37),(R (R u62 (R Z3180 u58 58) 62) u64 64),Z805⟩⟩,⟨⟨Z156,(R u85 Z1167 85),(R u106 Z2264 106),Z3666⟩,⟨(R u26 Z473 26),(R u62 (R u26 Z1513 26) 62),Z2457,Z3885⟩,⟨(R Z668 u69 69),(R Z1788 u33 33),Z2824,(R Z668 u69 69)⟩,⟨Z825,Z2011,(R (R Z3263 u123 123) u125 125),Z825⟩⟩,⟨⟨Z185,Z1215,(R u62 Z2349 62),Z3752⟩,⟨Z521,Z1574,(R (R u50 Z2562 50) u58 58),(R (R Z4062 u60 60) u124 124)⟩,⟨Z724,Z1844,(R Z2884 u64 64),Z724⟩,⟨Z969,Z2046,Z3331,Z969⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1076,(R u106 (R Z2165 u105 105) 106),Z3524⟩,⟨Z331,(R u28 (R u26 Z1302 26) 28),Z2399,Z3820⟩,⟨Z558,(R Z1630 u64 64),Z2653,Z558⟩,⟨Z781,(R u101 Z1932 101),(R u57 Z3011 57),Z781⟩⟩,⟨⟨(R u65 Z117 65),Z1129,Z2228,Z3619⟩,⟨Z404,(R u28 (R u26 Z1406 26) 28),Z2425,Z3873⟩,⟨Z619,(R u106 Z1753 106),(R u62 Z2768 62),Z619⟩,⟨Z810,(R u37 Z1972 37),Z3211,Z810⟩⟩,⟨⟨Z172,Z1182,(R u37 Z2278 37),Z3683⟩,⟨(R u106 Z489 106),Z1529,(R Z2461 u64 64),(R (R Z3915 u60 60) u124 124)⟩,⟨Z695,Z1800,Z2838,Z695⟩,⟨(R u50 (R u26 Z901 26) 50),Z2022,Z3310,(R u50 (R u26 Z901 26) 50)⟩⟩,⟨⟨Z190,Z1220,(R u106 Z2366 106),Z3760⟩,⟨Z531,Z1584,Z2594,Z4078⟩,⟨Z748,Z1868,Z2907,Z748⟩,⟨Z980,Z2051,Z3412,Z980⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1012,Z2057,Z3454⟩,⟨Z284,Z1225,Z2382,Z3775⟩,⟨Z544,Z1589,Z2619,(R (R Z4151 u60 60) u124 124)⟩,⟨Z761,(R u101 Z1889 101),(R u57 Z2919 57),Z761⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1085 21),Z2194,Z3551⟩,⟨(R Z352 u69 69),Z1367,Z2411,Z3826⟩,⟨Z587,(R Z1653 u92 92),Z2666,Z587⟩,⟨Z788,(R u101 Z1938 101),(R u62 (R u57 Z3106 57) 62),Z788⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1142 21),(R u106 Z2251 106),Z3645⟩,⟨(R u65 Z434 65),(R u85 Z1475 85),Z2432,Z3878⟩,⟨Z645,Z1771,Z2806,Z645⟩,⟨Z816,(R u101 Z1988 101),(R Z3236 u64 64),Z816⟩⟩,⟨⟨Z178,Z1200,(R u101 Z2317 101),Z3719⟩,⟨(R u106 Z503 106),Z1563,Z2483,Z3966⟩,⟨Z717,Z1818,Z2850,Z717⟩,⟨(R (R (R Z934 u81 81) u90 90) u114 114),Z2030,Z3318,(R (R (R Z934 u81 81) u90 90) u114 114)⟩⟩⟩,⟨⟨⟨Z35,(R Z1040 u92 92),(R u57 Z2080 57),Z3501⟩,⟨Z288,Z1231,Z2388,Z3783⟩,⟨Z548,Z1596,(R Z2643 u113 113),Z548⟩,⟨Z773,Z1905,(R u57 Z2924 57),Z773⟩⟩,⟨⟨(R u1 Z100 1),(R u85 Z1107 85),Z2214,Z3569⟩,⟨Z378,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2415,Z3830⟩,⟨(R Z612 u92 92),(R Z1658 u92 92),Z2692,(R Z612 u92 92)⟩,⟨Z795,Z1958,(R u57 Z3118 57),Z795⟩⟩,⟨⟨Z150,(R u85 Z1157 85),Z2258,Z3661⟩,⟨(R u26 Z462 26),Z1500,Z2437,Z3882⟩,⟨Z651,Z1782,Z2814,Z651⟩,⟨Z821,(R u101 Z1998 101),(R (R Z3259 u123 123) u125 125),Z821⟩⟩,⟨⟨Z182,Z1205,(R u62 Z2339 62),Z3733⟩,⟨Z516,Z1571,Z2487,Z3980⟩,⟨Z721,Z1833,Z2875,Z721⟩,⟨Z956,Z2043,Z3327,Z956⟩⟩⟩,⟨⟨⟨Z61,(R u85 Z1062 85),(R u122 (R u106 Z2159 106) 122),Z3517⟩,⟨Z305,(R u28 (R u26 Z1290 26) 28),Z2392,Z3789⟩,⟨Z555,Z1600,(R u50 Z2648 50),Z555⟩,⟨Z778,(R u37 Z1909 37),(R u57 Z2928 57),Z778⟩⟩,⟨⟨Z113,(R u85 Z1111 85),(R (R Z2220 u105 105) u123 123),Z3608⟩,⟨Z401,(R u28 (R u26 Z1396 26) 28),Z2420,Z3861⟩,⟨(R Z616 u92 92),(R (R Z1734 u33 33) u42 42),(R u62 (R u50 Z2764 50) 62),(R Z616 u92 92)⟩,⟨Z806,(R u37 Z1969 37),(R (R u62 (R Z3181 u58 58) 62) u64 64),Z806⟩⟩,⟨⟨Z159,(R u85 Z1169 85),Z2267,Z3668⟩,⟨(R u26 Z476 26),(R u62 Z1516 62),(R Z2458 u64 64),Z3886⟩,⟨(R Z670 u69 69),Z1796,(R Z2829 u53 53),(R Z670 u69 69)⟩,⟨Z827,Z2016,Z3298,Z827⟩⟩,⟨⟨Z186,Z1216,(R Z2351 u42 42),Z3756⟩,⟨Z522,Z1580,(R (R u50 Z2563 50) u58 58),Z4064⟩,⟨Z741,Z1857,(R Z2885 u64 64),Z741⟩,⟨Z970,Z2047,Z3339,Z970⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u21 Z1077 21),Z2170,Z3525⟩,⟨Z334,(R (R u26 Z1313 26) u58 58),Z2401,Z3821⟩,⟨Z559,Z1634,Z2654,Z559⟩,⟨Z784,(R u101 Z1933 101),(R u57 Z3012 57),Z784⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1130 21),Z2230,Z3620⟩,⟨Z405,(R u28 (R u26 Z1408 26) 28),Z2426,Z3874⟩,⟨Z621,(R u106 Z1756 106),(R u62 (R u50 Z2770 50) 62),Z621⟩,⟨Z811,(R u37 Z1974 37),(R Z3232 u64 64),Z811⟩⟩,⟨⟨Z173,Z1189,(R u37 Z2281 37),Z3689⟩,⟨(R u106 Z492 106),Z1540,Z2468,(R (R Z3937 u60 60) u124 124)⟩,⟨Z697,Z1808,Z2839,Z697⟩,⟨(R u50 (R u26 Z903 26) 50),Z2023,(R (R Z3311 u124 124) u126 126),(R u50 (R u26 Z903 26) 50)⟩⟩,⟨⟨Z247,Z1221,(R u106 Z2368 106),Z3761⟩,⟨Z539,Z1585,Z2601,(R (R Z4111 u60 60) u124 124)⟩,⟨Z749,Z1869,Z2908,Z749⟩,⟨Z982,Z2052,Z3432,Z982⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1036 u92 92),Z2058,Z3458⟩,⟨Z285,Z1226,Z2383,Z3776⟩,⟨Z545,Z1591,Z2620,(R (R Z4162 u60 60) u124 124)⟩,⟨Z762,(R u101 Z1891 101),(R u57 Z2921 57),Z762⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1104 85),Z2195,Z3563⟩,⟨Z353,Z1384,Z2412,Z3827⟩,⟨Z592,(R Z1654 u92 92),Z2679,Z592⟩,⟨Z790,(R u101 Z1939 101),(R u62 (R u57 Z3111 57) 62),Z790⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1144 21),(R u106 Z2253 106),Z3652⟩,⟨(R u65 Z443 65),(R u85 Z1481 85),Z2434,Z3879⟩,⟨Z647,Z1773,Z2811,Z647⟩,⟨Z817,(R u101 Z1995 101),Z3237,Z817⟩⟩,⟨⟨Z179,Z1201,(R (R Z2325 u105 105) u125 125),Z3721⟩,⟨(R Z506 u90 90),Z1566,Z2484,Z3971⟩,⟨Z718,Z1819,(R Z2856 u117 117),Z718⟩,⟨Z936,Z2031,Z3321,Z936⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1041 u92 92),(R (R Z2086 u33 33) u42 42),Z3505⟩,⟨Z289,(R u57 (R u26 Z1239 26) 57),Z2389,Z3784⟩,⟨Z550,Z1597,(R (R Z2644 u113 113) u123 123),Z550⟩,⟨Z774,(R u37 Z1906 37),(R u57 Z2925 57),Z774⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1108 85),(R (R Z2217 u105 105) u123 123),Z3570⟩,⟨Z379,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2416,Z3832⟩,⟨Z613,Z1712,(R (R Z2694 u114 114) u124 124),Z613⟩,⟨Z797,(R u37 Z1959 37),(R u62 Z3178 62),Z797⟩⟩,⟨⟨Z152,(R u85 Z1158 85),(R u106 Z2260 106),Z3663⟩,⟨(R u26 Z465 26),(R u62 (R u26 Z1507 26) 62),Z2446,Z3883⟩,⟨Z654,Z1785,Z2815,Z654⟩,⟨Z822,(R u101 Z1999 101),(R (R Z3260 u123 123) u125 125),Z822⟩⟩,⟨⟨Z183,Z1213,(R u62 Z2343 62),Z3739⟩,⟨Z517,Z1572,(R u57 (R u50 Z2490 50) 57),(R (R Z4031 u60 60) u124 124)⟩,⟨Z722,Z1840,(R Z2880 u64 64),Z722⟩,⟨(R Z957 u17 17),Z2044,Z3328,(R Z957 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1066 85),(R u122 (R u106 Z2160 106) 122),Z3519⟩,⟨Z308,(R u28 (R u26 Z1299 26) 28),Z2394,Z3791⟩,⟨Z556,Z1605,(R u50 Z2650 50),Z556⟩,⟨Z779,(R u37 Z1910 37),(R (R u57 Z2929 57) u58 58),Z779⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1112 85),(R Z2221 u123 123),Z3613⟩,⟨Z402,(R u28 (R u26 Z1397 26) 28),Z2421,Z3866⟩,⟨(R Z617 u92 92),(R u106 Z1749 106),(R u50 Z2765 50),(R Z617 u92 92)⟩,⟨Z808,(R u37 Z1970 37),(R u62 (R Z3183 u58 58) 62),Z808⟩⟩,⟨⟨Z160,(R u85 Z1171 85),(R Z2274 u124 124),Z3670⟩,⟨(R Z481 u42 42),(R u62 (R u26 Z1518 26) 62),(R Z2459 u64 64),Z3896⟩,⟨Z687,Z1797,(R Z2832 u53 53),Z687⟩,⟨Z883,Z2017,Z3299,Z883⟩⟩,⟨⟨Z187,Z1217,(R u106 Z2356 106),Z3758⟩,⟨Z525,Z1582,(R (R u50 Z2565 50) u58 58),Z4070⟩,⟨Z746,Z1865,Z2902,Z746⟩,⟨Z971,Z2048,Z3349,Z971⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u21 Z1078 21),Z2191,Z3545⟩,⟨Z335,Z1341,Z2402,Z3823⟩,⟨Z560,Z1636,Z2657,Z560⟩,⟨Z785,(R u101 Z1934 101),(R u57 Z3013 57),Z785⟩⟩,⟨⟨(R u65 Z125 65),(R u21 Z1131 21),Z2232,Z3632⟩,⟨Z406,Z1447,Z2427,Z3875⟩,⟨Z622,(R (R Z1761 u97 97) u114 114),(R u62 (R u50 Z2771 50) 62),Z622⟩,⟨Z813,Z1983,(R Z3233 u64 64),Z813⟩⟩,⟨⟨Z175,Z1190,Z2299,Z3703⟩,⟨Z496,(R (R Z1548 u90 90) u126 126),Z2470,Z3940⟩,⟨Z700,Z1811,Z2840,Z700⟩,⟨Z921,Z2025,(R (R Z3313 u124 124) u126 126),Z921⟩⟩,⟨⟨Z258,Z1222,Z2370,Z3762⟩,⟨Z541,Z1586,Z2615,(R (R Z4130 u60 60) u124 124)⟩,⟨Z751,Z1870,Z2909,Z751⟩,⟨(R Z985 u81 81),Z2053,Z3433,(R Z985 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1037 u92 92),Z2060,Z3460⟩,⟨Z286,Z1227,Z2385,Z3778⟩,⟨Z546,Z1592,(R (R Z2641 u113 113) u123 123),(R (R Z4166 u60 60) u124 124)⟩,⟨Z768,(R u101 Z1895 101),(R u57 Z2922 57),Z768⟩⟩,⟨⟨Z87,(R u85 Z1105 85),Z2196,Z3564⟩,⟨Z370,(R (R Z1388 u89 89) u92 92),Z2413,Z3828⟩,⟨Z598,(R Z1655 u92 92),Z2680,Z598⟩,⟨Z792,(R u101 Z1941 101),(R u62 (R u57 Z3112 57) 62),Z792⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1145 21),Z2254,Z3654⟩,⟨(R (R Z455 u89 89) u105 105),(R u85 Z1487 85),Z2435,Z3880⟩,⟨Z648,Z1774,Z2812,Z648⟩,⟨Z819,(R u101 Z1996 101),Z3257,Z819⟩⟩,⟨⟨Z180,Z1202,Z2329,Z3722⟩,⟨Z512,Z1569,Z2485,Z3972⟩,⟨Z719,Z1820,(R Z2858 u117 117),Z719⟩,⟨Z945,Z2034,Z3322,Z945⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u106 Z2154 106),Z3508⟩,⟨Z291,(R u57 (R u26 Z1242 26) 57),Z2390,Z3786⟩,⟨Z551,Z1598,(R (R Z2646 u113 113) u123 123),Z551⟩,⟨Z775,(R u37 Z1907 37),(R u57 Z2926 57),Z775⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1109 85),(R Z2218 u105 105),Z3579⟩,⟨Z382,(R (R Z1393 u89 89) u123 123),Z2417,Z3835⟩,⟨(R Z614 u92 92),(R u50 Z1724 50),(R (R Z2699 u114 114) u124 124),(R Z614 u92 92)⟩,⟨Z804,(R u37 Z1961 37),(R (R u62 (R Z3179 u58 58) 62) u64 64),Z804⟩⟩,⟨⟨Z154,(R u85 Z1166 85),(R u106 Z2262 106),Z3665⟩,⟨(R u26 Z471 26),(R u26 Z1512 26),(R Z2456 u64 64),Z3884⟩,⟨(R Z665 u69 69),(R Z1787 u33 33),Z2823,(R Z665 u69 69)⟩,⟨Z823,(R u101 Z2000 101),(R Z3261 u125 125),Z823⟩⟩,⟨⟨Z184,Z1214,(R u62 Z2345 62),Z3742⟩,⟨Z519,Z1573,(R u50 Z2560 50),Z4050⟩,⟨Z723,Z1843,(R Z2881 u64 64),Z723⟩,⟨Z967,Z2045,Z3330,Z967⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u106 Z2161 106),Z3521⟩,⟨Z309,(R u28 (R u26 Z1300 26) 28),Z2395,Z3792⟩,⟨Z557,Z1606,(R u50 Z2651 50),Z557⟩,⟨Z780,(R u37 Z1912 37),(R u57 Z3010 57),Z780⟩⟩,⟨⟨(R u65 Z116 65),Z1128,Z2223,Z3615⟩,⟨Z403,(R u28 (R u26 Z1405 26) 28),Z2424,Z3868⟩,⟨Z618,Z1751,(R u62 Z2767 62),Z618⟩,⟨Z809,(R u37 Z1971 37),(R (R u62 (R Z3184 u58 58) 62) u64 64),Z809⟩⟩,⟨⟨Z161,Z1180,Z2276,Z3680⟩,⟨Z486,(R u62 (R u26 Z1519 26) 62),(R Z2460 u64 64),Z3897⟩,⟨Z694,Z1799,Z2837,Z694⟩,⟨(R u50 (R u26 Z898 26) 50),Z2019,Z3300,(R u50 (R u26 Z898 26) 50)⟩⟩,⟨⟨Z189,Z1219,(R u106 Z2362 106),Z3759⟩,⟨Z530,Z1583,(R (R u50 Z2567 50) u58 58),(R (R Z4076 u60 60) u124 124)⟩,⟨Z747,Z1866,Z2906,Z747⟩,⟨Z972,Z2049,Z3399,Z972⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u21 Z1080 21),Z2192,Z3546⟩,⟨Z346,(R u28 Z1346 28),Z2408,Z3824⟩,⟨Z564,Z1641,(R u50 Z2659 50),Z564⟩,⟨Z786,(R u101 Z1935 101),(R u57 Z3014 57),Z786⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1133 21),Z2241,Z3635⟩,⟨(R u1 Z408 1),(R u21 Z1461 21),Z2428,Z3876⟩,⟨Z630,Z1765,Z2795,Z630⟩,⟨Z814,(R u101 Z1985 101),(R Z3234 u64 64),Z814⟩⟩,⟨⟨Z176,Z1195,(R u101 Z2304 101),Z3716⟩,⟨(R u106 Z498 106),(R (R Z1551 u90 90) u126 126),Z2477,(R (R Z3958 u60 60) u124 124)⟩,⟨Z707,(R Z1814 u97 97),Z2841,Z707⟩,⟨(R (R (R Z931 u81 81) u90 90) u114 114),Z2028,(R (R Z3316 u124 124) u126 126),(R (R (R Z931 u81 81) u90 90) u114 114)⟩⟩,⟨⟨Z261,Z1223,(R u106 Z2373 106),Z3763⟩,⟨Z542,Z1587,Z2616,Z4132⟩,⟨Z755,(R u37 Z1879 37),Z2910,Z755⟩,⟨(R Z988 u81 81),Z2054,Z3439,(R Z988 u81 81)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
