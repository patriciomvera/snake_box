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
private def s2518449 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3244399) (lf 155653) (lf 155653)) (lf 88521357598865) (lf 56630687883271) (lf 13134568226422340206660)) (node (node (lf 110510650499207) (lf 117657945423896) (lf 110510650499207) (lf 110510650499207)) (lf 10994736881380318609442) (lf 7449747535) (lf 62129856897103)) (node (node (lf 10182728842672787832836) (lf 876579) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 106114751766673) (lf 1613973) (lf 8523833403)) (node (node (lf 120407194837147) (lf 13422362691) (lf 120407194837147) (lf 120407194837147)) (lf 69823216705567) (lf 123709890863261) (lf 3309867))) (node (node (node (lf 1089541) (lf 3473785) (lf 1089541) (lf 1089541)) (lf 8265006124671624773776) (lf 57729796874311) (lf 130857387475110)) (node (node (lf 24740957921293) (lf 10469531676) (lf 24740957921293) (lf 24740957921293)) (lf 7315365933) (lf 16040714383) (lf 8855513644349823500462)) (node (node (lf 47830836371475) (lf 117659019165736) (lf 47830836371475) (lf 47830836371475)) (lf 11363464594523139899412) (lf 122060287959238) (lf 140754603065566)) (node (node (lf 85837127663781805736280084) (lf 1597564) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 140200551866527) (lf 52232641437727) (lf 3227973))) (node (node (node (lf 7231862348606289805445) (lf 3473791) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1368103) (lf 1679555) (lf 7584161865)) (node (node (lf 43432789811215) (lf 10603749406) (lf 43432789811215) (lf 43432789811215)) (lf 7449485359) (lf 101553901283135817486237712) (lf 9445818464107210014928)) (node (node (lf 118208171532435) (lf 819252) (lf 118208171532435) (lf 118208171532435)) (lf 434217) (lf 15101272279) (lf 3326211)) (node (node (lf 86441664369572614550798358) (lf 15772336214) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 141300197630113) (lf 140202699579599) (lf 3359063))) (node (node (node (lf 11208417415) (lf 126453501706256) (lf 11208417415) (lf 11208417415)) (lf 1384489) (lf 5167947789) (lf 1958123)) (node (node (lf 7674638256168252850316) (lf 12885426211) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62126769446959) (lf 132506252353681) (lf 1040503)) (node (node (lf 84122774184073) (lf 15772074038) (lf 84122774184073) (lf 84122774184073)) (lf 68723839311917) (lf 14967087323) (lf 3277079)) (node (node (lf 18144022437905) (lf 15435915366) (lf 18144022437905) (lf 18144022437905)) (lf 55530236715013) (lf 12986944728738600452128) (lf 3539297)))) (node (node (node (node (lf 286739) (lf 3375473) (lf 286739) (lf 286739)) (lf 123708011454623) (lf 118211393167559) (lf 1892455)) (node (node (lf 84122371432581) (lf 10201423896) (lf 84122371432581) (lf 84122371432581)) (lf 1925293) (lf 5302181903) (lf 69826438291535)) (node (node (lf 10537312403) (lf 16107044899) (lf 10537312403) (lf 10537312403)) (lf 132503030800529) (lf 52232775721031) (lf 1711436586065690716)) (node (node (lf 102815008776339) (lf 15033172035) (lf 102815008776339) (lf 102815008776339)) (lf 96111964126363120197550110) (lf 53332690034775) (lf 3391797))) (node (node (node (lf 4630683653) (lf 3219847) (lf 4630683653) (lf 4630683653)) (lf 417827) (lf 99135754527523827993837576) (lf 57731273498697)) (node (node (lf 95117487743109) (lf 123155772080156) (lf 95117487743109) (lf 95117487743109)) (lf 11879686285) (lf 62127843434569) (lf 62129856946281)) (node (node (lf 47832446984199) (lf 11275165736) (lf 47832446984199) (lf 47832446984199)) (lf 105015642742935) (lf 122060220711062) (lf 140203706269886)) (node (node (lf 88521223397525) (lf 123158724870216) (lf 88521223397525) (lf 88521223397525)) (lf 140200551768223) (lf 123710025195735) (lf 3424585))) (node (node (node (lf 4764852231) (lf 85771570872336) (lf 4764852231) (lf 4764852231)) (lf 100617059377319) (lf 1794255) (lf 132506789404873)) (node (node (lf 96217938911367) (lf 123155906297886) (lf 96217938911367) (lf 96217938911367)) (lf 11879702695) (lf 132506252353743) (lf 9445818464106941382832)) (node (node (lf 118209782210711) (lf 16107044916) (lf 118209782210711) (lf 118209782210711)) (lf 335897) (lf 123709622509721) (lf 3383707)) (node (node (lf 122606352326799) (lf 15033204832) (lf 122606352326799) (lf 122606352326799)) (lf 9445602264933595480224) (lf 9371954918371161194702) (lf 3490139))) (node (node (node (lf 1122313) (lf 139647641436176) (lf 1122313) (lf 1122313)) (lf 92919941079177) (lf 14027432133) (lf 62129722662957)) (node (node (lf 1543675923) (lf 1335363) (lf 1543675923) (lf 1543675923)) (lf 62126769446953) (lf 8855446076609906966672) (lf 8523800679)) (node (node (lf 720660063086346376) (lf 12885450816) (lf 720660063086346376) (lf 720660063086346376)) (lf 68723570745373) (lf 1810525) (lf 3326235)) (node (node (lf 53330676293663) (lf 139653412798566) (lf 53330676293663) (lf 53330676293663)) (lf 112713432342661) (lf 123709890961617) (lf 3457381)))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (lf 106113677893777) (lf 127007083520135) (lf 108203214755541699262988326)) (node (node (lf 110511187370117) (lf 139648178307096) (lf 110511187370117) (lf 110511187370117)) (lf 1532067) (lf 14027448519) (lf 110621361574202983892762670)) (node (node (lf 10537312389) (lf 17046683683) (lf 10537312389) (lf 10537312389)) (lf 3959857203) (lf 103367511432038939215151174) (lf 2089087)) (node (node (lf 981886983952629915) (lf 15435874371) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115691372719) (lf 53332690001951) (lf 3522875))) (node (node (node (lf 11074084997) (lf 3441021) (lf 11074084997) (lf 11074084997)) (lf 1351717) (lf 110514274869385) (lf 7047274569)) (node (node (lf 112711552868493) (lf 131951865233436) (lf 112711552868493) (lf 112711552868493)) (lf 15906218149) (lf 62127843418185) (lf 13577312605488510992464)) (node (node (lf 118207768879251) (lf 139649252048936) (lf 118207768879251) (lf 118207768879251)) (lf 12282282134) (lf 53332287348761) (lf 141303419248833)) (node (node (lf 8117414157133615939732) (lf 15772221512) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4362575921) (lf 140202833862871) (lf 3195211))) (node (node (node (lf 79187223900077411688054791) (lf 92368640737296) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 127005875314855) (lf 1053962173398220994) (lf 131957033582792)) (node (node (lf 1187857) (lf 10604216350) (lf 1187857) (lf 1187857)) (lf 12819226791) (lf 132505178579145) (lf 974931)) (node (node (lf 7896026202252887867526) (lf 12214362166) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12819341499) (lf 14564270233) (lf 3326221)) (node (node (lf 8191075032088930599054) (lf 131956428636256) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 565315) (lf 1843297) (lf 3211615))) (node (node (node (lf 40133315338245) (lf 10939990040) (lf 40133315338245) (lf 40133315338245)) (lf 792726454291169416) (lf 14832738501) (lf 68726792429613)) (node (node (lf 10134659219) (lf 14362001443) (lf 10134659219) (lf 10134659219)) (lf 106114751783081) (lf 5839151123) (lf 7986798647)) (node (node (lf 972865490711134344) (lf 123158187999296) (lf 972865490711134344) (lf 972865490711134344)) (lf 105565801365676) (lf 68725987057693) (lf 3178789)) (node (node (lf 53330676293661) (lf 1925244) (lf 53330676293661) (lf 53330676293661)) (lf 1630279) (lf 9445746397716005191888) (lf 3408231)))) (node (node (node (node (lf 1597575) (lf 3375481) (lf 1597575) (lf 1597575)) (lf 123708011454617) (lf 7896134315035445444742) (lf 130857454854310)) (node (node (lf 110512261177481) (lf 92369446043676) (lf 110512261177481) (lf 110512261177481)) (lf 3288703013) (lf 14966972615) (lf 140203907735759)) (node (node (lf 30238650343447) (lf 105564391079976) (lf 30238650343447) (lf 30238650343447)) (lf 3557187605) (lf 103367511432038939215052822) (lf 14093884496544902398014)) (node (node (lf 33537319477275) (lf 1925315) (lf 33537319477275) (lf 33537319477275)) (lf 140200686117039) (lf 69825364451415) (lf 3522881))) (node (node (node (lf 13221601413) (lf 3359103) (lf 13221601413) (lf 13221601413)) (lf 55528894275589) (lf 8560262142083443769480) (lf 62129454227497)) (node (node (lf 918828892453732493) (lf 92369580261406) (lf 918828892453732493) (lf 918828892453732493)) (lf 1433647) (lf 62128917192777) (lf 141303419363537)) (node (node (lf 100615582834823) (lf 1597492) (lf 100615582834823) (lf 100615582834823)) (lf 532535) (lf 6510288969) (lf 3195139)) (node (node (lf 1302559) (lf 123159664394326) (lf 1302559) (lf 1302559)) (lf 106115691323553) (lf 140202833862815) (lf 3342667))) (node (node (node (lf 13355786375) (lf 9664225296) (lf 13355786375) (lf 13355786375)) (lf 127005875298439) (lf 7315529805) (lf 893035)) (node (node (lf 114909770817673) (lf 426019) (lf 114909770817673) (lf 114909770817673)) (lf 16040583343) (lf 132505178579089) (lf 1007667)) (node (node (lf 2214797333) (lf 123157516910646) (lf 2214797333) (lf 2214797333)) (lf 68723839311931) (lf 6376104027) (lf 3227925)) (node (node (lf 1318945) (lf 1925220) (lf 1318945) (lf 1318945)) (lf 1614019) (lf 53332555735073) (lf 3440993))) (node (node (node (lf 40134926082057) (lf 105563317338136) (lf 40134926082057) (lf 40134926082057)) (lf 1044931881915957384) (lf 8707854109071898083468) (lf 131957302050988)) (node (node (lf 1220629) (lf 819235) (lf 1220629) (lf 1220629)) (lf 132503030849681) (lf 14564237461) (lf 8523849851)) (node (node (lf 50029859676187) (lf 15772155968) (lf 50029859676187) (lf 50029859676187)) (lf 69823350956087) (lf 123709890977949) (lf 3309863)) (node (node (lf 88521357631641) (lf 139654083887216) (lf 88521357631641) (lf 88521357631641)) (lf 47833655336967) (lf 9445746397715736690848) (lf 3260781))))) (node (node (node (node (node (lf 286725) (lf 3285391) (lf 286725) (lf 286725)) (lf 106113677910169) (lf 98530627489893313900199942) (lf 13134568226422340206628)) (node (node (lf 92919001325703) (lf 123155503644696) (lf 92919001325703) (lf 92919001325703)) (lf 1433773) (lf 5436465167) (lf 62129856897071)) (node (node (lf 10182836931262867980292) (lf 1925155) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 132504104607917) (lf 120960776175764) (lf 68727732019293)) (node (node (lf 102814874558611) (lf 13423370312) (lf 102814874558611) (lf 102814874558611)) (lf 69823216672815) (lf 14832738461) (lf 3326251))) (node (node (node (lf 4630585349) (lf 3506553) (lf 4630585349) (lf 4630585349)) (lf 1335331) (lf 48933166964745) (lf 1908841)) (node (node (lf 42333143965709) (lf 13087506460) (lf 42333143965709) (lf 42333143965709)) (lf 7315234829) (lf 8781650092566125265038) (lf 9372026984762365821102)) (node (node (lf 47832446984211) (lf 123156577386536) (lf 47832446984211) (lf 47832446984211)) (lf 1499191) (lf 999917878962077846) (lf 140754603065534)) (node (node (lf 85837127663781805736280076) (lf 17046683715) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 105015642808479) (lf 69825364418591) (lf 3342661))) (node (node (node (lf 1543577607) (lf 3506559) (lf 1543577607) (lf 1543577607)) (lf 56628540203047) (lf 1794253) (lf 7584161833)) (node (node (lf 87420906365063) (lf 13087522846) (lf 87420906365063) (lf 87420906365063)) (lf 4228243495) (lf 123709085573321) (lf 9445818464107210014896)) (node (node (lf 118209782145171) (lf 15435874356) (lf 118209782145171) (lf 118209782145171)) (lf 434201) (lf 14564384969) (lf 3350935)) (node (node (lf 86441664369572614550765582) (lf 131955757547606) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 869299194305052832) (lf 122609976598687) (lf 3424599))) (node (node (node (lf 13355901063) (lf 15771762704) (lf 13355901063) (lf 13355901063)) (lf 26940786663433) (lf 7315628109) (lf 1941613)) (node (node (lf 7674638256168252850312) (lf 12886237248) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62125695688721) (lf 8855446076609906966728) (lf 974951)) (node (node (lf 88520954929289) (lf 131953610063926) (lf 88520954929289) (lf 88520954929289)) (lf 68723839311901) (lf 14832853147) (lf 3326231)) (node (node (lf 35736342749209) (lf 15772467302) (lf 35736342749209) (lf 35736342749209)) (lf 11953832472922519257092) (lf 12986944728738332016672) (lf 3375461)))) (node (node (node (node (lf 9518817198302440767492) (lf 3408241) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88521223381137) (lf 127007486189767) (lf 61029942616135)) (node (node (lf 92918464454789) (lf 15771828248) (lf 92918464454789) (lf 92918464454789)) (lf 1433763) (lf 7449862223) (lf 69826438291503)) (node (node (lf 86321931657349) (lf 16107462768) (lf 86321931657349) (lf 86321931657349)) (lf 132504104607889) (lf 48934106488855) (lf 1711436586065690684)) (node (node (lf 120407194820755) (lf 15033983072) (lf 120407194820755) (lf 120407194820755)) (lf 106115691405495) (lf 53332690034719) (lf 3506485))) (node (node (node (lf 4630814725) (lf 3375485) (lf 4630814725) (lf 4630814725)) (lf 811043) (lf 99135754527527676485877768) (lf 57731273498665)) (node (node (lf 112709673787525) (lf 126454307012636) (lf 112709673787525) (lf 112709673787525)) (lf 15906250925) (lf 62128917192783) (lf 62129856946257)) (node (node (lf 84022336846697872777953286) (lf 15771959336) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 104465886920854) (lf 1777753) (lf 141304358904033)) (node (node (lf 121506572230797) (lf 13422592072) (lf 121506572230797) (lf 121506572230797)) (lf 7084410014100092207262) (lf 140202833862875) (lf 3457353))) (node (node (node (lf 2617434119) (lf 86871082516496) (lf 2617434119) (lf 2617434119)) (lf 96218610196615) (lf 1925327) (lf 132506789404841)) (node (node (lf 113811198828687) (lf 126454441230366) (lf 113811198828687) (lf 113811198828687)) (lf 12819243183) (lf 123709085573265) (lf 9445818463007429755056)) (node (node (lf 118209782145159) (lf 1015860) (lf 118209782145159) (lf 118209782145159)) (lf 1531963) (lf 119311441666201) (lf 3522823)) (node (node (lf 105014032031887) (lf 126458870415456) (lf 105014032031887) (lf 105014032031887)) (lf 1153027620231053472) (lf 8265145767599913156766) (lf 3178845))) (node (node (node (lf 40133315338247) (lf 85772107743256) (lf 40133315338247) (lf 40133315338247)) (lf 128104447402149) (lf 14832771277) (lf 68727060930637)) (node (node (lf 1812111379) (lf 1597603) (lf 1812111379) (lf 1812111379)) (lf 62125695639569) (lf 8855446076609906933904) (lf 8523800663)) (node (node (lf 7969714099905612644488) (lf 13087801408) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 95507501207548606221221916) (lf 68725987057755) (lf 3522845)) (node (node (lf 18143888220177) (lf 16107044971) (lf 18143888220177) (lf 18143888220177)) (lf 13490495621) (lf 141302345474257) (lf 3506533)))) (node (node (node (node (lf 1597573) (lf 3359091) (lf 1597573) (lf 1597573)) (lf 123708011454621) (lf 127008023109831) (lf 108203214782563847118569510)) (node (node (lf 110512261111941) (lf 86871887822876) (lf 110512261111941) (lf 110512261111941)) (lf 1925307) (lf 14966989007) (lf 140203907735783)) (node (node (lf 702645114753925252) (lf 17046986878) (lf 702645114753925252) (lf 702645114753925252)) (lf 3557187603) (lf 103366625961301253300994070) (lf 69826438225983)) (node (node (lf 981886983818403986) (lf 15436636262) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115691372703) (lf 69825498701903) (lf 3178813))) (node (node (node (lf 13221568645) (lf 3473789) (lf 13221568645) (lf 13221568645)) (lf 55528357437477) (lf 8560262142083443769540) (lf 7047274537)) (node (node (lf 112710479093893) (lf 139648446742556) (lf 112710479093893) (lf 112710479093893)) (lf 12684992653) (lf 44535388905489) (lf 13577312605488510992432)) (node (node (lf 87421443301511) (lf 12214255668) (lf 87421443301511) (lf 87421443301511)) (lf 104465886920854) (lf 5973401673) (lf 141304291786976)) (node (node (lf 8117414157133615939724) (lf 131954818023496) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 11806208975238779502624) (lf 123710025162911) (lf 3244363))) (node (node (node (lf 9597689991) (lf 9664102416) (lf 9597689991) (lf 9597689991)) (lf 127004935774343) (lf 1679437) (lf 131957033582760)) (node (node (lf 26940249612297) (lf 139648580960286) (lf 26940249612297) (lf 26940249612297)) (lf 11745419407) (lf 114912724066449) (lf 974899)) (node (node (lf 7896026205551422750854) (lf 13087719478) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12685107355) (lf 123709622395033) (lf 3522833)) (node (node (lf 8191210140627843104918) (lf 15033401440) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 581699) (lf 53332690051153) (lf 3318163))) (node (node (node (lf 40133852209157) (lf 92369177608216) (lf 40133852209157) (lf 40133852209157)) (lf 1044931881915957412) (lf 15906480325) (lf 110016382146554406048989228)) (node (node (lf 10403094675) (lf 14362632278) (lf 10403094675) (lf 10403094675)) (lf 132503030849705) (lf 6107586579) (lf 7986667575)) (node (node (lf 972865490711117960) (lf 12885721152) (lf 972865490711117960) (lf 972865490711117960)) (lf 103916332482716) (lf 68725718491165) (lf 3326245)) (node (node (lf 53328528744465) (lf 17046683755) (lf 53328528744465) (lf 53328528744465)) (lf 47834058006599) (lf 8302034753247350751392) (lf 3424615)))) (node (node (node (node (lf 1335443) (lf 3408249) (lf 1335443) (lf 1335443)) (lf 123708011454609) (lf 8486430125394151096454) (lf 1071984270166769830)) (node (node (lf 110512261243017) (lf 10469408796) (lf 110512261243017) (lf 110512261243017)) (lf 4094042157) (lf 16040714439) (lf 140203907735727)) (node (node (lf 47830836387863) (lf 11274838056) (lf 47830836387863) (lf 47830836387863)) (lf 33538661834773) (lf 122610110881991) (lf 14093884496544365527102)) (node (node (lf 51129237069837) (lf 16107044931) (lf 51129237069837) (lf 51129237069837)) (lf 140200686117023) (lf 52232909938719) (lf 3547567))) (node (node (node (lf 11074183301) (lf 3383707) (lf 11074183301) (lf 11074183301)) (lf 88253503491431971867082756) (lf 8560262142083443753096) (lf 7047258185)) (node (node (lf 918828892453707908) (lf 10603626526) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288719399) (lf 53331750363153) (lf 132507191877809)) (node (node (lf 118207768879239) (lf 13422362676) (lf 118207768879239) (lf 118207768879239)) (lf 450601) (lf 53332287234073) (lf 3227907)) (node (node (lf 34636831121431) (lf 14362116182) (lf 34636831121431) (lf 34636831121431)) (lf 141300197744817) (lf 140202699612375) (lf 3391821))) (node (node (node (lf 10134610055) (lf 13087408144) (lf 10134610055) (lf 10134610055)) (lf 8486285992611741450374) (lf 5436448781) (lf 909419)) (node (node (lf 6493974569610265067656) (lf 1335348) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16040452239) (lf 132506252353737) (lf 811091)) (node (node (lf 1677893641) (lf 12214632502) (lf 1677893641) (lf 1677893641)) (lf 68723570860085) (lf 6241869907) (lf 3277077)) (node (node (lf 18144022470681) (lf 16107044964) (lf 18144022470681) (lf 18144022470681)) (lf 1630403) (lf 12986944728738600517712) (lf 3473761))) (node (node (node (lf 79790579942186610048679940) (lf 10201096216) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1044931881915941000) (lf 1695823) (lf 130307833036972)) (node (node (lf 15944596496403) (lf 1335396) (lf 15944596496403) (lf 15944596496403)) (lf 106114751766697) (lf 1810629) (lf 8389615707)) (node (node (lf 10404369013426501148690) (lf 131954281152576) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 69823350956079) (lf 14832853149) (lf 3326247)) (node (node (lf 88521357631633) (lf 17046683772) (lf 88521357631633) (lf 88521357631633)) (lf 56629748359175) (lf 9445746396616225063072) (lf 3309933))))) (node (node (node (node (node (lf 155655) (lf 3309935) (lf 155655) (lf 155655)) (lf 123705863954585) (lf 98531217785703672605851654) (lf 13134550210374361710628)) (node (node (lf 110511187370119) (lf 10201366552) (lf 110511187370119) (lf 110511187370119)) (lf 1417379) (lf 6375989319) (lf 69826572574799)) (node (node (lf 86321931657363) (lf 1335403) (lf 86321931657363) (lf 86321931657363)) (lf 106114751733905) (lf 1761367) (lf 68727732019261)) (node (node (lf 120407060603027) (lf 14362001475) (lf 120407060603027) (lf 120407060603027)) (lf 69823216672799) (lf 1008927827197264028) (lf 3178801))) (node (node (node (lf 2483134469) (lf 3539321) (lf 2483134469) (lf 2483134469)) (lf 303139) (lf 48933703852101) (lf 62129454243941)) (node (node (lf 9887797121270329483268) (lf 109961632350236) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11879686309) (lf 1712209) (lf 9372022478413690945710)) (node (node (lf 47830836371463) (lf 11275108392) (lf 47830836371463) (lf 47830836371463)) (lf 34638307581975) (lf 122060287959190) (lf 140754602934462)) (node (node (lf 85837127663780156267462668) (lf 17047249022) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 140200551833775) (lf 69825364353055) (lf 3227975))) (node (node (node (lf 2617319431) (lf 3539327) (lf 2617319431) (lf 2617319431)) (lf 56628540137479) (lf 1925325) (lf 62129453998121)) (node (node (lf 96217938927759) (lf 109961766567966) (lf 96217938927759) (lf 96217938927759)) (lf 7449468967) (lf 132505178595529) (lf 8892402629997261095088)) (node (node (lf 100615985488007) (lf 876596) (lf 100615985488007) (lf 100615985488007)) (lf 532521) (lf 14564384921) (lf 3416479)) (node (node (lf 122606352326811) (lf 14362312790) (lf 122606352326811) (lf 122606352326811)) (lf 1153027620231151792) (lf 140202699579551) (lf 3473751))) (node (node (node (lf 13356032135) (lf 131951059927056) (lf 13356032135) (lf 13356032135)) (lf 3288670245) (lf 7315496973) (lf 68727060930661)) (node (node (lf 7674638256168252833928) (lf 548899) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446957) (lf 8265082710607389065360) (lf 974935)) (node (node (lf 119307817394327) (lf 12214829110) (lf 119307817394327) (lf 119307817394327)) (lf 68723570810925) (lf 14967070875) (lf 3473689)) (node (node (lf 53328528793625) (lf 131956831289446) (lf 53328528793625) (lf 53328528793625)) (lf 11953940561512599404548) (lf 12986944727638820388896) (lf 3391845)))) (node (node (node (node (lf 1106053) (lf 3441009) (lf 1106053) (lf 1106053)) (lf 106113677893785) (lf 127008023060679) (lf 108203214782563847118798918)) (node (node (lf 110510650499205) (lf 131951596797976) (lf 110510650499205) (lf 110510650499205)) (lf 1532079) (lf 7449731087) (lf 110620845065368920025317422)) (node (node (lf 10537345173) (lf 1015843) (lf 10537345173) (lf 10537345173)) (lf 8855234388183685070992) (lf 52232641470535) (lf 1711436586065559612)) (node (node (lf 837756402579759250) (lf 819267) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115691405471) (lf 53332690001999) (lf 3522869))) (node (node (node (lf 9463472261) (lf 3391869) (lf 9463472261) (lf 9463472261)) (lf 1351843) (lf 99135754527527676485861384) (lf 7584161895)) (node (node (lf 95118293082253) (lf 10469859356) (lf 95118293082253) (lf 95118293082253)) (lf 12684992677) (lf 62127843434513) (lf 62129722695729)) (node (node (lf 87421443301523) (lf 131952670539816) (lf 87421443301523) (lf 87421443301523)) (lf 12752183462) (lf 53332287348809) (lf 141304358904001)) (node (node (lf 6936696433977169445004) (lf 126457259802696) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 9371806279240076607646) (lf 123710025195679) (lf 3490121))) (node (node (node (lf 4764917767) (lf 9663963152) (lf 4764917767) (lf 4764917767)) (lf 127005338443943) (lf 1794243) (lf 128108608430249)) (node (node (lf 927837190414786694) (lf 15771877406) (lf 927837190414786694) (lf 927837190414786694)) (lf 11879702671) (lf 132505178595473) (lf 1007735)) (node (node (lf 6715326495144419672198) (lf 17046683700) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 4228358203) (lf 15101272265) (lf 3211529)) (node (node (lf 122606218076303) (lf 15033262176) (lf 122606218076303) (lf 122606218076303)) (lf 1153027620096835744) (lf 9371954918371161129118) (lf 3277149))) (node (node (node (lf 40133852209159) (lf 86871619387416) (lf 40133852209159) (lf 40133852209159)) (lf 97318121824393) (lf 15906513101) (lf 68727060930605)) (node (node (lf 1812127763) (lf 13422362659) (lf 1812127763) (lf 1812127763)) (lf 62126769446929) (lf 8855446076609772716176) (lf 8523800631)) (node (node (lf 972865490711134356) (lf 109964048269376) (lf 972865490711134356) (lf 972865490711134356)) (lf 106115557187741) (lf 68725718605853) (lf 3408159)) (node (node (lf 53328528777241) (lf 16108052592) (lf 53328528777241) (lf 53328528777241)) (lf 13758931077) (lf 123709890896033) (lf 3539301)))) (node (node (node (node (lf 1204359) (lf 3391859) (lf 1204359) (lf 1204359)) (lf 106113677861009) (lf 118211393151111) (lf 131407277777095)) (node (node (lf 92919001391241) (lf 10469269532) (lf 92919001391241) (lf 92919001391241)) (lf 1053944579064430754) (lf 16040730831) (lf 132507192058063)) (node (node (lf 1237015) (lf 11274715176) (lf 1237015) (lf 1237015)) (lf 4094074931) (lf 103367511432038939215151126) (lf 14093884496544902529118)) (node (node (lf 981886983952621714) (lf 1925187) (lf 981886983952621714) (lf 981886983952621714)) (lf 140200686117047) (lf 53332689936415) (lf 3309887))) (node (node (node (lf 10000375941) (lf 3506557) (lf 10000375941) (lf 10000375941)) (lf 55528894308389) (lf 7969930299079227113608) (lf 7584161893)) (node (node (lf 112711552835717) (lf 10603487262) (lf 112711552835717) (lf 112711552835717)) (lf 15906349229) (lf 62128917192781) (lf 13577312605488242360368)) (node (node (lf 100615985504407) (lf 12885426228) (lf 100615985504407) (lf 100615985504407)) (lf 3691421737) (lf 48934106505241) (lf 141304291786944)) (node (node (lf 8117414155484147122316) (lf 13422788680) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115691421873) (lf 140202833862863) (lf 3260747))) (node (node (node (lf 10134560903) (lf 100065222246416) (lf 10134560903) (lf 10134560903)) (lf 100617059360903) (lf 5436448837) (lf 128108541313192)) (node (node (lf 82208726765350394861289480) (lf 11274616867) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 16040452263) (lf 132506252353741) (lf 1007715)) (node (node (lf 1253401) (lf 109963377180726) (lf 1253401) (lf 1253401)) (lf 104466222637210) (lf 1008925627905540248) (lf 3522835)) (node (node (lf 8191210140627843104910) (lf 139653010145376) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 680003) (lf 53332690051105) (lf 3375457))) (node (node (node (lf 40133852274697) (lf 10200973336) (lf 40133852274697) (lf 40133852274697)) (lf 8560081976655523119240) (lf 13758931085) (lf 132507057627309)) (node (node (lf 10403111059) (lf 15033172003) (lf 10403111059) (lf 10403111059)) (lf 106114751783057) (lf 1810649) (lf 860249)) (node (node (lf 17044376608787) (lf 126456722931776) (lf 17044376608787) (lf 17044376608787)) (lf 1564735) (lf 12839366271999406604316) (lf 3211559)) (node (node (lf 53330676293657) (lf 17047576702) (lf 53330676293657) (lf 53330676293657)) (lf 56630151028807) (lf 9445746397716005191840) (lf 3457383)))) (node (node (node (node (lf 1597587) (lf 3424633) (lf 1597587) (lf 1597587)) (lf 7084274890716363292816) (lf 8486466157489704943750) (lf 127558852591782)) (node (node (lf 7379454313395251101828) (lf 100066027552796) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7315267629) (lf 13893165199) (lf 140203773452495)) (node (node (lf 47830433718279) (lf 13087604776) (lf 47830433718279) (lf 47830433718279)) (lf 4094074917) (lf 122610110881943) (lf 14093884494345342271550)) (node (node (lf 51131384569883) (lf 16107724912) (lf 51131384569883) (lf 51131384569883)) (lf 105015911309471) (lf 69825364451359) (lf 3178821))) (node (node (node (lf 13221666949) (lf 3408255) (lf 13221666949) (lf 13221666949)) (lf 95119098552453) (lf 12175328519692063703106) (lf 7047258153)) (node (node (lf 17043571204103) (lf 100066161770526) (lf 17043571204103) (lf 17043571204103)) (lf 4228259887) (lf 62127843385361) (lf 141303419314385)) (node (node (lf 118209782161559) (lf 14362001460) (lf 118209782161559) (lf 118209782161559)) (lf 450585) (lf 6510288921) (lf 3252619)) (node (node (lf 34636696870935) (lf 126458199326806) (lf 34636696870935) (lf 34636696870935)) (lf 141300197744801) (lf 122610245099679) (lf 3359055))) (node (node (node (lf 11208351879) (lf 109960827043856) (lf 11208351879) (lf 11208351879)) (lf 8486322021408760414342) (lf 6241755205) (lf 1007723)) (node (node (lf 7674566190327676371080) (lf 12214255651) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8781505959783715618958) (lf 123709085524113) (lf 679987)) (node (node (lf 84628054144109948558278664) (lf 126456051843126) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 68723570860061) (lf 8255152219) (lf 3162391)) (node (node (lf 18144022470673) (lf 1015908) (lf 18144022470673) (lf 18144022470673)) (lf 1613893) (lf 106389051217826615441096736) (lf 3490145))) (node (node (node (lf 84122371432583) (lf 13087473688) (lf 84122371432583) (lf 84122371432583)) (lf 385069) (lf 5436465223) (lf 1957999)) (node (node (lf 29139004465171) (lf 15435874339) (lf 29139004465171) (lf 29139004465171)) (lf 97318390276241) (lf 14832672917) (lf 8389615675)) (node (node (lf 87421711769747) (lf 12885917760) (lf 87421711769747) (lf 87421711769747)) (lf 69823350956063) (lf 15101305037) (lf 3162411)) (node (lf 106113677910173) (lf 56630687948871) (lf 6913040483) (lf 3342701))))) (node (node (node (node (node (lf 286727) (lf 3342703) (lf 286727) (lf 286727)) (lf 106113677910161) (lf 98531217821735768159698950) (lf 13134568226422339960868)) (node (node (lf 110512261111943) (lf 126454038577176) (lf 110512261111943) (lf 110512261111943)) (lf 1532077) (lf 7449731143) (lf 69826572574767)) (node (node (lf 10268876947) (lf 1925283) (lf 10268876947) (lf 10268876947)) (lf 132504104607913) (lf 48934106587207) (lf 68726792364093)) (node (node (lf 120409073885339) (lf 14362894422) (lf 120409073885339) (lf 120409073885339)) (lf 69823216607263) (lf 1826911) (lf 3326257))) (node (node (node (lf 2483200005) (lf 3187075) (lf 2483200005) (lf 2483200005)) (lf 319523) (lf 99135754527527676485877828) (lf 7047274597)) (node (node (lf 86321394720901) (lf 117658213859356) (lf 86321394720901) (lf 86321394720901)) (lf 12685025453) (lf 53331750412361) (lf 1974385)) (node (node (lf 47832447049751) (lf 126455112319016) (lf 47832447049751) (lf 47832447049751)) (lf 93696104730988573316399126) (lf 118761685827734) (lf 1153061708313116862)) (node (node (lf 85837127663781805736230924) (lf 117661166649416) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 140200551833759) (lf 105784551419033653416149022) (lf 3408201))) (node (node (node (lf 4764803079) (lf 83572547584016) (lf 4764803079) (lf 4764803079)) (lf 88858040197222780681601030) (lf 1695939) (lf 7047028777)) (node (node (lf 113810124972175) (lf 117658348077086) (lf 113810124972175) (lf 113810124972175)) (lf 7449600047) (lf 114912858284177) (lf 9445818464107209818288)) (node (node (lf 118208171532423) (lf 1925172) (lf 118208171532423) (lf 118208171532423)) (lf 532505) (lf 123709622509769) (lf 3547567)) (node (node (lf 105014166282383) (lf 139652339056726) (lf 105014166282383) (lf 105014166282383)) (lf 1153027620231151776) (lf 140202699514015) (lf 3440987))) (node (node (node (lf 7305658333200028598407) (lf 9664692240) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288670217) (lf 100344827939109294114897932) (lf 62129722662989)) (node (node (lf 1204243) (lf 1597475) (lf 1204243) (lf 1204243)) (lf 62125695672337) (lf 8855378520966094717072) (lf 974903)) (node (node (lf 119307280507017) (lf 139650191573046) (lf 119307280507017) (lf 119307280507017)) (lf 68723570810909) (lf 122060556427418) (lf 3522841)) (node (node (lf 53328528793617) (lf 15436054630) (lf 53328528793617) (lf 53328528793617)) (lf 13758963909) (lf 123710025113761) (lf 3424613)))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 1204357) (lf 1204357)) (lf 123705863938201) (lf 118210990497927) (lf 108203214782563847118798886)) (node (node (lf 92919001325701) (lf 10201563160) (lf 92919001325701) (lf 92919001325701)) (lf 1925295) (lf 100949364644900102929432590) (lf 110621361578709332567638062)) (node (node (lf 10268876933) (lf 1335420) (lf 10268876933) (lf 10268876933)) (lf 8855301943827497320592) (lf 52232641372183) (lf 1711436585126035516)) (node (node (lf 981871590655615122) (lf 1597540) (lf 981871590655615122) (lf 981871590655615122)) (lf 140200686117051) (lf 69825498701911) (lf 3522871))) (node (node (node (lf 10000343173) (lf 3416479) (lf 10000343173) (lf 10000343173)) (lf 1368227) (lf 119310502125765) (lf 62129454243913)) (node (node (lf 112710479126669) (lf 15771861020) (lf 112710479126669) (lf 112710479126669)) (lf 11611185293) (lf 53331750395977) (lf 62129722499121)) (node (node (lf 100615582834835) (lf 11275305000) (lf 100615582834835) (lf 100615582834835)) (lf 12752183446) (lf 6510288983) (lf 141304358772929)) (node (node (lf 8117288054694580748428) (lf 13422649416) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1581121) (lf 123710025162959) (lf 3162443))) (node (node (node (lf 4765048839) (lf 10939924496) (lf 4765048839) (lf 4765048839)) (lf 100616656707719) (lf 1925339) (lf 132506789159081)) (node (node (lf 927837191354310790) (lf 131951999451166) (lf 927837191354310790) (lf 927837191354310790)) (lf 16040468655) (lf 123709085556937) (lf 974947)) (node (node (lf 7895918115861830975622) (lf 105565330604086) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 94905178124558541550665754) (lf 15101272217) (lf 3260681)) (node (node (lf 7010483411371519295630) (lf 15772418144) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 1597507) (lf 9371950412022486253726) (lf 3342685))) (node (node (node (lf 13745036271621) (lf 10200834072) (lf 13745036271621) (lf 13745036271621)) (lf 128104984289447) (lf 14027432077) (lf 68726792429645)) (node (node (lf 82814444134824463330082835) (lf 13423108168) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 91880723694654925561987088) (lf 6107619411) (lf 7986798679)) (node (node (lf 972861642219094152) (lf 117660629778496) (lf 972861642219094152) (lf 972861642219094152)) (lf 106115557073053) (lf 68725987057741) (lf 3522847)) (node (node (lf 53328528777233) (lf 1015915) (lf 53328528777233) (lf 53328528777233)) (lf 918844288368394372) (lf 141302345474209) (lf 3359079)))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (lf 123705863905425) (lf 127008023044231) (lf 130857454854342)) (node (node (lf 110511187435657) (lf 10940022812) (lf 110511187435657) (lf 110511187435657)) (lf 1417261) (lf 14027448463) (lf 132507192058031)) (node (node (lf 47830433718291) (lf 100066832859176) (lf 47830433718291) (lf 47830433718291)) (lf 3557187621) (lf 103367511405016791359471638) (lf 14093884496544902529086)) (node (node (lf 1286173) (lf 1597547) (lf 1286173) (lf 1286173)) (lf 106115691307167) (lf 69825498701855) (lf 3350935))) (node (node (node (lf 11074117765) (lf 3539325) (lf 11074117765) (lf 11074117765)) (lf 55528894341157) (lf 8560262138234951729288) (lf 62129454227529)) (node (node (lf 112711552966797) (lf 10940039198) (lf 112711552966797) (lf 112711552966797)) (lf 8707709976289488437388) (lf 53331750395921) (lf 13577312604388730732592)) (node (node (lf 118208171548823) (lf 548916) (lf 118208171548823) (lf 118208171548823)) (lf 450613) (lf 5973401625) (lf 141303352131776)) (node (node (lf 8117414157133615890572) (lf 139651399532616) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 141300197744829) (lf 123710025097375) (lf 3293515))) (node (node (node (lf 11208302727) (lf 105562780467216) (lf 11208302727) (lf 11208302727)) (lf 127005875364007) (lf 6241787981) (lf 131957033337000)) (node (node (lf 114908697059465) (lf 11275624488) (lf 114908697059465) (lf 114908697059465)) (lf 12819226767) (lf 123709085556881) (lf 1007699)) (node (node (lf 18143619768329) (lf 117659958689846) (lf 18143619768329) (lf 18143619768329)) (lf 1548349) (lf 1794139) (lf 3178773)) (node (node (lf 8191210140627843072142) (lf 15435874404) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 811075) (lf 53332689952801) (lf 3408225))) (node (node (node (lf 40134926016521) (lf 100065759117336) (lf 40134926016521) (lf 40134926016521)) (lf 1044928033423917192) (lf 14832738445) (lf 131957302051020)) (node (node (lf 84672462880915) (lf 15033720928) (lf 84672462880915) (lf 84672462880915)) (lf 132504104607919) (lf 1777861) (lf 206716105719896)) (node (node (lf 32437673631771) (lf 12885778496) (lf 32437673631771) (lf 32437673631771)) (lf 69823350956091) (lf 15101305051) (lf 3227943)) (node (node (lf 53330676293649) (lf 16107143280) (lf 53330676293649) (lf 53330676293649)) (lf 56630687899719) (lf 9445746397716005126304) (lf 3506535)))) (node (node (node (node (lf 873787397950718084) (lf 3449251) (lf 873787397950718084) (lf 873787397950718084)) (lf 8264866511433774596240) (lf 1646665) (lf 1071984270166769830)) (node (node (lf 7379454317793297612932) (lf 105563585773596) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 4094009381) (lf 16040845519) (lf 140203773452463)) (node (node (lf 47832447000599) (lf 109962437656616) (lf 47832447000599) (lf 47832447000599)) (lf 3557072917) (lf 122609976533143) (lf 141304358756543)) (node (node (lf 51131384602653) (lf 1015875) (lf 51131384602653) (lf 51131384602653)) (lf 140200551866551) (lf 69825364418639) (lf 3195205))) (node (node (node (lf 13221798021) (lf 3441023) (lf 13221798021) (lf 13221798021)) (lf 94569074278532) (lf 1695949) (lf 57731139051561)) (node (node (lf 25840603766799) (lf 105563719991326) (lf 25840603766799) (lf 25840603766799)) (lf 3288719375) (lf 62128917192721) (lf 141303419314353)) (node (node (lf 100615985488019) (lf 15033172020) (lf 100615985488019) (lf 100615985488019)) (lf 532533) (lf 5973286937) (lf 3293443)) (node (node (lf 86440483642843358226989070) (lf 14362173526) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 106115557105825) (lf 140202699612319) (lf 3178833))) (node (node (node (lf 13355835527) (lf 117657408552976) (lf 13355835527) (lf 13355835527)) (lf 8486322024707295297670) (lf 7315497029) (lf 1941739)) (node (node (lf 7674638247921714299016) (lf 12215148598) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1450033) (lf 132505178546321) (lf 13651140118577370775602)) (node (node (lf 88520954929301) (lf 12214689846) (lf 88520954929301) (lf 88520954929301)) (lf 68723839311925) (lf 104576584825608357357961242) (lf 3211543)) (node (node (lf 53328528793629) (lf 17046683748) (lf 53328528793629) (lf 53328528793629)) (lf 55530505183301) (lf 12986944728738600517664) (lf 3514795))) (node (node (node (lf 92918464454791) (lf 109961363914776) (lf 92918464454791) (lf 92918464454791)) (lf 368675) (lf 6376005711) (lf 69826572574823)) (node (node (lf 15944596496389) (lf 15436374118) (lf 15944596496389) (lf 15944596496389)) (lf 132503030833321) (lf 1810581) (lf 8523833435)) (node (node (lf 102815008792731) (lf 139650862661696) (lf 102815008792731) (lf 102815008792731)) (lf 69823216705591) (lf 15101304989) (lf 3244331)) (node (lf 123705863954589) (lf 47834057990151) (lf 59930162274341) (lf 3211631))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x27f61fb852d0a21 0x27fe4ab852f12b1 0x28064ae862d12c5 0xe14501c6f90e31) (w 0xe6414a4a058dda 0x1b5c38c4a07871e 0x24400f4a098da2 0x1cbc2fd4a0b810a)) (q (w 0x1f9641787e4941b 0x1b442894a0f9016 0x164429885138a32 0x28462e085208a33) (w 0x2812509c83b0f81 0x20bc4164a158b2e 0x1c2450cc7d7142f 0x15bc50ec5df1437))) (q (q (w 0x19fc38b4a1f8cde 0x6a4079818c9443 0x6dc1a9819481e7 0x16b422841a9835e) (w 0x1b7428a4a238b6e 0x16ac2284a258da6 0x4dc2924a278b6a 0x28ae41d88389453)) (q (w 0x1c3438c8a2d9056 0x28be37c86eb0b46 0x28c60968133003d 0x28ce2d784090a45) (w 0x1c2451aca171015 0x46c28c4a378d62 0x28e610281708a33 0xe5e1c683970529)))) (q (q (q (w 0x183251dc20302e1 0x154449d4a3d8bfa 0x20e441d8818947f 0x290e41487b09483) (w 0x23223fcc8030ff1 0x5c4522c2190406 0x29262a78922948f 0x20e4525c83b0fa9)) (q (w 0x1b7a527c5e3149b 0x17d2409c7491026 0x15444d44a518e5e 0x17142924a538a9e) (w 0x295649e88bb129a 0x26e252bc62d0d69 0x269a52cc9a90a96 0x296652c85490aa6))) (q (q (w 0x22fa523ca4712e1 0x5c45238219040a 0x296e2078066948f 0x1f163fa88110f89) (w 0x73a52ec3a70655 0xe9c1974a5f874e 0x292e52587c094c3 0x1034531c2510c39)) (q (w 0x221c440887f10e6 0x1f7c3ee4a6590ee 0x21cc3268a648fbb 0x149a532c88710fe) (w 0x16cc2924a67881a 0x29ae36b871494d3 0xde438c4a6d8a22 0x29be31389c886f3))))) (q (q (q (q (w 0x20aa538c20d1125 0x1d7c0954a739076 0x29d617d82948ebf 0x74253bc3e70a05) (w 0x136c2fd4a7983f2 0x29f641d880894f7 0x283c35b4a7f8fde 0x24f45338942941f)) (q (w 0x1e043e987b69503 0xcc2541c281087a 0x12345364a85849e 0xc1c1e244898912) (w 0x29b6207801e891b 0xf2a543c375065d 0x1e0a544c2030736 0xcba3c1c2810e86))) (q (q (w 0x93c1954a8b872a 0x28a2547c393151b 0x29345024a298b8a 0x7e40b54a918bc2) (w 0x2a56086889a9527 0x2a5e21b84690871 0xa523b1c7430ec5 0x20bc3c44a99854a)) (q (w 0x160c08485028f13 0x18d44424a9b87ce 0xcaa54fc88d153b 0xe7c14a4aa18492) (w 0x24fc10c89349547 0x29b61ed8a6c954b 0x2a9e4dc821912dd 0x2aa6107820d12e1)))) (q (q (q (w 0x2aae116822f04ed 0x148a556c81f1039 0x20ec3f74aaf8b66 0x1e063c082809563) (w 0x2ace10285b90bf1 0x295c53eca7d1071 0xeb255ac67f0e3a 0x1c5a55bc35105a2)) (q (w 0x94c13c4ab994fa 0x126c3524abb8c9a 0x2afe1288330957b 0x12642b0847108a1) (w 0x159a238c5f90bf6 0xc1c1e54ac1830a 0x2b1650485149587 0x1f543a487c11072))) (q (q (w 0x7a3a4c52f0bc6 0x4c43e0c8b71186 0x231a41cc1370276 0x20e447989871462) (w 0x8bc19888de9073 0x4e4097801e916f 0x1d262c787489187 0x9e2518c52f0a25)) (q (w 0x259a563c64f060e 0x269a564c9a51186 0x20c2565c4130816 0x15c43864acd903e) (w 0x2b462c18a76959f 0x5ca569c5690e19 0x7a44364ad58216 0x10f452187fe95af)))))) (q (q (q (q (q (w 0x207c3e14ad98d1a 0x2b6e288883f0f87 0x2b763ec881f0f51 0x1cea56fc5e30856) (w 0x2b86005877f102e 0x1c3250dca1b0bb5 0x1c323a2c745105a 0x205c3d9482d9432)) (q (w 0x2b9636a860295c7 0x2b9e375858f0a21 0x1d02574ca4d0e31 0x1f742ed47418e86) (w 0x1d0e50a85971086 0x1792575c6f90e19 0xe2c1e34aed9432 0x256c332896295df))) (q (q (w 0x2bce25c85e495e3 0x1b02416c82d0bbd 0x19ec57ac6c90556 0x1f7c3d64af78d82) (w 0x1d9e3a387668f5b 0xf341e5836f072d 0x12fc2f14af983fa 0x1cf439d800a95f7)) (q (w 0xb4416483c48e77 0x1b24236867a8e7b 0x18fc2144afd8d86 0x2bfe0bf81d28c7f) (w 0x1c2231fc0790c7d 0x12ec4294b0188be 0x1e3e3a3878e9607 0x10aa582c24d0529)))) (q (q (q (w 0x191603c84b90c8a 0x1e320d9c17f0365 0xc1407247478e8e 0x2b8657082808f1b) (w 0xa02583c4b9084d 0x1b54300477f8efe 0x1ece3d9843c9613 0x159a407c811101d)) (q (w 0x1e9a585c5bf0302 0x20443d547a78fca 0x21723b2c7650f57 0x1c62586c4b9097e) (w 0xe543914b0f8db2 0x2c4e08a85129623 0x22f258ac2070785 0xe9c3944b178236))) (q (q (w 0x2c6e18080e09633 0x2c762898a4b0bc5 0x2c7e490858f1261 0x2c86084817d01ed) (w 0x2462591c3a10e51 0x372592c94f04a2 0x1a42154b278112 0xd9c0ef882c9653)) (q (w 0x2cb633287089657 0x2cbe33683650e15 0x1f4621e8a430fa1 0x3321a9c35306e1) (w 0xd9c44f437185a6 0x298609a8a609487 0x2cc62d1837d0e31 0x11b6364846d0d85))))) (q (q (q (q (w 0x1aca599c2d3019d 0x7640724ab99572 0x2cde36d860c966b 0x19fc38a4b398a2e) (w 0x5dc0bc8a829677 0x10dc26d8652967b 0x20fa329c547086a 0x2b40db4b3f903e)) (q (w 0x2d0e34f82949683 0xf1c16782a70619 0x2b343f34b458796 0x16bc2904b478e16) (w 0x6541b781b49693 0x148205ac287016a 0x50c2934b4b8b52 0xe542d88724969b))) (q (q (w 0xdb41b78294969f 0x2d4e2dc872496a3 0x1fba5aac76702b9 0x183c38587ef94e6) (w 0x1e7a539c5fd0cca 0x1d940ae479f9052 0x19419847658856 0x126c3514b5780c6)) (q (w 0x1a243458a8296b3 0x2d7636d861096b7 0x1acc5afc81f1019 0xb4412d4b618fe6) (w 0x19945b0860e96c7 0x2d9602b817096c3 0xcc41978b5716c5 0x29ca5b1c13d0a4e)))) (q (q (q (w 0x2d82539c6f90cfe 0x28125b0c5fd0cfe 0xe445a84b678b46 0x2bba5b4c3cb079a) (w 0xc0c17b829516a2 0x133c2fd4aef96d2 0x1f9e40f87e696d7 0x1fca5b6c1790341)) (q (w 0x288c45d4b3f967e 0x1fd2511c939128e 0x13242fc47f59022 0x2dc62d985f896df) (w 0x2d8c5b9c13d116d 0x13242d785f896c7 0x16a42bc85f496eb 0x2dde1c5832c8af3))) (q (q (w 0x8bc164813904b5 0x2b525bcc32d065e 0x2fc59e4b7b8122 0x2f405f8ae096fb) (w 0x7040e1817702ea 0x1994385417783ba 0x15c017809c95c3 0x2dfe0b8816d0662)) (q (w 0x5b23f4c8110fd1 0x140a408c171005e 0x2d7c3d44b818066 0x2e0e16483ca8f53) (w 0xe2c1c883030529 0x20725c2c3c7079a 0x1bdc3868acd959a 0x145a5c4c6f9170f))))))) (q (q (q (q (q (q (w 0x284c40c4b8b96ba 0xfdc37b8513171b 0xfc43084b8f8a66 0x290437b4b918bfa) (w 0x1bdc5c685149727 0x2e5e1c58294972b 0x280a5ccc3950659 0x14925cdc6e11726)) (q (w 0x1cbc5a74b9d8a82 0x15c2a78170969f 0xb2c54c4b9f80c2 0x2e365c686f69533) (w 0x2e863848a350d6d 0x1c8a5d1c4bd0859 0xb3e50383cb059e 0x2cf23a0c7410015))) (q (q (w 0x7740d081a70142 0x2e8637c8ba08143 0xf1a5d2cacd0ded 0xcb25d3c35706ea) (w 0xcc25c1c3911706 0xfdc3094ba984b2 0x2eb606281d69757 0x96a5d7c6eb1661)) (q (w 0x1c8c196869b0d26 0x2a8a5d9c39f1763 0x1ea421543a5874a 0x1ea625e867f0d6a) (w 0x2072551c5fd0c1d 0x16c4292481d96be 0x3c006815296bf 0x9041ba832a82a7)))) (q (q (q (w 0x2ede33f86b2976b 0x1e625dcc67d0e51 0x21141d987998f36 0x2ef625e86b69777) (w 0xfdc5dfc5fd0c21 0x2ac5998b269783 0xcb43928a270b6a 0x2c9e3778bc08157)) (q (w 0x2f0626d86490871 0x2dca3f9c81f0fe5 0x4e4197481f8646 0xbdc14a8bb316e7) (w 0x2e225d9c2a7072a 0x24ec28185330ad2 0x43c0b98a0b0066 0x1b9449c812f1186))) (q (q (w 0x2e6c2c385f49787 0xcac5c483750ad2 0x7c49d80570a66 0x5c440881071416) (w 0x1b9449c8bc302da 0x15c00f4bc58a9e 0xc3426b80aa978f 0x1841538bb31186)) (q (w 0x2e0c1e5832f144e 0xe545a987251732 0xedc19740ab8e5e 0x250431e8bc51786) (w 0x2ac4a6854f1296 0x1744552893504c2 0xd044a38939068a 0x135c07040ab86ae))))) (q (q (q (q (w 0xacc3048a81013a 0x15c4a3829504b6 0x15c2288b330722 0x16a42d7838b076a) (w 0x149419783310b66 0x152409e81711022 0x24d413080ab127a 0x24e41a285d1154a)) (q (w 0x252a055c341128e 0x24449d85331736 0xa9e2a7810f02e6 0x5c40838a0b16fd) (w 0x153c15388c302da 0xa5432185a30602 0xe444a4894d1176 0xdd41ca83930716))) (q (q (w 0x9841e683c7170a 0xd142e88aa5126a 0x2ac1a089471272 0x2e6c2d188ba8157) (w 0x2f1a153c3750726 0x2502186c1711022 0x15a45d083b58cca 0x214c28184bd05d6)) (q (w 0x24404480331276 0x24e4461810f02e6 0x14cc15348c38c86 0x282c186893b0656) (w 0x230c0b68171020e 0x25244a686430a9e 0x2ac398872f1296 0xd142e88aa5126a)))) (q (q (q (w 0x2c6a055c3411272 0x103404e80b109ae 0x2d3412d84511666 0x15c2d485af052a) (w 0xe4c1c58391061a 0x204419783310a4a 0x24f42a4813d02e2 0x2a9449c89470156)) (q (w 0x17441a08345126a 0xa341b940ab84c2 0xfdc28840b18506 0xc361c9832a854f) (w 0x1e6c3b746438482 0xd0419d89328edf 0x282e37c87169187 0x21d2055c0ab1185))) (q (q (w 0x149a513c3410692 0x2ac5134a8187e2 0x2ac1a088da8157 0x2c6e2088bc08157) (w 0x1e82598c6f91661 0x1c92571c43d15c6 0x280a1d0c2950742 0x1741b84b338b46)) (q (w 0x976117825c86e3 0x1072352c6610d49 0x1984350441d87b6 0x106e1ed841a8d43) (w 0xfba20cc3db0831 0x151c51943ef87b2 0x97e117825e9467 0x1a8a12dc22f04b5)))))) (q (q (q (q (q (w 0x197c33b46a38cc2 0x19e632f86788cef 0x8fa32fc65f0cf5 0x198455e423f845a) (w 0x2a661168a988cf7 0x19ca55ec66116b1 0x89c12346738cb2 0xf961e883e4848f)) (q (w 0x101a201c3d30805 0xf4c202440787a6 0x8ee112823a880b 0xf8a347c65b0d1d) (w 0x196c34843e387a2 0x1a3632d868c8d23 0x2aea547c145151d 0x244c5644abb810e))) (q (q (w 0x2c9e3148b269593 0x28824fec6ef13f9 0x1bb41bc4b538dd2 0x191629d864486f3) (w 0x2e22376c6eb1661 0x1bac5994b318dc2 0x11c61ec84709667 0x29ca5acc62516c1)) (q (w 0x1b8c55a4a738c4a 0x12262cf8488956b 0x2caa3a4c6e50e91 0x110c05a4b2b8ae2) (w 0x2d863778b8e816b 0x1ea25adc65b16b5 0xc8c5b147a98c5e 0x1cfe39f800a96c7)))) (q (q (q (w 0x142005c7390015 0x1d5407740518e96 0xa063be828081df 0x10f21a7c791069d) (w 0x1ec421e47398f5e 0x1d563da843c8e97 0x10f23bec7b70879 0x1eec233443d8f72)) (q (w 0x123e3de848e88cf 0x157a3c8c7c90abd 0x205436f455f8f8e 0x123e41d848e8dbf) (w 0x1b7a233c82f08cd 0x1f7c3c846df905e 0x1dae3cd876a8f23 0x1423a9c79b0ea5))) (q (q (w 0x1e6c07740518f36 0xd3e3cd834e81df 0xa023aec8270eb9 0x209c39c4281904e) (w 0x2e414800a8e73 0x1d623a5c8290e95 0x205c3bb4759902e 0x1e6e40b87a08eef)) (q (w 0x1d3a3d0c8170f49 0x200c3aa474f9006 0x1cfe3e9873e8eab 0x1dca3bec7d30ef9) (w 0x1e5c3b447738f2e 0x1dee3cb877a8ed3 0x1e1a3a8c7970ea1 0x266400f47878f2e))))) (q (q (q (q (w 0x111e223801e8f2f 0x7a1ecc3d9003d 0x265c00f47a591ce 0xf3e1e7801e8f5f) (w 0x7a1edc3db003d 0x113400f44418882 0x1ec648e801e889b 0x7a3dac98f003d)) (q (w 0x25ac00f47b79306 0x1eee4d0801e8f73 0x7a3dec9a5003d 0x261c00f47c7933a) (w 0x1f4e4a9801e8f93 0x7a3efc993003d 0x262c00f480390fa 0x205e49c801e902b))) (q (q (w 0x7a413c85b003d 0x74228401f9146 0x20a64758450803b 0x1142009c01308a1) (w 0x241c41440198032 0x1e5e483879688a3 0x1eba3d2c2230f49 0x23a41e747af920a)) (q (w 0x1ec646b87b0879f 0x1eda3dac8fb0f69 0x238c3dc47b791de 0x1eee48787ba8f73) (w 0x1f1a3dec9130f79 0x23cc3e447c79216 0x1f4e46f87d28f93 0x200a3efc8ff0fbd)))) (q (q (q (w 0x23dc40a480390e2 0x205e46d8816902b 0x7a413c84f104d 0x1ba45ac401f912e) (w 0x20be3748a729053 0x2d2244c6eb0911 0x18c45b040b5801e 0x4e409787b89077)) (q (w 0x216e3f28602909f 0x21f609c812f07b1 0x225e2d585b50031 0x1c22165c2cb061d) (w 0x285c0e08ae1033a 0x2d9c422883d0ede 0x199437c85a3070a 0x228e152823e861f))) (q (q (w 0x94c3268abb04ee 0x23ae1d2832e91cf 0x1ec2482cb731761 0x2ef2483c107021e) (w 0x10e248ec2ed0cca 0x24ca49cc4db0c9e 0x250a4a9c339067e 0x1b0a4b5c93b07ee)) (q (w 0x1cea4c1c64b0d26 0x145428984f107f2 0x28c2598466930f 0x119e337857307be) (w 0x12ce4a4867f1285 0x4e443e83db086d 0x18d44a0498b825e 0x18d44b1498f9292)))))))) (q (q (q (q (q (q (q (w 0x18ec4ef499392b6 0x19044d54997936e 0x18ec4aa49998c6a 0x18d44fb499d92b6) (w 0x18d44f249a193ba 0xd8c44d49a58c4e 0x13242f84a7386be 0x24ec31d894096b3)) (q (w 0x277431d89b496c3 0xcb41cf8a9896cf 0x944325827904ee 0x7045be81c29533) (w 0x1ec2060c1c30182 0x205a5b9c139025e 0x1ada5bec139025e 0x190425e86f7103a))) (q (q (w 0x2dfe1288618903b 0xe6c3924b838d26 0x2e3e1cc83ca9713 0xf1c17a8301172d) (w 0x14ec5794b97879a 0x1c225d0c1f515e7 0x1f9450b86030daa 0xc0417a82949763)) (q (w 0x2ef61ba83c29767 0x2f0625584b50879 0x2f0e4b3839b1179 0x2f0c1c9839511a5) (w 0x2f1606181d69787 0x2f1e42b81fb113d 0x1ee25e4c4091421 0x2f2e0098019003a)))) (q (q (q (w 0xf225e6c0a701c9 0x19fc3064bcf8736 0x2b406d4bd18bfa 0x12d42f24bd38186) (w 0x2f5e1c0871897ab 0x894115860311f1 0x2f6e332860097b3 0xf441eb898d133e)) (q (w 0x197438589ee97bb 0x1be45704bdf8cb2 0xdae3c9836a97c3 0xf341e183950e65) (w 0x2f8e1ca87288f27 0x2f9623a803907dd 0xd745f3c6fd0e19 0x2fae1f5843a97d3))) (q (q (w 0x2fb615e82c10e2d 0x1efa5e7c72d179d 0x1482260c4c10e72 0x1d043d147bf881a) (w 0x2fbe1e8802907c6 0x10f25f8c5430a49 0xa6c38747878f0e 0x2fd61ac8be697e7)) (q (w 0x25fa5e7c207179d 0x18425fbc8bf0b8a 0xaec5514bf9809a 0x1fa44104bfb8582) (w 0x2fe60258bf897fb 0x18025ffc6930d91 0xe541e24c018bfa 0x197432d87149807))))) (q (q (q (q (w 0xaf415f81c2980b 0x301e3498726857f 0x22f2604c40d0c2d 0x1b8c5df4c0b8b8a) (w 0x303603c842a977f 0x164c2f184810e29 0x19c414d870a981f 0x2c26584870a9823)) (q (w 0x10aa605cc0b12cd 0xfc1ec4c13894e 0x305e25d842c982b 0x30463388ae51821) (w 0x1ed212bc2570665 0x3066009801d0032 0x1cda5f9c29d17e5 0x306e39287290d26))) (q (q (w 0x2a8a60ec54314cd 0x165c5cd4c1f8dc6 0x308e3d688229843 0x3052612c5871735) (w 0x25e45e54c15845a 0x309e400868c9797 0x30a6434830b13f1 0x128a615c7f51041)) (q (w 0x31c26686950826 0x90419944a38b86 0x30be00e83da985b 0x19ca5c4c72d1711) (w 0x1a323fdc77d0ff6 0x643e44c31900e 0x30ce4e0801d0026 0x2b762f18add0859)))) (q (q (q (w 0x1c6438d86e90d19 0x103c0a58526986b 0xddc3808c34986f 0x30d63a58a830ffe) (w 0x1c6e38e86cd0e35 0x281c392471d967e 0x281c3914c398e5a 0x11b261dc72d0606)) (q (w 0x1a4c61d86490d26 0x150c3df4c3d8e5a 0x4541f88522987f 0x310e1ba83c49883) (w 0x1924622c40d0871 0x312600c8c14988f 0x2b2e34a8acb0c3d 0x312e4db85c51189))) (q (q (w 0x1ca2626c6650d6d 0x12442714c4f8936 0x12de25b85e498a3 0xa52629c5710bbd) (w 0x2b7217bc30305ee 0x1c844fa4c558976 0x103c6174c578cc2 0x643e34c2f8812)) (q (w 0x180262cc9ed003a 0xfa421d4c5b88aa 0x317637d870887d3 0x317e21c80330865) (w 0x10d2630c2d90d41 0x19fc4654c6380aa 0x177c526871498cb 0x319e37c8714949b)))))) (q (q (q (q (q (w 0x382634c69915ed 0x231a17cc2f9018a 0x1d460b41198232 0x1dce3b9823a982f) (w 0x31ae1ef866f0c01 0x1832239c47307dd 0x1a3a636c48108fa 0xb40704c6f8ffe)) (q (w 0x16542f14c7181c6 0x31d6124832c98e7 0x2e0a63bc5bb0a41 0x1b5c5c34b838c96) (w 0x2ab437b4b878da2 0x177c41687d90d9a 0x31ee1af870a98f3 0x22e20cac0f50329))) (q (q (w 0x1f744114c7d8b22 0x2452640c5df18ff 0x1d840954c83866e 0x7cc25d85e28ec3) (w 0x321e08a832a990b 0x2144834c898482 0x5ca645c16d02e2 0x323e0488c8d821e)) (q (w 0x28de33f86f9146d 0x1aca648ca1715c1 0xec63328ae10762 0xc3a649c10702d9) (w 0x13f421a430f824e 0x199437c8ab889fb 0x322c6478b729573 0x154c48a8337122e)))) (q (q (q (w 0x323e5338b629917 0x246464ac33f1229 0x322c64cc219192f 0x326e31886f69917) (w 0x5c42938059120d 0x5b264ec13d02da 0xcdc48b4c9f827a 0x24540878b731943)) (q (w 0x1744524817302e2 0x2ccc45c4ca39932 0x329619583750726 0x247c653c63b1249) (w 0x1a4c61d4ca99916 0x24545bc8ca09877 0x246461d82f7071e 0xe3e49588d7192a))) (q (q (w 0x1ea261dcc83122d 0x16420d47a987ee 0x149429385af1907 0x152409b8a689957) (w 0xf2c1ca8c3a94d3 0x32be64e8c3a995b 0x32c62e88a491932 0x129435a867d0e41)) (q (w 0x32ce16f872f0bf2 0x1adc65ac6651249 0x4c3d84cb7894a 0x28342be8897003a) (w 0x32cc2d585b5196e 0x208440782df1256 0x248437285330dee 0x32b41c7892d1962))))) (q (q (q (q (w 0x322c48f872f1952 0x292464a89191932 0x1dfa1c7c92f0ba2 0xe1c1c08b3106ca) (w 0x168c5998569130e 0x8401988b90a06 0x4540b08b73026a 0x284c494891b11aa)) (q (w 0x14cc37b88191456 0x15c6524ca98dc2 0x28ac654816d120e 0x14cc37086f71032) (w 0x248461d8915194e 0x32644978c8b123e 0x29246518c951232 0x32bc1c789310ba2))) (q (q (w 0xe3e2e88a491932 0xcc2524c7470641 0x43c5b9817100ae 0x2492483cca1120e) (w 0x13bc3d9892f143e 0x261c28a83f30dae 0x17743ea8a131462 0x164425d81e70ad2)) (q (w 0x14bc48f88510a06 0x22401988b90dca 0x4d449080210122 0xcdc48b8c9d16e6) (w 0x248c494891b11aa 0x5b408a8173071e 0x28642f045dd920e 0xcc402b816e920f)))) (q (q (q (w 0x177c52585149433 0x325609e85249917 0x32662c385911242 0x32762b8836718f1) (w 0x328637b8c7f0bc5 0x2caa482c8d71209 0x2482651c5970df2 0x24bc09e8ca30a5e)) (q (w 0x22e44828931065e 0x241610688990406 0x18d4490852f18f1 0x249409e857106ce) (w 0x2414496832f125e 0x83444c81d91932 0x20f2482c2031172 0xd9c50186f90e8a))) (q (q (w 0x11840d347458ae2 0x165c3a2892e88c3 0xdd41ca89310dc2 0x226410188b9120a) (w 0x246419b8917041a 0xe3c49185dd067e 0x249663f86f6920b 0x1f5c50b8cb50e1d)) (q (w 0x15c40ec84bf0bc2 0x4f46474ca586ce 0x14bc29c8921123e 0x24b439689311946) (w 0x241464c892f194a 0x80c44c88511172 0x246448b820d042a 0x248c2ee833f066e))))))) (q (q (q (q (q (q (w 0x190437b45dd871e 0x190425c8ca0920b 0x246609e8526922f 0x1ada30ac6150d41) (w 0xb3c5a84c8f897e 0x164464542cf86de 0x329624c841a9933 0x5c2654c5270a4a)) (q (w 0xfd43064caf8266 0x19fc38d4cb18d02 0x1c2436686f69967 0x1f5c3ec8a17155a) (w 0x5b402a8172996b 0x17762ee8914996f 0x1c3a65cc72d1511 0x15442ee4aed95da))) (q (q (w 0x1c341b389149977 0x285c55686f70d9a 0xcba65ec7d70fb2 0x32fe0ef88b9026a) (w 0x164437b8c7f0bb5 0x248445c8cc18dca 0x14ac197813d026a 0xe3c49184b90bba)) (q (w 0x330e65d891f0c82 0x841f989870f65 0x235408a8b731462 0x31f437289291236) (w 0x2064509832f026a 0x151449086e50dee 0x14ac661856b0ade 0x24bc1c789230bba)))) (q (q (q (w 0x24a665d891f0c82 0xe5445c8c211261 0x190449483750726 0x1774295838f1246) (w 0x24a64978cbb123e 0x1f645568ca70ded 0x14ac0ec85e31843 0x15c461085da98fb)) (q (w 0x24ac63e8aef1132 0x3086497852b11ae 0x22641ba87451261 0x2bbc1e58cad122a) (w 0x12ec42882150616 0x235c495892f1842 0x24a449689210dca 0x248c2ee8cbb123e))) (q (q (w 0x1d1448a4c21871e 0x32fc4164c7d86ea 0x15c463e83c306ae 0x24bc39689310df2) (w 0x12ec428830b042a 0x59c5e68b7298fb 0xdd46538b9a979b 0x22645e6832f195b)) (q (w 0x214410a830b18fa 0x24bc29584a50976 0x24ba5e6c72d1262 0x31f63968931195a) (w 0x28ac4c38c270e29 0x1f541f983871426 0x1b942f18b1d0e92 0x2d44169832c8e93))))) (q (q (q (q (w 0xc2c05383c301b6 0x22e43a481e710a2 0x59c5b981350042 0x24ac304832f022a) (w 0x14ac46b891b11aa 0x24bc39689310df2 0x2ca23a4c92d041a 0x45441181690f5a)) (q (w 0x18c41fb883b0dee 0x43463e8749124e 0x1b945e6852b041a 0x329c65e4749925a) (w 0x1d2444c85710bb6 0x14ac610892f179a 0x24a449689210dca 0x248c2ee8cbb123e))) (q (q (w 0x2d744fe4749871e 0x284c558824110a3 0xdd408a88190656 0x1b945cd883b0dee) (w 0x1d2244cc3f70c62 0x2c7a3a4c5dd0a8a 0x1c9245cc7110a8a 0x24c446bc3950e5a)) (q (w 0x24b43a485871172 0x17741c789231252 0x16442f1438f9876 0x206437b45dd83d2) (w 0x22e664086f68e93 0x5a21c7c38f192d 0x280a48fc10b0112 0x90459349238dd6)))) (q (q (q (w 0x127e24f86a0924f 0xe3c43983431229 0x24a6030825a871f 0x24b633286351969) (w 0x123a497cae90bbd 0x1a141f984898912 0x1832247ca2b1426 0x1ba459d47c58f8a)) (q (w 0x2ba62fe8bda9263 0x19fc4988a7d0d61 0x1e1e3c382ee94fb 0x2c7e1038bb30785) (w 0x1ea2594c14b0a51 0x1d45d147a980ea 0x284c5588b389677 0x2d7626d86ca9673))) (q (q (w 0x180a0cec19d0381 0x322a0e0c5fd0c4a 0x2dce2b5858909de 0x1bda5d1c11f0a2d) (w 0x18d45ee8bcd97fa 0xb6c0eb4bdb931a 0x79c57d4c218e4e 0x16440ef8c8a984f)) (q (w 0x4441f585029877 0xf4c3208b0698fb 0x18f43024c8b87a2 0x329e3498720992f) (w 0x10a2514c5451451 0x16d43934cad9846 0x4c1e74cbb8d32 0x125c0eb4cbd803a)))))) (q (q (q (q (q (w 0x2ff65fe8604997f 0xf5c1e88235192d 0xf5e1838a88846b 0x5ba64bc20302d9) (w 0x2ff437b4cc38136 0x33165df899097fb 0x331e34c85c70e4d 0x33264c88a671301)) (q (w 0x332e29284990a4d 0x804666c09502d1 0x334618480e4999f 0x1832669c4131421) (w 0x15fc2fa4cd58cfa 0x336637c837899af 0x149266dc0ab1235 0x149a66ec52100c6))) (q (q (w 0x31843924cdf80c2 0x20c13c4c618e42 0x1eb441186f699c3 0x3396042898099c7) (w 0x32f2673c1e50bbd 0x1bda4cac9950032 0x32f61e883d3195a 0x33a62d485af1329)) (q (w 0x1c9a675c5ab0acd 0x2542676c493092a 0x187a4a8c937066e 0x8642fc461f881a) (w 0xbb425e86b499df 0x33ce08383ce99e3 0x33ca38dca4f0e35 0x13143644a4f821e)))) (q (q (q (w 0x33de2c885de99eb 0x106c2904cf983be 0x26c2a8817299f7 0x33fe04d8b6299fb) (w 0x244680c10f02dd 0x34161288caa9a07 0x341e4a8813d0662 0xf3a684c4db0875)) (q (w 0x5c4083810f0272 0x2140b84d0b82e6 0x2862687c1391a1b 0xd0449b4a198272) (w 0x344e2a789889a23 0x331268ac2c50d1d 0x297448d824104a2 0x45449b88c1046a))) (q (q (w 0x144428b89a30b22 0x1f945098ab115ce 0x18d437b881b1032 0xf541e986e50a5e) (w 0x230211ac98d12a2 0x163c2c889a314c2 0xcfc49b4cc592a2 0x26c5638d1792d2)) (q (w 0x18f44c0891b04a2 0x284c40c86f70c76 0xf4c4c88cc50a22 0x1b944cd895107aa) (w 0x29744604cc58a5e 0x268c2c881150482 0x2b9c2888517177e 0xf541e98a131562))))) (q (q (q (q (w 0x189c29786e512a2 0x14bc66286270e92 0x263411a8cc58dca 0x293c67f816e846b) (w 0x260467fcc3714ce 0x254409e852b0a72 0x33fa68cc235130a 0x26142a28951027a)) (q (w 0x160c4504cff846a 0x7644cf8995193a 0x3464281816d0ac2 0x149c24c8587126e) (w 0x15144a8813d0a4a 0x260431d8235130a 0x293a4cac98d19fe 0x149c4ca8cff96ae))) (q (q (w 0x26144a8813d0a8a 0xe541954235846a 0x332268cc251132b 0x1bda664c63b0c4e) (w 0x346e5df8c2b9856 0x136c68ec09b0875 0x18f44cd89811236 0x26244c686350c76)) (q (w 0x26c66d499b846a 0x254266dc2351312 0xcfc4b44d0b9a16 0x8d44c48d1f8432) (w 0x348e0348d0a9a43 0x26144d1813d16bd 0x2544692c6e50dc2 0x33ca693c2351312)))) (q (q (q (w 0x149c408816d00b2 0x32f42998985027a 0x1a46938cdb1302 0xcfc4b482191a16) (w 0x8d44c489511336 0x33ce11a8d129337 0x14cc6908d231979 0x266e679899b0c46)) (q (w 0x262466d8d1f1a15 0x140a66dccf3046a 0x149c674857d19fe 0x266c4c2813d0a4a) (w 0x26244a88cdb1302 0x33cc6928cf3046a 0x24dc11a898912a2 0xcc01e816e846b))) (q (q (w 0x85c683809c9337 0x2d340b7816d0862 0x8d409e899b079e 0x2762958a4f12a2) (w 0x4f449b8d1f02e1 0x16448c499b92a2 0x254404e899b19b7 0x347c687409d8a56)) (q (w 0x347c0b6499b92a2 0xfac43e899b149e 0x2744c285331302 0x8d44a888e9126e) (w 0x293c0b7409d8a56 0x4f42938c370862 0x14bc29c89851302 0x8d44a8809d1312))))))))) (q (q (q (q (q (q (q (q (w 0x110c2e6409d8a56 0x32f437289848863 0x5c4527806919b6 0x266e04e895102da) (w 0x15144c286e517b5 0x322c4c44cbd813a 0x299c3d68b5f1302 0x26144d189910fd6)) (q (w 0x1b9437086e317ba 0x263404e8bdb0c6a 0x20c52747eb997a 0x153c10c816d02e2) (w 0x268e0ef8c9c9323 0x24dc54788a11182 0x2744a88a4f021a 0x260462a88589183))) (q (q (w 0x1a404d809503b2 0x161c460816f02da 0x26142a285251992 0xf444c88989198a) (w 0x149242cc7eb013a 0x31e44c288c18b0e 0x1fac04e863d198a 0x15c40ec88591236)) (q (w 0x8644c4820d1142 0x339452748a19a2e 0x22840b681711336 0x345c42c891b0c7a) (w 0x262466289849143 0x1fac450854f0a8a 0x2164688891a8fd7 0x22861af893690b3)))) (q (q (q (w 0x1fac450885912d1 0x145a3f5c99f131a 0xf4c372863b171a 0x261408a809d07aa) (w 0xfac4c0898d027a 0x23a44a887eb10fa 0x26c0b8409d846a 0x3da3f5c553046b)) (q (w 0x24c13b4185830a 0x132463448598c9a 0x29d2450c72b087e 0xbcc13c48e985e2) (w 0xe0c541491b849a 0xb14123496986fe 0x18024c6c60d0c22 0x178a4c8c665179a))) (q (q (w 0x32c20abc42b02ae 0x7d456b499b8c5e 0x6400e8802933f 0x62527c88b0026) (w 0x279253ac4c3099e 0xa5256bc6310c82 0x4c62c4b8d86a2 0xb41384bcd93da)) (q (w 0xbc1384bdb806e 0xd9c5674bdd8076 0x79c2f14acf8df2 0x15242914c558976) (w 0x12843504c59827a 0xb3c1e34c6985b6 0x20b2167c3950e5e 0x31d2645c57106c6))))) (q (q (q (q (w 0xfdc3084c758722 0x32c611582270dde 0x2cc265ec67f0c1d 0x52c5424cc58ad2) (w 0x31662d88c58950b 0x332612781390661 0x339609c812f0f49 0x1452674c3911541)) (q (w 0x29ac28a4cf38b0e 0x33fe66d817094d7 0x1e92615cc2b1961 0x32c60098019003a) (w 0x109a683c203078d 0x1c743074d0b88be 0x19f42c387268e3b 0x344e2c389309a23))) (q (q (w 0x24c268bc2190795 0x32f268fc6f90b1e 0x1c52113c22b044e 0x179265ec6f90b1e) (w 0x23c3d24d218ae2 0x8640b681730262 0x15142904d238a92 0x349e08a85289a4b)) (q (w 0x2f6647c866517b1 0x34a6396869315f9 0x2252695c5710bb5 0x3e4086832106ce) (w 0x34b646c82250452 0x339446a833511b9 0x23645bd816d19fa 0x238444a820d0aa2)))) (q (q (q (w 0x34b446c835f06ce 0x2372697c8ed0f12 0xfac6728d31866e 0x34ce2a888d90a06) (w 0x285c04d816f15a6 0x2b4e3c485511a5a 0x2b4c69ac34111a9 0x2b4e46c88ed1a5e)) (q (w 0xf7447c863b0c09 0x34be3f2822b044a 0x140a69bc3951585 0x34be3c48d2d1a5e) (w 0x178c09581e700f5 0x1eb43ee8a310856 0x1bdc40c88231426 0x14cc00480070006))) (q (q (w 0x190431d8672800f 0x129c2c683f3000e 0x1d7439c87f90e9e 0x15c408087570eb6) (w 0x118c697854f11ea 0xd04385870d0ad2 0x240018321066e 0x2404472827f044a)) (q (w 0x5542778a170f12 0x8ac46c86df15a6 0x20c0b440038452 0x192c13c40078272) (w 0x19944848009860e 0x94447c863b0c06 0x22d42c8883b11fa 0x4546728135011e)))))) (q (q (q (q (q (w 0x30aa080c22b044a 0x23d2115c5330c62 0x23c0b9854f0202 0x8ac47e8abf19ca) (w 0xcdc1a088dd11aa 0x1e2469687e511b2 0xd9c4708895041a 0x2364569800306be)) (q (w 0x40631d88f88007 0x192c13fcbd91211 0x1d5e1a188d88e9f 0x33da001c00310de) (w 0xcfc46c475b83ca 0x23d42b48c988ebb 0x86408a8d33116a 0x33f40b781d90406))) (q (q (w 0x1bd443785510136 0x238436b88d90686 0x1a6467a47f98eba 0x24061a1886e91cb) (w 0x1fe646c87f91a5a 0x1fe446a863d11f1 0x1fe408088ec8ff3 0x2b4e11e827a8ff3)) (q (w 0x30ae472841d086d 0x2424476872d0aa2 0xfc47e8bd90456 0x141413c827b04a2) (w 0x2a2c672808f0272 0x2f64183827e97b3 0xd0c46a88dd10de 0x244446c8341066e)))) (q (q (q (w 0x23843f287f90df2 0x2f663c480030eba 0x8ac476864f04fd 0xd0446a874f11fa) (w 0xc3f287f911b2 0x22d2001cbd90f12 0xe541c989111666 0x328c44a422b86ea)) (q (w 0x80c10688f5116a 0x8fa13fc8d90432 0x92413c8273011e 0x240c1118b5106de) (w 0x23741a088d50c46 0x21bc19f88e1066e 0x21323a7c8d90686 0x7bc09a8d2d199e))) (q (q (w 0x20dc41688b50e8e 0x225456785711946 0xd5c47a858f0e9e 0x9fc1e583c30e62) (w 0xcdc46e86f50df2 0x2354183834310de 0x236419f88e10682 0xfac54c8c2a8deb)) (q (w 0x33940b2816311da 0x2a2c1e581010272 0x8ac37a89110e5a 0x2374470886f060e) (w 0xcdc19f834311aa 0x236448186230682 0x406001883d0a0a 0x23d410c87310795))))) (q (q (q (q (w 0xc1c11586f70a5e 0x235446e88e110de 0xd0419b833f0686 0xc41e881b11b2) (w 0x18d447c41018202 0x43c67241639212 0x86404d8cfd02e2 0x14bc29988f511da)) (q (w 0x21bc0b186f70a56 0xd0c46a88dd11c2 0x4041a08337067e 0xe001881b11b2) (w 0x1fda080c55314f5 0x8541e541658fba 0x1bd624985fa8457 0x43c3a7c1070f49))) (q (q (w 0x136c2a685fa8f13 0x1b94001890c8f4b 0x1fde04781728007 0x299a3fcc9031961) (w 0x4f455f484d8262 0x29ee2a58a6691f3 0x23c409e85490a49 0xcdc46e8bd98006)) (q (w 0xcfc4704c2b91b2 0x9cc682827a9933 0xab42a288f516ba 0x22d41b98ca3056a) (w 0xf2c44a839306a2 0x9fc09e8b8516d2 0x235446e886f060e 0xd0419b83430c46)))) (q (q (q (w 0x23c448182230dee 0x1d7447088d90006 0x348a45ac6e1121a 0x2b3c07c88f5000e) (w 0x2da41ab88950642 0x21bc183827f170a 0xcdc1a188d511ba 0x240c11182290682)) (q (w 0x236400188f1044a 0x1d1c486875d11c2 0x22d440d8a17104a 0x6dc5f28502844b) (w 0x22d619b88d88453 0xe54481c13d065d 0x238445a88dd17cb 0x23c411289110eba))) (q (q (w 0x89646c89010006 0x22d62be85770ff1 0x17ec2d484d50ff1 0x8942958b750bea) (w 0x16bc45a800311e2 0xc4788c2b0432 0x238446c834310de 0xec3a748b58eba)) (q (w 0x26c61b827b02de 0x23d429c88ed0c9e 0x21bc183813d116a 0xcdc1a188d511ba) (w 0x2384112852b0682 0xc47888d90eba 0x30dc3c4816e844b 0x4f41a088d50136))))))) (q (q (q (q (q (q (w 0x23c42a2833711ba 0x23641a1886f0006 0x22543ee8d2a8ebb 0x2434696810d0f16) (w 0x7640348ade8f13 0x12e43c4816d02de 0x161c3ae88ed0a72 0x1514293852507e2)) (q (w 0x4f4112890902c6 0xd0c437833711ba 0x58e00188f111b2 0x1fe40838cdb0881) (w 0x16bc2d4816d02e2 0x4f45ec82191022 0xd0c46e88e110de 0x23641118337067e))) (q (q (w 0x58c47a800311e2 0x8961ab82288447 0x58c47a85410445 0x21ba0b1c00311e2) (w 0x23c446c83430a8a 0x336c3a742238006 0x9fc0b6881102e2 0xc478813d0446)) (q (w 0x1d744764229921a 0x24c213fc8f50a72 0x18b4113874f967e 0x23e45ec88fd0b0e) (w 0xc47889090e66 0x1be4370871102c6 0x1cc413f4227921a 0x24040b18229044e)))) (q (q (q (w 0x326446c8d3111b2 0x1c7c197422791b2 0x1d5c437813d0a4a 0x88c0b1800311e2) (w 0x236469882271222 0x21ea001c8d91a6a 0x152c426409d813a 0x88e3138bbe82c7)) (q (w 0x2f3a113c627183d 0x192c48d42298616 0x1c7e3128bd084ff 0x305a3abc6371239) (w 0x14ec642475d8a76 0x1e2e3798ba28f13 0x239a3fcc44b1141 0x1bbc59c484d801a))) (q (q (w 0xb3e10682ce90df 0x304243dc6351321 0x14e448b48958532 0x123e2cf848e9143) (w 0x226245ac6eb14d5 0x10fc27548998a66 0xd141c744eb89da 0x1c7e374871e89db)) (q (w 0x213246ac6eb1979 0x111461e484d810e 0x123e254848e91b3 0x12a6319863d13ad) (w 0x1c7246ec0f10a4d 0x74624471d8dd2 0x1ecc3cd83e291c3 0x13c408b851691cf))))) (q (q (q (q (w 0x23b637783f70a6a 0x17f4478c3f70c19 0x23f64ec8c1891eb 0x240626d854d0be1) (w 0x1452022c045048d 0x84c2fd4117822e 0x1cc426d854d0afe 0x20c12782769213)) (q (w 0x4ec09887bc921b 0x1bdc63f85e49223 0x1bbc1fb8516922f 0xf7c33386009237) (w 0x8640b9491d8db6 0x12ec48b49918a9e 0x165c2c889c694d7 0x231c2c788d29673))) (q (q (w 0x1b9c4b34b399672 0x1b6c28a4b3f8dc2 0x276c31d89b29747 0x15c463c4bbf9332) (w 0x1b9c4ab4bcf83be 0x1a7c3944bd18dca 0x3046332881c97b3 0x2b12525ca4b0a25)) (q (w 0x2b1609385a3070a 0x305e2d183851735 0x2722572cae515c1 0x2e5260cc3f71a36) (w 0x7bc4494b958a5e 0x79c4244c1f9096 0x2d0a60fcc1f03be 0x269a5a1c6210cc2)))) (q (q (q (w 0x26ca615c52f0a72 0x209a61ec4bf0976 0x218c00c8013003a 0x1bd637a85f49893) (w 0x31fe15d82c50d69 0x2e32642c2511731 0x6bc0d882d70566 0x148a16bc1d314f2)) (q (w 0x148a53cc06100ca 0x2d2a5c6c05500b2 0x166438a4c99881a 0x168c45a4cb18dfe) (w 0x166c28a4cbd8236 0x167c5414ccf8236 0x177a672c0030b32 0x5da67ac5e308ae))) (q (q (w 0xc59e41778006 0x28600180a0967b 0x2a5adc00316b5 0xc3a0400b8006) (w 0x1cee001873a8e83 0x1e0239fc0030e7d 0xc06047818006 0x1e0e00187828183)) (q (w 0xa023bfc0030efd 0xc4c342818006 0x30d60018c34930f 0x2fba541c0031505) (w 0xc4b44bef8006 0x25a62b085ca8007 0x2c3a682c4a71505 0x189c4ae46d38da6)))))) (q (q (q (q (q (w 0x15842e64b0f92b6 0x348e09e83309a37 0x1b12695c283047d 0x1c72696c2b1054a) (w 0x1c762fe867f0c4a 0x91a697c09502e1 0x2052123c77f0eee 0x273c00e80130032)) (q (w 0x34ce3a0843c9a63 0x34d625383f3084d 0x2b9a629c1f118a5 0x50c2924d398a5e) (w 0x6d40e281b69a77 0x9e40498802836b 0x9ca0e2c64d1576 0x144269ec2790062))) (q (q (w 0x289c1c74d3f8a66 0x1b8437189e89a83 0x8642a485fa9a87 0x2c161178b049a8b) (w 0x2e3452d4d478c36 0x15d252dc13b14f2 0x36a53cc7390f96 0x2e360448bb30152)) (q (w 0x1a1438a847f0d61 0x208440788191456 0x1d7e005875e9a93 0x352e2c685890f65) (w 0x4a6a6c3a50e51 0x15442814d4f98ae 0x10d26a8c3eb021e 0xfac2818d53805e)))) (q (q (q (w 0x355e12886209aab 0x35664f683071255 0x27d26adc6350c7a 0x2ce44914d5d872a) (w 0xdd41ca839313ea 0xcdc4b04d5f8a0a 0x20645158d5f1ac3 0x357e372852f0dee)) (q (w 0x2e6c4d8853f149d 0x17342cb8c3f192a 0xe541c989f5119a 0x11142258d3106ea) (w 0x357c6198d61089e 0x113c222844b1a62 0x23e44954d6393e2 0x35841a183411116))) (q (q (w 0x1c341b388ae9acb 0x20f42b4857f142e 0x173c37c8b330bea 0xe541c989f5119a) (w 0x27041ba844f0896 0x35a602c84189acf 0x358c6b28d671ac1 0x358e1dd89f10772)) (q (w 0x358c6adcd5b13b1 0x35961a0892a9ac7 0x27c46af854d139d 0x35943268c091382) (w 0x30266b18d5b0cc2 0x198419b8b7f12c1 0x30cc28d8c569ab7 0x207437286e10c42))))) (q (q (q (q (w 0x356c13788fd0cca 0x358c295866105be 0x112c1828c490776 0x30244d88445089e) (w 0x146e4f8830713da 0x30264e08d5f1a61 0x146e4a3851b1ac9 0x10163d987a10809)) (q (w 0x20c0b881391ac1 0x251c1dc83411256 0x356e0978c9298af 0x251c1dc833712c2) (w 0x5ca62bcc570f2e 0x24aa6b1c17101e2 0x4e43cb4335866a 0x20ec4d84d67825e))) (q (q (w 0x45408781730122 0x23c6464d6b9022 0x27042d18d6a9adb 0xe4c09e89f5119a) (w 0x204428d89e3072a 0x35b26b5c3b918ae 0x258419a8c570772 0x2e6a19ac9471ad6)) (q (w 0x30244f84c578b46 0x112c22285450a9e 0xcd619a8947089e 0x302631686331ab1) (w 0xcd628d89e3066a 0x251a28dc6f91441 0xcd45278a218686 0xcd6222844b089e)))) (q (q (q (w 0x251a6acc67f1571 0x1e5a6b5c961066e 0x35be6b181710276 0x1e5a336c66d1505) (w 0x43c6b74d71820e 0x32546b54d6f82e6 0x113c22582030b9a 0x5b26b9c52b0ba2)) (q (w 0xcba6bac1070262 0x251a494c32d1252 0x43c4c84d779aca 0x35ba6bdc0911af3) (w 0x14e461989b10136 0x2ab437b852b0a5e 0x199425f86b7101a 0xf0439789f11a62))) (q (q (w 0xb7c1a1888b0e46 0x113c22583051892 0x35dc18389ed088a 0x198419a8c090dc6) (w 0x359a1e0c9d9128e 0x9b40b84c499ada 0xcdc4b08c490656 0x109a6b6c6f70a56)) (q (w 0x19944ec4d7d87ee 0x2ede410880f176e 0x34c46b9852f1381 0x222c4a38d6d0432) (w 0x1ba45db86f71442 0x27b41e089f51812 0x1114227844b060e 0x27c416f83351aee)))))))) (q (q (q (q (q (q (q (w 0x27b637c87088783 0x2c4e19983f11625 0x25845dbc2510659 0x30261a4833d1256) (w 0x293a6b6c6650d65 0x113c22584451812 0x30261e089e3066a 0xf044f182511ac1)) (q (w 0xf044f186610c32 0x42c0b44d739aca 0x359e6b3832e9aff 0x10626c0c1230a29) (w 0xcac310813d0272 0x1934137833712c2 0x112c3308d731aca 0x30241e089e3066a))) (q (q (w 0x2ac1c7426f928e 0xf060308b64866b 0x2d96098810702dd 0x251a604c13d02e1) (w 0x9bc6b2c979067e 0x2dfe3308b7e84df 0x355a6b9c35f13e1 0x43c6b84d578cc2)) (q (w 0x154c09a8a389ae3 0x4d41954d838136 0xa7c15086029b0b 0x362631389d89b0f) (w 0x172a6acc6251ab1 0x113c2258135027a 0x21461fb88509b17 0x2e2e20081291715)))) (q (q (q (w 0x320e2938c8302d5 0x96a6c6c375190d 0x337a136c05704da 0x2ac44284cdf80ca) (w 0x1e0c40348519426 0x363e032841a900f 0x1c2a6c8c6831505 0x8c41394d938df2)) (q (w 0x15ac5ad4d958c06 0x36662c785da9b2f 0x109a6cdc4b90a5a 0x5b23d3c6010f4e) (w 0x2b6c4984d9d821a 0x12c435b4adb8dd2 0x1b6c3f988f09b3f 0x1ba44988adb107e))) (q (q (w 0x5c26d0c3f70cfe 0x17c20d4da380fa 0x222e510888a9b4b 0x2262510cc230855) (w 0x1a2438a48998b1e 0x4fc5904c238b26 0x369e2a685f29643 0x29e26d4c0790859)) (q (w 0x1c2253cca8306ba 0x2f022acc6fb0ab2 0x36ae2ef85e30ad6 0x36b637e835b0e15) (w 0x193419580630831 0x112c5bf82511aae 0x36be37c89309aaf 0x19ac38484570d61))))) (q (q (q (q (w 0x2084407881b142e 0x36ce1c983ca9b63 0x222a5f1c66117c5 0x41c4454db58a9e) (w 0x20440b680830f2e 0xcd46da8c4902e2 0x25e410c833712c2 0x273c4458947067e)) (q (w 0x312627086c6939f 0x24c46dac6d50c1d 0x43467e4db78cfe 0xdcc4f888991362) (w 0x9bc14982890786 0x25e44fa89cf1116 0x24ac6ab89e3067e 0x355e28289470682))) (q (q (w 0x8344578acf13e1 0xcfc4bc888b1aae 0x251c37b881b142e 0x273c4fa852f0dca) (w 0x355c6af89f09aaf 0x273c4a3833f12f2 0x23c6bf4d579ad6 0xdcc1a0892b1ace)) (q (w 0x362c10189470786 0x35945f183950b96 0x113c22582930512 0x14142e8888b04de) (w 0x6c2144cd57139e 0x15bc25b4be38ad2 0x355e094873a896f 0x183a5c5c2451715)))) (q (q (q (w 0x35aa161c2c3058e 0x43c3cb42898512 0x26c0b78b65186e 0x357e29585391362) (w 0x222c0ec854502d9 0x152c6614d7f81f2 0x218c10a8ccc9b17 0x362c4d884bb199b)) (q (w 0x222c4e78d7f0bc6 0x15142934d7f81f2 0x27026ddcd8f1b73 0x222c1ba82891206) (w 0x240e4a3833712c2 0x1b4e3698d5d065d 0x25864668c551999 0x3336445810f1acd))) (q (q (w 0x9c41288d8f0a51 0x26c462a8863012a 0xe4c2e688cd17e2 0x113c2258ccd072a) (w 0x222c4e785d104de 0x36ea137c8230fba 0x362c225832b04a2 0xe4c4b048639116)) (q (w 0x9bc6c589b110c6 0x273c6bf83210462 0x1f7441287471116 0x273c3698d5f1046) (w 0x358440c8a2b1116 0x251c48182891382 0x278a137cd651aee 0x1b8437189f51a32)))))) (q (q (q (q (q (w 0x1b4c6af86f68da7 0x222c14489c1139e 0x251c6b2826f1ac2 0x4f46b0426f9aee) (w 0xa244e0888b04de 0x8c4138426f928e 0x25e46b989468da7 0x129421a486384de)) (q (w 0xe541c985cc9207 0x113c2258c950656 0x222c2a289cf0ba2 0x25e66b8888a92c3) (w 0x8d24d8c4b90bb5 0x362c20d42358a96 0x149c127825112f2 0x222c2a2844b12c2))) (q (q (w 0x33361068d9c92c3 0xa244e089611ac1 0x25864318d77128e 0x834457836713e1) (w 0x1e5c04785451ade 0x35dc4b0813b0262 0x222c1378863128e 0x1ca2137c2891382)) (q (w 0x198613785870cc2 0x23341d5859713ea 0x9bc4e78293051e 0x218e2a28524851f) (w 0x161c14489c11116 0x6b42c248af84de 0x35bc019802d0a06 0xedc1de854512f2)))) (q (q (q (w 0x165c4fa8d4f0cc2 0x654466828f0f2e 0x4dc09e813b0262 0x27041378587115e) (w 0x112c22282930512 0x273c2e8888b089e 0xb431e89d8805b 0x24ac5bf8d6a832b)) (q (w 0x188c6c489e3032a 0x4a43a0402d805a 0x9be2ae8812832b 0x27aa144c6710e15) (w 0xb7c1e4428f8d62 0xf2614d86b68527 0x10ca222c3610511 0x32ca225c64909b6))) (q (q (w 0xa52227cdb7176a 0xcc41c58391045e 0x27ba2aec02d065e 0x2f5a330c65913da) (w 0xd3438c47978e02 0x238c1d247018e02 0x1c92445c02d072a 0x8bc19648af874e)) (q (w 0x24ae0918516919b 0x281a4a3c3950e49 0xb414a4961805a 0x11c60168470852b) (w 0x2be21cbc02d072d 0xb457e4979805a 0x273e0168b509383 0x2da24ecc02d15ed))))) (q (q (q (q (w 0xb41d249e3805a 0x27c60168b84874b 0x23aa1d0c02d0741 0xb454c48eb805a) (w 0x4e016801293eb 0x2eca503c02d172d 0xb400c4a99805a 0x76016801c8033)) (q (w 0x30e244bc02d112d 0xb417b4af7805a 0x2bbe0168aee85ef 0x2c7a57cc02d185d) (w 0xb41674afd805a 0x23a601688e8859f 0xb5a53ac02d14e9 0xb447042d7805a))) (q (q (w 0x2c7e0168d2891c3 0x351a5a8c02d1a99 0xb45c64b69805a 0xb60168b0496ff) (w 0x2522582c2c10d21 0x3a43af4b858e5a 0x82443640e9813a 0x22a23afca451106)) (q (w 0x205a5c6c20d0432 0x5141954b978026 0xba617486b69767 0x1f4a5ebc6930c2d) (w 0x8344594c2f9732 0xdae140836a9873 0x4c00e80190fbd 0x81c0fe88489a33)))) (q (q (q (w 0x19342194bc7978e 0x351e1838db29a53 0x2522077c17501dd 0x260a0bac8bb07ae) (w 0x193c68443d78cc6 0x645cb4d4d8136 0xbec4b04d4f803a 0x10aa6aec3c7079a)) (q (w 0x8bc6174d5f8086 0x30be00d8011002e 0xe5c6b0c8e90785 0x258447483ca9acb) (w 0x29c61018a709acf 0xf341e3838b11d1 0x35be2fe86029ad7 0x1c3a4c6cbf91319))) (q (q (w 0x26c49c4d7186be 0x154c6a649398aa6 0x85c2708cd09a9b 0x35ce63481d699a3) (w 0x2f62610c3a91841 0x30841d043a98752 0x2f6604a81728743 0x9e2610c64f16b9)) (q (w 0x6c26bbc3090c9e 0x154c0b74d7f81ea 0xdbc6b34d898136 0x359e3978d5d06da) (w 0x2052546c1391519 0x22fa6cec1050216 0x2a0a6d9ca7103f2 0x83c44f4db797f6))))))) (q (q (q (q (q (q (w 0xe7414a4dbb8432 0x5fc6b0439d8746 0x358624d87208747 0x19a6dec67d1479) (w 0x7a6dfc24b0192 0x3706009801d0032 0x20c6e1c17d102d 0x236c0b482d7011e)) (q (w 0x28e62a98a3885af 0x371626d864f0d91 0x10dc21a864f09d1 0x3be18980ee9b8f) (w 0x1b0a189c3a90529 0xea6325869305fe 0x298a6e4c38b0529 0x35926e5c7df0c9a))) (q (q (w 0xf0c17d81b102fe 0x20c09981688363 0xf3417d83969acb 0xe446e44d079a0e) (w 0x92c04182709b93 0x373e2a98d0e9b9b 0x1c5a6e5cdcb0f6d 0x1b545a94dd18d0e)) (q (w 0x28e604d8a3896a7 0x374e2d685b71a9d 0xa52577c73115dd 0xe8a57fc39d15fe) (w 0x1a1c35943a3939e 0x375e55f88fe9bab 0x9041288227110d 0x37663bb87b2844f)))) (q (q (q (w 0x273a6edc457084d 0x35ae6b589e305e2 0x8140b64ddd841a 0x2af430c4ddf826a) (w 0xb1c150836a9bc3 0x37962c38bb89bc7 0x379e19683751665 0x2b826f4cc6903a9)) (q (w 0x2646bb4a35946a 0x37ae27085fa9aef 0xf0a5e9c07f17a5 0x4b43e94ded8422) (w 0x37c604187bc9bdf 0x2f4a6eacbed1ba9 0x19ac3364bd385fa 0x37ce09688168cdb))) (q (q (w 0x27026fac2131ad5 0x1a6e4e7836f0d36 0x10dc21d84910839 0x37de1fc8d329383) (w 0xf6a6f7c1331bdd 0xd5c5de4df996ae 0x37ee18f8602977b 0x17923e2c6d50f89)) (q (w 0xcb26fec1f3097e 0x11c46a64dff8776 0x17ea700c4db1272 0x13443654e0389aa) (w 0x359e1098d669c0b 0xf32703c9cf1ab9 0x381a704c20d139e 0x1ddc6a54e07841a))))) (q (q (q (q (w 0xbc41e54e0b931a 0x127a703ce070732 0x2e644a38b110492 0x8b41178272893f) (w 0x381e1068e069c1b 0x34ce20083fd1a65 0x188255ecabd14c5 0xdf46594e0f8832)) (q (w 0x6760cf819c9c23 0xfdc56d87c50a21 0x113a3e2c6eb0cfe 0x2ac45158515022a) (w 0x24a2227c6eb1426 0x23c239ec32d0e7a 0x1a5430d48f18dde 0x2b6e1a0838e8d2b))) (q (q (w 0x2aae55588e904f1 0x384e4e886351391 0x245270ac63d1109 0x2aaa70bc9410c7a) (w 0x282016c09b005a 0x1872050c1a70146 0x643db40a39bc2 0x275a70cc01d0026)) (q (w 0x1a524edc9db0c5a 0x61c2b3440b8816 0x18ae3158d6e830f 0x5c234ac39d065d) (w 0x35be1058b7b16fa 0x5a2153c6ef054d 0x1a046c84e1b8416 0x4d46b98b189b23)))) (q (q (q (w 0xb6c7074d73874e 0x9b2064c0cb0192 0x151c64c40cb8592 0xb262a28c9484db) (w 0x37ba64cc1971b65 0x19242054db3826a 0x2fbe22e8bee8817 0x2472658c6eb1961)) (q (w 0x152c52d46378c6e 0x296e2a28b64923b 0x33425b2c6e118cd 0x14c43ad4cd1812a) (w 0x333e2778cce8eb7 0x356247ac6ef11e9 0x1ba428d4d598dd2 0x34d62968d348a37))) (q (q (w 0x308a69fc6e51a7d 0x84c5774c238dd2 0x34de3968d3695df 0x3802077c0fd01dd) (w 0x193401640fd8aa6 0x37be2cb8c26805b 0x2142562c6eb1589 0x445bf48518dde)) (q (w 0x2e2e3798b8a96ff 0x341a202c3d30809 0x19643364d078406 0x34ce1e98d328cdb) (w 0x3226c8c65b1b21 0x1b945ca40c985a6 0x2e563178da085a7 0xe8a29ac5350f51)))))) (q (q (q (q (q (w 0x18bc3e243a383fa 0x6c60fe81b08f53 0x30234dc72d0d35 0x14ec0ab40c183ba) (w 0xb5e0fc82d682af 0x2f4a29dc62911e9 0x8545bf47c583f6 0x2dfe37086f691eb)) (q (w 0x1a8a5e9c5a31c21 0x36fc21c861b092e 0x1a8e208825300ce 0x2bfe1ce8bad15fd) (w 0x5ca348c8070d21 0x16ac53a44fd89fa 0x29d62e38d4e900f 0x16ac44b801d172d))) (q (q (w 0x38544394b978b6a 0x277c31389e890e7 0x25043138942975b 0x29be53789ca9b43) (w 0x284c57383f10c39 0x36fe1a3887495cf 0x221a305c60b0a21 0x23fa700c8850c4e)) (q (w 0x26b2707c8fb0c4e 0x275a708c63b0c4e 0x384670889ab0c62 0x8bc48986930c31) (w 0x9fc6b48b689c2b 0x276a5b4c28d0d2e 0xe9419649a5934a 0x23ea70ec25113b7)))) (q (q (q (w 0x36fa70fc90b0c6a 0x18b44a14dbf867e 0x4cc6f94e219292 0x26cc31689ac8267) (w 0x388e03c89149be7 0x3742712c03b0a05 0x4440db437b86f6 0xac411f4dd1814e)) (q (w 0x186a713c2731a7a 0x1c541ba867d1626 0x163c57386d71412 0x1862573ca2b1426) (w 0xf6c5314abd957a 0x9441458abc94c7 0x13bc37f855e957b 0x18dc3d946ff8b32))) (q (q (w 0x18de28a898709de 0x1a8a589c46907dd 0x1a8e3268145010e 0x22d41f8867d0c41) (w 0x38a65098a2b0a26 0x1882715c109102d 0x9445734e2d892a 0xf7c6fb4e2f8dd6)) (q (w 0xf921efc42d0856 0x4545da4df78f3a 0x38c622a8428976b 0x22ea719cdbf1269) (w 0x47c58b4e3583ca 0x10fc22185ca962f 0x38de19e89328b97 0x38e62cc84ef0a29))))) (q (q (q (q (w 0x38ee39d8125130d 0x360271ec33710ed 0x4bc55f4d8189e2 0x41c08788149c7f) (w 0x390e06180dc9c83 0x30c2722c33712b1 0x37241974c318f06 0x392619b89629c8f)) (q (w 0x1f1a725c13514b9 0xd0c4464e4d820e 0x394604d8ac69c9f 0x3222729c3431121) (w 0xcdc4a74c89872a 0x395e19e88749cab 0xeaa72cc33d1121 0xa1c1d642d185a2))) (q (q (w 0x14cc4d443ab8506 0x39762d58ca69cb7 0x331a72fc3431105 0x13543634cc78736) (w 0x14dc299887e9cc3 0x39961a389349cc7 0x34444374e678686 0x2b5e56b8df29a23)) (q (w 0x37ce2a684c30be1 0x17c2734c0f10225 0xf2a735c54d099e 0x86407e4e6d860a) (w 0x396e2978e5a81fb 0x1442737c1e919ed 0xc321e9c3d307aa 0x1b5c227430d826a)))) (q (q (q (w 0x1b5c3d443d59262 0x1f7457d444f972a 0x261c0908e3a8f53 0xf4c6c0819495f7) (w 0x1a041fe8a3c832b 0x38ee60289f2972b 0x144428a804d0809 0x39c60868502809b)) (q (w 0x19a739c393065d 0x96430d406784b2 0x282650482a69ceb 0x234a73bc0890f6d) (w 0x39444774e7983be 0x39e44594e7b845e 0x39f608788169cf3 0x28ea726c10f1c99))) (q (q (w 0x41c3de4e7f826a 0x140c43e816e9d03 0x18de1f9863690fb 0x28265098a2b1411) (w 0x355a661c5511985 0x14ec4f041238246 0x196c1474d578cb6 0xb14637428f8cb2)) (q (w 0x355c29d8b270e96 0x109c01183e498df 0x1e6c6a543e58856 0x13c44954d5787ca) (w 0x8c03d874d0016 0xfdc5c584270856 0x1434306407b813a 0x28ac1ea450d8db6)))))))))) (q (q (q (q (q (q (w 0x1d3606187bc87ab 0x14362868d150c21 0x26da1eac3d51031 0x19044aa492b8c82) (w 0x18b44464b8b92c6 0x189c4b94e83910e 0x18ec4b64e8592ea 0x24ac4fc4e8792e6)) (q (w 0x25d4318896c9257 0x13bc3058cb09d13 0x250c318893a8c17 0x221c318887e9d17) (w 0x2dde5bb8aaa9d1b 0x3a3e4bd863512e5 0x20ea748c5511ce1 0x41c6f84e938b46))) (q (q (w 0x3a5640881711be3 0x3a5e26284d10025 0x47608e84010a25 0x184a08bc4f1022d) (w 0x1006558886f064a 0xf5637283d50ded 0x2ac45158b5311e1 0xc1458a4b538cfe)) (q (w 0x18de31b8512962b 0x26c326898b157d 0x25b255ec64d157a 0x163c2274e99867e) (w 0x3a7614087849d37 0x29ea74fca9502e5 0xd0c4a24ea1827a 0x1cb434987229d47)))) (q (q (q (w 0x193430e4ea5872a 0x12e41474ea7881a 0x3a8c444428f93d6 0x3a8e2a0852093d7) (w 0x25da754c33f1289 0x27ac09e8ea91516 0x27ce4df895f13e6 0x28ac60285870591)) (q (w 0x25da754c6e11056 0x1514666894506be 0x19845ef8571115a 0x19864f7813d1d52) (w 0x5c40828cdb0f5d 0x22b46dd816d1022 0x197432c8c7b06ce 0x2f7c4a28549027a))) (q (q (w 0x196633089cd13de 0x20ac51588c11809 0x19844e685490cb2 0x19664af86e1027a) (w 0x2e7232ec4091d45 0x19644f546618292 0x20b232cc9bf13e6 0x1782456c57106ce)) (q (w 0x15dc2f945958b2a 0x32fc2f948c18b5a 0x119405249eb8b6e 0x11fc36d851088cb) (w 0x1cc46a349ef98da 0x2f7e1a18e3c93e7 0x2f7c63dce3710e9 0x351e66e841a997f))))) (q (q (q (q (w 0x95e6e482570529 0x251a754c3431101 0xd544744eab8b56 0x126c3634355878a) (w 0x3abe37089c69d5b 0x112a32ec5af0cb9 0x2f3468c83d915f2 0x151c00c801d0026)) (q (w 0x124400c841a979b 0x125435c84e29a33 0x2c2a758c7290e4a 0x18bc6be4b0b8af6) (w 0x1a7420986169afb 0x52c0a183d88d3b 0xd841ac8ce49d67 0x25ec37188a086b3))) (q (q (w 0x3ad64b6897112ea 0x3ade42980971275 0x244425812d104d 0x4b473b4827812e) (w 0x32dc41388c510ba 0x3272096c17302da 0x50c07b482783de 0x32de1ed85209097)) (q (w 0x39de37e86fb0cd9 0x3a6a75cc23d04e1 0x273c1e34e9b8a5a 0x3c40a74ebb8426) (w 0x3af66358a82829f 0x3afe2778599054d 0x298a4f9c20913e5 0x94413b890d011e)))) (q (q (q (w 0x8bc30e4a639c7e 0x38fe479840d0c3b 0x3b062e085bb1a9d 0x1dfa706c3071c19) (w 0x1f7a201c4030f42 0x39ec016890b0cfe 0x5c008801b050a 0x17e2761c41f0522)) (q (w 0x29cc5754ec58a92 0x376e22e8dda9d8f 0x1abe33286af07c9 0x1ee4764c33f11b5) (w 0x3b2e00d80170022 0x1c3a2d3c7d10b4d 0x3b3628187d18ad2 0x31ba192c3251075))) (q (q (w 0x3b3e30486f90df6 0x4f41648ca50a4d 0x17fc7664ca58a8a 0xfd421345ff87ba) (w 0x121454143f598da 0x31b63048e0e890b 0x3a8a707c367003d 0x106c2944ecd8836)) (q (w 0x3b4e248841a9da3 0x15dc2be84c308a1 0x2daa76ac5f50bf2 0x16ac2288b6b8afa) (w 0x3b563978ed50b6a 0x1ed413882df1571 0x39ec04d8ec31216 0x8b4466837515b6)))))) (q (q (q (q (w 0x243c6178913045e 0x21c400b87d31d96 0x1ba420f80110036 0x3b2c6368c2f1226) (w 0x146c6c6886e9573 0x1f026c6ca2b0cfe 0x6c1ba83931666 0x1f0273dc0170022)) (q (w 0x4546d9883b0b46 0x20645158e7b0656 0x2ae43db85330dee 0x1ba4479890f18da) (w 0x1f4c6178913103e 0x5c008801b066e 0x2ae67658871045e 0x236a617c357170d))) (q (q (w 0xcdc40b4ab99572 0x2e4e5c98b6498db 0x207c73dc3370fa5 0x1cbc2d88ec49d87) (w 0x19045cd890e9d8b 0x222c489859706ea 0x23341c987c1050a 0x6c00b8ec911c6)) (q (w 0x4400d87d30022 0x6c636488b802e 0x222c466c0170022 0x31b674e82ee9117) (w 0x222a74ec39b0e51 0x1b8445c488b8a72 0x3b5e56d88da9d93 0x3b2c55c88ff005a)))) (q (q (w 0xb6148828510e2 0x3172142c7a307c5 0xd0c40b42918ad6 0xb41a188da87c7) (w 0x140a016c88b11de 0x28d435947a38afe 0x1994312867f0df2 0x28d62bb85f49117)) (w 0x16a47664c5d8b52 0x378430e4ecd8892 0x1a9c311862d11fe 0x145c28b045e)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2576128490155799620174094440783916),(3,6752269527285920596103),(4,8892371081156141301896),(5,1769950938648330244),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(22,10939670625),(34,10846928735012546469897),(38,3813588059840263222847001787407899843604611144),(40,130868802688602808906743815),(51,69822771817639228533178503),(61,267918647371185972463201348324302104863987761435312144),(78,548888),(80,3166850113202627106908418604445470220431294481),(81,9372026980913873535142),(85,1843241),(88,12685009052),(90,544755581855044992760196268165),(96,389300641935232441916208542080267184160785),(100,8523359642336978264207),(101,126455716831369),(116,16321605477540953281576964),(119,130869245478019521155612691),(121,837758051981418645),(126,77380144799400225215422617),(128,77380144799410671112683673),(139,103367511432038939214684179),(140,7895918079571503816727),(142,103366958029716727928135687),(145,14647106643980540108804),(150,65287897906425674170875920),(153,716156463525953588),(167,7895918115861831000198),(169,963870386419851397),(171,58492684702407144246499531251719020567),(177,1040449724912705683),(178,2941281),(186,633902376256319538267307802654),(187,389300641935207681905832873525591345864708),(194,986374640124461203),(195,999920078253678749),(202,8296352314547184466384474482073604),(206,708130115659372115451963482134),(212,544759509646406076895413289100),(216,4462608015089444818718515073884308),(217,66497856896837421320347788),(218,67405731857672160349945996),(224,13134590746619634556964),(226,571989053166296435671879008280),(273,1612345298226036774),(274,66498889973052344076763197),(275,886420382720331327734381584408),(276,9408924951217557463185),(277,9445602264932789985425),(282,7933005268139679883414),(285,10773132750418941878276),(287,11544076420),(291,262460819745340580137078677510),(299,69822587363727434275111062),(301,1035923583082487942),(302,1035927981128999046),(303,1035927981531652230),(310,1040455223679312073),(311,124825944748215754623172658),(319,1085494515534733448),(320,1751958533056086060),(322,1837510434241421316),(324,14020088513049668321325),(325,139648916398185),(327,13577884560991651110985),(328,1711436585126076507),(329,9445602264933595349041),(330,102266259734690),(339,103366958029716727928602697),(351,86441664311034065799340054),(353,108203214755541699262930991),(356,122060220588185),(357,8855301951524280041616),(359,77077322904561123455115417),(360,7084410014100092149918),(361,3837359668178327322646),(363,4503239676710939051920031873138740),(372,111225344855152482161532969),(379,1085473625552068770),(380,72845455265533977341075596),(390,869295344537821337),(391,2576175538829464527169595507990557),(393,77077544396096047102050463),(402,31133308234815862628343847),(410,1843368),(423,130870721258093759498174490),(425,105565801250971),(426,77378373754336013704249498),(428,21104029996757999467943174895263260718),(437,262462633392378466706752110620),(440,113260906021007),(444,14093884496543291547703),(445,115457101795695841719623727),(455,1376296),(459,869299742987010207),(462,860288145685758111),(464,633902377326244210292368334998),(465,477902285560816616055923515547),(466,1148522920622260386),(468,77380661380311127124451497),(469,1144019320927789214),(472,7708226811039982178460666096820289),(474,68727060930612),(480,972869339471618183),(484,111225344855152482161500205),(487,80273342496835),(489,12618104422856315822147),(490,453124441942654536740139368535),(491,77380661380308374654361709),(492,887298196832829572),(493,896305396087570564),(495,245448422574926069058715598029328151317532899547348996),(497,80273342496793),(498,6653432566578965880628686281580614),(500,70125667467949770584162437),(503,112163609419908),(506,59489605733910268203474826212166672452),(512,68623788879107757350288349883804409911),(513,2150148367250544283765036835766278),(514,262474119257666047147497807878),(515,12027736550504854511622),(517,1085494517682479270),(524,963883583378350214),(525,1035941177416278150),(526,1035945575865442438),(536,9371954918370355814558),(542,15053020595190753755202),(544,923326993851793540),(546,14020088513049668362285),(547,932334193106534532),(549,72846304040972138493558980),(550,986377388634980484),(551,38387564200847579227545673),(552,119860593524899),(560,703177750449056501326776868884),(562,9887945740058032709636),(563,126035128835749417312296977),(566,9445818464106941358256),(568,77379554463061318557016224),(569,130305551278212),(578,2150170653798176453410861072367660),(580,562209947727087625842204203496954823041094),(582,9445818439365111021737),(583,124826276857160326758129737),(591,77380661375804226412142761),(593,8892371093253319286929),(596,15435898921),(601,1080990362929848372),(603,106390084249003342296252433),(608,2271892346101135253292025345753104),(629,1080987069898621072),(630,1376321),(638,547234787033148138531511804040),(646,33435841958856862548429836807236202815307750424646),(649,12617996333166656798742),(652,12618009843414641926169),(653,14093884498193834369086),(666,314470925933311835585707712529),(669,13208364209366677250121),(684,1711436585126060123),(686,106115154411670),(687,126941712488478997090025498),(700,77379554476576516559077533),(714,106389051208812818512216095),(723,2150173131189928875084353894891550),(741,1008928926440464542),(750,106389051190802268360810527),(767,940899717311947450200185339941),(773,63477573697286618966887176397136789591),(778,8855513643798457016494),(783,8781695141207319584934),(789,13134568225872583925796),(795,32522225018673593348898117115195992547684008509444),(799,812119194395110487953636663321),(801,869295344067985447),(802,99136086609449551411879961),(809,569520428081633533429688893576),(812,7181353014),(814,123709488226505),(815,15906472108),(816,1013431976378949791),(822,309519165997544756919495245870),(825,13429734148748914294828),(827,16108069068),(828,16108069036),(829,1144045712428294318),(838,13503521126143398363182),(839,13503584177088541343790),(840,311994441502579288907440308268),(842,824253300681728150),(845,631422266376334270451305169053),(846,1148545463832207567),(848,1080995317645164718),(849,5152326320369817251723372529967239),(850,1144045712428351662),(855,446504301669681561009203291696485007671345),(873,792726454290939941),(879,15385134061506068627506),(886,14093884498192089227295),(890,9445746396616225054880),(895,15495837029652341907482),(896,14093884494344268259387),(909,314470019017617729175188652064),(910,38387564200851427920691238),(911,13208440776058035019846),(924,14352044320389790793794),(925,1787965337157812228),(926,77379738826909367880048808),(927,1823994134176776196),(928,1842008532686258180),(929,314474552489432276835339001887),(930,314474553264218049226603929629),(931,3547445),(932,226507315019864),(933,14499618272979467206722),(934,76772656267749662018011262),(935,13245334269153927553118),(936,3350797),(937,3547409),(938,14794766178158820032578),(939,111225787599526599590420497),(940,3252501),(941,12986944727638752878617),(942,99135754568056224505602065),(943,869283245211238424),(944,120894574344944062606491654),(945,3350807),(946,17281748995341499459303909360840900616),(947,3547417),(948,3350811),(949,3547421),(951,3547423),(953,15089670863666976956420),(955,3252519),(957,3350823),(958,14942340130748496445506),(959,1783483730447679532),(960,1819512527466643500),(961,1842030525603495980),(963,144294678971646624732480099834657809694736),(964,12986944728737324933137),(965,103366404595866019574505497),(966,62871263824369476659413128),(967,3547447),(968,129661795582611912733114394),(969,72543814187520866819375264),(971,14093884494344268242975),(972,3547457),(973,3252549),(975,3219781),(976,3252551),(977,1013428676568785044),(978,9445818456959310438560),(979,2190757759251544668352068463411268),(980,129661463554730484153188369),(981,3481929),(982,3514697),(983,80273342496875),(984,756685010740740136),(985,14610298737421724516418),(986,80273342496868),(987,900800198816596040),(988,864771401797632064),(989,80273342496892),(990,1143994578694602878),(991,1040453574210543817),(992,711649014467035166),(993,3449175),(994,6383334645262242160775),(995,1080944183911415920),(996,963850593599782998),(1000,1711489362825150524),(1001,819735405523927094),(1006,3514721),(1007,1035908187637710950),(1010,3416421),(1011,3449189),(1012,3481957),(1013,8301940149613870915734),(1015,3121511),(1017,3449191),(1018,3481959),(1019,7969754636150751002757),(1020,1148550411701723343),(1021,2271899778577775274351287710793772),(1025,684627416702812184),(1027,9408852910117603582087),(1031,3481969),(1032,972865490711134341),(1033,15237560108916392214578),(1034,1008886589873487968),(1035,80273342496820),(1038,35667481129229362179473425),(1039,118209782243481),(1043,309516445471746786130017886225),(1044,38388006967746293204910118),(1046,309521885637935054162676383776),(1047,38388006967746293205008422),(1052,689133764974657566),(1053,463922444504735766),(1061,968374535534575763),(1062,127007083274375),(1063,7084373967159050666048),(1064,1022569908321500267456127115302),(1068,8523301078498788278405),(1069,15385071003414905503780),(1073,122060220342422),(1079,1022571721747150195846537592854),(1081,92369178140696),(1085,37783285803520846971207748),(1086,544758906032064509170951454852),(1093,38388006967746293205008432),(1098,114861087508177387602190381),(1099,1148541615004549255),(1100,55313042283370591749333065),(1104,4353940561485969825824),(1105,11879620740),(1110,309521885637935051961304088605),(1111,1153061707239055519),(1114,945889557857576023181557948438),(1115,10939973686),(1116,35667149038299739316748320),(1120,8302021240248908120223),(1121,1490985),(1126,1335351),(1130,14093884498193632993367),(1131,1148550411030372535),(1132,77077913371520365246292130),(1134,972895730300788883),(1136,981897982156251301),(1138,77380661380308926490812592),(1139,262470492037476336092465086468),(1140,869296994543542434),(1141,1148518521837469846),(1142,12618036865012607426579),(1144,108202919607636519910301769),(1146,58337533764408135539343493),(1148,1040449723704877209),(1150,119860593524836),(1152,9445818456959444811977),(1153,7969898772232433369169),(1154,1693418338661367881),(1155,14056855885013754445856),(1156,1085491218744877213),(1158,8560113501852780404871),(1160,9371914347487110922366),(1163,35667149038298639536619552),(1164,972895730301067417),(1165,103366958002694580072947734),(1166,8191322753158112985223),(1167,5903665252851260727429),(1169,14093884498192559169598),(1170,194071722000472),(1171,13208620914545437368393),(1172,1035932380182200488),(1173,1144046260170244201),(1174,13023964328121550471256),(1175,2576168112700238546999185020272672),(1176,14093884496544566927454),(1180,8892344063958369771673),(1187,1153061707239137463),(1192,1491011),(1193,1491009),(1200,1148524020670759074),(1204,8265145769249180598430),(1205,1035937871297044532),(1212,9445602257235269116061),(1217,77380661380311127124476073),(1219,65969876167093161339265914265216925700),(1221,4706053878899433496267874852995204),(1222,59488916131983744046680402108340305943),(1223,16106987572),(1224,1013416029299310728),(1225,131953610006582),(1226,1148524020133838998),(1227,139651399532649),(1228,13422698601),(1229,108203214796074095909396553),(1230,109963377451062),(1231,711652310518341665),(1232,16107143273),(1233,309516445471746786130017902621),(1234,16108011625),(1240,106389641527148872808988745),(1248,574473699433001609407595872390),(1255,869298643609600157),(1260,9445818464106941382860),(1261,1148518521837502626),(1265,77378373722804218773110941),(1269,557139516568425717738950090902),(1270,1711437685778645084),(1271,59489889687644719326815724927789424710),(1272,77380144655277889642840224),(1273,8892344059559316627615),(1274,9408924972107942928520),(1278,103366958043230825345597513),(1279,1008923976489705526),(1280,1080990366620786742),(1281,14093884498194169839678),(1282,14093884498192558907423),(1283,77378373745326065200660625),(1284,1022576859644949537476464681022),(1285,14093884498194169970750),(1286,77077323026176458423279776),(1287,13171484234767120597040),(1288,1148536666665377990),(1289,3383639),(1290,14093884498192760234015),(1291,3416445),(1292,972878135094837383),(1293,309521886043776935682948923472),(1294,309521886043776935682948923424),(1295,309521885785522518650746675232),(1296,113945095817806883876028424),(1297,1013432525395492894),(1298,12617996333166656643094),(1299,1245225),(1300,140202162249881),(1301,3383679),(1302,3137917),(1303,38388006873161902319960095),(1304,12618009847264073793558),(1305,1013428127551529110),(1306,9445746397715938082976),(1307,314474553079800153585719410768),(1308,8301940149613803806870),(1309,7969862721992052097160),(1310,108203214782563847118823494),(1311,119307279859764),(1312,3137913),(1313,7084252354570109820981),(1314,869283249036984350),(1315,65287639638491247896166430),(1316,15975150612950527803412),(1317,13023824702788266934294),(1318,2576168112700718175857000131002400),(1319,981897982155882520),(1320,77077323035185857238147232),(1321,119307280056392),(1322,7969669049061636210718),(1323,13577312605488175251504),(1324,977365238222078024),(1325,118207768846472),(1326,1148518521434792086),(1327,77075773229426949473091726),(1328,140200014766233),(1329,70126220757662197494333593),(1330,45942944668496099384033304),(1331,1040450275608436886),(1332,123709487833241),(1333,292185284921742455083517607953),(1334,7933005284632488460420),(1335,126458870440032),(1336,869283249036443676),(1337,85770296107069),(1338,9408843900169233883188),(1339,990910679036272788),(1340,170158797678754987868579696304014959689772),(1341,1040449724912705686),(1342,314473646385435442613838397520),(1343,3023207),(1344,118761685434439),(1345,262470492037476332793191841836),(1346,118209782292615),(1347,12282150975),(1348,9445881489758954447001),(1349,140200686051478),(1350,855784545856987271),(1351,869295344739147911),(1352,2576175533993503016825790451154975),(1353,65287861030954679275782280),(1354,84122639171612),(1355,8560262140434176327816),(1356,869296994543485073),(1357,972890232944042131),(1358,83570467872792),(1359,131951596740632),(1360,855784546259771542),(1361,108203214782563847118823462),(1362,725163659089150004),(1363,7895931627206777421888),(1364,725165861937872960),(1365,8560158547195238596744),(1366,3449209),(1367,8302007728899599098006),(1368,3383655),(1369,77380661308242536426627225),(1370,38387564200847578690469936),(1371,9371806280889343991966),(1372,10939588632),(1373,1040442026653720711),(1374,5152326320369817251723372529918084),(1375,127005875314838),(1376,999920078253432979),(1377,9445818439365110866080),(1378,115465033918149040544342047),(1379,8892235973167320187016),(1380,9371635123209427206198),(1381,72846340961476933524832328),(1382,3121529),(1383,14020097521897922011165),(1384,972890232944042132),(1385,8560081978854747472005),(1386,7969714102104837128325),(1387,131956832010345),(1388,2271904730338006202848682145497134),(1389,1376309),(1390,2109610787560398836092709978243080),(1391,2109610787560398836092710112460808),(1392,14020088513050473963580),(1393,11990861078954968186946),(1394,7708197100478707265419444872511524),(1395,68626101373407941757181506039352852567),(1396,107599010140684363347304516),(1397,1711437685778513980),(1398,309517654397557393561750044704),(1399,8892344059559316570269),(1400,1080963974516547638),(1401,106389641527147772021833753),(1402,9445818464106941382829),(1403,9408924967160811716770),(1404,65894390187793823386845316),(1405,65969876167093161339265914265216999428),(1406,58337681405932862709162129),(1407,4503148070054836992469201363058833),(1408,14020088513049064480837),(1409,648571678091714612),(1410,13503584176538181550129),(1411,812122821762973238486863757380),(1412,940942028867007175288410374204),(1413,140202430685341),(1414,900799097895395409),(1415,126456051867702),(1416,1153061708312879287),(1417,114912388489348),(1418,7121298999746523029649),(1419,819741999438700567),(1420,1148548761762848927),(1421,72846304040972138493051015),(1422,240188780625143531241661005846),(1423,77077913376038257987813548),(1424,100615985537171),(1425,1148548761762881695),(1426,8523260544995784310824),(1427,13208332683068834390054),(1428,999917328065290375),(1429,309521885637935051961304080413),(1430,14020088513050473963612),(1431,14020088513050473570349),(1432,4686036001856426803260),(1433,14093884498192089202719),(1434,7674638247921580048417),(1435,108203214782563847118676038),(1436,1144031963700273247),(1437,812122821762932697843544301585),(1438,2150128559605231334346751075393563),(1439,17047142519),(1440,66497856833787026402869393),(1441,77077544288009656045191330),(1442,633897844481704544924962390160),(1443,1607853794636169276),(1444,1013428677844263110),(1445,1013430327178879174),(1446,972895730301067411),(1447,1148541614467588279),(1448,9408911456361258516642),(1449,1022576860013929463193266626622),(1450,130869466744369514490789896),(1451,13356163207),(1452,77380144799411771899838671),(1453,314470321470415540720478142508),(1454,77380144848956865694474416),(1455,1148541614534877334),(1456,13422633012),(1457,8486475169635688054937),(1458,1720444885033402462),(1459,13422788713),(1460,4888635188481643205678709427503273),(1461,9445746394416463552672),(1462,703177750965524787600768081940),(1463,77380144799411771631329440),(1464,77379554463065167451390111),(1465,309520676712101926535528972310),(1466,77380144799408473029337248),(1467,8560158545545971155080),(1468,8486358058452787724441),(1469,7969898751339095335045),(1470,824242854582845492),(1471,206716709699672),(1472,990910675210543237),(1473,1148550411634270377),(1474,1157565304919687220),(1475,4612154443372075573308),(1476,1148550411030372511),(1477,1080973873946370102),(1478,869283249036984348),(1479,9445881489758954578080),(1480,108206203191132585085149222),(1481,38388006990268139834163288),(1482,886400735609443500039659511887),(1483,1148541615004549172),(1484,140200686051494),(1485,4686036001856561020990),(1486,123709958054038),(1487,1013401736117952647),(1488,106389641527147772022104089),(1489,103367511454560235954036758),(1490,209464884789336),(1491,1153027618216861757),(1492,127005875159175),(1493,886400735498763035596462563366),(1494,139653412798569),(1495,14093884496542821785631),(1496,126035128867289459990429732),(1497,855784545655709831),(1498,100609542119447),(1499,127006345191593),(1500,140202632265839),(1501,14130498728526183006240),(1502,869291495843684413),(1503,16107765865),(1504,123314603042287727034376258),(1505,869299739899117598),(1506,67102393472023290447011975),(1507,725166955476254736),(1508,1148536666665377993),(1509,981897982156210240),(1510,4564081967666118052877509807964262),(1511,309516445471746786130487664669),(1512,14362787959),(1513,115457101755155196991250463),(1514,106389641527147773028835360),(1515,1148550411701772486),(1516,7969754636150751002769),(1517,792726454290980997),(1518,792726454291046533),(1519,12215058485),(1520,14020097521898996146236),(1521,6936696433977169444957),(1522,1148536115432972441),(1523,1711436584052031547),(1524,1711436584052023325),(1525,8560262142083443261573),(1526,14093884496544902029359),(1527,3431418694817707868166),(1528,122060220735638),(1529,1711436584051941421),(1530,1711436584052072507),(1531,8228216236355917185054),(1532,108203214755541699262603271),(1533,108203214755541699464142895),(1534,35667149056316336580886564),(1535,77380661380308928101482672),(1536,13134568226422474448964),(1537,9445881489759759950000),(1538,1720444884563615838),(1539,9445881516150925017278),(1540,7969961814378463568008),(1541,8228216230858358964254),(1542,812120101089506725772310945817),(1543,7748752016770491319457928652120096),(1544,309520677302442772889568935953),(1545,812120101421584151194838286344),(1546,108312969494662),(1547,38388006927205649281900575),(1548,4543551936503117296362551769636902),(1549,9408879932265995960510),(1550,127008023060630),(1551,711654512695975969),(1552,77380144848953015792959657),(1553,14093884496543895789647),(1554,8227819882753592852542),(1555,106389641527148872540086289),(1556,9371815281487770419216),(1557,117661166739545),(1558,104465886789671),(1559,6973432266996411203667),(1560,277332120402588641210264829996),(1561,981902380337037398),(1562,4259615214973086965939501976721855834537443372),(1563,972895730502393991),(1564,9371815272693489451036),(1565,2393564521407059343750799619760150),(1566,1080973868241920017),(1567,127008492937417),(1568,999917878961037335),(1569,1153027620096835647),(1570,70126220906306276918108296),(1571,72846304000439192561197192),(1572,77380144857966263972266129),(1573,8228216240753963761694),(1574,111225787599528250737033264),(1575,1148539964663324862),(1576,8855446076609772716231),(1577,106390084249006641569603613),(1578,106389051217824415410806801),(1579,38388006927205649281957919),(1580,9408852905718818726041),(1581,107598382910851810973065293),(1582,9445746396066469306528),(1583,8560262142083443769477),(1584,9445881515601102094542),(1585,65289669010057028514799751),(1586,8486213912474090856478),(1587,14093884498194169970782),(1588,131957436235919),(1589,107599010100150317097787465),(1590,262462633281657466569179332624),(1591,3992146471252161624255490651304732565120294978),(1592,7674638256168252850309),(1593,106389051190798420002734111),(1594,106115154436265),(1595,1148538315999994054),(1596,309516445471746788331390205984),(1597,12215058484),(1598,990910678767476869),(1599,13577312602188096593959),(1600,13909281932424078098464),(1601,4665489063924219245439207366377620),(1602,1148544911525994665),(1603,104465886920727),(1604,1148524020132798487),(1605,309521885637935051962109394973),(1606,972865490711019653),(1607,111225344855152483302244369),(1608,15385147574504980783164),(1609,972865490711134355),(1610,999917878961954969),(1611,7969862721992052097172),(1612,725165861937610782),(1613,1693418337990279241),(1614,309516445471746786130017910813),(1615,7969961814378463568020),(1616,35667149038299739048247328),(1617,38388006895680449608409117),(1618,8486470657789723353222),(1619,1153061708514517214),(1620,8486475169636828758150),(1621,69521536635570077278847113),(1622,113945095817803035383988232),(1623,7969714103204348756103),(1624,1720444884026613847),(1625,14093884491596093440062),(1626,13023964325372972728408),(1627,67103352950414751847989380),(1628,9408924951216752156825),(1629,9445881516150522241214),(1630,945889557857576019882955497497),(1631,1491096),(1632,31435650392710208264208415),(1633,905316444102901908),(1634,8154032906458754646076),(1635,9445881516149314166943),(1636,100616656593031),(1637,118761685901462),(1638,972883632921452694),(1639,103367511418528140332621849),(1640,8892344046363163631756),(1641,1148544913069760719),(1642,108207678930658481849253958),(1643,9445746397715736297629),(1644,14093884498192558989367),(1645,7969961814377993674887),(1646,122060287959175),(1647,118761685573767),(1648,8560081976655523029127),(1649,180877582467160),(1650,2576128491667288936085707345477676),(1651,106389051217826615440695321),(1652,869295345141883030),(1653,1148541614803345562),(1654,1153061706366836926),(1655,77379554490087314971697305),(1656,111225344864159680946511889),(1657,103371385356380809277882390),(1658,12986944728738331992096),(1659,106389051208817217095598111),(1660,106389051208817217095589917),(1661,69521425955105635424600198),(1662,905316444572688532),(1663,65289927183388373549236359),(1664,972861642218995845),(1665,972888030699503749),(1666,17614238560735380151456110419145769004),(1667,77378373745318368619258009),(1668,72846340934460285912645768),(1669,812121612837113087063264665670),(1670,7969898751338826875015),(1671,7969898763983680381063),(1672,562189010621740356531403943064112462348310),(1673,14094316844858177626215),(1674,13503584177088541343783),(1675,9445746381771072995481),(1676,8486484173537817460935),(1677,9371954918371362455710),(1678,70125667467947571225632921),(1679,115457101809203891151839319),(1680,106390084249003342497579037),(1681,118209782268057),(1682,122060220711065),(1683,122060220710935),(1684,69823436013043914066395305),(1685,11745403012),(1686,8892402627796626940069),(1687,7969754636150751019153),(1688,1008926177124515936),(1689,262474421489161483201370275844),(1690,99135754568063921825587268),(1691,9408924951217222000800),(1692,12618144956902162448454),(1693,999917878961954963),(1694,1044931881915957381),(1695,12617996332616565465158),(1696,1376408),(1697,17047535735),(1698,77379554481079565961142425),(1699,69521425955105635424600263),(1700,933445177517486532621052477519),(1701,119687567288493311217205314),(1702,8892344063958235553945),(1703,119860593524788),(1704,120959769190533),(1705,65289669010057028514783365),(1706,8117540284314414530693),(1707,29961965646353113902888719474181765241513559244866),(1708,38388006967746293205024816),(1709,972878135564640403),(1710,77380661164111952570761376),(1711,812120101089506725772310798343),(1712,1153061707239252167),(1713,972865490711109768),(1714,6235720160275651002503),(1715,9408852893622244491421),(1716,963883583378350217),(1717,77378373722800370482413725),(1718,111225787599531549473415216),(1719,534850852245935394114015133748),(1720,14020088505352482988085),(1721,631421964071222991588758380697),(1722,972895727750684819),(1723,1085478022457639057),(1724,1013416029299212421),(1725,1013420430030217349),(1726,812122821726039217393512292420),(1727,66497856775238581576958099),(1728,103367511432038939214929939),(1729,8301940157311056339097),(1730,855784545655709849),(1731,13134550210374361653293),(1732,8301940149613401129108),(1733,7933005268139210096788),(1734,562176879610988390351344598577665159127110),(1735,1035941177416278183),(1736,279808000370424893023302664236),(1737,1711437685778645052),(1738,7221112276277194897570290918531170),(1739,21104030009139818081447655068085469228),(1740,106390158035981836896362576),(1741,106390158108042179981795401),(1742,8264848494286016135264),(1743,111225344855152481960271920),(1744,15435898932),(1745,7969714099905612619911),(1746,1035941177416278159),(1747,8302034753246813823136),(1748,812120101089506725772176728089),(1749,67797767502730360792979215978949263392),(1750,1711436585125765173),(1751,14093884498193834369118),(1752,113945870734198511432958029),(1753,716156463525953590),(1754,108203399286036679835312166),(1755,32702415023542671729334191421990178057594792714284),(1756,118210788794518),(1757,1013398437112578076),(1758,108207678930658481849278534),(1759,1245249),(1760,981897982155915292),(1761,5866771765802279403572),(1762,77380144857960215047700649),(1763,37222765392544992020978127761417830536),(1764,869299743725289634),(1765,490279570148915054280358805576),(1766,6494042136800291659911),(1767,8301940157310452310151),(1768,8117414157133615865989),(1769,1013432525396369460),(1770,7748791630851748451635522859499567),(1771,824251651481321574),(1772,10884056434532395089986),(1773,99135754550050072937701446),(1774,77378373722800370482389145),(1775,8302007711304795758740),(1777,2251617368972795316747496375877660),(1778,140200484135007),(1779,115459168029195429401518111),(1780,594283460661206683532781674650),(1781,77380144799410672119316625),(1782,7121298999746992775313),(1783,106390158108042179712901137),(1784,76773025234158532221239422),(1785,9445746397716005118153),(1786,77379554359464781218594973),(1787,1747451636101980164),(1788,896316942033502340),(1789,107598382910851810972835861),(1790,106389641527147773028409361),(1791,1157531219388670118),(1792,126454038601752),(1793,77380144799410672119685280),(1794,77380144848956864352297136),(1795,77380661164101506740494489),(1796,77378373691277921869865113),(1797,2194621922286481955280034744208846636962962954947270082583),(1798,1085495066498506915),(1799,47153494017794987226800181),(1800,15436677225),(1801,131956428578912),(1802,1085495069048594558),(1803,11275149364),(1804,981897982156275784),(1805,5792966772361092276360),(1806,9408879909722651959458),(1807,16107462761),(1808,131956831232052),(1809,756644873062522889),(1810,990910678431998085),(1811,1067480666848174246),(1812,1022608294040697893208715878422),(1813,707147064107106356),(1814,1040446426780844198),(1815,8377209640308586653791743034196055),(1816,812120101089511231571163136008),(1817,12886147124),(1818,711622070928416793),(1819,12214239257),(1820,103367843581520306378563606),(1821,1720514703551979614),(1822,100065759109144),(1823,1044962120633180246),(1824,1008890439170834528),(1825,62870046294216368882516103),(1826,123157516910645),(1827,869295344940499094),(1828,131953610063925),(1829,1148518521434792089),(1830,1080948033208762480),(1831,131951596798005),(1832,8892235973167320187033),(1833,139648178307125),(1834,105565330604085),(1835,10200997940),(1836,139648178307127),(1837,123158724812887),(1838,9445881516150925041883),(1839,123155503644725),(1840,77380144857966263972503728),(1841,109961364054103),(1842,12885327897),(1843,1572889),(1844,702645114888167556),(1845,9445746397716005101769),(1846,9445602264932320280721),(1847,106389051208817217095868447),(1848,990910678431932569),(1849,106115154305174),(1850,8781695141206178586759),(1851,37783470270965980770877486),(1852,9371657643955940237345),(1853,819735405523927093),(1854,689132666402947124),(1855,7969862735186594308232),(1856,9371635122110049845374),(1857,1080990364607520792),(1858,126456722956352),(1859,109964048539712),(1860,1035937878343753792),(1861,126457259827252),(1862,1035937875659399192),(1863,131954281095232),(1864,990902432094724249),(1865,4685936913317500280854),(1866,628938828186952526601104040062),(1867,1085487370991116421),(1868,109964048269365),(1869,4685981958111478079561),(1870,1148548761762930847),(1871,7969714099904672333852),(1872,1040449724912951449),(1873,123709958054086),(1874,1148550411634352311),(1875,1040449724912836774),(1876,117657945423925),(1877,9445881507354026451127),(1878,77380144848943670346965168),(1879,139652338999382),(1880,77077286141691661699842238),(1881,7932987261437885997188),(1882,594280740356652543635903479840),(1883,689126064366452752),(1884,6494033129601170997381),(1885,77379554359468629844836509),(1886,32519805371484503681167479345375530309060292624428),(1887,103367843513966311968006217),(1888,1148540514956050484),(1889,64985777131985363784466485),(1890,77077323003654061233012889),(1891,14020228127388506751041),(1892,38387232132432654959837216),(1893,1573027),(1894,8486515704233505390726),(1895,487305121113231729941588436390342484893762),(1896,69521425950597087591841926),(1897,1035942826683719814),(1898,77077323008153812569710752),(1899,1376419)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2518449,get4 s2518449 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2518449 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdd43e0853318ad 0x2af41968db30f6e 0x1f4c2a788ff1bae 0xd0c19b88711572) (w 0x244c487822f066a 0xa2c00b801b0022 0x205c01688f70d4e 0xa2e00b801b0022)) (q (w 0x2ae230ec54d1da9 0x6c00b88170686 0x199447d4abd8022 0xd0c40148fb8d62) (w 0x37862fd854f1baf 0x114276ac2191bad 0x378276cc57d0aee 0x17e26f0c72f1daa))) (q (q (w 0x378476c85b509ea 0x5c0088ed50e5e 0x124471644f58036 0x19f447d4e2d845e) (w 0x129471684190c42 0x208447f880f09ea 0x1edc2998905157a 0x1a9c70f8ed50c3a)) (q (w 0x205c01688f7045e 0x4448786e50a0a 0xa2c76580170036 0x205c7618870805b) (w 0x6c008802d0f92 0x4440b8343002e 0x1982016c0170036 0x52457f428b8b66)))) (q (q (q (w 0x152409b8aae89eb 0x23ee33587088c3b 0x20e42a485971a61 0xf6c2268529196e) (w 0x20e62828441088e 0x36e2487c5450a45 0xf6c19b87d3027a 0x200a557c817005a)) (q (w 0x2abe55783e387c6 0x15bc2b5858d1505 0x1adc48b85e30582 0x375a55ec6e50d62) (w 0x111c2268e190aa2 0x364257fc02d0882 0x1ac411b86fb0ae6 0x7046d68ae10e1e))) (q (q (w 0x20843f28a17101e 0x36e61b386651036 0x29f224fc72f093d 0x127c3de86f90b46) (w 0x2f2c6988d830f82 0x36e437b833f0a5e 0x19343ef83370fa6 0x10d421b801f094a)) (q (w 0xd0c527809b1d22 0x1eec37286350cca 0xf3c35387b515fe 0x2abc61983db07b2) (w 0x1104223844d1c32 0x29f61a087b1005a 0x2f2c527809b1321 0x33f257fc33f0686))))) (q (q (q (q (w 0xd0c5e58a4f041a 0x1bdc40d8a171ae2 0x2bfc69885850a5e 0x1ed43dd86350cca) (w 0x38645578c3309fe 0xb42208447089a 0x29f42b483410f62 0x2abc61986ef14fb)) (q (w 0xb42268441088e 0x1f4c3798a7c95ff 0x30cc1ed8aff1b96 0x1104223844d155e) (w 0x1ec61a087b1005a 0x205a53ec39b1629 0x375454147b18f62 0x15cc2b6835d06d2))) (q (q (w 0x185c128865695ff 0x156428846218c42 0x153c738455989de 0x15ac2b68d311b82) (w 0x16242ed46578ad2 0x2cb447e4d718972 0xf6437d86571b73 0x1eec482881b142e)) (q (w 0x2abc61985330dca 0xb42268441088e 0x36e232bc3e30f62 0x1eec482881b142e) (w 0x2abc61985330dca 0xb42268441088e 0x48c3e94db98f62 0x34d4310851307c2)))) (q (q (q (w 0x2a0c3ef85d507e6 0xb046c88abd0efe 0x1ac435b8dad0cfa 0x205c59787b50cca) (w 0x1a9c25c8db90ade 0x107c1ed83cf0f5e 0x284c40d8a170c82 0x208c3ee87ad1032)) (q (w 0x1eec4828821101e 0x2abc61985330dca 0xb42268441088e 0x2b82091c6570f62) (w 0x4343da801f06ce 0x241440d8a170a06 0x205c29986e50f76 0xf8c0918d310a9e))) (q (q (w 0x111c5578c330f62 0xb41ec844d0882 0x15fc707870c9b73 0x34c440b8db90ad2) (w 0x241440d8a170246 0x30cc29986e50f76 0x11342208447155e 0x23f2091c7b1005a)) (q (w 0xd9c47ec70f0cca 0x241440d8a17003e 0x30cc29986e50f76 0x11342208447155e) (w 0x23f26dcc7b1005a 0x1eec482881b142e 0x2abc61985330dca 0xb42268441088e)))))) (q (q (q (q (q (w 0xe6c1e148fd8f62 0xd7c35b8bcb05be 0x1f0447e83570e0a 0x17942ed81d90b22) (w 0x208c3ee86410972 0x1b944828821101e 0x1be43de87b10a66 0x2abc61987bb0246)) (q (w 0xb42268441088e 0x1e8e2a787a28e0b 0x36e408687051a62 0x1134220844707b2) (w 0x1c1640b83e3005a 0x2a0c2ea83f31a7d 0x1adc11b82c1157a 0x12e42b786030d62))) (q (q (w 0x140c2a78d310f6a 0x206c3f283cf0f5e 0x208c3ee88191426 0x1b944828821101e) (w 0x1b5c36a86570a66 0x1eec09187030dfa 0xf8c3828569102e 0x2abc61987b10c82)) (q (w 0xf642268441088e 0x39b427343cf805a 0x34c410c8de10e5e 0x1f4c2b88bcb072a) (w 0xcdc00f8adb067e 0x15a440b83cf021a 0x48c37c87bd0e0a 0x1ec420f87bb07c6)))) (q (q (q (w 0x1a9c22684470882 0x16bc66e401f805a 0xf3e2d48cdc8247 0x329a1f1c21914a1) (w 0x1b5c28b46578e56 0xda438545178d9a 0x37f2381c7830cda 0x2bfc57047058a7a)) (q (w 0x199437c89ed1a92 0x2064515881b142e 0x1f223d7c821101e 0x1f2247ec12f0272) (w 0x390a528c083011e 0x330c4cb40818102 0x1b5c61d811515b6 0x234c59c8c9d1656))) (q (q (w 0x15c429786e50a0a 0x80c19f897e957b 0x1bda55ec1d9157a 0x15bc2f24aff8c7a) (w 0x389269fc4af1797 0x125c06d4d49807e 0x37061088db981ca 0x1d326e5c2f5139d)) (q (w 0x8040b580db020e 0x1d3623584e88403 0x37860b88df102d9 0x4a6f8c6d915c1) (w 0x383e2c1857b1b82 0x387e2c1857b0025 0x4a712c4131691 0x38b66a4857d0aee))))) (q (q (q (q (w 0x1492721cadb1299 0x83c7294e6d8b52 0x1ef407b8191036e 0xd0c0b788908323) (w 0xab4157819100b2 0x253411f85b3050e 0xfc27d85270a4a 0x102429341919cda)) (q (w 0x159407b87bc9ce3 0x23842938525081e 0x238601f83e71ce2 0x21a444880950401) (w 0x22cc64e882703da 0x173415282ad036a 0x253411f89fb0b0e 0x10fc22184750a4a))) (q (q (w 0x265c1f7853909f6 0x6444ea88e1136e 0x39644b34191807e 0x644100ceb31222) (w 0x259a0c8c03f1226 0x72407248e1867a 0x13dc0c841c981be 0x13de729894c8323)) (q (w 0x149c20b87bd020e 0x24460c884f9007e 0x27541f385a915f1 0x244c29f853d136e) (w 0x1ef408388909cb3 0x149429384171cb2 0x11a43634e5989f2 0xfbc0b883bd0ca2)))) (q (q (q (w 0x164546824f19c2 0x41c33d87bd186e 0xa0c15282b10a4e 0x8fc4b3889112fe) (w 0x396419b8343067e 0x64427c803f129a 0x17f45fe41919c86 0x24444f48d43175a)) (q (w 0xf744ef82310322 0x244c01f82011c86 0x10dc1348ea68323 0x265c5d68543081a) (w 0x19ec69642018c46 0x15f470144f98506 0x244619b894c8cf7 0x2a3671682191bc1))) (q (q (w 0x3a025d6ce9502d9 0x26dc6a48503186e 0x32742e685390ac2 0x27545d681d90406) (w 0x25fc66688b3151a 0x161c66589fb067e 0x1514164813d129a 0x2532546c91112ce)) (q (w 0x2a3427b4bfd8686 0x64672181910402 0x6b2100cb3918f1 0x8fa27bc0f101ea) (w 0x2a360db8037055e 0x6da535c57114d5 0x25321a9c1af06a6 0x2540724ce1867e))))))) (q (q (q (q (q (q (w 0x177c252886903b2 0x208c3ee85db18aa 0x265c15282af0dee 0x14bc37289b7047e) (w 0x2cd44344d2d8b22 0x31542ef8c29094a 0x2ec43ee86650bb6 0x265c37b881b1046)) (q (w 0x34b4018803713be 0x164429786e50462 0x9fc4f44037936e 0x2a8408a81671076) (w 0x1ccc54689cf076e 0x22cc0868ddd041a 0x26dc01b85690ae2 0x259c4fd89130aa2))) (q (q (w 0x1f8201bc9d50b22 0x177c07c86d91492 0xd9c2b88abd1656 0x33345d688b303b2) (w 0x9fe2c8852f13f6 0xec3fb8abd1871 0x8c401b827f1592 0xde4a689d513f6)) (q (w 0x9a40b4803b1d01 0x2a3c10181351b0a 0x259c01b88d31786 0x1fda01bc94d066e) (w 0x2b245d6403b8076 0x153c10c803b1222 0x25fc0c889c7006e 0xde5fe889119c2)))) (q (q (q (w 0x6462b881df0bbd 0x29aa01bc0371c85 0x37c4190426983de 0x1fb43f487471066) (w 0x9ca13fc6650382 0x10342254321860e 0x1e8e08687a28e8f 0xcd23f6c57f1b4d)) (q (w 0x19d470249118106 0x205c09d81129227 0x355428188dd0a4e 0x23761f385430afa) (w 0x149a524c085102d 0x11242c24a6b8262 0x6643864a8d887e 0x177c27786fb0abe))) (q (q (w 0x157e2b88d4b0f66 0x24d445d8e731265 0x314c57d81150252 0x14b437289371462) (w 0x24d2094c3f91296 0x8a61ab83630452 0x68c38782a30149 0x1da43a8817b0452)) (q (w 0x175c21e88bb129a 0x4a42c485910b1e 0x1dac13488530e76 0x2fa440c8a13104a) (w 0x157c25c89490ae2 0x285c41187dd094e 0x1b9437b8aad1036 0x24dc4a2852d1296))))) (q (q (q (q (w 0x1da40bd81a4814b 0x181421e8027004a 0x250a012c3e11a6a 0x24d4767872d194e) (w 0x176c0f885870b1a 0x14b435389370bca 0x9405241298ae2 0x68a012c945126e)) (q (w 0x3a2052c1a701d6 0x360407681a503be 0x2942eb81ed130e 0x14b4000800508ca) (w 0x467c80248003 0x129c2af843d0ea2 0x19c433289490252 0x1c3c36a86fb0cde))) (q (q (w 0x1eb43ee8be90e1a 0x1f9450b8a131562 0x20644118aad0ed6 0x253437b88251036) (w 0x1b945b08b3104d2 0x107c4a08945126e 0x4a000c5710a5a 0x24ea002caf90812)) (q (w 0x11ac6a74025987e 0x353a052c5610926 0x2e9c6ac40e98aee 0x28b428d40eb9116) (w 0xf2c1ab83750e16 0x199407582df079a 0x132c6a740eb8df2 0x42c0b540ed89ae)))) (q (q (q (w 0x5ee16d80ce8253 0x5cc0d1c08f0669 0x8a61a883ac834b 0x1be45028a2d1659) (w 0xb6e5a287228547 0x16bc232c57d1a9d 0x20f40cf8c9089af 0x67e37c8a05061e)) (q (w 0x205a187c2171bd5 0xa52296c13b0262 0x13346a742d985b2 0x1d4600681128abf) (w 0x1da626484d51a9d 0x1da229ac2ed0a69 0x222e2fa85fb0b52 0x15dc4458b7508c9))) (q (q (w 0x1d443a49879116 0x1eb42fa842b0a9e 0x1bdc5cd88230b0e 0x25ac42985770a66) (w 0x136c27087691276 0x252c4a186e9094a 0x1b2415a82d8940b 0x281216cc3510d96)) (q (w 0xdd416c84db1d16 0x236c18383cb079a 0x3ac4a042d9866a 0xb644a4894b1286) (w 0xcf41ea893281d7 0x14dc4a189491c42 0x310c0ce42d98b46 0x285c385870906ae)))))) (q (q (q (q (q (w 0x2d94422883d0ede 0x30846e286630cfa 0x20ec49d82d9060e 0x226c45d85a30236) (w 0x864109820910ea 0x1be44a1833501d6 0xbec11f40eb9296 0x1840cec27904ee)) (q (w 0x35ec0b88d63102e 0x21d449d809b154a 0xebc29585370a66 0xed435942d98ba2) (w 0x2b844a04a0585be 0x3632564c357157b 0x2af257cc6130482 0x1ba437b881b142e))) (q (q (w 0x1be471089491286 0x28141e14b359296 0x22ec1048b3506ae 0x1c5c6d783750b46) (w 0x20644108a2b101e 0x250c37482d90dee 0x12cc4a4894b0df2 0xcd407587311c42)) (q (w 0x19b42ba870881d7 0x1f341c383810e06 0x1be421e87550b4e 0x1f362a089868b4f) (w 0xefc19d873d1265 0x100a1dcc9150772 0xd2c2568669097a 0x23a435a86b310a6)))) (q (q (q (w 0x251446d82df060a 0x19a65818ade8807 0x2143d8c1070f61 0x35424c3c81102da) (w 0x24cc2cb82a30ad2 0x4dc296813d1176 0x24ec4c38170940b 0x77c09988ba930f)) (q (w 0x250a581ca95021e 0x2cd61f8840d0e3e 0xae43878e770e19 0x382215cc357139e) (w 0xdaa5a2c20d171e 0x14921b5c37f0706 0x161c2cb88bb0292 0x2e9e0ef889a971f))) (q (q (w 0x353a5d6c1811a9d 0x372c5034bfd89b2 0x2a947624c2993c6 0xcca61cc3af127e) (w 0x14e41344c438716 0x2eee5dd8a0298a7 0x5a2648c52f127d 0x34ec71b4ce1952a)) (q (w 0x3acc63d4d2d902e 0x311c6948c5f0136 0x311e533840d11b6 0x9440a18d3d0899) (w 0x399c19e83071266 0x35442964c5f91b6 0x21d44268c5e9a53 0x124c0528d4f1a52))))) (q (q (q (q (w 0x30fc5338c4709a2 0x2d844c78da11c2e 0x150c5b044938c46 0x14b429344938926) (w 0x213640b8113082e 0x24fa623c5451a81 0x3b042924c5f8156 0x34f66a38c769a6b)) (q (w 0x214a6a1caa502d9 0x254c49a4d5998a6 0x369e0a485289b0b 0x1cea0bdc4a102f5) (w 0x2522039c07300da 0x1612250c93b0c82 0x4cc0e8818b02fa 0x22406c807d102e))) (q (q (w 0x35e23580a501ae 0x330449e852d10c5 0x245445d85390c8e 0x129404a808901ae) (w 0x24fc49d80a50ad2 0x3660fb893481af 0x5f603a8b551049 0x27d20c5c54b1929)) (q (w 0x263c6d08e170136 0x130c1368d4e8c8f 0x1da426184a096ab 0x372e23585771a9e) (w 0x2e0e5c18e2f1299 0x80c58e85911175 0xfc46618173022a 0x7bc2248dc709fe)))) (q (q (q (w 0x24fc2bd889b10a6 0x13ec04d841f147e 0x254c19e893510ea 0x17943ea8b831266) (w 0x15ec44d885303de 0x188c49f852f0ad2 0x2d84235898f09be 0x124c49e8dcb094a)) (q (w 0x263a27dcda11c2e 0x2d8427d8d4f098a 0x3a744a644fb88d6 0x24d43ee85db0b1e) (w 0x1bdc0fb88bb1046 0x214c29789171982 0x125426184c7127e 0x11ac2b484a51a9e))) (q (q (w 0x30fc49e86e509f6 0xed435844ff814a 0x25341cd87290cfa 0x1f7440785db0b1e) (w 0x22ec4118821126a 0x245c66086f703e2 0x15ec49f889b0a5e 0x24f437284ff0aee)) (q (w 0x2942b484a5187e 0x13fe4a4894b09f6 0xc14053808b1b81 0x2e846238447126a) (w 0x14a449681470282 0x13ac54689410a42 0x236c49f84e318a2 0x252c23580a50ad2)))))))) (q (q (q (q (q (q (q (w 0x13fc49d853f1292 0x2e0e71280e8963b 0x21d42358b1d0bd2 0x24cc1c98bb6963b) (w 0x21d419a8e67067a 0xe6c5918afc988f 0x24d44a682b91b83 0x366c23d8495151a)) (q (w 0x24fc27184eb1742 0x208c50b87dd188e 0x24f437286f71036 0x15a446d8937163a) (w 0x252427d846b014a 0x24ec43a853f1296 0x24b44a04b1d89fe 0x24fc0f285e51743))) (q (q (w 0x252c4a48569094a 0x13fc49d88750a7e 0x2502623cb1d1176 0x333c07f80fb07be) (w 0x1d9c50987ad02ba 0x209440c88231136 0x1b9408d86f70afe 0x1d40f08e25127a)) (q (w 0x24dc23d84cb10a6 0x14fc27d84a5128a 0x22ec27f893b10ea 0x3a462385e9163a) (w 0x3a207dc46b188e 0xb9c75e40ff88d6 0x1b5437d86fd05c6 0x1f943328b2d0d6e)))) (q (q (q (w 0x2084407881b142e 0x7864a289371282 0x132c429847b094a 0x24f462c893287bf) (w 0x1b8437286e7129a 0x3fc24883df0dee 0x252c4a484fb0ad2 0x3fe07d84ff1276)) (q (w 0x1b941efcd251279 0x6ac09981d08997 0x1c8237ec20b014e 0x1bf406d8a990e6e) (w 0x366c45d894d1646 0x15a425288db1982 0x125c24a893f1276 0x2a34275820b01ae))) (q (q (w 0x132c37b88230fba 0x13fc07f8c5109c6 0x13ec05280fb08d6 0x3fc62883df1292) (w 0x3ec27f846b014a 0x24f45c1893e81af 0x35c29585330a72 0x35e23584ff1276)) (q (w 0x35c07dc5770ed1 0x329c396893481ff 0x1d0c48b894d03d2 0x4dc49988bb0dce) (w 0x1cb465344cb992a 0x1514265852489ff 0x15ec44d81ed10ea 0x7cc43a44cb8ad2))))) (q (q (q (q (w 0x12442518d2510a6 0x165c45d84cb1a9e 0x245c41187dd0bb6 0x15a425286e10dee) (w 0x35c27d846b014a 0x128e4a580ff127e 0x349443a84ff1ccd 0x128c4a680a50922)) (q (w 0x2544fa44cb81ae 0x24d42768dbf12a6 0x253426584e509fe 0x11ac0528c3f0946) (w 0x24d2251c0ff01ae 0x15ec44d84ff03e2 0x2e2406c88528997 0x25342658d4f099a))) (q (q (w 0x208c3ee85db0b1e 0x330437b89171176 0x1294251893d0dca 0x13ec23580a50ad2) (w 0x35e07f893f01ae 0x14bc29c80251279 0x29407f893f01ae 0x25345028940804b)) (q (w 0x13145e485231292 0x29446d8d4f000a 0x5ca06bc94b08d6 0x14b439b810f042a) (w 0x28dc4a68d3518c2 0x13a404b89410cca 0x2942b484a51292 0x250c27d894b08d6)))) (q (q (q (w 0x245206cc449004a 0x97c72880ff9186 0x128e46d8af70506 0x128c4a685971521) (w 0x4dc45d8339126a 0x2fc420782c91266 0x940528569094a 0x36426f885303de)) (q (w 0x15ec44d85d11296 0x24f449d852101ae 0x14f4297853910ea 0x21d206bc52b014a) (w 0x24ec29f853307be 0x15dc6a784910986 0x35c49f846b014a 0x25341da8a3681af))) (q (q (w 0xf7e4a4894318c2 0x245a251c54b0a49 0x136c429893f03ce 0x362265c4a509be) (w 0x4dc45d84cb0a96 0x11ac46d80050946 0x250c37180d7014a 0x3662b484fb004a)) (q (w 0x132c06c85eb07bd 0x124425181371176 0x252c0528569094a 0x944a186e309f6) (w 0x2942a5852101ae 0xf7e6f4872881b3 0x131c251c57b1a9d 0x1c140f688531136)))))) (q (q (q (q (q (w 0x11ac2b484a5122e 0x208c3ee80d910ea 0x35c27d89490dee 0x131e01289430dc6) (w 0x131c49f84c301d1 0x7cc48b40e988d6 0x137c26d8853127e 0x129406c887501d2)) (q (w 0x250c37184fb0ad2 0x74206cc0d7004a 0x3a676980630186 0x226c42984cd0945) (w 0x245c23581ed03e6 0x13ec01289430dc6 0x128e06b8569094a 0x22ec09b80e90a45))) (q (q (w 0x29444d81df0a8a 0x15ec0ec80d9004a 0x11ac2668d4f0ac6 0x944a186e3122e) (w 0x35c2b484a509f6 0x243a074c4a310ea 0x79c24888bb026e 0x21d4074885309ca)) (q (w 0x12942e889170946 0x13ec23580a50ad2 0x35c01289430dc6 0x17b43e640e981b2) (w 0x3a6074893f0bd6 0x1ad41ba82931269 0x12cc28d835719e2 0x214c508894d1662)))) (q (q (q (w 0x15dc6a780ed1a32 0x15a425285eb0bda 0x206451584fb08d6 0x25244828821101e) (w 0x36449d80d701d2 0x252c01289430dc6 0xa4c62885208527 0x364074846b014a)) (q (w 0x146c150836a8527 0x25321b5cb31146e 0x369c499836b1b82 0x7940fa82b91176) (w 0x65c2a288751cce 0x245c23d8495151a 0x24fc27584e318a2 0x285c51582930bd2))) (q (q (w 0x2524482881b1032 0x24dc06c893b01d2 0x15a425288db128a 0x13ec4a5846b014a) (w 0x35c01289430dc6 0x15454c80da81b3 0x5540f9815110a6 0x2dea074c1d911b6)) (q (w 0x4cc57e84eb0aa2 0x24d446d80e910ea 0x3a645d81d9127e 0x21d40f98afd10a5) (w 0x5fc0d580e9026a 0xe6c0eb81d501ea 0x125c0ec88bb0572 0x353c48b8cc108f6))))) (q (q (q (q (w 0x24dc2bf857b127e 0x2942b484a511b6 0x1a9c06c893d08d6 0x13ec37b881b142e) (w 0x250c371894b01ae 0x21d2074c935004a 0x7640f688bb1ae6 0x1b8c2b489171982)) (q (w 0x54644d86a71286 0x15dc0d5cced1a9d 0xe540a8893f0bd6 0x9423580a5094a) (w 0x13ec06c893d01ae 0x3572149c0e9126a 0x49c48a891b185e 0xe6c21588bb00ee))) (q (q (w 0x33b4429893b12d6 0x15dc6a780ed0986 0x129446d85eb0bda 0x36449e846b0ad2) (w 0x208c3d688191426 0x252c06b84fb0dee 0x24d401289430dc6 0x22ec1cd83de8573)) (q (w 0x245c660856303b2 0x24cc15c893f0b0a 0x129449a80e90526 0x1b8c23580a50ad2) (w 0x24f406b80251286 0x3a635384fb01b2 0x1254390429392a6 0x2942f585771a9e)))) (q (q (q (w 0xe9c0d542b988d6 0x33040a888bb0af6 0xa4c15c893f0e6e 0x129435380e9075e) (w 0x9423580a50ad2 0x13ec06c893d01ae 0x226c585855e81d3 0x7dc0f888bb10a6)) (q (w 0x15a425289171982 0x944a186e308d6 0x13ec06c893d01ae 0xf2a0a8c0e91292) (w 0xe6c39687270d76 0x5440ec88bb126a 0x3ec49f89171982 0x15a425280e91292))) (q (q (w 0x944a186e3014a 0x13ec06c893d01ae 0x1ad41718ce4814b 0x2fa442989310cd6) (w 0x226c07689490966 0x24fc2bf857701f6 0x203c4f682a11b32 0x208450b8a2b0fba)) (q (w 0x1bdc40d88191046 0x2944a686f91662 0x1b8c06b80d9127a 0x252c27d80251286) (w 0x15a42528945126e 0x2962488a10804b 0x35ba06bc66505d1 0x31dc49e40d9812e))))))) (q (q (q (q (q (q (w 0x91a074c3f112d6 0xb8430887a31cae 0x1b5428b83dd0086 0xba435b8a7306c2) (w 0x2fd43848d7d0856 0x2ac43d6880f0e1e 0x208c4108a171426 0x14cc482881b1032)) (q (w 0x10e371862d128a 0x31dc69a80631da5 0x18240748043127a 0xed42528a37129a) (w 0x110c271893b0c5a 0x10a074c4490d4e 0x3a42a0893d12d6 0x1124252893b09c6))) (q (q (w 0xed430486a70886 0x3a62a88e328087 0x7c41ee8e911135 0x21d4012891710f6) (w 0x3ee25283af1cce 0x14bc49e8d291a69 0x17f4733887501f6 0x1b8c22180251282)) (q (w 0x3a61d7862d01d2 0xf745398e911b7d 0x1f9450b8c010e1e 0x214c17686b71016) (w 0x3a449f84dd1282 0x18b451b894d0086 0x10e1da8025094a 0x199460082ed141d)))) (q (q (q (w 0x129426e894110a6 0x33246a887b081d3 0x140c19a89531b7e 0x107c2a680e907ba) (w 0x3292074c62d004a 0x254c6df893d1992 0x24ec37b8533066a 0x10f4172877281f7)) (q (w 0x266c06b86b70056 0x203c0e08c0118d6 0x206441087e51562 0x3ec2fe86651036) (w 0x12944a289371282 0x1b8c31686090aae 0x34ba06bc0e91276 0x36fc5be854f042e))) (q (q (w 0x21ea0a8c33512a6 0x34a42fe893d0a5e 0x82c1ee816b1282 0x25c2a88e91152a) (w 0x13a42b8889b1b7e 0x1b8c06b893f09c6 0x110c22480250086 0x2412021c94b0d4e)) (q (w 0x109c36787ad1046 0x36fa06bc6650f4e 0x1c3a0b5c9530592 0x15c41b181ab876a) (w 0x1b940b5893c8527 0xa4c4188aad0dee 0x15c41b18c790b0e 0x43c557429383e2))))) (q (q (q (q (w 0x4f461b8a5b1b16 0xae627689530136 0x14f449e893b10ea 0xa4c295852f0a72) (w 0xb862a182b88527 0x150c0128d290a4d 0x9c4201893485cb 0x181438f82310572)) (q (w 0x9143f287f3101e 0x20fc42082410486 0x12cc659871d107a 0x10e41ee864f1292) (w 0x141404d82e5086a 0x25044a185fd0926 0x9163278d1c8487 0x353a0c0c1811135))) (q (q (w 0x205a15cc5bd0b86 0x7942f141418282 0xfc430642e58b2e 0x177a174c6db0a42) (w 0x41c40b436b974e 0xed621f8430874f 0x24d21efc0c71a9d 0x121c213440389da)) (q (w 0x10c62c984a70e2a 0x109c2168047080d 0x1ffc34687150ba6 0x10c43d9874b0f42) (w 0x101e0fd84f4808f 0x28ac3848de316c9 0x206c40c834d142e 0x1be437b8b9b1662)))) (q (q (q (w 0x2edc499434d8dc2 0x280c1ba833d0863 0x121e37087d51456 0xebc49f8aa5173d) (w 0x165c25f8ab48947 0x22ec1ba894910a6 0x253416f8307060a 0x381c7048d07078e)) (q (w 0x2ea263c8db139e 0x36c1e6846f0566 0x314c429830501c6 0x34263889b1296) (w 0x1b9c4a1805d0496 0x20c251824f1266 0x132e1298e8b1276 0x2ac43d684a500f5))) (q (q (w 0x208c18280e31426 0x314c37b88531032 0x28fc49e8e8b1296 0x55413085450aa2) (w 0x1b9c129894300ba 0x20c251824f1266 0x338226fc3c10a56 0x184041889b041a)) (q (w 0x9a6134894a89cb 0x13d6295893b1d16 0x1b9c27a841f147d 0x25343968e2089eb) (w 0x28ac5568ac50dee 0x177c3ea87d91426 0x320227dc6e70b22 0x124c48e86f70b0e)))))) (q (q (q (q (q (w 0x1b9c27d893d0abf 0x14bc66f893c89f7 0x252c2b884fb0ac7 0x80c45d84f500ba) (w 0x137c0ec821510a6 0x94c12789330946 0x14e413444f589ca 0x13d427dc93b1d16)) (q (w 0x139426f821510a6 0x93c49986e704a6 0x3a2c62944e58946 0x252c2b8855f1276) (w 0x94c26f821510a6 0x93c49986e700ba 0x388202ec4a303be 0xc9c37b8375091a))) (q (q (w 0x20b43c78aad06ae 0x1b7436b87e10fb2 0x252c2b88c3b0bbe 0x17449e8591024e) (w 0x1b9c129824103be 0x1394251824f1266 0x28ec2a884ca80bb 0x139403080830406)) (q (w 0x17429585628997 0x17625184cb1176 0x17444d820d098d 0x94c4a184a309ca) (w 0x8fc6e6405d8496 0x131c125c28305e2 0x92a251c20d001a 0x359445d424b801a)))) (q (q (q (w 0xdd45cd8597152a 0x1cb41e1894b129a 0x14e40ce8651060e 0x20c006893b1d16) (w 0x250c251820d00ba 0x226c46d824b139e 0x128e2958e9e8497 0x92c263ca9519f9)) (q (w 0x24ca125c89b041a 0x1b84373894d132a 0x174006819c8997 0xf8431b44df8106) (w 0x1b6c3f28a1310f6 0x1bdc169881b1032 0x24f44a085911296 0x454320854517a2))) (q (q (w 0x5a4003893b1176 0x2a5426381731aca 0x128c12580091292 0x1740418945126e) (w 0x3a7a003c89b041a 0x834003893f0a9e 0x672003c0831136 0x128e006824b8c46)) (q (w 0x9a2272c05d0106 0x9a629c893d0dca 0x4ec2a2884d02d1 0x2ec227ac00d002a) (w 0x15c4182881b0da6 0x252c42986f70cca 0x13d449e82690dca 0x19344a0893b0a72))))) (q (q (q (q (w 0x20c004894909be 0x1394003819700ba 0xf3435e80e48013 0x411f8357055e) (w 0x107c4a5893d0ca2 0x214c182827904e2 0x174041800d04d2 0x137e00484e5000e)) (q (w 0x4cc5818cf71175 0x24ec51f8cfd02e2 0x1bdc41187dd09be 0x24f4297894b0ae2) (w 0x13940038083001a 0x2600489430dc6 0x137e09d854502e1 0x13d6506880707c5))) (q (q (w 0x13d44a685a3033d 0x168c151419f8ad2 0x13d401284fc8547 0x25040cf82a3129a) (w 0x17449d8ac71292 0x22ec031893d1296 0x5c45be89330266 0x137c004893f0a9e)) (q (w 0x67e0068083000e 0xa8e2fc80250be9 0x13d628a86d71579 0x206c40c8a171426) (w 0x225c33d8949120a 0x35741ab82a30b0e 0x14cc60b894d0e5e 0x2df445d8933033e)))) (q (q (q (w 0x153c0b881150266 0x24372894b127e 0x236c27284df127a 0x2522004c083001a) (w 0x15c45638917097e 0x14bc134894b1276 0x13ea0cfc5050dca 0x1b9c293884d081e)) (q (w 0x4ec0b789951266 0x174041800d002a 0xebc5528007032e 0x9a6004821510a6) (w 0x9a449e824b033d 0x1c02e8083001a 0x214c1d78aa503b2 0x2522134c009042a))) (q (q (w 0xc1c50e8a4d0d52 0x252c13c85710df2 0x1b84297819f0c46 0x2ad41c2893289bf) (w 0x9e455582df1886 0x13ee61b865089cb 0x14e449d840f0485 0x13ec49983850e36)) (q (w 0x1a9c25f867f09ca 0x340cb884d1286 0x24f409d816f002a 0x80c45d859709be) (w 0x8544298269129a 0x240ec83af154a 0x90e041805d000e 0x139629c892518a9))))))))) (q (q (q (q (q (q (q (q (w 0x90c4a48ac71276 0x165c26f893d0926 0x20c134894d0dc2 0x2a940ec800700ba) (w 0x22ec10a8853075e 0x24f2121c0090406 0x90c125819f0a8a 0x764552821510a6)) (q (w 0x20c02e80070012 0x2d82003c00d075e 0x2b1a004c4a3010e 0x17440038555010e) (w 0xe5c157827080bb 0x81c06181d701b6 0x1fc2c388db028e 0x395a0cfc30700ba))) (q (q (w 0x52c4ca4243800e 0x165c4a682431266 0x67e02e819f1176 0x2534121c3751735) (w 0x92e0a589950656 0x1c43a819f1c6e 0x67e02e80090a56 0x9a63c485431275)) (q (w 0xfc419e8b291265 0x12ec03a87ad0856 0x132c0a589328947 0x128c49d44df8dce) (w 0x14ac37b88230a86 0x1f7413485870947 0x67c42986f71046 0x24295800710ea)))) (q (q (q (w 0x1764a5805d09be 0x67e45d8a8f1c6d 0x11bc05689611d61 0x9a610880e301b6) (w 0x9a402f805b0a51 0x226c429830500fe 0x245c2c385710946 0x252c49d84b91142)) (q (w 0x14f42e888db0a86 0x2426f800710ea 0x2f12004c05d1292 0x214c2e281470736) (w 0x7640f281f31176 0x17620b852680b7 0xae40f6818103a1 0x129426c85e31a9e))) (q (q (w 0x1e24429820701c6 0x6062cb819e80ff 0x226c134c5711295 0x12940718211082f) (w 0x22ec0f285df0bc6 0x6043c4807f10a6 0x17c20a853d060e 0x67a031c06300b2)) (q (w 0x18c4a484b905ca 0x5546a089350a7a 0x1fe0a1833080c7 0x9c411e8dc90659) (w 0x236c03f88170116 0xf0c121894a8303 0x9a444d8211139e 0xcf449981810492))))) (q (q (q (q (w 0x14f40aa88db1a82 0x18144a041818616 0x5745f78027033f 0x250c08e8d3300de) (w 0x9e289894504a2 0x5740818029033d 0x2b1c13980690462 0x1ecc3278759004e)) (q (w 0x33d462a847d1276 0x1f7428985e30bbe 0x13c43b387e51426 0x206c40c88230db6) (w 0x24dc37b82d3104a 0x65c3728307128a 0x46c46d8aef127e 0x2edc1de86ca804f))) (q (q (w 0x178c2528da11c4e 0x236c577893f03b2 0x38ca014c623060e 0xa2037c2110416) (w 0x3a944a68597090e 0x7f445d8da1131e 0x252c109893f0a7a 0xa41288da08053)) (q (w 0x208c3d489488053 0x252c5b986f7004e 0x24f437285910236 0x1cc462441038a7a) (w 0x1594002419f8616 0x34a45358bf101ee 0x150c28183e711b6 0x150c20785268463)))) (q (q (q (w 0x21d461b8e368487 0x149a134c93b0a86 0x150c20782690276 0x8342c242699276) (w 0x43c3fb83b50ac2 0x296c40b8d7b1aa2 0x254c48a89350136 0x105638885451186)) (q (w 0x9144a08a051291 0xfac49f802502de 0x205c6bd8d51021e 0x5ac48a8a5b126a) (w 0x252c19185451186 0x10560dc8323082a 0x1054251c09b01fd 0xce46a144158646))) (q (q (w 0x218c0d1852c89b3 0x14b40b08b808347 0x43c5c044df8a8a 0x24cc55f833489f7) (w 0x205c0838cab09b2 0x353c2be84df09f6 0x15140d185af0b52 0x3fa0d1c9110ba2)) (q (w 0x1366296813d011e 0x34d42c3858306d5 0x1f7450a894d0a4a 0x1bdc40c88231456) (w 0x252c2b486e70926 0xae4292436b8a8a 0xbdc07044df8a8a 0x3dc4a48189039a)))))) (q (q (q (q (q (w 0x41c5b285db0d56 0x22429288170b0e 0x24d4429820300fa 0x11dc44d8a7318a6) (w 0x1f744f684df0b06 0x20644118a171456 0x14e459886f71036 0x942b4849311b6)) (q (w 0x141426c8a551176 0x24ea03ec94b0a8a 0x1b9c03e81898946 0x14e40c441cd9266) (w 0x24cc26c81cd06d6 0x41c1188b630313 0x26c0488a7b102e 0x7362a2893b04d2))) (q (q (w 0x24d40f48a7318f1 0x353c4a58a8b0b06 0x104c2c385610b9a 0x62465282c9169a) (w 0x6e424985450ad2 0x73429c841f0ba2 0x25410a84028313 0x1f6c62a885302da)) (q (w 0xfc42c384290f56 0x140c1ee85270a4a 0x151440b81070312 0x73429c849300d2) (w 0xbde02c85268313 0x161c56f436b8a8a 0x79c293852507e2 0x62404488530976)))) (q (q (q (w 0x15140e6853906d6 0x120c4c49300d2 0x8c47368b4d0afa 0x205c20a81071266) (w 0x2d7c0428091129a 0x236c0c4893f0346 0x29a445d41898a8a 0xfc465641a38312)) (q (w 0x140c1ee85270dee 0x41c17b88168463 0x14e403e84fb0462 0x1b840d1893f039a) (w 0x1414249818914aa 0x1f626c80690a8a 0x626087820d02e5 0x14b409e8953126a))) (q (q (w 0x2a920d1c54500fa 0x73649a82151ab2 0x16c41b5c72f0545 0x128e2c58a828807) (w 0x68c44d81cd02e5 0x254c49986e7021e 0x1f4296813d0926 0x1ac20d1c94b0a8a)) (q (w 0x12fc33e8a3d14fe 0x8541de88530e52 0xb8449a81731872 0x19945e48c610dce) (w 0x230c48a82451292 0xfc428f840d1286 0x10544a6807d086a 0x124c09b88bb0276))))) (q (q (q (q (w 0x34a4012813d1266 0x25044a583eb0a8a 0x14b408781a31276 0x43c00388168347) (w 0x296c0b78915126a 0x1f42a288c312a6 0x2a5454941cd8346 0x43c6fc42e19136)) (q (w 0x7342938a5b02de 0x68c03e854511b6 0x68e0888e2a80fb 0x160c44d81ed1171) (w 0x3b220e6c53d0ad2 0x73415c88bb03ca 0x124c03e88750a7a 0x10562b485870dc2))) (q (q (w 0x158420a84d7127d 0x363c1288e22882b 0x3acc29383330462 0x2e6c1ba83851266) (w 0xfb41f3893b0a7e 0x16bc2d98d4f1176 0x1f443a88db0b52 0x140c2c386e10926)) (q (w 0x50226bc4151296 0xc244a44141828e 0x109c0e489150972 0x8c41f8806900f2) (w 0x1d7442981410a4e 0x11d41f683e71276 0x140c1ee83b508d2 0x14f437b88230f5a)))) (q (q (q (w 0x124c03e8875127e 0x1c2c14f860680f3 0x303c2b58a830ce2 0x7941c085df143e) (w 0xb1c03c82b91176 0x285c51587dd18ce 0x206c40c88230fca 0x24fc29e86f71736)) (q (w 0x252c4a086f909ae 0x161c20a850307ba 0x1f443a8945126e 0x1e637084930e22) (w 0x22843388c01008d 0xfac2b5893b1506 0xe1c1c08c0f0bbe 0x28ac3d687dd1d66))) (q (q (w 0x1be45cd8a1f0fca 0x206c40c88231266 0x1bdc19e894b1282 0x24dc28183dd0a4a) (w 0x124c28288db128a 0x165c29e80790dc2 0x11e03e887503ca 0x24d20a3c4930ded)) (q (w 0x22ec10381fb14e6 0x7260ec85df0b2e 0x724072830b1ccd 0xfbc42980330072) (w 0x2cc41ee841f0eba 0xfac69641c98a7a 0x1f443a893b04d2 0x7244a4423180f2))))))) (q (q (q (q (q (q (w 0x7264a086f9165a 0x15a401282311296 0x1eb440d8a170926 0x14f40a388230fba) (w 0x1b8403e8875127e 0x39466c8bc68463 0x252418485710ba6 0x129425c89150392)) (q (w 0x1d74213863f10a6 0xcc01c83eb1276 0xfc40a481411266 0x22ec292894b1282) (w 0xf7411880470a42 0x28ac40d8a170926 0x208c3ee87ad1032 0x21d449f853d028e))) (q (q (w 0xe6370807900fa 0x339a023c1ed0699 0x52471b41c98b2e 0xa7e0e482319176) (w 0xe428185690a4a 0x14f40a388230fba 0x1b8403e8875127e 0x2cb44a0403980f2)) (q (w 0x2dc43988949028f 0x206c50b86f90412 0x124c4a586e10dee 0x10567598e368573) (w 0x2d6c54182c30e2d 0x24dc4a085fd0cde 0x28ac55886f9128a 0x252c37086f71032)))) (q (q (q (w 0xc1c1dc44758926 0x12cc39887cd0d8e 0x11d42ce8c670cfa 0x27b433182b91176) (w 0xda450b8a2b126a 0x206c40c8a7306ba 0x1b8424986f71662 0x250c23d889b1296)) (q (w 0x197449d42b99c4a 0x15dc6a782b90a7e 0x21d42b480250afe 0x113215cc03900fa) (w 0x141f5856701ea 0x17cc10d8e6686d3 0x109c03a84a510a6 0x1bdc41187ad0852))) (q (q (w 0xfc41b4893b0a7e 0x14841ee852519ba 0x236c01c82b90a06 0x1b84249807d10ea) (w 0xfb420a403980f2 0x1f443a88db0a06 0xae601c80790a4a 0x24fc0e685970461)) (q (w 0xe429282b90afa 0x124c03e887500f2 0x1f7414f40398dc2 0x14f437086f71046) (w 0x1f742ef85870a4a 0x14f40f686f71046 0x15f42c1893f1136 0x124c03e88750ad2))))) (q (q (q (q (w 0x7d402340798dc2 0x1bdc41187dd0bbe 0xe22023c6e10a7a 0xb1c3808a8306c2) (w 0x1e5437c871918ce 0x36fc03141cd8efa 0x15c444d81a304d2 0x14942938587008e)) (q (w 0x208c3ee8039128a 0x1f443a853d0dee 0x252c249893f0dc2 0x8c610d878c80c7) (w 0xdd41c2832f1265 0x16cc5cd88bb053f 0x14fc4a585250b0e 0x18c249807d10ea))) (q (q (w 0x1fcc12082228573 0xcf441f89330662 0x1b8403e88751406 0x161c2d988bb053e) (w 0x252c4a183f10a4a 0x250453384cf11ba 0xae449d429f80c6 0x19ea14fc197053e)) (q (w 0x32ac0ce42b98e62 0x24cc15c824f0ca2 0x3504733833d0426 0x68c088805d0486) (w 0x21d4031829f1136 0x38da031c03900fa 0x21d40d1819d8296 0x147c2f9424380fa)))) (q (q (q (w 0x14fc49d84cf11ba 0xae44a487af0dee 0x21d44a289371cce 0x226c4a080790926) (w 0x1f437082431296 0x180214fc03900c6 0xb8c3f28783050a 0x20bc41487f106ba)) (q (w 0x250c46e8b350bfa 0x14fc12082511276 0xa5c17d86f717ba 0x24dc4a486790f5e) (w 0x25042298493128a 0x35044a580211136 0x86c429833d1266 0x198c14f88751cce))) (q (q (w 0xf401a807908f2 0x18c37082431cd2 0x1c2a142c03900fa 0x24ec1ab853f174a) (w 0x9ec6e4864f06aa 0xa1418387310cea 0x124c46d84790cc6 0xbc01a803d1a92)) (q (w 0x252c37c80791cd2 0x63c19e89331a82 0x1f443a8e670412 0x1b842218243053e) (w 0x1e601c806301e2 0x24ec3d7853f1209 0x24dc26a84cf1292 0x252c03c86e1128a)))))) (q (q (q (q (q (w 0x21d44a082431136 0xe4031849300fa 0x63e2b8804680f3 0xa1644d82439296) (w 0x24cc5c7814b0346 0x18c03c893f067a 0x124c03e8875128a 0x251412140638072)) (q (w 0xcf44998b8f0926 0x252a03cc07d10ea 0x226c0d1824f0496 0xcf44998b8f00f2) (w 0xe42498d411cce 0x1e603e88750a7a 0x353a121c0150ea1 0x2e72125c5a90b5e))) (q (q (w 0x5f4429429f822a 0x124449d82310dee 0x148432e8035005e 0xcf44998d3b196e) (w 0x76c14f8d411cce 0x3e4249887511b6 0x5f603e81970486 0x5f445d86611c6d)) (q (w 0x354a0bec07d10ea 0x28cc2618e69007a 0x5f429f893b000a 0x1f443a88db1a9e) (w 0x24fc12580390dc2 0xf60cb806300f2 0x5f62918d551cd1 0x146c22a84ad0b4d)))) (q (q (q (w 0x210430086b11b5e 0x214c3f28a171012 0x86c3f88ab10fea 0x1cd425986650e3e) (w 0x1c444a289371292 0x250c2fe894b127e 0x8c63988e6683b7 0x17c40be83f103b6)) (q (w 0x124c43a85050be6 0x155c031824b0072 0x1f40cb89410aee 0x1e449f803d04da) (w 0x2ac459a8ea282fb 0x12cc33286b11012 0x5f425284db1292 0x92c249826d1296))) (q (q (w 0x24fc01e894100c6 0x3104215417d80f2 0x214c0f5807502ba 0x17c20cbc4a509c2) (w 0x1eb44a481970462 0x209441187af0ece 0x24ec29f894b0dee 0xf42bb894102fa)) (q (w 0x1f443a8945126e 0xe407c86e10926 0x18c03c893f0496 0x226c66e81a2807b) (w 0x1e449f824b007a 0x11a01cc03900c6 0x38c02c894b0302 0xa1201ece67128a))))) (q (q (q (q (w 0x12e44a4803d00de 0x399c1828945094a 0xf449282e4807b 0x124c2a1893b0a56) (w 0x150449f85970dc2 0x1f443a80391a82 0x12e40c08948807b 0x165c73382e50392)) (q (w 0x24ec295814b124a 0x24cc37084930a86 0x24fc03e8875067a 0x33a023c0390a82) (w 0xf402f849d19d2 0x399c6a080470a52 0x1f443a833d1266 0x349c0ae403d9176))) (q (q (w 0x1f8456f876707e2 0x214c3c480750976 0x22ec2cb81e5007a 0x124c2a1893b0a56) (w 0x21d401c8541127e 0x524739404780fa 0xcf4499804700b3 0x11e03e88751cce)) (q (w 0x22ec01e85970cd1 0x14ac29483f11ce6 0x24fc24985431276 0xcf44998e670a82) (w 0x17e03e88750072 0x165c42989250f11 0x17c0a488bb007a 0xcf40ad81591266)))) (q (q (q (w 0x24ec295807d10ea 0x24fc37084930a86 0x2eb201ec0390a82 0x17e0eb81d3018e) (w 0x6dc0e5802501c1 0x2a64056836f035a 0x226c02f838d072e 0x7940f689351176)) (q (w 0x18e46d81d903ea 0x249201ec03d008d 0xe437084930a56 0x2a844e783c2808f) (w 0x2e6c44d837500de 0xc1446d8945031e 0x252c19e89331cce 0x21d43c488531a82))) (q (q (w 0x1e6053881680df 0x2bc0da82f9139d 0x56610388db0346 0xbd454c89cf0365) (w 0x1474023806e82b7 0x24fc249803d0b0e 0x14ac2a185411276 0x38da01cc07d0072)) (q (w 0x21d40db836f080e 0x253446d85c500fa 0x100a01ec1a30072 0x11e01c894d0a82) (w 0xe44a6805b0079 0x11c49f81e51176 0xf603e887503b2 0x2bc053814100c5)))))))) (q (q (w 0x79445d85c5007a 0x11c49f805b0346 0x253403e887503b2 0x214c0f6889b0072) (w 0x764023893f03e6 0x139a01ec07d10ea 0x3e4281865708d2 0x3b4c29f80750eca)) (q (w 0x12441f888751276 0x3182023c853094a 0x11c2678b5509b6 0x4542f884910436) (w 0x1cbc75182a319ba 0x1f42a08b5f0b62 0xf42498039129a 0x8f)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,37782510923160765145186333),(1,2576128490155799620174094440783916),(2,8043748802220925706402),(3,869287647083814964),(4,42373544180900739660547939339784847392),(5,1769950938648330244),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,80273342496881),(18,14832771124),(19,1477470137858320953616298011167350298871251113176882946065),(20,477900169756128818168349491225),(22,1335409),(27,17047003262),(28,14429446196),(29,7969754638899999875205),(30,990910128473931809),(33,8080615218736223756340),(34,10846928735012546469897),(35,1013430876867403828),(38,3813588059840263222847001787407899843604611144),(40,130868802688602808906743815),(44,118210453495967),(46,1040450275608019079),(47,4503200068976579375225583965446196),(51,69822771817639228533178503),(57,14647043593583743614985),(60,5792935244414451761204),(61,267918647371185972463201348324302104863987761435312144),(62,14429659188),(63,118209782268051),(64,62871558931741709610090631),(78,548888),(80,3166850113202627106908418604445470220431294481),(81,9372026980913873535142),(82,1148536666665394383),(85,1843241),(88,12685009052),(90,544755581855044992760196268165),(96,389300641935232441916208542080267184160785),(100,8523359642336978264207),(101,126455716831369),(107,2535581006341135247579534057848900),(108,65289410674552660414308404),(116,557136191468650117792965074996),(117,70126184053338426080682036),(118,1013429776952729652),(119,130869245478019521155612691),(121,837758051981418645),(125,931000431079169425874625241140),(126,77380144799400225215422617),(127,12215189556),(128,77380144799410671112683673),(129,2386442464639558160185691291168487346989637649),(139,103367511432038939214684179),(140,7895918079571503816727),(142,103366958029716727928135687),(145,1013428677844263047),(148,65287897924442826694787205),(150,65287897906425674170875920),(153,716156463525953588),(160,968361341193584692),(163,14020088513050473889844),(167,7895918115861831000198),(168,1013389639610277940),(169,963870386419851397),(171,58492684702407144246499531251719020567),(172,328069258404812341132929941269642426236980),(173,4462608011159476633745091311313036),(177,1040449724912705683),(178,2941281),(181,14899929153),(186,633902376256319538267307802654),(187,389300641935207681905832873525591345864708),(189,131402243891334),(194,986374640124461203),(195,999920078253678749),(196,7969862720892540354693),(197,999917328266616985),(200,106390084249006641569325085),(202,8296352314547184466384474482073604),(206,968356942072676377),(207,8892402629996791210129),(209,86321663098932),(210,8302007698660009345157),(212,544759509646406076895413289100),(213,14020088508101262016564),(216,4462608015089444818718515073884308),(224,13134590746619634556964),(226,571989053166296435671879008280),(230,34894767858756205590257700058195897279868710600734),(240,62642404882370501313762064026466418705),(256,42207329693053095605569389984391594016),(273,1612345298226036774),(274,66498889973052344076763197),(275,886420382720331327734381584408),(276,9371806280889344049310),(277,9445602264932789985425),(282,7933005268139679883414),(285,10773132750418941878276),(287,11544076420),(289,85772108734599),(290,72845750562080486868721817),(291,262460819745340580137078677510),(299,69822587363727434275111062),(301,1035923583082487942),(302,1035927981128999046),(303,1035927981531652230),(308,118206560272436),(310,1040455223679312073),(311,124825944748215754623172658),(319,309519165776233357734404456468),(320,1751958533056086060),(324,14020088513049668321325),(325,123709488029855),(327,13577884560991651110985),(328,1711436585126076507),(329,37783101295545511991214109),(330,102266259734690),(337,9445746397715736297524),(339,103366958029716727928602697),(348,8892344072205176938656),(351,86441664311034065799340054),(353,108203214755541699262930991),(356,122060220588185),(357,8855301951524280041616),(359,77077322904561123455115417),(360,7084410014100092149918),(361,3837359668178327322646),(363,4503239676710939051920031873138740),(364,70125999441769304219639860),(365,633902377990421587931786641552),(368,65287861012938630558547996),(372,7261652348774667611242077862289491),(379,972895727079465095),(390,869295344537821337),(391,77380144799410672119259281),(393,77077544396096047102050463),(400,8892375584755768672420),(402,31133308234815862628343847),(410,1843368),(422,21104029996760719809363794531438723100),(423,130870721258093759498174490),(425,66498004403236016451911820),(428,21104029996757999467943174895263260718),(436,36890539545520098366575220882450604166),(437,77077323035183656671117364),(440,113260906021007),(444,14093884496543291547703),(445,115457101795695841719623727),(455,1376296),(459,869299742987010207),(462,860288145685758111),(464,633902377326244210292368334998),(465,477902285560816616055923515547),(466,1148522920622260386),(467,689132665597624372),(468,77380661380311127124451497),(469,1144019320927789214),(472,7708226811039982178460666096820289),(474,1144037465621373086),(480,972869339471618183),(484,111225344855152482161500205),(487,1013430327178879111),(489,12618104422856315822147),(490,453124441942654536740139368535),(491,77380661380308374654361709),(492,887298196832829572),(493,896305396087570564),(495,8043699237882254450740),(497,77077323035185857238147225),(498,6653432566578965880628686281580614),(500,70125667467949770584162437),(503,112163609419908),(506,59489605733910268203474826212166672452),(512,68623788879107757350288349883804409911),(514,262474119257666047147497807878),(517,1085494517682479270),(523,85768417288244),(524,963883583378350214),(525,1035941177416278150),(526,1035945575865442438),(536,1040435978869063732),(542,15053020595190753755202),(544,923326993851793540),(546,14020088513049668362285),(547,932334193106534532),(549,72846304040972138493558980),(550,986377388634980484),(551,38387564200847579227545673),(552,119860593524899),(560,703177750449056501326776868884),(562,1013431426824650804),(563,126035128835749417312296977),(566,9445818464106941358256),(568,77379554463061318557016224),(569,130305551278212),(578,2150170653798176453410861072367660),(579,874055489437132741705910878233),(580,562209947727087625842204203496954823041094),(582,9445818439365111021737),(583,124826276857160326758129737),(585,14429265972),(591,77077876473539612779143337),(592,131954817966132),(593,17614238573113873849913672600012554271),(596,15435898921),(601,1080990362929848372),(603,106390084249003342296252433),(608,2271892346101135253292025345753104),(611,7416352313939463667740),(613,869285997614915636),(626,35667149038299738041212945),(629,1080987069898621072),(630,1376321),(634,517286024752239658079248982150128842735638),(635,6936696433976968110220),(636,628946386297930153534623686821),(637,990910675546087557),(638,547234787033148138531511804040),(639,1148550411634589889),(646,33435841958856862548429836807236202815307750424646),(649,12617996333166656798742),(651,12618126937555850543126),(652,12618009843414641926169),(653,14093884498193834369086),(666,314470925933311835586848563217),(669,13208364209366677250121),(684,7708162438157791742205337094774854),(686,106115154411670),(700,77379554476576516559077533),(714,106389051208812818512216095),(741,1008928926440464542),(750,106389051190802268360810527),(767,940899717311947450200185339941),(773,63477573697286618966887176397136789591),(778,8855513643798457016494),(782,1013428126947205273),(783,8781695141207319584934),(784,8855509139098915356855),(789,13134568225872583925796),(795,32522225018673593348898117115195992547684008509444),(801,869295344067985447),(802,99136086609449551411879961),(803,9408744801732555251764),(809,569520428081633533429688893576),(811,1148550411634614494),(812,7181353014),(814,123709488226505),(815,15906472108),(822,309519165997544756919495245870),(825,13429734148748914294828),(827,16108069068),(828,16108069036),(829,9445818456959042035872),(839,13503584177088541343790),(840,311994441502579288907440308268),(842,824253300681728150),(845,631422266376334270451305169053),(846,1148545463832207567),(848,1080995317645164718),(849,5152326320369817251723372529967239),(850,1144045712428351662),(855,446504301669681561009203291696485007671345),(879,15385134061506068627506),(886,14093884498192089227295),(890,9445746396616225054880),(895,15495837029652341907482),(897,4561019643068894426825963467554573223954071581),(898,12987016787981905371153),(911,13208440776058035019846),(924,14352044320389790793794),(925,1787965337157812228),(926,77379738826909367880048808),(927,1823994134176776196),(928,1842008532686258180),(930,314474553264218049226603929629),(931,72846304040972139433107652),(932,226507315019864),(933,14499618272979467206722),(934,8855446083207178076304),(935,13245334269153927553118),(937,3547409),(938,14794766178158820032578),(939,111225787599526599590420497),(941,12986944727638752878617),(943,869283245211238424),(944,120894574344944062606491654),(945,3350807),(948,1085491219885858868),(949,3547421),(951,3547423),(955,3252519),(957,3350823),(958,14942340130748496445506),(959,1783483730447679532),(960,1819512527466643500),(961,1842030525603495980),(963,144294678971646624732480099834657809694736),(964,12986944728737324933137),(965,103366404595866019574505497),(967,3547447),(968,129661795582611912733114394),(969,72543814187520866819375264),(971,14093884494344268242975),(972,3547457),(973,3252549),(975,3219781),(977,123708212748441),(978,9445818456959310438560),(982,3514697),(983,62642445476904501575201048702302568477),(985,14610298737421724516418),(986,80273342496868),(987,900800198816596040),(988,864771401797632064),(989,80273342496892),(990,1143994578694602878),(991,1040453574210543817),(992,711649014467035166),(993,3449175),(994,6383334645262242160775),(995,1080944183911415920),(996,963850593599782998),(1000,1711489362825150524),(1001,819735405523927094),(1006,3514721),(1007,1035908187637710950),(1010,3416421),(1011,3449189),(1012,3481957),(1013,8301940149613870915734),(1014,8302034746649273958557),(1015,3121511),(1017,3449191),(1018,3481959),(1019,7969754636150751002757),(1020,1148550411701723343),(1021,2271899778577775274351287710793772),(1025,684627416702812184),(1031,3481969),(1032,972865490711134341),(1033,15237560108916392214578),(1034,1008886589873487968),(1035,80273342496820),(1038,35667481129229362179473425),(1039,118209782243481),(1043,309516445471746786130017886225),(1052,4503227295194704603312754841870431),(1053,463922444504735766),(1061,968374535534575763),(1063,7084373967159050666048),(1064,1022569908321500267456127115302),(1068,8523301078498788278405),(1069,15385071003414905503780),(1079,1022571721747150195846537592854),(1081,92369178140696),(1085,37783285803520846971207748),(1086,544758906032064509170951454852),(1093,633898146196772226005132902452),(1098,114861087508177387602190381),(1099,1148541615004549255),(1100,55313042283370591749333065),(1104,4353940561485969825824),(1105,11879620740),(1110,309521885637935051961304088605),(1111,1153061707239055519),(1114,945889557857576023181557948438),(1115,10939973686),(1120,8302021240248908120223),(1121,1490985),(1126,1335351),(1130,14093884498193632993367),(1131,1148550411030372535),(1132,77077913371520365246292130),(1136,139650191573017),(1138,77380661380308926490812592),(1139,262470492037476336092465086468),(1140,869296994543542434),(1141,1148518521837469846),(1142,12618036865012607426579),(1144,108202919607636519910301769),(1146,58337533764408135539343493),(1148,1040449723704877209),(1149,14020088513050473889869),(1150,7896030706402270937174),(1152,9445818456959444811977),(1153,7969898772232433369169),(1154,1693418338661367881),(1155,14056855885013754445856),(1156,1085491218744877213),(1158,8560113501852780404871),(1160,123705326903431),(1161,77380144830927622167199917),(1163,35667149038298639536619552),(1164,972895730301067417),(1165,103366958002694580072947734),(1167,5903665252851260727429),(1169,14093884498192559169598),(1171,13208620914545437368393),(1172,1035932380182200488),(1173,1144046260170244201),(1174,13023964328121550471256),(1175,2576168112700238546999185020272672),(1176,14093884496544566927454),(1180,8892344063958369771673),(1187,1153061707239137463),(1192,1491011),(1193,1491009),(1200,1148524020670759074),(1204,8265145769249180598430),(1205,1035937871297044532),(1212,9445602257235269116061),(1217,77380661380311127124476073),(1219,65287897906426776434311220),(1221,4706053878899433496267874852995204),(1222,59488916131983744046680402108340305943),(1223,16106987572),(1224,1013416029299310728),(1225,131953610006582),(1226,1148524020133838998),(1227,139651399532649),(1228,13422698601),(1229,108203214796074095909396553),(1230,109963377451062),(1231,711652310518341665),(1232,16107143273),(1233,309516445471746786130017902621),(1234,16108011625),(1240,106389641527148872808988745),(1248,574473699433001609407595872390),(1255,869298643609600157),(1260,9445818464106941382860),(1261,1148518521837502626),(1265,77378373722804218773110941),(1269,557139516568425717738950090902),(1270,1711437685778645084),(1271,59489889687644719326815724927789424710),(1272,77380144655277889642840224),(1273,8892344059559316627615),(1274,9408924972107942928520),(1278,103366958043230825345597513),(1279,1008923976489705526),(1280,1080990366620786742),(1281,14093884498194169839678),(1283,77378373745326065200660625),(1284,1022576859644949537476464681022),(1285,14093884498194169970750),(1289,3383639),(1290,14093884498192760234015),(1291,3416445),(1292,972878135094837383),(1293,309521886043776935682948923472),(1294,309521886043776935682948923424),(1296,113945095817806883876028424),(1297,1013432525395492894),(1298,12617996333166656643094),(1299,1245225),(1300,140202162249881),(1301,3383679),(1302,3137917),(1303,38388006873161902319960095),(1304,12618009847264073793558),(1306,9445746397715938082976),(1308,8301940149613803806870),(1309,7969862721992052097160),(1310,108203214782563847118823494),(1311,119307279859764),(1312,3137913),(1313,7084252354570109820981),(1314,869283249036984350),(1315,65287639638491247896166430),(1316,7416280248647771258932),(1317,13023824702788266934294),(1319,981897982155882520),(1320,7895967656007152246870),(1321,119307280056392),(1323,13577312605488175251504),(1324,977365238222078024),(1325,118207768846472),(1326,1148518521434792086),(1327,77075773229426949473091726),(1328,140200014766233),(1329,70126220757662197494333593),(1330,45942944668496099384033304),(1331,1040450275608436886),(1332,123709487833241),(1333,972895730300821651),(1334,7933005284632488460420),(1335,126458870440032),(1336,869283249036443676),(1337,85770296107069),(1338,9408843900169233883188),(1339,990910679036272788),(1340,170158797678754987868579696304014959689772),(1342,9408708775685389541521),(1344,118761685434439),(1345,262470492037476332793191841836),(1346,118209782292615),(1347,12282150975),(1348,9445881489758954447001),(1349,140200686051478),(1350,123160135065756),(1351,869295344739147911),(1354,84122639171612),(1355,8560262140434176327816),(1356,869296994543485073),(1357,972890232944042131),(1358,83570467872792),(1359,131951596740632),(1361,108203214782563847118823462),(1362,725163659089150004),(1363,7895931627206777421888),(1364,725165861937872960),(1366,3449209),(1368,3383655),(1369,77380661308242536426627225),(1371,9371806280889343991966),(1372,10939588632),(1373,1040442026653720711),(1375,127005875314838),(1376,999920078253432979),(1377,9445818439365110866080),(1380,14020376745076497195060),(1381,72846340961476933524832328),(1382,3121529),(1383,14020097521897922011165),(1384,972890232944042132),(1385,8560081978854747472005),(1386,7969714102104837128325),(1387,131956832010345),(1388,2271904730338006202848682145497134),(1389,1376309),(1390,2109610787560398836092709978243080),(1392,14020088513050473963580),(1393,11990861078954968186946),(1394,7708197100478707265419444872511524),(1395,68626101373407941757181506039352852567),(1396,107599010140684363347304516),(1397,1711437685778513980),(1398,309517654397557393561750044704),(1399,8892344059559316570269),(1400,1080963974516547638),(1401,106389641527147772021833753),(1402,9445818464106941382829),(1403,9408924967160811716770),(1404,37729003096102265173828378894675729057479503044678),(1405,65969876167093161339265914265216999428),(1407,1693418337856061481),(1408,14020088513049064480837),(1410,13503584176538181550129),(1411,812122821762973238486863757380),(1412,940942028867007175288410374204),(1413,140202430685341),(1414,900799097895395409),(1415,126456051867702),(1416,1153061708312879287),(1417,114912388489348),(1418,7121298999746523029649),(1419,819741999438700567),(1420,1148548761762848927),(1421,72846304040972138493051015),(1423,77077913376038257987813548),(1424,100615985537171),(1426,8523260544995784310824),(1427,13208332683068834390054),(1429,309521885637935051961304080413),(1430,14020088513050473963612),(1431,14020088513050473570349),(1432,4686036001856426803260),(1433,14093884498192089202719),(1435,108203214782563847118676038),(1436,1144031963700273247),(1437,812122821762932697843544301585),(1438,2150128559605231334346751075393563),(1439,17047142519),(1440,66497856833787026402869393),(1441,77077544288009656045191330),(1442,77380661164105355031191705),(1443,1607853794636169276),(1444,1013428677844263110),(1445,1013430327178879174),(1446,972895730301067411),(1447,1148541614467588279),(1448,9408911456361258516642),(1449,1022576860013929463193266626622),(1451,13356163207),(1452,77380144799411771899838671),(1453,314470321470415540720478142508),(1454,77380144848956865694474416),(1456,13422633012),(1457,8486475169635688054937),(1458,1720444885033402462),(1459,13422788713),(1460,4888635188481643205678709427503273),(1461,9445746394416463552672),(1462,703177750965524787600768081940),(1463,77380144799411771631329440),(1465,309520676712101926535528972310),(1466,77380144799408473029337248),(1467,8560158545545971155080),(1468,8486358058452787724441),(1469,7969898751339095335045),(1470,824242854582845492),(1471,206716709699672),(1474,1157565304919687220),(1475,4612154443372075573308),(1476,1148550411030372511),(1477,1080973873946370102),(1478,869283249036984348),(1480,108206203191132585085149222),(1481,38388006990268139834163288),(1482,886400735609443500039659511887),(1483,1148541615004549172),(1484,140200686051494),(1485,4686036001856561020990),(1488,13023964328120946458676),(1489,103367511454560235954036758),(1492,127005875159175),(1493,886400735498763035596462563366),(1495,14093884496542821785631),(1496,126035128867289459990429732),(1497,855784545655709831),(1498,100609542119447),(1499,127006345191593),(1500,140202632265839),(1501,2576175540340363448195508410384416),(1502,869291495843684413),(1503,16107765865),(1504,123314603042287727034376258),(1505,869299739899117598),(1508,1148536666665377993),(1509,106390084249003342497947680),(1510,4564081967666118052877509807964262),(1511,309516445471746786130487664669),(1512,14362787959),(1513,115457101755155196991250463),(1514,106389641527147773028835360),(1515,1148550411701772486),(1516,7969754636150751002769),(1517,792726454290980997),(1518,792726454291046533),(1519,12215058485),(1520,14020097521898996146236),(1521,6936696433977169444957),(1522,1148536115432972441),(1523,1711436584052031547),(1525,8560262142083443261573),(1526,14093884496544902029359),(1528,122060220735638),(1529,1711436584051941421),(1531,8228216236355917185054),(1532,108203214755541699262603271),(1533,108203214755541699464142895),(1534,8892312543159561363508),(1535,77380661380308928101482672),(1536,13134568226422474448964),(1537,9445881489759759950000),(1538,1720444884563615838),(1539,9445881516150925017278),(1540,7969961814378463568008),(1541,8228216230858358964254),(1542,812120101089506725772310945817),(1544,309520677302442772889568935953),(1545,812120101421584151194838286344),(1546,108312969494662),(1547,38388006927205649281900575),(1548,4543551936503117296362551769636902),(1549,9408879932265995960510),(1550,127008023060630),(1551,711654512695975969),(1552,77380144848953015792959657),(1553,14093884496543895789647),(1554,8227819882753592852542),(1555,106389641527148872540086289),(1556,77378373722796522057474193),(1557,117661166739545),(1558,104465886789671),(1560,277332120402588641210264829996),(1561,981902380337037398),(1562,4259615214973086965939501976721855834537443372),(1563,972895730502393991),(1565,2393564521407059343750799619760150),(1566,1080973868241920017),(1567,127008492937417),(1570,70126220906306276918108296),(1573,8228216240753963761694),(1574,111225787599528250737033264),(1575,1148539964663324862),(1577,37783285762986249623412753),(1578,106389051217824415410806801),(1579,38388006927205649281957919),(1581,107598382910851810973065293),(1582,9445746396066469306528),(1583,6442876969),(1584,9445881515601102094542),(1585,65289669010057028514799751),(1586,8486213912474090856478),(1587,14093884498194169970782),(1588,131957436235919),(1589,107599010100150317097787465),(1590,262462633281657466569179332624),(1591,3992146471252161624255490651304732565120294978),(1592,7674638256168252850309),(1593,106389051190798420002734111),(1594,106115154436265),(1595,1148538315999994054),(1597,12215058484),(1598,990910678767476869),(1599,13577312602188096593959),(1601,4665489063924219245439207366377620),(1602,1148544911525994665),(1603,104465886920727),(1604,1148524020132798487),(1605,309521885637935051962109394973),(1606,972865490711019653),(1607,111225344855152483302244369),(1608,123151275712564),(1609,972865490711134355),(1610,999917878961954969),(1611,7969862721992052097172),(1612,725165861937610782),(1613,1693418337990279241),(1614,309516445471746786130017910813),(1615,7969961814378463568020),(1616,35667149038299739048247328),(1617,38388006895680449608409117),(1618,8486470657789723353222),(1619,1153061708514517214),(1620,8486475169636828758150),(1623,7969714103204348756103),(1624,1720444884026613847),(1626,13023964325372972728408),(1628,9408924951216752156825),(1629,9445881516150522241214),(1630,945889557857576019882955497497),(1631,1491096),(1633,905316444102901908),(1634,8154032906458754646076),(1635,9445881516149314166943),(1636,100616656593031),(1637,118761685901462),(1638,972883632921452694),(1640,8892344046363163631756),(1641,1148544913069760719),(1642,108207678930658481849253958),(1643,9445746397715736297629),(1645,7969961814377993674887),(1646,122060287959175),(1647,118761685573767),(1648,5903647236802543517724),(1649,180877582467160),(1650,2576128491667288936085707345477676),(1652,869295345141883030),(1653,1148541614803345562),(1655,77379554490087314971697305),(1657,103371385356380809277882390),(1658,12986944728738331992096),(1660,106389051208817217095589917),(1661,69521425955105635424600198),(1662,905316444572688532),(1663,65289927183388373549236359),(1664,972861642218995845),(1665,972888030699503749),(1666,17614238560735380151456110419145769004),(1667,77378373745318368619258009),(1668,72846340934460285912645768),(1669,812121612837113087063264665670),(1670,7969898751338826875015),(1671,7969898763983680381063),(1672,562189010621740356531403943064112462348310),(1673,14094316844858177626215),(1674,13503584177088541343783),(1675,9445746381771072995481),(1677,9371954918371362455710),(1679,115457101809203891151839319),(1680,106390084249003342497579037),(1681,118209782268057),(1682,122060220711065),(1685,11745403012),(1688,1008926177124515936),(1689,262474421489161483201370275844),(1691,9408924951217222000800),(1692,12618144956902162448454),(1693,999917878961954963),(1694,631418941461512557183219908808),(1695,106390084249003342296588320),(1696,1376408),(1698,77379554481079565961142425),(1699,69521425955105635424600263),(1700,120960775921797),(1701,119687567288493311217205314),(1702,8892344063958235553945),(1703,119860593524788),(1704,120959769190533),(1706,8117540284314414530693),(1707,29961965646353113902888719474181765241513559244866),(1709,972878135564640403),(1711,812120101089506725772310798343),(1712,1153061707239252167),(1713,972865490711109768),(1715,9408852893622244491421),(1716,963883583378350217),(1717,77378373722800370482413725),(1718,111225787599531549473415216),(1720,871543943390394558302225358921),(1722,972895727750684819),(1723,1085478022457639057),(1724,1013416029299212421),(1725,1013420430030217349),(1726,812122821726039217393512292420),(1727,66497856775238581576958099),(1728,103367511432038939214929939),(1729,8301940157311056339097),(1730,12886392884),(1731,13134550210374361653293),(1732,8301940149613401129108),(1734,562176879610988390351344598577665159127110),(1736,279808000370424893023302664236),(1737,1711437685778645052),(1738,7221112276277194897570290918531170),(1739,21104030009139818081447655068085469228),(1740,106390158035981836896362576),(1742,8264848494286016135264),(1743,111225344855152481960271920),(1744,15435898932),(1745,7969714099905612619911),(1746,1035941177416278159),(1747,999917328065290399),(1748,812120101089506725772176728089),(1749,67797767502730360792979215978949263392),(1750,1711436585125765173),(1751,14093884498193834369118),(1752,113945870734198511432958029),(1753,716156463525953590),(1754,108203399286036679835312166),(1755,32702415023542671729334191421990178057594792714284),(1756,7637744768020833730696),(1757,1013398437112578076),(1758,108207678930658481849278534),(1759,1245249),(1761,5866771765802279403572),(1762,77380144857960215047700649),(1764,869299743725289634),(1767,8301940157310452310151),(1768,8117414157133615865989),(1769,1013432525396369460),(1770,7748791630851748451635522859499567),(1771,684627416702812213),(1772,10884056434532395089986),(1773,99135754550050072937701446),(1774,77378373722800370482389145),(1775,8302007711304795758740),(1778,140200484135007),(1779,115459168029195429401518111),(1782,7121298999746992775313),(1783,106390158108042179712901137),(1785,9445746397716005118153),(1786,77379554359464781218594973),(1787,1747451636101980164),(1788,896316942033502340),(1789,107598382910851810972835861),(1790,106389641527147773028409361),(1791,1157531219388670118),(1792,126454038601752),(1795,77380661164101506740494489),(1797,2194621922286481955280034744208846636962962954947270082583),(1798,1085495066498506915),(1799,547227834528895546174341185669),(1800,15436677225),(1801,131956428578912),(1802,1085495069048594558),(1803,11275149364),(1804,981897982156275784),(1805,5792966772361092276360),(1806,9408879909722651959458),(1807,121509860581509),(1808,131956831232052),(1810,1040455223477985487),(1811,1067480666848174246),(1812,1022608294040697893208715878422),(1816,812120101089511231571163136008),(1817,12886147124),(1818,711622070928416793),(1819,12214239257),(1820,103367843581520306378563606),(1821,1720514703551979614),(1822,100065759109144),(1823,1044962120633180246),(1824,1008890439170834528),(1826,123157516910645),(1827,869295344940499094),(1828,131953610063925),(1829,1148518521434792089),(1830,1080948033208762480),(1831,131951596798005),(1832,8892235973167320187033),(1833,139648178307125),(1834,105565330604085),(1837,123158724812887),(1838,9445881516150925041883),(1839,123155503644725),(1840,77380144857966263972503728),(1841,109961364054103),(1842,12885327897),(1843,1572889),(1844,702645114888167556),(1845,9445746397716005101769),(1846,1013430327178879126),(1847,106389051208817217095868447),(1850,8781695141206178586759),(1851,37783470270965980770877486),(1852,9371657643955940237345),(1853,819735405523927093),(1854,689132666402947124),(1855,7969862735186594308232),(1857,1080990364607520792),(1858,126456722956352),(1859,109964048539712),(1860,1035937878343753792),(1861,126457259827252),(1862,1035937875659399192),(1863,131954281095232),(1864,990902432094724249),(1865,4685936913317500280854),(1867,1085487370991116421),(1868,109964048269365),(1869,4685981958111478079561),(1871,7969714099904672333852),(1872,1040449724912951449),(1873,123709958054086),(1874,1148550411634352311),(1876,117657945423925),(1877,9445881507354026451127),(1878,77380144848943670346965168),(1879,139652338999382),(1881,7932987261437885997188),(1882,594280740356652543635903479840),(1883,689126064366452752),(1884,6494033129601170997381),(1885,77379554359468629844836509),(1887,103367843513966311968006217),(1888,1148540514956050484),(1890,77077323003654061233012889),(1891,14020228127388506751041),(1893,1573027),(1894,8486515704233505390726),(1896,69521425950597087591841926),(1897,1035942826683719814),(1899,1376419),(1900,123709890871459)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2518449 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x68c28183e706d1 0x150c5f882690a42 0x53202dc8db083e 0x250a031c39b072a) (w 0x1b8c3738d410862 0x1ac44068aad0dee 0x18a037c7290cfa 0x1bc1db83bd1afe)) (q (w 0x1cb44a484b90cca 0x38da031c8750a7a 0x25020a6c875128e 0x1f4249814d00c6) (w 0x24fc01c894d1296 0x68c02d893b008e 0x2524396872080c7 0x208c3d6842b0972))) (q (q (w 0x250c03986e30dee 0x11ec209849b0f66 0xe44a68945126e 0x11c49f853d0926) (w 0x5761f8807d10ea 0x39c0ae8ac11a9d 0x18c294805b1276 0x1bc1ca8e3681cf)) (q (w 0x13fc4a484b90cca 0x14f424984490836 0x25344a5807d10ea 0x24ec023893f0072) (w 0x8ea0aec94100b6 0x191430186b70532 0xb1434784b90cca 0x1eb44078a3d0446)))) (q (q (q (w 0x208c41087e51562 0x17f437b881b1032 0x250c3b888050dc6 0x11ec20987390efa) (w 0x844a0815d1a9e 0x14a41f880e7102e 0x124c4a2893700c6 0x252c03e88750a7a)) (q (w 0x24ec023893f0072 0x67443a406380b6 0x246a040e780fa 0x3374073852900ca) (w 0x1f401e80630013 0x11c49f8039129a 0x253403e800880c7 0x1f451340098072))) (q (q (w 0x2bdc33a83a880cb 0x122c3c340e78e5a 0x1ac403a82c1112a 0x1994450842b0d6e) (w 0x245407389490972 0x285c3d6880f00ca 0x206c41188210fca 0x236c4a289370dee)) (q (w 0x124c1d78039129a 0x11c49f853d007a 0x19603e88751282 0x1b9c49982510995) (w 0x5763968c0681cf 0x252425c866500dd 0x1b9c499839502ba 0xfc420d894100ca))))) (q (q (q (q (w 0x14f42498039129a 0x11c49f807d10ea 0x11e2032c43f1276 0x2bdc33c821109d6) (w 0x2cc1f680b50352 0x31ec6d38143102e 0x240d180650a52 0x236c02d80630886)) (q (w 0x25344a5803d00fa 0x26023893f0072 0x68c04f800f0351 0x34dc07080e500a6) (w 0x214c10880af0616 0x1f742f18789094a 0x1bdc45088231292 0x16e20f88750a7a))) (q (q (w 0xdb41b7814304ad 0x84405781b70352 0x14740738d4080c7 0x1d456e83dd0a06) (w 0x236c03188530976 0x1b8c4a188750a7a 0x171476085bb00b6 0xf4023893f0b0e)) (q (w 0x1f401c894d0926 0x52c073891480c7 0x250c03181a30692 0xf4249805b0dc6) (w 0x11c49f807d10ea 0x16ec76085c50b0e 0x140a02dc039129a 0x9a42a183e70346)))) (q (q (q (w 0x16c71b40639276 0x15ac0048ec100c6 0x24fc20b894b0ade 0x253403e8875008e) (w 0x31ca004c5690072 0x15dc232405b894e 0x24fc032c04700c7 0x2f246df89350a7a)) (q (w 0xe44a6807d10ea 0x14fc49d406f8a56 0x1be03e887500de 0x1d66838a7d0e65) (w 0x2c2204fc6f91159 0x3072059c7e5142e 0x19a05ac3eb1d66 0x28ea033c0850822))) (q (q (w 0x11f44f740e7826e 0x206269808082bb 0x5fc1998371039d 0x6063728eae82fb) (w 0x27b46c9855914f1 0x284c40d8a170dca 0x1824637418f9032 0x6760f88c8a832f)) (q (w 0x26320d6c63b0ded 0x284c28985110db6 0x126462741b39562 0x7c3e341b58832) (w 0xb6016890a836f 0x726731853f134d 0x111a0e5c14b1751 0xcaa0e7c107021e)))))) (q (q (q (q (q (w 0x9640338d0f038e 0x74452f85c880cf 0xf6406681930896 0x25c0db83db089a) (w 0x2044083810d039e 0x19c60e816d02e2 0x1a5414382830aa2 0x25e2a88d0280cf)) (q (w 0xf640db8649086d 0x134421d40cd87b6 0x21ec4a5419387ce 0x237a0e3c9411292) (w 0x7461ca8961119a 0x1b8c1118d151479 0x178c2b58d0483a7 0x149a0edccf50bbe))) (q (q (w 0x7ae5428abf0836 0x7d636a8cd50e51 0x120433983e1084d 0x8c632d877d091e) (w 0x376c4f684591a15 0x208c3d6881b142e 0x1cea11dc6e10dee 0x2a0c11884811abe)) (q (w 0x144c28884ef09e2 0x1dfc67287fd18ce 0x28ac50987810f06 0x248c1638c668463) (w 0x95e0bf81d48497 0x331a12cce150059 0x383401642698e5a 0xa6609e88fc850b)))) (q (q (q (w 0x23d20e4c1550391 0x15f4735429f850e 0xb963798d80858f 0x3b1207ec73101f9) (w 0x151c3a342f98432 0xd563778b948617 0x33fa1aec6350ded 0x196c61843618272)) (q (w 0xdc601683a086d3 0x6521c4c62f16a5 0x11445e641958de6 0x576377815c871b) (w 0x2da20adc21102b5 0xf4c57d43a18506 0xee637884008753 0x35a200c5871071))) (q (q (w 0x1b4417440d78c82 0x100e6658c8285d3 0x182a203c6eb15cd 0x18d43d744138dde) (w 0x2860ee80a0882b 0x18da0eec6ad0d5d 0x1bbc03d43d387a6 0x73660281cc80f7)) (q (w 0x33a20bc10914ed 0xb3607280dd059a 0x10664da863113cd 0x262c01f8d09131d) (w 0x26c3118abf14c6 0x189c4ee403f8aa6 0x32f445d442993ce 0x111e71386ca8863))))) (q (q (q (q (w 0x263c26d8731060e 0x112e19a862316c2 0x11364aa863112b9 0x1c92228c72b1cb9) (w 0x16642094455874a 0x231432088ce8827 0x11d600981b688cb 0x19b4381857513d9)) (q (w 0x1ce43e5843d0df2 0x12663958ab28917 0x12b61ed89190fa5 0x16646c9837b0cd9) (w 0x285c37286f90b3e 0xdee40c8a2b1036 0x2de05b867508f1 0xa1c14686a116a1))) (q (q (w 0x540a18ed088f3 0x4c409d8814802b 0x20605780808997 0x23ea26bc5b119b9) (w 0x11fc5b244d988ba 0x164465044df8902 0x1b9429784bf03ce 0x13fe2d68a3489d7)) (q (w 0x2f62291cd470a41 0x244094452d842e 0x11c62388d088253 0x2d0a2aac57f18f9) (w 0x24c56941b5836a 0xb6e1ca82da8aaf 0x2ffa2acc5bf0e49 0x2ed4518455f8e5a)))) (q (q (q (w 0x163c5098a0910a2 0x152c686456187ee 0x73c0b945638276 0x9445bb45939a1e) (w 0x37244748eb88b4f 0x2f045e545ad8716 0x36ac2c68589087a 0x191c6df45318a62)) (q (w 0x172649e86e50dee 0x173646d887d1265 0x15c46a88a950672 0x245404d894b0ad2) (w 0x39bc53088ba8bd3 0x24cc2e488230fba 0x14bc28285e90672 0x19c0658a888b93))) (q (q (w 0x1cb41018a3b132a 0x136c24c4067826a 0x12661a285c88197 0x236c4998067126a) (w 0x32c49f807d127a 0x24fa033c93b147e 0x24ec51f80cb0932 0x5ca065c07d127a)) (q (w 0xcd46484499821a 0xcd22f5c91515fe 0x361c6c945ed8c9e 0x180650b87e50ce2) (w 0x177c59881990699 0x1f74556856b0dfe 0x6662c7852f1046 0x21d41a6c07d1279))))))) (q (q (q (q (q (q (w 0x32fa302c53d0a5e 0x2a6463846078292 0x17c063814104ae 0x214c2e2839b1a9e) (w 0x22ec01285830af6 0x7640f2803d03e6 0x253403e887511b6 0xc1c4c1403d8072)) (q (w 0x1cb43718d411286 0x2ab433189490dee 0x17e3ec8cb5125a 0x161c2e28e350bbd) (w 0x7b401e889a818f 0x32fa01ec07d10ea 0x1cb40a64141872a 0x25340638af31292))) (q (q (w 0xf403e88750072 0x181a0a6c6050012 0x1fea12bcbf100fa 0x51c3be880503a6) (w 0x1c3438482a108b2 0x124c01c8937128a 0x51c0a081f4828f 0x2ac412b88bb0b16)) (q (w 0x1bdc40d8819142e 0x14844a183f10dc6 0x53449d8543187e 0x31c2ef85e508fe) (w 0x21d424980090c0a 0xf401c894d00fa 0xf402f8940807b 0x124c004807d0c0a)))) (q (q (q (w 0x264a58039129a 0xf625f81e70bc9 0x1f742ed8de50d69 0x17e410880f1046) (w 0x250c71086e30ded 0x1b6c1ee81c6818f 0x15ac44d804d1d22 0x1b944a285690ae2)) (q (w 0x12ac25a86051296 0x5064a484b91276 0x1c2436b86fb0099 0x12e425a84ab0282) (w 0x252437289450d6e 0x284c40d8a171296 0x1814410880f1032 0x1bbc36d850c809b))) (q (q (w 0x184c1208a5c8283 0x45455886310cfa 0x24cc28c88bb1236 0x206450983f70f16) (w 0x21d4371853f1936 0x24cc58c858f129a 0x284c28c88bb0f16 0x1b8c29f8c9b1032)) (q (w 0x25342c3887507ee 0x12bc21541478b1e 0x1ffc400874b00e6 0x16342c481470282) (w 0x18c449b89450b1e 0x208c3d68ab107ee 0x326c40c8a1311da 0x50643a86e30a7e))))) (q (q (q (q (w 0x1ecc3bb83490365 0x55c08f815d095e 0x5044fe8a3109de 0x284c55887ad0fba) (w 0x251464d88191046 0x14fc31886e3126e 0x24ca0a0c3f710ea 0xcf441d8375190e)) (q (w 0x9044a585331736 0x1b6c37183f70c22 0x38c421541478c62 0x1ffc400874b00e6) (w 0xcf402240738d1e 0x8c036800b0eea 0x12041fa842b181a 0x24dc4a2814700e6))) (q (q (w 0xb1427884ef0a66 0x1b8c1fb86110c1a 0x338a036c6310db6 0x1d543b040738dc6) (w 0x8ec3448379175e 0x1b5c29983f70c62 0xa8a0a3c4f109de 0xa8a0a6c2050b72)) (q (w 0x55e395867b172e 0x1b0432a82ff11d5 0x1834331867d0d8e 0x45436b86db0e16) (w 0x18241fb883b054e 0x107c372872b11b6 0x192c19a41d38a66 0xe9439142578d82)))) (q (q (q (w 0x250c34982570cea 0x285c5098ab103a6 0x14cc37b881b1032 0x179c2c3872b11b6) (w 0x1b942da85ab1a9e 0xce44998a73127a 0x24fc2d8894b041e 0x353419a41d3954a)) (q (w 0x74a12bc93b07ce 0x353c12b841f16c2 0x74e49f85ab0b6a 0x1c8212bc6571b41) (w 0xa8649f872b0d32 0x24fc49a8aa506d5 0x206c50b81aa8693 0xdae37285330dee))) (q (q (w 0x13b44a9809b0b25 0x15a4031836b1276 0x252403e893d11b6 0x24fc2a782a30e56) (w 0x41c664881686d7 0x36fc04d8d510b9a 0x153419c84ed12a6 0xfd6395890086f3)) (q (w 0x39d21bcc3791275 0x104633e84b30822 0x10ac4a183f10c41 0x19f413282670c56) (w 0x1eb440786b10d6e 0x206c41188210fca 0x2449e86e50bd6 0x18e4353893b0972)))))) (q (q (q (q (q (w 0xcd449f86051186 0x19941a2893504c2 0x15c406c889a84cf 0x9941758bb110a6) (w 0x107c51f86651186 0x17ac40d8d4104ce 0x24fc004893d0dca 0x9841a28935066a)) (q (w 0x39f40b940d98c72 0x3adc10a8d0f1ac6 0x203c06c8c8f10a6 0x24f437285eb1042) (w 0x230c31c8a3f0012 0x98419a893f1a82 0x107c3328345126a 0x24f206cc94b04ce))) (q (q (w 0xfcc60942658072 0xbae1f6850284cf 0xccc0be82550529 0x5f62e78145073a) (w 0x24ba12ac09307d1 0xe761be81e90b2e 0xfa62c88a4b1cdd 0x35021f6c23d10b1)) (q (w 0x5541ba847f976e 0x12421084048903 0x46c0e185190906 0x22ec1c9847e8093) (w 0x1f742f180490387 0x20fc421876f0f86 0x120438c8b9b108a 0x1b84304856b0ade)))) (q (q (q (w 0x24d42c786f90a6e 0x25140aa894b068e 0x177c2438d408093 0x5544a585370092) (w 0x7940e140498b1e 0x5541a389350092 0x8243d24049929a 0x112c73341c38e62)) (q (w 0x101612886e10dee 0x399c4f98de71175 0x94420288191456 0xcd44a4894b0a6e) (w 0x2ccc45d4405927e 0x37fc1e183750726 0xd5c44d82131bea 0x236c4a08ae1082a))) (q (q (w 0x1be43708937128a 0x28ac40d8a17129a 0x24fc73282511032 0x10144a586e1120a) (w 0xcd429b894d0092 0x2502210c049127e 0x10c2225c91501b2 0x19342a686a30822)) (q (w 0x1bdc40c8a2b1426 0x108449d844b131e 0x12420286a7127e 0x104629b894d0dc2) (w 0x71c08d85a31745 0x140c59083dd1176 0x31f420881a3102e 0x1054509889b0afe))))) (q (q (q (q (w 0x25044c786f71032 0x1a9c210893b0a9a 0x252c024893f080a 0x1b8449b89450a6e) (w 0x1264a68265129a 0x98470b8a871735 0x317c49e858f0c0a 0x21d44a6807d1296)) (q (w 0xffc1b441a38092 0x1dfc39d8a3111aa 0xe1c2788a131456 0x2e6c16988190702) (w 0x250470b80d915fe 0x9843708937128a 0x216a0e3c58f0c0a 0x19c4119881b0db6))) (q (q (w 0x385c0e38aff05a6 0x4d401088bb1282 0x18240d1811516fa 0x163c30282610dc2) (w 0x252c4a68c5f127a 0x68e024887500fa 0x163c19683751245 0x1bdc40c8a2b069a)) (q (w 0x94402488750dc2 0x18144a681a3122a 0x23e448a41c79296 0x8ce02488750346) (w 0xd360d18abf1229 0x1f9450b889502ed 0x211441e8bbb0ede 0x1bb41be889b14e6)))) (q (q (q (w 0x214c49a81d9041e 0x14b44c881730b46 0x23c08788bb1282 0x4545be81350042) (w 0x8cc49e894b069a 0x25140e3893f0a9e 0x24544a686e1126e 0x71e02488750346)) (q (w 0x18141ce8a3f0bd1 0x24d431d803f127e 0x169c4a08b610df2 0x4d404788bb1296) (w 0x188c4a686e116fa 0x236c0248875038e 0x245455f81a3122a 0xbec733403f8346))) (q (q (w 0x24d4642803e8093 0x252a0d1c08f1b7e 0x24f437285331822 0x214c0248875027a) (w 0x9c44a482df05fa 0x2afc4a0825113ea 0x2e647334049807e 0x68c0e3cb7d10ea)) (q (w 0x2afc49d82510092 0x2df46df4049807e 0x68c64289348347 0xfc55f8049047a) (w 0x12601f88db1c3a 0x12470e83ed038d 0x94401f88db157e 0x20d1c4ed0093)))))))) (q (q (q (q (q (q (q (w 0x64a5893d06c6 0x25240d18ea51269 0x12448a803f01b2 0x1263978eaa807f) (w 0x205a01fc03f1281 0x14d442940c38186 0x153c49d80ed10ea 0x17dc15180e90086)) (q (w 0x252c49e857f03fe 0xddc1c440438072 0x326c227881906f6 0x36fa076c6e30a66) (w 0x24ec2a682a3040a 0x24dc0218a7301da 0x10e01c894b127a 0x36fc2768a3901f5))) (q (q (w 0x161c498883f155a 0x1be44a186e30086 0x1cd471089491296 0x31a021c3af0e22) (w 0x12cc30288d51482 0x203c1d8894081db 0x2f4c41e8841142e 0x24fc02180fb9176)) (q (w 0x252471084b301da 0x252c37c893d1286 0x13e411f40438072 0x24e40838817121a) (w 0x13b46c480970c9e 0x24ec0d1c4db007e 0x1c4429b853310ea 0x36fa0e3c039127a)))) (q (q (q (w 0x71c37b8e8b0346 0x1c4401f89430dc6 0x71e01f8da08347 0x20645588c2d1545) (w 0xd362b48ec68467 0xdd40e382331281 0x68c40c8a2b0e2e 0xfc4a186e30086)) (q (w 0x51a119c94b0df2 0xa9c36d806d17f2 0x1b8c49b89451076 0x1dc022406d8a66) (w 0xf942158853164e 0x8142f984a509c2 0x15a473388750a9e 0x1ce457587790f3a))) (q (q (w 0x161c2cc83590efa 0x25ac299823b00da 0x24dc4a2893b1d16 0x22ec35383af0646) (w 0xe449e894b0dda 0xfc4a186890d16 0x1fb41a685f280db 0x81471940778a9a)) (q (w 0xebc491858700ee 0x24f44a586ed1176 0x11144a040778072 0x2bac2b68573186a) (w 0x24dc4a2889b14e6 0x5f21a6c94b0df2 0x288c1f38081016e 0x1fb446089eb102e))))) (q (q (q (q (w 0x15fc59081ff18fa 0x1dc1ba8713069a 0x1a24036854d09b6 0x1bb445d82330d16) (w 0x284c5588a2b0f5a 0x206c40c8823142e 0x1c444a188db0346 0x1a9c01c894b127a)) (q (w 0x2922021c03f0086 0x7e42a882e10252 0x12c0a3406d9136 0x206450988511a72) (w 0x3a2c4b58c9b1076 0x22ec590806d1276 0xfc4a186e30dda 0x251449b834710ea))) (q (q (w 0x24f42c7819d1136 0xe44a586050df2 0x13b46618e8a80ef 0x18144a186e30dee) (w 0x28ac03b8c66816f 0x67454a80b71032 0x18141a3858f10ea 0x24f401f89430dc6)) (q (w 0x1de01c894b0df2 0x24fa094c3af1ccd 0x17aa021c0770086 0x136c1f58941048a) (w 0x20fc41d8aad1276 0x2df445d86ed0b46 0x250c37181350a9e 0xe44a5893d007e)))) (q (q (q (w 0x1de6df8043022a 0x4a443a813501f5 0x1dc4a48e210966 0x1be449e803f1286) (w 0x1de02180391296 0x22ec63e85690739 0x2df444d893b147e 0x21d40ce883b026a)) (q (w 0x24fc30283470b1e 0x1be4021811500ee 0x1b8c01c893d1296 0xfa2021c03f1286) (w 0x15a4012843507e2 0x28fc1f58d510122 0x22ec2c8883b1276 0x250c08a813516fa))) (q (q (w 0x1f449e8605007e 0x1de1a285e8804b 0x1b644d8b2100d9 0x3ee4a48e210525) (w 0xc8c07d800100cd 0x603e894b007e 0x1d8c02584f10255 0x175c21e885113fa)) (q (w 0x250207dca13095e 0x24f449b84a7032e 0x1f44a5856b0ade 0x297449389408253) (w 0x2064558803f1286 0x2a5403680b71276 0x253401f88bb0002 0x9403e893d0086)))))) (q (q (q (q (q (w 0x4a42ee400190ea 0x208c55887dd1cde 0x1b8c64d88a11032 0x1f449e85910c0a) (w 0x1dc737402583d2 0x1b8c37b88230fba 0x1de03e893d0c0a 0x28fc03b86330b91)) (q (w 0x24f400080251276 0xfc4a1887500fa 0x24fc7338043129a 0xb043094001875e) (w 0x17f443d40258576 0x3a421a894107ba 0x25ac49c809b1292 0x153c4a186e307e2))) (q (q (w 0x239c2b9870e80ef 0x1e8c015889b14e6 0x21ec33283dd0382 0x16842cd89410bfa) (w 0x251420f8d831176 0x36fc4a186e3126e 0x25240b5893d09da 0x31c40d8a170fca)) (q (w 0x42c3894b007e 0x14b40878150816f 0x3a66df854f09da 0x2dc49d87571281) (w 0x25240638821101e 0x3a4429803f1296 0x3cc28140b78002 0x1da42138ceb07ba)))) (q (q (q (w 0x17c43d6893b094a 0x18c143882307ea 0x55c22a814d0dee 0x2dc39582570542) (w 0x5ac2a7893d00ee 0x250c3718dbf09da 0x161c4a585d1007e 0x236c021894d0002)) (q (w 0x1fe432784ec816f 0x3ce49d83f500c6 0xdd44a08dbd0e4d 0x2ac442982ed0766) (w 0x7642f782170f32 0x6ac1b588371056 0x1b8c2b4857f14e6 0x252471083790ba2))) (q (q (w 0x14cc284887501e6 0x2dc037893d0a6e 0xfc4a185871296 0x2de0008043129a) (w 0x35b2094c3790001 0xdd439389410cfa 0x1e6440782ed0766 0x85c41b883310a6)) (q (w 0xdac0d581d90bde 0x18c2bf85b514e6 0x252471081290ad2 0x1744021894d007e) (w 0x3ca094c94b0002 0x14cc094815703a6 0x10c4a6807d127a 0x4ae29580010ba2))))) (q (q (q (q (w 0x21d429b806f1279 0x74c0ab406f8256 0x10aa095c54f0ba2 0x1dd4252800b00e2) (w 0x48403181b30be2 0xa840398819024a 0x95c45d8c9b1076 0x1cac095814d01e6)) (q (w 0x250c3718323126e 0x2dc2e88043129a 0x13b403b83450a9e 0x1f44a5806f127a) (w 0x3a4429803f1b7e 0x1e7c1f2400b8002 0x1eb4332866b0eea 0x2064411881d0366))) (q (q (w 0x31c09482ed097a 0x214c00589491c42 0xd1427680e900ee 0x36fc03e893d1296) (w 0xc8c00080b700de 0x601f89430dc6 0x1c22005cc891299 0x10e2b785db08b2)) (q (w 0x77c51f8eb71d3d 0x177c43a81d903ce 0x1be2c886050eb6 0x1ce6618097074d) (w 0x15446a88b7d1999 0x253203bc001126a 0x20ec44c81151516 0x15c444d80771276)))) (q (q (q (w 0x24d401f89430ad2 0x253203bc94b0002 0x250c44c84b9170a 0x252c0008935007e) (w 0x214c44d8c2900de 0x177c0ec81e703be 0x24d446d80770bb6 0x1be2c886050002)) (q (w 0x93c124847b019d 0x2646bb84c101c6 0x2de35384a501a2 0x2dc4298da1004d) (w 0x24d449b8945060e 0x20ec49d81b90002 0xfc4a188750236 0xc145648792804f))) (q (q (w 0x206c42986d7142e 0x388406384eb05a6 0x449a80271292 0x2dcc67a8d410ba2) (w 0x18140f285e30dc6 0x164401f89430236 0x21d43ad85711136 0x40a013c94b00de)) (q (w 0x9c10888530052 0x7943ad85711136 0x24d403788751a82 0x9e282894b0002) (w 0x2ab4014cda10ded 0x250c37180270fb2 0x24f2013c605007e 0x24d4013806f8012))))))) (q (q (q (q (q (q (w 0x2449a40278002 0x235c4a640b78002 0x2dc49e80c78b1e 0x18140ec85df0b0e) (w 0x252c2b887051292 0x80c43a81fd1136 0x9c45d820710a6 0x208c3ee8001126a)) (q (w 0x2c9c162804481a3 0xf944a480d90a76 0x25343bb879b1712 0x174c2c78d4b0856) (w 0xc8c49b89450b0e 0x20645588001126a 0x1eb420f896b1bb6 0xfc4a186311046))) (q (q (w 0x1dc0a040458c0a 0x24f402288a100ef 0x22ec01f89430dc6 0x449a8009004e) (w 0x504530894c8013 0x11601f89430b1e 0x177c2f284b900de 0x9c45d86050012)) (q (w 0x208c3ee8001126a 0x3ec0aa81408013 0x20ec0ae84b909de 0x24dc4a285db054e) (w 0x284c01386050646 0x208c3ee88191562 0x2401f89430c62 0x355a074c0b7127a)))) (q (q (q (w 0x25340fa8b2d09b2 0x175c2c78045084e 0x25ac4a580e90b0e 0x24dc4a280b7127a) (w 0x22ec1c986050dc6 0x285c0008935004e 0x1eb440c8ab11036 0x250c318841f1046)) (q (w 0x28c2022c009007e 0x25ac4288e9b0016 0x20645098001126a 0xfc4a18631083e) (w 0x1bc00480450baa 0x24f2005c001126a 0x175400580b700ee 0xfc4a18009008a))) (q (q (w 0x2e09a806c8013 0x8440b8a8f1a81 0x226c5908001126a 0x24ec4a585710016) (w 0x1b60408158808b 0x308c4a68d371a81 0x34cc21e85110dae 0x47408b80450e82)) (q (w 0x250c3718937128a 0x18140008935007e 0x34440c8a2b1426 0x2c43a856b0ade) (w 0x252c2b880271176 0x2532005c0091276 0x2c2c3858f1712 0x9c45d8001126a))))) (q (q (q (q (w 0x24d42c380c68017 0x1cb445740458002 0x66203bc001126a 0x10c38681cd0826) (w 0x24dc4a284df0df2 0xfc4a186e30646 0x206c50b80270002 0x252c40c8a2b1426)) (q (w 0x181441187dd0bb6 0x214c2c1806c8103 0x21d40f681f31136 0x1dc2ac8d4f00ce) (w 0x2044a6872d04d2 0x1142ef85db094a 0xe4c30283230016 0x449a80271176))) (q (q (w 0x24ec06888230fba 0x24d44a4806f0012 0x5546a0400b8002 0xfc6348b18808b) (w 0x2c8406140678d4e 0x12fc44d802110a6 0x45c2f185710e82 0x19c2c385df023a)) (q (w 0x24f40768531129a 0x1b8c49b8945016e 0x284c01388bb0c0a 0x252c41187dd1032) (w 0xfc4a1800b0d4e 0x2bc0ad80e080cf 0x16fc2e388531a9e 0x253425284bf1136)))) (q (q (q (w 0x36bc2f185690ae2 0x250c46d85870bbe 0x18140008935007e 0x206451580271176) (w 0x252c06888230fba 0x348444d406d8016 0x36c07180a7094a 0xc14494406f8c0a)) (q (w 0x1f74046806f05ea 0x4fc0a288171046 0x24d41c9806d03ae 0x9c45d80d10002) (w 0xfc004893b1296 0x11463a83a280df 0x214c6fe85711136 0x19c03681d500de))) (q (q (w 0x22ec1c9860511b6 0x1f740008935004e 0x2c4a580d11046 0x4fc03c80da808b) (w 0xdbc4e788eb018a 0xc1404c8b150e66 0xe4c46d8a8f1ad6 0x214c2258001126a)) (q (w 0x1140f6889b03e6 0x344004893b0d4e 0x2c2e880271176 0x3442a88986808b) (w 0x4d400580091276 0x9c45d804510ea 0x250c37186050052 0x8c40c74009807e)))))) (q (q (q (q (q (w 0x2ccc30086890702 0x31ac41187ad1456 0x23c4162881b0fca 0x20645588b270bfa) (w 0x2e29986e31936 0x9040058b991299 0x326c40c8ab1164e 0x24ec4b589410a66)) (q (w 0x1b8c49b89450c9e 0x71c4a5803f1286 0x2449f89f31176 0x33ca005c001126a) (w 0xad43858af70dae 0x21d4365811b0cc6 0x1da41ab8a171426 0x300c40d88190432))) (q (q (w 0x253437b8d371d56 0x22ec00580eb05b2 0x1b8c46d89f3060e 0x1cc44a5803f1286) (w 0x24fc0e38001126a 0x2449f83350012 0x192013c2650017 0xe542d887270d32)) (q (w 0x2c49e8027129a 0x24d4004893f0e62 0x251c49a400b8002 0x45432140278002) (w 0x25ac43788bb0c26 0xe4259893d197a 0x20645158ab11426 0x388449d853f0dee)))) (q (q (q (w 0xfc4a186e30016 0x144a014c001126a 0x24f445d896b0236 0x14fc2c385b10b72) (w 0x1cbc01340459276 0x284c014894d008a 0x1b8c29f86f71032 0x24d4004893f1286)) (q (w 0xfc0058e210002 0x1a8439140279276 0xd241e385b50162 0x236c1ca872f059e) (w 0x24d4005893f007e 0xa60048001154a 0xa44a684b315f1 0x14cc37b88191562))) (q (q (w 0x153c03e893d12d6 0x250c371802710ea 0x2524004893f1296 0x24ec01f800b1c42) (w 0x359c61482da804f 0x197403140298e5e 0x24fc0008935008e 0x239a022c0270012)) (q (w 0x1be42598cb11b62 0xd5424f802b129a 0x1f945588a2b0382 0x1bdc43d881b1032) (w 0x38843718937128a 0x17f4022893d083e 0x252c332803f1286 0x36448a8001126a))))) (q (q (q (q (w 0x2449f80271282 0x1faa01fc00b1292 0x21d45528d7b16fa 0x36448a803f0a6e) (w 0x24fc00089351282 0x9c00589490012 0x3fc000c045127a 0x2e0008cbe8013)) (q (w 0x9ec013c03b0265 0x28fc04d82031476 0x28ac50a88bb0016 0xce449a841f0012) (w 0x24fc4a580011266 0x9e10180268077 0x1e3c3e18a25064d 0x28541c28845107e))) (q (q (w 0x90408a80271176 0x26c728807304f6 0xc1c65f8abb147e 0x24cc3738339126a) (w 0x252c20f86050002 0x24fc01c893d0b1e 0x34aa013c0090c9e 0x9ec4e0825f07d6)) (q (w 0x418380071ca2 0x26c20f8a3f0c9e 0x240138cbf007f 0x24cc01c8339126a) (w 0x199402640278002 0xec16f8941131e 0x25242c788190016 0x9c076864d0c12)))) (q (q (q (w 0xe449e893f1296 0x263c37b403b8012 0x1b9c013803b008b 0x24fc30280011266) (w 0xee2668bfc804f 0x19b400183c91b25 0x123c3ee880f0086 0x6641bf8383142e)) (q (w 0x206c40c88231042 0x128425c89051736 0x1b9c49b89451292 0x1be42c7893b0c0a) (w 0xe00089330672 0x3382023c32510a1 0x178c6cc81d90ae2 0x2c3d6826700d2))) (q (q (w 0x2b641f98513022a 0x66400186a7008e 0x206c50b80430672 0x235437c88230fba) (w 0x24dc5cd83831456 0x284c013893b128a 0x24cc37386f71032 0x24f42c7894b0002)) (q (w 0x129c49f86050072 0x10c46a804715b2 0xe0c50b8a2b0fba 0x206c40c88230332) (w 0x24dc4a286f71736 0x163c49d86050dce 0x449983390df2 0x24f44a580030d4e))))))))) (q (q (q (q (q (q (q (q (w 0x2d8449f80270072 0x1cb45614003804e 0x20643738044804f 0x4499893f0c0a) (w 0x2d140c8889a808b 0x1a9c183872d02ea 0xce449a8cbf008a 0x449988db0faa)) (q (w 0xc4a680090c0a 0x11649f858d1296 0x1b5c50d83d71285 0x14542b8847d07fa) (w 0x2d14093889b0a26 0x1a9c183872d02ea 0x449986e711b6 0x252c001894d0c0a))) (q (q (w 0x114509893f0b1a 0x2e842ed40478012 0x12ac2c686051296 0x99a032c93f1292) (w 0x4543d6816900d2 0xfcc48285131046 0x83467e893b0942 0x1942b8889b152a)) (q (w 0x24cc37380471292 0x252c00486050002 0x114509893f0b1a 0x465f80011b0a) (w 0x38c05783de808b 0x7e4184809501ca 0x1963968e06808f 0x2400088db1b0a)))) (q (q (q (w 0x226c0058003129a 0x19e4a5893f0ae2 0x1b628b8ae107c9 0x454036831312d5) (w 0xb5c1ab836f06da 0x1eb445d839b0362 0x161c2c88a171426 0x228440d88191046)) (q (w 0x24ec25089050972 0x254c49a820d098e 0x1b9c46d80671292 0x2430280011266) (w 0x226c2b48003129a 0x1e740058571152a 0x251449b856f0e72 0x1144a5893f0ad6))) (q (q (w 0x252437384f480cf 0x2064509881b142e 0x175400089330c0a 0x1b64a5893f00ce) (w 0x273c1b6824d0369 0x1c1cd81b106de 0x15a400488db126a 0x24fc2b88a951136)) (q (w 0x253400585051296 0x24cc09388bb0006 0x2bc53a406f8002 0x6ba03bc35306e2) (w 0x1dc05687c51b86 0xebc0fb873710a6 0x49c45d8b0b00de 0x240008933022a))))) (q (q (q (q (w 0x226c2b48003129a 0x252c49f8571152a 0x1be03381d90016 0x1c1c0268b050d61) (w 0x1d04010806f00da 0xc4b583f907ee 0x1df4402843d0016 0x11449b856b0ade)) (q (w 0x190420f85d9128a 0x284c1728821101e 0x1b9c4a589051032 0x449986051292) (w 0x13649f80670baa 0x109c21580230329 0x284c3d6804d0a26 0x241432088191046))) (q (q (w 0x181400089330dce 0x252c2b5856f087a 0x17540228937128a 0x252449f80670bb2) (w 0x2467e893a809b 0x252c49f8571152a 0x1b603381d90016 0x214c585803b008d)) (q (w 0x24d40f481f71176 0x19c036804d00ca 0x24fc46d85711136 0x252c001894d0012) (w 0x44a9403b8016 0x250c1eb8a1c808f 0x30ec0ef883b0dae 0x5d444d81270b22)))) (q (q (q (w 0x236c183872d00ca 0x181400089330dce 0x252c001894d0012 0x1a9c01d800b127e) (w 0x19e0238934809b 0x32c4a6404d809a 0x1b6026800b0006 0x1b449a872d02e9)) (q (w 0xc4a680091176 0xfa036c6a70016 0x1b5c50e86631306 0x19444d8c3b03be) (w 0x1b9c46d83070e5a 0xc4a680090c0a 0xec00585051296 0x24cc093804d1276))) (q (q (w 0x24fc03685910002 0x39f201fc0011b0a 0x1a40b4804d820e 0x12e42ed850f0856) (w 0x2524302893b0942 0x1cc08a87dd0f5a 0x45409388bb0406 0xec49f80011266)) (q (w 0x11c49a8007007e 0x19641180090016 0x11c49a800700e5 0x33f2036c00b0012) (w 0x80c0368133021e 0x2c0048047126a 0x190402281e080db 0x449986e7120a)))))) (q (q (q (q (q (w 0x252425c803b1296 0x1be49f8605007e 0x17c63f82bd064d 0x1c3438786d91cee) (w 0x1bc429807506ae 0x176c2c888bb0736 0x1e3c50b87dd101e 0x206c411882100ca)) (q (w 0x12e44828641104a 0x24cc373893711b6 0xc4a686050002 0xec022893f1296) (w 0x11c49a803f1292 0x22ea001c00b0012 0x24ec49f859100da 0x1b449d40098006))) (q (q (w 0xfc4c740038006 0x250450b8b2c808b 0x1bdc169881b0dae 0xc45d8127008a) (w 0x449986e70012 0xec49f894b0c0a 0x2a001c03f1292 0xe001893d00fa)) (q (w 0x26001854f02ad 0x252a005c54f0005 0x16a4511893d182e 0xee00180011266) (w 0x3a2a01fc0011c6d 0xec1d686230742 0x13543b485331ba6 0x222c2fd86f5127a)))) (q (q (q (w 0x20f450b870d0ad2 0xd4449d83570e32 0x2b0c07e83cd06ea 0x161c37c8335060e) (w 0x24151894d1296 0xfc43a8aa50016 0x1b9c03383af0e62 0xc2e880011266)) (q (w 0x35ec1d38cfc8013 0xcd400385d1154a 0x24cc19c89350006 0x13201dc001197e) (w 0x24d40018335000e 0x465f89330672 0x1fdc0998c96800f 0x2a9449a800b066a))) (q (q (w 0x44998339197e 0x22ea01fc0030ba2 0x1c01f8533182e 0x252c01d893b0942) (w 0x240008933127a 0x11a428140098072 0x353c00380630bf6 0x1cbc1a485ab0b6a)) (q (w 0x2c49a8009129a 0x24cc65f8339154a 0x600185d10002 0x1ac435a829d18d9) (w 0x1e24e8da48007 0xcd2004c5b516dd 0x2de41e5400b9586 0xee2d583e28073))))) (q (q (q (q (w 0x30ca01fc45d1601 0x30ca022c5ab0b6a 0x17d42fc85770992 0x48c00c40478cf6) (w 0x150462e404d879e 0x19605a843680c7 0x19e37285330ded 0x2036c05d036d)) (q (w 0x1ce4a7806f866e 0x1cc09e8ccb03d5 0x15f41754073866a 0x17609d805c80eb) (w 0x21e44b8807312dd 0x14ac29f85390a66 0x2146574073883e 0x244726817280ef))) (q (q (w 0x44408481b680f3 0x16ec5608a6c80fb 0x2161098cd68103 0x29da046c5bb0a49) (w 0x2b6c00040918afa 0x188c2d389a4815b 0x14bc2c889f7104e 0x2de04d89d11386)) (q (w 0x296c04b8c37036d 0x22c42a880b7027a 0x854106809b10ca 0x26cc00080ad1c9e) (w 0x2d8a056c06f12c6 0x8d440881b702c6 0x2de09e854b0ac6 0x328c4588ddd15b5)))) (q (q (q (w 0x14bc01687110e66 0x2dc4e189f713a2 0x6dc2a88078816f 0x27e45458139025e) (w 0x26cc1a1888d016e 0x4056806f12c6 0x343c726816c80f3 0x80c09a80ad8aa2)) (q (w 0x30e1a18000816f 0x233c05b80c5911a 0x1bc4d9807912c6 0x52c0a181b680f3) (w 0x35ec09781b6816f 0x31410c8dcf015a 0x26cc037896300f2 0x9542ab865e80f3))) (q (q (w 0xcd4183864f16ba 0x364a056c4db0e62 0x21aa062c891142e 0x1b8c4de40c786ce) (w 0xc0c48940cb8dca 0x1e42a680ac81a3 0x15c02a832a815b 0x300c06287f080af)) (q (w 0x389c44282b5044e 0x223c43583670cbe 0x37d407e80010686 0x371433e864f050a) (w 0xcd41838c210cc6 0x12062c0790e62 0x151c0a18b4d1cda 0x3a63248e3e81b3))))))) (q (q (q (q (q (q (w 0x15f41f381130a05 0x151c00d881f1212 0x1b1c5a786a481d7 0xc0c48986750c92) (w 0x136c398855d0506 0x50c22040ed887e 0x3ae07580ed0296 0x39a2048c54d0121)) (q (w 0x24245b580910432 0x1a92076c7310a9a 0x33a46e280d111d6 0x1cc4183864f157e) (w 0xb5458840d1887e 0x34446c833304b6 0xe5408982430036 0x2440e182190b9e))) (q (q (w 0x2424163857d16d6 0x110c07580ed0a9a 0x1cc405680c5087e 0xd0c43f40ad80f2) (w 0x34610c80c58002 0x1eda062c0ad0189 0x5c40b681071222 0x217406081151022)) (q (w 0x15a42b9876f061e 0x168c5018a2f108a 0xe5414b88c5136e 0x26041ba8dc90726) (w 0x294c37289b5135e 0xd5c57788a50ba2 0x2c39888ef13e2 0x1cc44d380d1018a)))) (q (q (q (w 0x3862005c0ad00f2 0x15045ba867b00c6 0x1e4005873101a2 0xd04000400b815a) (w 0xe5439683ca815b 0xe041c38a82818b 0x2e6c5de8b3081a3 0x3b62b78d9681d7)) (q (w 0x1c92079c49509c5 0x11bc07940fb8b56 0xa6109802881e7 0x2eca036c0b700d9) (w 0x7f443540fd8726 0x17942c8857110da 0x27a07fc1d90bc6 0x285c572410383de))) (q (q (w 0x11c2089c6650fca 0xad432f411789b6 0x4762b88aec8237 0x4860098e1f05d5) (w 0x48e292813b036d 0x48e09181310a49 0x199405985ff0225 0x47c08c40b3942e)) (q (w 0x37415480ba8233 0x6423a40bb81c6 0x30f443240dd803a 0x49626780dc823f) (w 0x148a093c7391bed 0x2f82094c5211ac2 0x3642095cdaf145a 0x4ce35986b708ae))))) (q (q (q (q (w 0x247a09fc31d15c1 0x27020a0c1fb026a 0x19ac1f2414587d6 0x189457441478cca) (w 0x54609b8c96829b 0x105a0abc10d15a1 0x187a0acc5830a86 0x16ec69e415b8c92)) (q (w 0x28b4567415d8892 0x43c03a416b9b5e 0x2fb435a41758a9e 0x12c4216417d8d0e) (w 0xb24441403f807e 0xcd419d89b912b2 0x29417c418f84c2 0x64609d8c1c814b))) (q (q (w 0x136c39884fd0201 0x167406841018432 0x30944e340d18b4a 0xf2c69b804706ea) (w 0x3aa418382190a9e 0x270c4e28731066a 0x66631d89ba832b 0x5c40b6810714a1)) (q (w 0x1c3423180c1022a 0x1dbc50b885f1b26 0xacc422883d19a2 0xdd46e48a03052e) (w 0x26fc4f98ac3118e 0x161c57788a7130a 0x60447989f106ae 0x11c02289c70df2)))) (q (q (q (w 0x271410c82b90e62 0x14ac29f8881066a 0x270c0058199032a 0x1bc4ab40478002) (w 0x15ec2c180dc8183 0x153c08781a48303 0x6564dc83af154e 0x5c40838a510669)) (q (w 0x153c0ca829902da 0x6561d78aa71372 0x28a0cec6e11725 0x28f2051c64d04a2) (w 0x68e095867f0a12 0x3112092c4c30249 0x1b346da41a58a8e 0x15c44838ace8357))) (q (q (w 0x6c62a18bc8835f 0x5d40dac34310f1 0x41c0da41758002 0x30dc47181750882) (w 0x5d62a380010122 0xd0c532812b1109 0x107c282800b0682 0x41c00083670646)) (q (w 0x2442a38d3b0b0e 0x70e1a1888e836b 0x2440838001036a 0x41c5a780011ca6) (w 0xd0c43541b58122 0x56408381b5038f 0x71a0dac0010122 0x2c00f85551aa2)))))) (q (q (q (q (q (w 0x151c61b8001083e 0x45a78e52838f 0x107c005801f1aa2 0x4920e6c547186e) (w 0x74e2a38d551696 0x35440eac1c30001 0x75e2a38c370f76 0x221438f87ef17c1)) (q (w 0xd9c1a0834314ca 0x74c6a8800107e2 0x107c00586a7003e 0x14141918547186e) (w 0x7e0eb81cd038e 0x7c00d81b501b1 0x36419f8174803f 0x36600f801b0002))) (q (q (w 0x5d40dac33f0001 0x11e439a4175803e 0x10ec10e80df0d7e 0x17d206fc5f10be6) (w 0x137423c821d0e6a 0xa3406780df09b6 0x159c0178035031a 0xfac00985030b52)) (q (w 0xa2c00885551aa2 0x7c32e8547186e 0x200a017c17501b2 0x1ee41a38ecb095a) (w 0x151c61b8323005e 0x37200fc0d9003e 0x9b4017c38d0d4e 0x19740ba801f0c12)))) (q (q (q (w 0x9b4037895c803f 0xbe32e802f003e 0x400f833712b9 0x10d402a81b6806b) (w 0x307420681d301e2 0xf9c04880350616 0xbe2a3802f099e 0xd62078c630a4d)) (q (w 0x35440838ab907b5 0x2ae422040d982aa 0x37e0aa8d51020e 0x3c6000801f17bd) (w 0x133c1f3803501be 0xd601780910a8e 0x149c49c81610ca5 0x13406c81b707b2))) (q (q (w 0x354401a86090a8e 0xbc0aa8ab9020e 0x7c73d402f81e2 0x134000850307d6) (w 0x7e2a38035005e 0x16a429280f50acd 0xd432e801f003a 0x145a4401f8a8e)) (q (w 0x15dc2a3801b003a 0x372017c01f0afa 0x7c2be85770cba 0xf642f68432806b) (w 0x6476c801307b6 0xbc01a84db0cba 0x151c00f85770afa 0x1c841de8728803f))))) (q (q (q (q (w 0xd62dd8720805f 0x16c417c846b07c5 0x2a9c62988a6809b 0xb32048c96f041a) (w 0x6a4224844309c6 0x340858141014e 0x2b6a007c20b001e 0x80c000839b004e)) (q (w 0x193c1a08920804f 0x183c0b285e081bf 0x17f43658241094a 0x19f44dd811b132a) (w 0x25a46a887230532 0x65401385870b96 0x3a9406589bd072a 0x37c4a3872d11ca))) (q (q (w 0x2442b889a70002 0x65439683bf138a 0x270c75280cb008e 0x217c10688a703b2) (w 0x1cf2013c96f042a 0x189c4dd4047891a 0x3a9402389bd004e 0x25bc4e1872d072a)) (q (w 0x9c69b8038804f 0x25bc39683951d4a 0x255a013c0c11386 0x30c4404039867a) (w 0xd9c4b24027804e 0x11ac2c24091913a 0x274c27588d08183 0x37e4e289f710ce)))) (q (q (q (w 0x253a078c33f12dd 0x259207ac337067e 0x4644ab410b866e 0x28ac45a4119962e) (w 0x2cdc28841419426 0x1a041fe8a131562 0x15b43c841618b1a 0x5d63958cba82cb)) (q (w 0x91a0c6c5970f2d 0x31fc0d5404f809e 0x2ac433f86e902fa 0x208440788191456) (w 0x16742d2843c82fb 0x71e0a185288357 0x19fc36b8d1305d1 0x74e3a7871e839b))) (q (q (w 0x12220ebc1b510f1 0x284c26f86890b3e 0x146c44741e19456 0x1ba455187f51082) (w 0x7ac19a41ed8cfe 0x7ae2a0801f1996 0x21ac0458177108d 0x21146fa85ad0ede)) (q (w 0x222404e8a03066a 0xa5c1c9886d06ea 0x224437088711b92 0x5de010888f072a) (w 0x2a0c59e8311069d 0x1c5c2fe868b18d6 0x389451587e7110e 0x293c41b882b1062)))))))) (q (q (q (q (w 0x140c2b485770e1a 0x2f74019836700ea 0x27447485ad0002 0x21b41c583751112) (w 0x21c46e482970726 0xe5444886e10df2 0x21fc31d8541111e 0x21ac19a8885003e)) (q (w 0x161c2d2859d010a 0x52c194880302ee 0x15040f581150286 0xe54448839310da) (w 0x5de29981ac810b 0xcd40008df5018d 0x2ab40bb800b15c2 0x2ccc41e883f142e))) (q (q (w 0x21c41ba80851102 0x221437c839310da 0x223c1ca88910dc2 0x12941288446810b) (w 0x3fc3118a9f1c02 0x210c3ee852f1736 0x1d1443589e31406 0x712063c8710dc2)) (q (w 0x18ec128887f00fe 0x16b20f5c8851c02 0x21c403f88030126 0x149c5c8888683df) (w 0x7bc120832904a2 0x14ac29c887f186e 0x31c44081eb1736 0x21c41c588e90002)))) (q (q (q (w 0x280c41f87f3110a 0x21b404288830b2e 0x1b8444783750726 0x2166a083951122) (w 0x71419082af09ed 0x1d14128886b157e 0x431188731c02 0x174429787330dee)) (q (w 0x1bac0bb887f111e 0x221a063c8851122 0x418e81c10146 0x2c3328ae1066a) (w 0x21fc06388830e62 0x223c44286f902ee 0x285c55688910dd6 0x2ccc41e883f0fca))) (w 0x28e44788910b46 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,52),(1,500914421684389411279827512961182669799440),(2,8043748802220925706402),(3,126457260597391),(4,77380661380305078804144288),(5,1013416031312281672),(7,39881383678052764490052708648612855941),(9,119860593524869),(10,69521425950597087592112275),(12,119860593524871),(14,119860593524883),(15,15101255881),(18,108203214755541697383768111),(19,1148535560240545856),(20,77077876451004021784985757),(22,1966243),(23,1148548761762930849),(26,1153061708313092311),(27,17047003262),(28,117659958689817),(29,77077323026178108227592345),(30,106389641527147773028458513),(31,63144982739655387939105788379632574472),(33,940940819941250607205258559565),(34,9408852910117939150934),(35,77380144821913825104593079),(36,1148541614736023735),(38,77077323008161509956657305),(39,262464748901864310168371920935),(40,130868802688602808906743815),(43,104465886683271),(44,118210453495967),(45,106389051190797869844267039),(46,1040450275608043655),(47,62645041786264462606758299079524614192),(49,1153045214363574432),(50,4706091021635264648516825269944456),(51,206715166056521),(54,72544072545535533589348484),(55,55),(57,105559089553472),(58,1013428677172691077),(59,7969898751339229552775),(60,131954348261448),(61,32704913009175648984887211630271354934821810012176),(62,131951932645510),(63,118209782268051),(64,5172559208745083154613084496306308),(66,9445602265483015553048),(70,1148538315999994006),(72,819740898182479925),(75,110511187476613),(78,548888),(79,314474552489441284032781615133),(80,386578382959305066761281567924922548912145),(81,192333434937319992080530365933198930189267000860336152),(82,77077323008161510090875033),(85,1843241),(86,41),(88,12685009052),(89,1032507280219065597142139445308),(90,8523364146487838040226),(91,1080982120351064196),(93,515044717463179285298995593348),(96,1008927827197304988),(97,25),(98,9408924951217222058144),(100,8523359642336978264207),(101,15436791927),(102,571993587560425658023180025988),(104,314468810017930061362114166815),(107,309519165702387845640869167172),(108,66498336566222684335161447),(110,131956026753228),(111,72543814282079963702067304),(115,7969961819875954598024),(116,1085494517279514710),(117,3914940856760319666265607539228760),(118,2576175538225075449395465035399212),(119,130869245478019521155612691),(120,117660629778485),(121,8855513638850856026253),(122,12886392885),(125,1153061707440677054),(126,869295344537821319),(127,58489946718252439623320052873583788056),(128,596755108982805387624687280264),(129,314474552489441284032781590545),(133,12214829109),(137,126035128889807458127020068),(139,5192893615759762727192692924874888),(140,963870386418819095),(141,15906472125),(142,309517654397539374763851644957),(143,8855337954478413062225),(144,8043753306917111496837),(145,8855437073259546484868),(146,1080987620258488521),(147,262473514794756239832709087236),(148,77380661330763833635692744),(149,38388006967746293205286972),(150,65287897906425674170875920),(153,500914421643819640010615308132436888911916),(159,114852565098909482709590053),(160,124826276843652826478075926),(162,574473699433001609403569324165),(163,54504919637412299927881261193687015494),(166,13134644792563942072388),(167,7895918115861831000198),(168,7969961819875954598036),(169,963870386419851397),(171,972890232944042137),(172,968386633316671635),(173,8892402627247341117606),(174,9408875425917187055816),(176,8376927354313403025639790586028111),(177,1040449724912705683),(178,1062190337140148175408543801370),(181,314474553079777631738687561757),(186,1148550411231813822),(187,1693418337856053321),(189,131402243891334),(190,113945944480637461352546351),(192,131956228079773),(194,986374640124461203),(195,999920078253678749),(196,7969862720892540354693),(197,999917328266616985),(198,14093884494344469569567),(199,999851899606081560),(200,1040449724912705671),(201,8892375597402568597640),(202,7896075758891352981590),(203,487305287043602413890328299680920874065986),(204,117654791307337),(206,4686036005155767042136),(207,8892402629996791210129),(209,487305453460810353680756729324555335295036),(210,70126220946838673564442760),(212,544759509646406076895413289100),(213,123315119551120690450546719),(214,1693418337856061513),(215,314474552489441279634735104029),(216,140202162643145),(217,562195321675817293192200774836860364439592),(218,65),(219,131951194325124),(224,13134590746619634556964),(225,10201563189),(227,999917328065290387),(228,117661166673945),(229,127008022913159),(230,7748766898952993365385630368718931),(231,932334193576419462),(232,140200686117036),(233,38387896287281850947977286),(234,1245308),(235,12886147096),(237,3925101313739088712783034078501311690052042784),(238,54504919637412299927809197002109534257),(240,1022576860456646809116331335750),(246,3083240730681024181836703462637592),(247,35727079628952536194357943381085175832),(250,7261734054629726861080875672330310),(256,42207329693053095605569389984391594016),(273,1612345298226036774),(274,66498889973052344076763197),(276,9371806280889344049310),(277,9445602264932789985425),(285,38388006927205648610959430),(287,11544076420),(289,85772108734599),(291,262460819745340580137078677510),(293,115457101809206639326847023),(300,127558852305022),(302,1035927981128999046),(303,1035927981531652230),(310,1040455223679312073),(311,124825944748215754623172658),(319,309519165776233357734404456468),(320,1751958533056086060),(322,127556302217379),(324,14020088513049668321325),(327,13577884560991651110985),(328,1711436585126076507),(330,102266259734690),(332,824242854582845526),(335,7121222419309793493125),(351,86441664311034065799340054),(353,108203214755541699262930991),(356,122060220588185),(357,8855301951524280041616),(360,7084410014100092149918),(379,972895727079465095),(380,9408852905719489896601),(390,869295344537821337),(410,1843368),(426,108203030288100962368938063),(430,1693418338661474392),(432,7969961814378463568007),(455,1376296),(459,869299742987010207),(466,1148522920622260386),(468,8052963399303364421297108674666500),(469,1144019320927789214),(474,1144037465621373086),(476,8376907544552654404374835960995895),(480,972869339471618183),(489,3969998171224803875597914686913573309043097604),(490,453124441942654536740139368535),(492,887298196832829572),(493,896305396087570564),(497,77077323035185857238147225),(503,112163609419908),(506,9408924968812025708745),(512,532363184033769196465056374879),(513,569517707998534876020811677844),(515,8377209640308586640280944152084567),(517,1085494517682479270),(522,7646782895129944039941534063804445),(524,126457259982953),(525,1035941177416278150),(526,1035945575865442438),(532,15436054633),(542,15053020595190753755202),(544,923326993851793540),(550,1035937877672665142),(551,38387564200847579227545673),(552,1148550411634614491),(560,703177750449056501326776868884),(562,1080973872335757342),(563,126035128835749417312296977),(566,9445818464106941358256),(569,130305551278212),(578,2150170653798176453410861072367660),(581,4237314471934693842528054887920280583996391470),(583,124826276857160326758129737),(588,972865490979594376),(593,17614238573113873849913672600012554271),(596,15435898921),(598,534855082711522775972787028022),(603,106390084249003342296252433),(608,2271892346101135253292025345753104),(613,8265109703064537825376),(619,1148541614534877319),(626,35667149038299738041212945),(629,4169432588351757869073),(637,990910675546087557),(639,9445746396066468855967),(651,12618126937555850543126),(653,14093884498193834369086),(682,1013428676904329349),(686,106115154411670),(687,77077913376038258994585776),(688,8377088290749750493726729583648841),(689,968384431541919879),(700,77379554476576516559077533),(714,106389051208812818512216095),(778,8855513643798457016494),(782,1013428126947205273),(812,7181353014),(822,309519165997544756919495245870),(827,16108069068),(829,9445818456959042035872),(840,311994441502579288907440308268),(845,631422266376334270451305169053),(846,1148545463832207567),(850,1144045712428351662),(879,15385134061506068627506),(895,15495837029652341907482),(927,1823994134176776196),(930,314474553264218049226603929629),(932,226507315019864),(933,14499618272979467206722),(934,8855446083207178076304),(937,3547409),(943,869283245211238424),(949,3547421),(951,3547423),(957,3350823),(958,14942340130748496445506),(959,1783483730447679532),(960,1819512527466643500),(961,1842030525603495980),(971,14093884494344268242975),(973,3252549),(977,123708212748441),(982,3514697),(985,14610298737421724516418),(986,80273342496868),(987,900800198816596040),(988,864771401797632064),(989,80273342496892),(990,1143994578694602878),(991,1040453574210543817),(992,711649014467035166),(996,963850593599782998),(1000,1711489362825150524),(1001,819735405523927094),(1006,3514721),(1007,1035908187637710950),(1010,3416421),(1011,3449189),(1012,3481957),(1015,3121511),(1017,3449191),(1020,1148550411701723343),(1031,3481969),(1033,15237560108916392214578),(1034,1008886589873487968),(1038,35667481129229362179473425),(1039,118209782243481),(1043,309516445471746786130017886225),(1053,463922444504735766),(1061,968374535534575763),(1063,7084373967159050666048),(1079,1022571721747150195846537592854),(1085,37783285803520846971207748),(1086,544758906032064509170951454852),(1098,114861087508177387602190381),(1099,1148541615004549255),(1100,55313042283370591749333065),(1104,4353940561485969825824),(1105,11879620740),(1115,10939973686),(1130,14093884498193632993367),(1131,1148550411030372535),(1136,139650191573017),(1139,262470492037476336092465086468),(1141,1148518521837469846),(1153,7969898772232433369169),(1154,1693418338661367881),(1160,123705326903431),(1163,35667149038298639536619552),(1165,103366958002694580072947734),(1173,1144046260170244201),(1192,1491011),(1200,1148524020670759074),(1204,8265145769249180598430),(1212,9445602257235269116061),(1221,4706053878899433496267874852995204),(1224,1013416029299310728),(1225,131953610006582),(1226,1148524020133838998),(1227,139651399532649),(1228,13422698601),(1229,108203214796074095909396553),(1230,109963377451062),(1231,711652310518341665),(1232,16107143273),(1233,309516445471746786130017902621),(1234,16108011625),(1240,106389641527148872808988745),(1248,574473699433001609407595872390),(1255,869298643609600157),(1260,9445818464106941382860),(1261,1148518521837502626),(1265,77378373722804218773110941),(1270,1711437685778645084),(1278,103366958043230825345597513),(1279,1008923976489705526),(1280,1080990366620786742),(1281,14093884498194169839678),(1283,77378373745326065200660625),(1285,14093884498194169970750),(1289,3383639),(1291,3416445),(1292,972878135094837383),(1296,113945095817806883876028424),(1300,140202162249881),(1301,3383679),(1309,7969862721992052097160),(1310,108203214782563847118823494),(1313,7084252354570109820981),(1314,869283249036984350),(1315,65287639638491247896166430),(1321,119307280056392),(1323,13577312605488175251504),(1324,977365238222078024),(1325,118207768846472),(1328,140200014766233),(1331,1040450275608436886),(1332,123709487833241),(1333,972895730300821651),(1334,7933005284632488460420),(1335,126458870440032),(1336,869283249036443676),(1344,118761685434439),(1345,262470492037476332793191841836),(1349,140200686051478),(1350,123160135065756),(1355,8560262140434176327816),(1357,972890232944042131),(1358,83570467872792),(1359,131951596740632),(1364,725165861937872960),(1366,3449209),(1368,3383655),(1371,9371806280889343991966),(1372,10939588632),(1381,72846340961476933524832328),(1382,3121529),(1383,14020097521897922011165),(1386,7969714102104837128325),(1387,131956832010345),(1389,1376309),(1392,14020088513050473963580),(1393,11990861078954968186946),(1399,8892344059559316570269),(1400,1080963974516547638),(1402,9445818464106941382829),(1403,9408924967160811716770),(1411,812122821762973238486863757380),(1414,900799097895395409),(1415,126456051867702),(1417,114912388489348),(1421,72846304040972138493051015),(1423,77077913376038257987813548),(1424,100615985537171),(1426,8523260544995784310824),(1427,13208332683068834390054),(1429,309521885637935051961304080413),(1430,14020088513050473963612),(1431,14020088513050473570349),(1432,4686036001856426803260),(1433,14093884498192089202719),(1436,1144031963700273247),(1437,812122821762932697843544301585),(1439,17047142519),(1440,66497856833787026402869393),(1442,77380661164105355031191705),(1443,1607853794636169276),(1446,972895730301067411),(1451,13356163207),(1452,77380144799411771899838671),(1453,314470321470415540720478142508),(1458,1720444885033402462),(1459,13422788713),(1461,9445746394416463552672),(1462,703177750965524787600768081940),(1466,77380144799408473029337248),(1469,7969898751339095335045),(1471,206716709699672),(1475,4612154443372075573308),(1477,1080973873946370102),(1478,869283249036984348),(1484,140200686051494),(1485,4686036001856561020990),(1493,886400735498763035596462563366),(1498,100609542119447),(1500,140202632265839),(1503,16107765865),(1505,869299739899117598),(1511,309516445471746786130487664669),(1512,14362787959),(1514,106389641527147773028835360),(1515,1148550411701772486),(1517,792726454290980997),(1518,792726454291046533),(1519,12215058485),(1520,14020097521898996146236),(1521,6936696433977169444957),(1522,1148536115432972441),(1523,1711436584052031547),(1525,8560262142083443261573),(1528,122060220735638),(1529,1711436584051941421),(1531,8228216236355917185054),(1532,108203214755541699262603271),(1533,108203214755541699464142895),(1536,13134568226422474448964),(1540,7969961814378463568008),(1541,8228216230858358964254),(1546,108312969494662),(1548,4543551936503117296362551769636902),(1549,9408879932265995960510),(1551,711654512695975969),(1553,14093884496543895789647),(1555,106389641527148872540086289),(1556,77378373722796522057474193),(1557,117661166739545),(1563,972895730502393991),(1567,127008492937417),(1573,8228216240753963761694),(1574,111225787599528250737033264),(1575,1148539964663324862),(1577,37783285762986249623412753),(1578,106389051217824415410806801),(1579,38388006927205649281957919),(1581,107598382910851810973065293),(1584,9445881515601102094542),(1586,8486213912474090856478),(1587,14093884498194169970782),(1588,131957436235919),(1589,107599010100150317097787465),(1595,1148538315999994054),(1598,990910678767476869),(1606,972865490711019653),(1609,972865490711134355),(1610,999917878961954969),(1612,725165861937610782),(1614,309516445471746786130017910813),(1615,7969961814378463568020),(1617,38388006895680449608409117),(1618,8486470657789723353222),(1619,1153061708514517214),(1620,8486475169636828758150),(1628,9408924951216752156825),(1634,8154032906458754646076),(1637,118761685901462),(1638,972883632921452694),(1641,1148544913069760719),(1645,7969961814377993674887),(1646,122060287959175),(1647,118761685573767),(1655,77379554490087314971697305),(1660,106389051208817217095589917),(1661,69521425955105635424600198),(1664,972861642218995845),(1668,72846340934460285912645768),(1672,562189010621740356531403943064112462348310),(1675,9445746381771072995481),(1677,9371954918371362455710),(1679,115457101809203891151839319),(1681,118209782268057),(1682,122060220711065),(1688,1008926177124515936),(1695,106390084249003342296588320),(1698,77379554481079565961142425),(1700,120960775921797),(1704,120959769190533),(1709,972878135564640403),(1713,972865490711109768),(1716,963883583378350217),(1720,871543943390394558302225358921),(1722,972895727750684819),(1724,1013416029299212421),(1726,812122821726039217393512292420),(1734,562176879610988390351344598577665159127110),(1737,1711437685778645052),(1738,7221112276277194897570290918531170),(1742,8264848494286016135264),(1743,111225344855152481960271920),(1745,7969714099905612619911),(1747,999917328065290399),(1748,812120101089506725772176728089),(1750,1711436585125765173),(1751,14093884498193834369118),(1752,113945870734198511432958029),(1753,716156463525953590),(1755,32702415023542671729334191421990178057594792714284),(1756,7637744768020833730696),(1757,1013398437112578076),(1764,869299743725289634),(1768,8117414157133615865989),(1770,7748791630851748451635522859499567),(1771,684627416702812213),(1772,10884056434532395089986),(1773,99135754550050072937701446),(1775,8302007711304795758740),(1778,140200484135007),(1782,7121298999746992775313),(1783,106390158108042179712901137),(1785,9445746397716005118153),(1788,896316942033502340),(1789,107598382910851810972835861),(1792,126454038601752),(1797,2194621922286481955280034744208846636962962954947270082583),(1799,547227834528895546174341185669),(1800,15436677225),(1801,131956428578912),(1805,5792966772361092276360),(1807,121509860581509),(1812,1022608294040697893208715878422),(1820,103367843581520306378563606),(1821,1720514703551979614),(1822,100065759109144),(1824,1008890439170834528),(1826,123157516910645),(1827,869295344940499094),(1828,131953610063925),(1829,1148518521434792089),(1834,105565330604085),(1837,123158724812887),(1839,123155503644725),(1840,77380144857966263972503728),(1841,109961364054103),(1852,9371657643955940237345),(1853,819735405523927093),(1855,7969862735186594308232),(1857,1080990364607520792),(1858,126456722956352),(1859,109964048539712),(1860,1035937878343753792),(1862,1035937875659399192),(1863,131954281095232),(1865,4685936913317500280854),(1867,1085487370991116421),(1868,109964048269365),(1869,4685981958111478079561),(1872,1040449724912951449),(1873,123709958054086),(1878,77380144848943670346965168),(1881,7932987261437885997188),(1882,594280740356652543635903479840),(1885,77379554359468629844836509),(1887,103367843513966311968006217),(1893,1573027),(1894,8486515704233505390726),(1897,1035942826683719814),(1899,1376419)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2518449 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9041948a810c21 0x20fc56d87f303de 0x220c2cb8a030002 0x21fc00f8543186e) (w 0x28c70086e11102 0x37241db83bb077a 0x2141ba839110e2 0x22441c9886d111e)) (q (w 0x221444385fd072a 0x165c29c8b9a818f 0x1f946ca8334838b 0x19940f6883d0482) (w 0x1cc444686510a36 0x31c20f81c51106 0xeec4438e010bfa 0x223c442808506ea))) (q (q (w 0xe54448839310da 0x1d433b82b6818f 0x1b411e8bdd17b6 0xcd42a0825100fe) (w 0x18ec0e288830e62 0x10ca03ac88f110a 0xca4324815b0d72 0x299c05a840d0e66)) (q (w 0x1d443f801f0a86 0xef40518881018e 0xdd404283b70776 0x22444388dc90722) (w 0x1d61c9886d072a 0x16c251408583ae 0x36b43c0405b83b6 0x2d60f3885e8147)))) (q (q (q (w 0xe3a063ce970869 0x2ae447f415b84f6 0x33407481b683b7 0x3a6586811e819b) (w 0x2e6a08fc2151b45 0x4aa0f5c52f0b1e 0x80c03b41ed8b46 0x20e041838e80ef)) (q (w 0x33a0f7c597035d 0xc0414f80e5092e 0x22604482150506 0x33e2c084d51a89) (w 0x7ce1b385710e1d 0x25543718c5312c9 0x25744ac889d10aa 0x149c4ca8a6d089a))) (q (q (w 0x76c256813b19be 0x13944aa41f782aa 0x207c25641fb889a 0x2cfc0fd41ff8fa6) (w 0x29b44ac88bd10aa 0x33742938df90b0e 0x5c408f821903ee 0x5c09d805d199a)) (q (w 0x47e0738a5b03fe 0x47a0fbcc551091 0x9dc1c741fb80de 0x82e2a581fa840f) (w 0x152c28281630199 0x58e0378958819b 0x1cb43498723072a 0x170c2de8d30843b))))) (q (q (q (q (w 0x2962a480a4844f 0x220a118c54d0aa9 0x78e4cf88c903c6 0x7c60f881e91125) (w 0x86401d84ff0755 0xa1201dc5770a9e 0x3b5c0ed8ecb0c96 0x8ce06183d9036e)) (q (w 0x49211ac64f071d 0x16c4022412589b6 0x89e2d98226808b 0x482122c62506a9) (w 0x15345b541118222 0x9562e087be8243 0x5da026c5490099 0x7c76641778dca))) (q (q (w 0x96e1088c2884af 0x1a42125c6eb0495 0x3404442658cb6 0x99e1e888e68113) (w 0x582134c0a71c1d 0x258439241618dde 0x9ee370841484ef 0x7820fac6cd03e9)) (q (w 0x18b41ea41e187fa 0x77633581dc850b 0x68a0d9c6ef0365 0xbec1c741a38dd2) (w 0xa2e17e838e850f 0xe3a146c2ff071d 0xbc41c7423d847a 0xa76182838e8527)))) (q (q (q (w 0xe3a14fc307071d 0x19341c742a18c96 0xa9e184838e8547 0xe3a154c2f3071d) (w 0x2641c74095812a 0x26e04d838e8133 0xe3a047c08f071d 0x21c1c7408b8116)) (q (w 0x926124838e810f 0xe3a126c24d071d 0x9441c7425384a6 0x24e049838e84a3) (w 0xe3a135c26b071d 0x9cc1c7424f849e 0x9c6138838e84e7 0xe3a13cc279071d))) (q (q (w 0x98412e427584ea 0x98614f827884bb 0xabe2a5809b086d 0xade4a7824f0f71) (w 0xae604d8235086d 0x8bc0ed82a104e5 0xae20edc155045a 0x6dc2a880010682)) (q (w 0x11a116c3db0466 0xcfc3dc4047872a 0x2c9c1208b99045f 0x2ac43048ca50f92) (w 0x1b8c31886f71032 0x205411687b70a72 0x1bda15dc0011cf6 0xdca15ec4bb1442)))))) (q (q (q (q (q (w 0x1cc41e683cb06a2 0x1f7a160c7a30432 0xf6c0db82bb17ae 0x1c5420087c8858b) (w 0xf6c30b867d11aa 0x1f22163c7bb0df2 0xcdc3e98899194a 0x17443ef82bb0f7a)) (q (w 0xaee3da841f0f76 0x6b440c8a2b058d 0xa8416287bd0dc2 0x17443da81b70576) (w 0xa7c0ed41ad8a72 0x154415c41db9d96 0x6dc14f822e8573 0xe5462b87bc845f))) (q (q (w 0xdd43dd83370fa6 0x1f041c98e7a8577 0x3a8a15dc5330576 0x187419183ab008a) (w 0xf2c15d87c9095a 0x1ee410c87310582 0x20542a7822f067e 0xae43db863b035a)) (q (w 0x1ed40ed83db0882 0x41a08233036e 0x9641ed8616808b 0x6b63de81b70d26) (w 0x273a117c2510655 0x22dc19583c30492 0x8ce19181490726 0x6b60db82a10359)))) (q (q (q (w 0x375a12cc29f0795 0xaee00082b9808a 0xaea160c3f70365 0xb1e01882c580fe) (w 0x25f2162c08f0589 0xa9c11042cd867e 0x34240b98e1f026a 0x15446a8809704f2)) (q (w 0xb32110c26107d6 0xc6018800104c2 0x30c447809b04f1 0x2d9c018823f051a) (w 0xc64ee863d1342 0x754153c09b040d 0x277431e8b670062 0x75626d81a48063))) (q (q (w 0x81c196823d1b91 0x14a42178524859f 0xb563448a3c85a7 0xa3614682a90529) (w 0x51216bc4ab0b29 0x10e20a2c00d0aa2 0x2e6216cc09b046a 0x14c07042db84a2)) (q (w 0x19ac6cf405381ca 0x1f3c3c2857505de 0x2382140c7830502 0xa6c14042e18e5e) (w 0x117435b8da91676 0x27b46c985730962 0xe0471c866d0916 0x123c3d6880f0d0e))))) (q (q (q (q (w 0x5045cd8a171426 0x206c40c88231042 0x22f45c589050b46 0x25544b2895f12c6) (w 0x17441d782e1067a 0x2f4401c89510e62 0x89201cc1c90232 0x466086857f0a9e)) (q (w 0x86408c8af11b25 0x2e2c033881b142e 0x2594397896712aa 0x15b433641198e62) (w 0x22740488d930e1a 0xe043428a170232 0x2e6c0ce881b070e 0x1be400085a300ce))) (q (q (w 0x258c45e8b8b0a66 0x25544b2896710ee 0x254401c806f12ae 0x122a01cc72f0e62) (w 0xe0432d8685142e 0x67440d856d0ae6 0x19044828b311736 0x324a08cc5a30a66)) (q (w 0x35e20a0c12f0a56 0x4e415d41c9811e 0xaea14dcd6302e2 0xaea170c29b1222) (w 0xea202bc29b00ae 0xcc3d188a50a66 0x1dfc02b80211af2 0x168c599879706ea)))) (q (q (q (w 0xce10c854f1ab6 0x356c17080ab0391 0xe601c82190a9e 0x94419581151c51) (w 0x233a170c819110e 0xb965998a0b18ca 0x190422782e100cd 0x21b443f80750b46)) (q (w 0xd041a18bdf10f2 0xcc2170ce63067e 0xba61288e29022a 0x33341ab81191139) (w 0xe410c854f078e 0x4540dd88a112b2 0xb840aa809d0dc2 0x2ccc1ba85a30496))) (q (q (w 0x28ac19b850512ca 0xe632080671032 0xfc1b380710501 0x2a0c6c987090086) (w 0x19041a0833f0cda 0x38e201fc6f9165e 0xea401f894f0072 0x1be41258b2f0efe)) (q (w 0x1e5c71d82e912ca 0x123c3d687dd101e 0x208450b8a131456 0x19c40d88191046) (w 0x1b8438885330c82 0xcfc1708155013a 0xe62d18341066e 0x1c637082e90e91))))))) (q (q (q (q (q (q (w 0x50408cc0830575 0x5060e482190536 0x2efc038852b1cb6 0x168c01c895512da) (w 0xcdc19f82e10d4e 0x46414d40398682 0x7242a78d5b0233 0x1c459c88c9148a)) (q (w 0x231445f88bd0a66 0xcdc1a0803908ca 0x14143538711067e 0xcc4e5403985c2) (w 0x6ec37f88a10ada 0xea401f8e39037a 0xe0459789750efe 0x203c4ae837d070e))) (q (q (w 0x28ac24787ad0fba 0x1be45cd8a171426 0x208c4108aad066e 0x168c299881b1032) (w 0x26b44f0806713ce 0x1b8401c8ad71196 0xb840aa809d0d4e 0x67422789b48067)) (q (w 0x25b201cc62d0cfe 0x396c055833f0282 0xfe01c852b0a66 0x21bc3098bb505c9) (w 0x19c40c8ab11456 0x2344462853307ee 0x1a9c370803f0b46 0x18b433f860905c2)))) (q (q (q (w 0xcdc45e403f8066 0xcdc4aa40ab807e 0x168c01c85330283 0xce019803f0156) (w 0x32a201cc2510659 0x4f401fc32b19be 0x6ee0478d008157 0x21401c41bd827a)) (q (w 0x94403f806d037a 0x7fa125c52b0d4e 0x8640e4805d1aea 0x1cc125887712b2) (w 0x14ac19f83370682 0x7ea125c5390a7e 0x52c19542818106 0x6544ab42e1849e))) (q (q (w 0xb9619f833712de 0xaea039c07312d9 0x4f472242eb820e 0x1594280884a85db) (w 0xb4c40a8527000a 0x23dc1f583e71d66 0x387c63e42d3986e 0x31dc2bd808085df)) (q (w 0x5ca040c1b105de 0xbce19f82f19552 0xbd61a0810d0136 0x14ac06188830002) (w 0x3de0c180f685f7 0x4f460d818705a1 0x15ec04685bb043a 0xbc2046ca2902ba))))) (q (q (q (q (w 0x9740c1c08f0672 0x334c64a84cb12b2 0x23469885c11996 0x60a046c10d19be) (w 0x32542658959031e 0x26e408685c11996 0xd0415041879106 0x57434980010c32)) (q (w 0x26e404681871a62 0xa34362408d9106 0x1740d682a101ee 0xbca07bc7110d26) (w 0x2b407b841b0106 0x132c2398b130a4e 0x160c08880010a06 0x23dc046843f0886))) (q (q (w 0x23644189b9021a 0x92c201833f1551 0x110c08880010996 0x2744086852b087e) (w 0x3de4d48e5b1372 0x2344e8824b0001 0x396c4dc852b1352 0x25620c3c0c305f6)) (q (w 0x332c64a84cb0306 0x61c0ae8d310b82 0x14ac04680f7021a 0x220c17d8e5b1372) (w 0x24fa046c0ad0186 0x30544e040f7867e 0xb6c030826b025e 0xe5404d832d1516)))) (q (q (q (w 0x4e4127899480c3 0xcdc03089588273 0x4bc72240618002 0x1ca20aec10702de) (w 0xa0c21d84350c2a 0x11dc4b480b909d2 0xfac0208215151a 0x390415d81731aa2)) (q (w 0x25641ca8e7f0272 0x26c030815d066e 0xe5472240418002 0x56c11f82ad078a) (w 0x1cb414f8235028a 0x396c04d8041043a 0x4046852b1372 0x18607b8971015a))) (q (q (w 0x3912046ccdf04bd 0x29ac665841b05b6 0x23c04184cb0576 0x4056852b0136) (w 0x2e603080f712e2 0x57672082ed02dd 0x25c44ac81bd023d 0x403080b9066e)) (q (w 0x18629580ad01ee 0x196151840d00c9 0x2cb205cc0c10869 0x206450b8ab103ea) (w 0x397a060c62d1036 0xcba030c00100c2 0xe040274183816e 0x1834307851b1baa)))))) (q (q (q (q (q (w 0x19fc3f8880b107a 0x9fa0c3c6f90dd2 0x1b7a0c7c317062a 0x36bc0e9883d0a0e) (w 0x6b62fe86f90dd2 0x2ac451581cd1025 0x109435841bd8dd2 0x18a43f18809029a)) (q (w 0x20c52341cd8cca 0xb4c06c850283a7 0x346c20689cb081e 0x220c0c584090406) (w 0x14ac03089710186 0x3647208c9e81b3 0x30c441852b081e 0x30c441813d0a4e))) (q (q (w 0x336c0fd40d98a56 0x13ec1f7418b801a 0x5441da8d1b0a06 0x332c0c58e4102de) (w 0x14ac09e80d90592 0x25c4061888300c2 0x36006828081b3 0x36600080d91c89)) (q (w 0x396c00083410135 0x30c44180d91372 0x29bc128826083eb 0x2724311863d1c26) (w 0xa1c167823e83f7 0xa8c1288279040e 0x81c143823e843b 0xc6c0c7425d84f2)))) (q (q (q (w 0x5ba0d6c1ad0256 0x9844c5824f1c82 0x97e4e88235028a 0x23dc10e89cb035a) (w 0x168c4e489d30002 0x27542958e7f1192 0x7d4037895900c2 0x220c06c89b91cb6)) (q (w 0x41a089710186 0xa6a06cc001067e 0x15417b41ad991a 0x7d612882c480ab) (w 0x5b40b880831b39 0x90411189c884d7 0x23241c981350656 0x10f43bd82c10b46))) (q (q (w 0x26241fb8ebf0476 0x7845588a13139a 0x274c37286f71032 0xc8c07b897101b2) (w 0x36bc12f422382c6 0x26c73f88c90b46 0x58c11189a914a6 0x2064515860911ee)) (q (w 0x14144e986e50dee 0xd0407b897101b2 0x88e3048a6f0002 0x23242d181fb00e1) (w 0x88c4e580d9026a 0x168c311807083f7 0xe4c14388c904f2 0x23dc0fd832b1c8e))))) (q (q (q (q (w 0x25c44e5825101b2 0x1c61118001067e 0x23c15d812f0661 0x272c12880710106) (w 0x1c60b180ad0446 0x9e20fdc09502d1 0x25c2111c2510542 0xbd402040f781ee)) (q (w 0x222020c0010aa2 0x5144c540898152 0x1544020816f046a 0x4e472088f70136) (w 0x25641a082da8083 0x403889d500de 0x1c45cc89d48153 0x19ac6ed870884bf))) (q (q (w 0x90412f816284ff 0x26a4020816284bf 0x2a403889d50a0a 0x36460c4041815a) (w 0x104318825f0dca 0x2a2a020c0a91396 0x9441984071825e 0x10602080f68153)) (q (w 0xcc2056c33f12e1 0xb0c24240f7849e 0x2d6c38b8a3d18ce 0x58e37c86e90bfa) (w 0x8de33882370c05 0x97e1b28671168e 0x2562140c4911d59 0x472f806f17ca)))) (q (q (q (w 0x9d611e827480df 0x3a1414f809315ee 0xb0e31184a91c22 0x8d457b829f04e9) (w 0xe5417042758126 0x8d41278260858b 0xab411f42cf810e 0xb4e124832c85a3)) (q (w 0x1482178c5af16b1 0x135c67d42818502 0xe6c04442f38b62 0x37427380fb04ee) (w 0x152417c804d0246 0x1362d8802d014a 0x3a8c393849b05e5 0x15a052c5b10a82))) (q (q (w 0x153c10c81c900e2 0x8641e64057872a 0x7400c82b881f7 0xdcc01d80090026) (w 0x3ec68b867b06a2 0x410c81db168a 0xaea004c29f0a9e 0x4e00e80190026)) (q (w 0xa7c2af846d0992 0x6634984510542 0x7626a86750d8d 0x4a01dc54f19dd) (w 0x15dc00941db8cf6 0xec33d85f50992 0x46201dc54f0432 0x153c10c8d5b0392)))))))) (q (q (q (q (q (q (q (w 0x2dd403181da8233 0x16dc00940638a82 0x33c00941db89fe 0x33e10c8b750af2) (w 0x4641398ab71a2d 0x76c150829f01f6 0x8642a7803b0cf6 0x17d42bb81248077)) (q (w 0x4a0edc54d0bf2 0x4840ed85b50b56 0x38c07980da8243 0x19f46348a5705be) (w 0x20c04782b881b7 0xaac158815a8107 0x3ce1a181d681c7 0x26e20ebc28f135d))) (q (q (w 0x156c13741db8082 0x9de1208baa84df 0x6c00880170575 0x166c2d081968023) (w 0x6e0ef8916802f 0xe5402382d3139d 0xa3e396887710d6 0xa1c14981d11d75)) (q (w 0x8b2155c72f168a 0x152c5bd8d630ac6 0x26c5bd829a845b 0x11214dc553041e) (w 0x15cc13342b18262 0x8b2179c2450df6 0x37b2116c09b041a 0x1b9c4ae42f5853a)))) (q (q (q (w 0x19940f942f78dc6 0x86408b810085f3 0x40611a809b0aa6 0x31dc12a8a9701b9) (w 0x1034151809b0a96 0x20c146822281bb 0xcc4196812f073e 0x16c4653411784a2)) (q (w 0x1a7400942558e56 0xd6349872d006a 0x1cbc00c80dd0099 0x2234320887e8033) (w 0xaa41268278809b 0x11b401a40dd8542 0xa7c39686930542 0xa362c88c26806b))) (q (q (w 0x2f52154cd3f00b5 0xe544be42fb8ade 0xd6c5f342fd92ca 0xc0607a800085ff) (w 0x29b2181c1b118c1 0x1514055430594b6 0xb2406188788157 0x3ad2061c1b50602)) (q (w 0x4f402a817103b2 0x15643c8ca50a8a 0x2fdc02a81e51d69 0x6d44b880c30b0e) (w 0x3ca02ac3010e22 0xc1429340c38592 0x150c09e809b012e 0x15400080f3036b))))) (q (q (q (q (w 0x3952016c02d0602 0x135c19f8879194a 0x15601680010a82 0x1514692800d0835) (w 0xc1602a8bdf03cb 0x4c4041802f02e5 0x34292849b039e 0x4443b85451a4a)) (q (w 0x73e02a8305066e 0x8dc4cd8dad1b6d 0x22142fe8665189a 0x12e404e856f0ad6) (w 0x22c06d8728860b 0x179401e81d9108e 0x6dc6d3886d060a 0xb141ca80150836))) (q (q (w 0x223c28283230cb2 0x206c50b87e500aa 0x208c3ee88191562 0x1b8c37b8821101e) (w 0x220c25c8ad7110e 0x73c164887f111a 0x22c0538db8802b 0x77c423886b053a)) (q (w 0xc142f2803d03b2 0x71c6d381b710da 0x220c25c8015189e 0xc8c32c82c5072a) (w 0x223c446887f0a0a 0x206c50b87e500aa 0x208c3ee88191562 0x1b8c37b8821101e)))) (q (q (q (w 0x2b5c0e782c9110e 0x5439780a4802b 0x402a81cf072a 0x9c200ac0010686) (w 0x7cc44e403d847e 0x4443b822d15e2 0x7c016833700ab 0xbdc37b881b142e)) (q (w 0x29600a810b0686 0x391405283371401 0x3a0a052c015003e 0x28a45ef40db8686) (w 0x1bdc0608884836f 0x221c43586e30ae2 0x14841f881c30686 0x1e41648e5f072a))) (q (q (w 0xbbc00f802d083e 0x6c45f880a5016e 0xb2406d80150a86 0x50200ac001014a) (w 0x14f429c887f194a 0x29600a852b19ba 0xcfc039872f0251 0x5405280610a56)) (q (w 0x1cdc18140618002 0x28f2052c061003e 0x25744ad80550fde 0x19f419b810b05ee) (w 0x1140878173005e 0x3374292809b0262 0x14f4295852107e2 0x29400a801f01b2)))))) (q (q (q (q (q (w 0x14f471e89a500c2 0x54030801f01b2 0x2ac45dc8a3c805f 0x221433281f31056) (w 0xbbc04286e310d6 0x3a0c446888f110e 0x149401782c9016e 0x6c4295852107e2)) (q (w 0x18400f80d90a7a 0x50200ac001002a 0x472017c0d90a72 0x2594578889d0122) (w 0x62461f80e9066e 0x23c0b9821503b2 0x151400a8123021e 0x174091808f02ba))) (q (q (w 0x2f7c07a80150a8a 0xbe00a8c3f005e 0xbc00a801901e9 0xb6c061801997be) (w 0x560008019002a 0x2045368a9b0009 0x440d8854305de 0xa7c5a28bde8033)) (q (w 0xbe00880150e5a 0x25410a80890175 0x21540038ed3087e 0x1514692800d03ca) (w 0x255444e8bdf18a6 0xbc0858af705ee 0x6dc19b8011002a 0x29b40988bde800f)))) (q (q (q (w 0x2fc4290808d04ea 0x1bc14180070a86 0x4400a80f515ee 0x5401a80f4800f) (w 0x1e0008007005f 0x380202ac33f1d11 0xb0c15c81310686 0x150c5f88cdd011a)) (q (w 0xebc57b82831c22 0x4400380150602 0x2672003c02f0002 0x1c000402f866e) (w 0xd0c46b8878800f 0x1c1648015067e 0x1cac09440078002 0x1c2a0801f04aa))) (q (q (w 0x1e0008341002a 0x5cc00ac10f0089 0xb6c055404594b6 0xd0c447897d05fa) (w 0x2aa02ec323067e 0x42a030c13d045e 0x176000841f00ba 0x333408881310571)) (q (w 0x17042c38c9d113a 0x1c2d889590b76 0x44408f40818a8a 0x77c42a889d012a) (w 0x1514006808103ce 0x302c5c588770a72 0x17042d8871112b2 0x17420f80070b76))))) (q (q (q (q (w 0x444158408181ea 0x112044c545199a 0x15140ec8c1f012a 0xd0c19b8080808b) (w 0x11464e889c8103 0x21dc2a2800d168a 0x16c44ac85c50b0e 0x14e41a18011000e)) (q (w 0x1c2d88959089a 0x1cb414f805d083e 0x20607a8081006a 0x1be00385b100dd) (w 0x1b2040c3370101 0x4f412881bb00fe 0x16c4079802d0a8a 0x4fc301402d800e))) (q (q (w 0x1f5c036c7e5142e 0x22842f186cd0d9e 0x23633284b90a72 0x6a44e7824900fd) (w 0x79c42380af05ea 0x234008886d03b2 0x161c0c0807d110a 0x17042dd80130b8a)) (q (w 0x13444682c5000e 0x174016839500c2 0x21aa03fc41f0102 0x21b4026807f1346) (w 0x14e4016839500c2 0x107c00385c50b0e 0x3292030c08100ba 0x1fe2a2818b05b6)))) (q (q (q (w 0x16c40308883005a 0xb6040841f000e 0x1f4281851d065d 0xd0c01640618302) (w 0x43450c8ca8805b 0x3cc2a2813d022e 0x45c652407d8022 0x107c03e408d8022)) (q (w 0x268a03ec02d0102 0xcfc054889f1d12 0x107c00385870296 0x1f429c808100ba) (w 0x1f404680f280fb 0x1f60168081083e 0x1c4403e833f17ed 0x1c2d880ad000e))) (q (q (w 0xa3c7468c9c80fb 0x76429c83430022 0xd404680c500de 0xb403e82c5053e) (w 0x1c2c380810646 0xd04000805d083e 0x78c43c402d8002 0x3d40da896c806b)) (q (w 0x44016833f01e6 0x1be0ab89b480bb 0x1f611a809b0325 0x25c6a8851f0171) (w 0xf9c04d820b0103 0x223c2a2806f136a 0x17042dd80130b62 0x502037c02d000e))))))) (q (q (q (q (q (q (w 0xae203fc02d00fe 0xf9c04d8a5b0102 0x1514006808900fe 0x17042dd80130b62) (w 0x2db4133407f800e 0x53430182d7063e 0x20d43b587e70fba 0x17f40f988371062)) (q (w 0x19444388850cca 0x8404983670ae2 0xe54030818310d6 0x1e42298bdf058a) (w 0x150c2e2886d1112 0x1bc03f887f07ce 0x16ec009802d00ba 0x2a7c00880070b82))) (q (q (w 0x502030c05d00fe 0x1514006807d011a 0x1c2e085bb0026 0x31471e4065805a) (w 0x10cc04c8019043e 0x150c1f384d10326 0xa7c032887f046a 0x17142d8805d00c2)) (q (w 0x1c2e085bb0026 0xd7c521405d805a 0x1761a0805c80c3 0x7c444f81df117d) (w 0x312c0f4896c80cb 0x150c0ab803480df 0x11201ac06500de 0x1be2a2800d0112)))) (q (q (q (w 0x26426980190869 0x150c1f3884710d6 0x21b443f81e703be 0xd41a0801300de) (w 0x17142d8871100ba 0x1c2e085bb0026 0x41a18001005a 0x26a40da8e448033)) (q (w 0x6400385b1005a 0x16c400c8e5f0022 0x1e0008341000e 0xb8200cc2511a45) (w 0x524436402d8726 0x211c14381e70aba 0x21dc03a82f50786 0x223a01ac87903b2))) (q (q (w 0xf0a02ec3571662 0x7f4119406f841a 0x92435e826080ff 0x29c04589cf01ca) (w 0xa7c108825b1ba2 0x4401440818022 0x2260088aee8053 0x149a045c21300c5)) (q (w 0xa1c6e4408d96ae 0x9e204bc01113c6 0x72417540999146 0x18a052c549001a) (w 0x1cc406740638e62 0x28426040a78a92 0x69c611817908b6 0x1dac51583870342))))) (q (q (q (q (w 0x20dc41581af0e8a 0x2b3c37c86e90b2e 0x72c16340ab86ce 0x102406340ad84e6) (w 0xbbc04983eb0892 0x2de0c781bc815f 0xe5a05cc0110529 0x444bc40bb8022)) (q (w 0x30e00889ce8183 0xe92063c01113c5 0x444c540cf8022 0x3960088a0681b7) (w 0x3722002c0110009 0x4434d41118022 0x48e008887c823b 0x96a094c0111689))) (q (q (w 0x44155413f8022 0x45e00881168283 0x23aa0a5c0110439 0x444ed41578022) (w 0x4600881b482bb 0x14c070817b033d 0xe4c08882b3056a 0x138410d80e50796)) (q (w 0x41c04140538e62 0x4dc51d815101c3 0x4460ef81ee81cb 0xf1a031c21900c5) (w 0x41404140bb8176 0x4a2082c17102da 0x102416c41298e5a 0x2ea09bc54b098a)))) (q (q (q (w 0x2ee06081fd050e 0xb601681491951 0x27420a4c57d0025 0x9dc6c64151803e) (w 0x5ee1fb867f1562 0xcba0c0c2410659 0xf0a0a7c243029e 0xa220c5c1fd0186)) (q (w 0x23540c68b5b06ca 0xa4c061418f8df2 0x2b8a05dc0c10176 0x1adc35a81470d02) (w 0x51e5a081d08183 0x30c1b7824d0079 0x4a201ec29d05ea 0x154424c4129853e))) (q (q (w 0x38c3614193841a 0x1cb414f8693163e 0x67e041816881c7 0x25e3998097078d) (w 0x67a00ac1070029 0x43409a81f91642 0x56c1288650833f 0xa2c04a823d04e2)) (q (w 0x5ce00a81728343 0x3de0b780f70029 0x69e0e9801502d9 0x5404183c104e1) (w 0xab40e841a9820e 0x86468b80fb0352 0x1cbc09041a98a9e 0x377c07081ac8243)))))) (q (q (q (q (q (w 0x20a0d7c54f040a 0x1cc408041b1825e 0x6d610c81208203 0x19fc51583b90a35) (w 0x85c04a81ac836f 0xaec12780fc8377 0x21c15d40fd9642 0x2bd406740878126)) (q (w 0x65a067c1750d32 0x3620bac5890b1a 0x1d419641978a72 0xd0c43b825110f2) (w 0x221c0e3c33f066e 0x63400141cb8686 0x21e402c886d1bde 0x19fc51588771112))) (q (q (w 0x3a6c0be8881067e 0x20843ee880f0396 0x12e437088191046 0x2234441889116fe) (w 0x107c19b8343009a 0x20ea001c341032e 0x2f7a0bec3f71a22 0x221c001887905b6)) (q (w 0x35c20e7c33f0686 0xd040e741d18ad6 0x77444a80a2839f 0x304093879b17f6) (w 0x10ac01187b30efa 0x1ee03d82468047 0x34c308804b04c6 0x1b5428b868317e6)))) (q (q (q (w 0x9fc17f86b10d6e 0x8c2b7866b05f6 0x5841fb8d7d0856 0x1f7440781d1039e) (w 0x285c5098ab10f5a 0x206441188210fca 0x1b9444780671036 0x222444188810972)) (q (w 0xd0c04e804d111a 0x107c0cb8003000e 0x1834027860e8007 0x21b459780d08097) (w 0x36bc37c851b1b62 0x3cc5ef888f00b2 0x220400388910cfe 0x285c444888d013a))) (q (q (w 0x1bdc40c8a2b1036 0xd0c02681cb0dc6 0x5ec43b404f883e 0x1b8c37b8819036e) (w 0x223c1fb841f009a 0x13c1a181cb111a 0x5f408a832e8147 0xc43c872f0183)) (q (w 0x13437186f71032 0x13c0e58085083e 0xd0c051889110ee 0x221a001c337067e) (w 0x14cc440888d0496 0x732027c3430006 0x19fc44285fd016e 0x1c448888f0df2))))) (q (q (q (q (w 0x107c026888d0a56 0xc2998881009e 0x6f40e640a38686 0x28c18c88850bfa) (w 0x13c33f888f0df2 0x14cc44080071122 0x107c02680030a56 0xe1a08343111a)) (q (w 0x259a013c027138d 0x982026c957000e 0x944150829f015a 0x27a400389bc809f) (w 0x25fc003896e8147 0x22e398808a815b 0x2de4dc800713a9 0xaa4076805d0069))) (q (q (w 0x7142cb838716ca 0x21ac03f886d031a 0x2244444809d159e 0xc43c829f000e) (w 0x206c50b834310ee 0x208c3ee88191456 0x72c37186310dee 0x4c3528e60806b)) (q (w 0x95c2b4866305e2 0x2c45988d930a82 0x1cc443583c506ce 0x285c01a88830112) (w 0x18c430486f71036 0x1c44881cb0dc6 0x1d41708003053e 0xd61a1887910ee)))) (q (q (q (w 0x15b40d58b5b16c9 0x1be46c9870d0cde 0x31ac0b1405d86ce 0x3bc55887e709e6) (w 0x17441b882b1062 0x12a03fc5fd0c62 0x119c3f984f316b6 0x211441e883f01de)) (q (w 0x17f4371863100fe 0x604028404b8f06 0x1ac05e83fb106e 0x2a0c3f982d480a3) (w 0x174337856d107e 0xfec0288d930e1a 0x1e043c1804b0e7e 0xd9c37c86e30c62))) (q (q (w 0x66c21180d48097 0x6fc3868a3d17f6 0x1dbc3a98a170fe6 0x282c422883d107e) (w 0x18c43458387017e 0x1461b386f90dc6 0x4c08d85af0501 0x12c1a580b880bb)) (q (w 0x17421f86a5003a 0x2c4010888500a2 0xf1442382bb03b2 0x4540a1886b04b2) (w 0x95c398805310da 0x65c016803f0116 0x1d417080350a56 0xa7c0e1833710ee))))))))) (q (q (q (q (q (q (q (q (w 0x274001841f10f2 0x22440e586091112 0xcfc1a18881000e 0xb62fe825e803b) (w 0x18c40e186f9110a 0x220400388910396 0x96200ec01d0686 0x168c441875f0e62)) (q (w 0x21dc16080750ac2 0x3afc3a58775066e 0x27400181e10476 0x223c1fb85331112) (w 0x7403388191426 0xd0c43c81cb0c62 0x21dc03a80c0806b 0xd4448872d066e))) (q (q (w 0x19c40c85330006 0x21e40e58631003a 0x117c38740038686 0x76257856f084e) (w 0xe1a0833f0005 0x1f943338c5b0d61 0xd6410880f1036 0x9b401fc1250349)) (q (w 0x277c00389ba8097 0x21c124827880a3 0x14e1c98b210316 0x1764d38007136d) (w 0x2d340a181850009 0x25b40058954800b 0x1fe42bb814880d7 0x21fa03fc23507ea)))) (q (q (q (w 0x2260018343003e 0xcfc43c805917bd 0x198c6fd40598686 0x380436285fd0156) (w 0x319c027867d110e 0xe1451587e710ee 0x1d144158831094a 0x2b3c2b8811103be)) (q (w 0x8d43708889013a 0x165c19f8879053e 0x224441805910da 0x21fc44280071122) (w 0x13e1a1888d0006 0xaec08481590009 0x21ac0578bdf186e 0xc43f8543009e))) (q (q (w 0xd0c4408343111a 0x2202002c343111e 0x61a027c34300b2 0x221c01685fd00da) (w 0x221454f814b0cca 0x2244444888f0df2 0xcdc027886d000e 0x1435381830126)) (q (w 0x2f7c44080f300ea 0x16001834310fe 0x342458d83eb0575 0xb62a68235010e) (w 0x7ca027c251080d 0x129443586cb0cc6 0x11e02380ff023a 0x12d401a8de50bb5))))) (q (q (q (q (w 0xa4411c82670ade 0x17f4332814d0c06 0x285c3f288890006 0x21441187dd1036) (w 0x2a7400540358686 0xd0c079800317be 0x364c3f781a280b3 0x20cc3e8406d8cca)) (q (w 0x4c3f485b51be6 0x4e1ee83e71802 0x1c3c2b4814f0a05 0x1a9c014854d010a) (w 0x1cbc00981210412 0x2f7c00586650092 0x1640e3888701e6 0x21fc002888f0a0a))) (q (q (w 0x1182009c0030686 0x5e40b240498ae6 0x99c277859b0df6 0x180c015831f0092) (w 0x2ac43f38245029a 0x20ac41888350ed6 0x7643af8013106e 0x2244014812110d6)) (q (w 0x1a9c43f888900da 0x71c44385fd00b2 0x2f7c441800b0cca 0x1444780f30006) (w 0x61c436402b8686 0xa43f280fd1122 0xd9443586030462 0xcdc4448367063a)))) (q (q (q (w 0x17f402c86a710fe 0x2c33281c7110e 0x223c079800317be 0x4c44840298686) (w 0x1bdc40d8a1717c2 0x2c37280290056 0x223c079800317be 0xd0c4418059000a)) (q (w 0x3802005c343110a 0xd0c5ef80850072 0xb6c02788908027 0x206411a8bdf01e6) (w 0x2c29786e50dee 0xd0c43f80050026 0x14c43640298006 0x10c435856b031e))) (q (q (w 0x163c37c8acf1662 0x21fc11a8bdf013a 0x221444780f3053e 0x28ac40d8a170006) (w 0x1bdc41187dd1032 0x2c29786e50026 0xd0c0148887000a 0x1cb402380c48057)) (q (w 0x3cc14f823517be 0xc1a1887f111e 0x208c3ee881b142e 0x14bc37280130dee) (w 0xe01480050016 0xd6c40984ef02c5 0x1be40158043062a 0x8dc00188910b1e)))))) (q (q (q (q (q (w 0x1f7401488870bfa 0x1f9450b8ab11456 0x206c40c8823110a 0x222404e80130dee) (w 0x14bc1a1888f0dca 0x2212001c0050016 0x28ac68f8891006a 0x221c40c816117be)) (q (w 0x1b9437b888f038e 0xc446800b0a5e 0xd041a180050026 0x57c56582208007) (w 0x6b419889c30532 0x94420f809b1d42 0x640cc89a6800b 0x1544002400b8006))) (q (q (w 0x1631180030016 0x272c4de801f1c21 0x26ea002c0050017 0xc4cc89a51d42) (w 0x1600286350d4e 0x3341138d1b1aa1 0x64461f81d5026e 0xb94001809b000e)) (q (w 0x107c52c862300fa 0x5444e140138006 0x1401740138026 0xa002c00b0026) (w 0x8a407d400b85ca 0x29a414f87311a2e 0x7e03189748027 0x384c4dd809b0095)))) (q (q (q (w 0x1a9c31180031332 0x62415d40298c6a 0x414098813b0106 0xa601480048057) (w 0xa4002863513ad 0x3ec168803a800b 0xa614f87310392 0x1cc400980b101f5)) (q (w 0x6400380a7053e 0xc00c80f50006 0x26c151803e8027 0xd840fa8c08805f) (w 0xcfc4bd82191c92 0x2c00185490026 0x279419f801e8027 0x4e00580030026))) (q (q (w 0x151400182ed04d5 0x391200fc8a9171a 0x2c00989cb0032 0x23c56a40138006) (w 0xd600181050532 0xba01cc0190005 0x15fc112402f84da 0x285c44e8be1014a)) (q (w 0x92c37b881b04f6 0x25944ad89550432 0xe419b80f50cb2 0x140aa809d005e) (w 0x2c00185490026 0x4644ae402f8dc2 0xbc01dc975066e 0x132017c003067e))))) (q (q (q (q (w 0xbc0518039066e 0x9ec00f402f8016 0xc4e68155013a 0x1bdc19f897113a6) (w 0x2dc06c89c90dc2 0x14009800b005e 0x2e0158002800b 0x352429980611989)) (q (w 0x81c0358e871552 0x25f4047802d035a 0x2a408c884f025e 0xc020854f04a2) (w 0xa44a740138542 0xc38880410026 0x258c08c897a8027 0xcfc00180410026))) (q (q (w 0x3a3a009c337000a 0x7e00189930232 0xc08c81af117d 0x7246d981a68053) (w 0xa44a788bd0432 0xcb2015c0030a9e 0xa9c13c82a50596 0x153c12881190376)) (q (w 0x972017c2a30136 0x7244c8801504a6 0x26c151802f129e 0x10401581b90066) (w 0xcfc19b86a70006 0xb2009c013000a 0x45c0548997025e 0x1f44ec402d8006)))) (q (q (q (w 0x2674395869309b6 0xc2a7802d12ce 0x20c103402d8542 0x45c0548037025e) (w 0xfe150800304a2 0x2200fc02d003d 0xfc4a789670e5e 0x15c4fc40098006)) (q (w 0xea2016c97b12c6 0xfcc2d080d707c2 0x36b4358877f04ca 0x208450b8a13101e) (w 0xb8c173881b1032 0x199425e881d0dee 0x25f442b807312da 0x6ec017897312ee))) (q (q (w 0xac2a786e50232 0xcfc004802d003e 0xc00280410026 0xa7440e8854805f) (w 0x206c05981a905be 0x2444aa853302ee 0x5043978af10242 0x25944b3895b0432)) (q (w 0x24016802f129e 0x4c2a786e5003e 0xcfc00180050082 0x3840b84009866e) (w 0x1072009c00302da 0x1fc21c80cf112e 0x136c11a807d0e56 0xea00fc09b0a9e))))))) (q (q (q (q (q (q (w 0x140208009067e 0xfac06640058006 0x26c2068191055e 0x7d40b740098546) (w 0x16440fb402d827a 0xc538820d042a 0xdc0ad402f8a5e 0x213a01bc29f01c6)) (q (w 0x4342b48169001e 0x76403280950bb6 0x208c45088570fba 0x12e4482859109d6) (w 0x392c4bd8bbf117e 0x25b4592894f022e 0xcfc19b85d112fe 0x1824002852f0006))) (q (q (w 0x4a44b3403b8dca 0x17a020c003007e 0x2e2c45e817f17c6 0x3a416d80b912c6) (w 0xb7c14982870e66 0x2f0c03783c705ea 0x83430480050ba2 0x51c17a40478006)) (q (w 0x31544d888550ad2 0x14bc16d895512c6 0x142c88003041a 0x25c4b3404b8c12) (w 0x11c3ee804a809f 0x25544b189051046 0x834020804f05b6 0xc19b85d1021a)))) (q (q (q (w 0x1b9430480050a5e 0xb6c45940478076 0x32416e404b913a 0x1a7c149824d0732) (w 0xf40a9816880a7 0x164462a8855012a 0x208c3ee8053117a 0xe644aa8963120a)) (q (w 0x14297850505b6 0x83408686e50c12 0x1ccc063403d8006 0x30c149803d12ce) (w 0x17441068041008e 0xc19b8609000a 0x267400d403d8076 0x157c65c84a5117a))) (q (q (w 0xfc150829f12ce 0x1824002852f0006 0x2bc40f9401b8dca 0x258c482881b142e) (w 0x14372852f12aa 0x39e4100403f8c12 0xb6c128830d1256 0x15c41b3801b007e)) (q (w 0xcdc01d803d0096 0x1429785050006 0xa940ae401b8c12 0x2c944a78279040e) (w 0xee151809b12fe 0x2bc40f98acd06b9 0xdc44e896312b6 0xa8c01d814b0326))))) (q (q (q (q (w 0xcfc19b801b0136 0x1824002852f0006 0xb6c4be401b8dca 0xcfc00d89fb12ca) (w 0xe44e3401b866e 0x6c02680ad05b6 0x5ca00dc33f066e 0xcfc743403780ee)) (q (w 0x102c11080da8073 0x154404d8e8f0662 0x227c311810d0072 0x20ac40c8acf0dee) (w 0x25f4592894f05d2 0x6c2c7852f0dc2 0xcfc19b8609000a 0x26745cd40398006))) (q (q (w 0x163c29783c306ea 0xa7c30480050036 0xe4001820d066e 0xb741db86c88077) (w 0x186c6b4849d0922 0x30c06e8697049a 0xcdc282889d0076 0xee01c829f0542)) (q (w 0xec05481b10445 0xee01c8003053e 0x22744b180bb0065 0x20645df86f6807b) (w 0xec399803d05d2 0x14bc37087110ba2 0x1824002801b0b1e 0x267201dc039066e)))) (q (q (q (w 0xd9c4158b3105d2 0x14bc01d8acf0ae2 0x1824002801b0b1e 0x54096403b866e) (w 0x27c45e81d900ee 0x64c44e8ca30206 0x107c2a8809b0296 0x6c2c7852f0076)) (q (w 0xc19b8609000a 0x188c01840398072 0xba412888190dee 0x163c19b803912ca) (w 0x1b8430480050a5e 0x83400540318036 0x154410180368017 0x25bc00c894e806f))) (q (q (w 0x2a40b382608033 0xe612880030542 0x1ccc450813f0169 0x83401a80391386) (w 0x231c59c8ca3114e 0x30ac4d38251061a 0x182400285d112ae 0x6400d86e10e22)) (q (w 0xc19f8031066e 0x328c005889c806b 0xb44aa88bd0a72 0x151400680e5002a) (w 0x6c3048005006a 0xcfc01883370032 0xc44e2401b8006 0xb44b240358036)))))) (q (q (q (q (q (w 0xd42a2800d002a 0xc419b80190036 0x255a00dc003067e 0x6c004809b0296) (w 0xcfc01883370032 0xaf442b40098006 0x660018069012a 0x315408a8e1b10ad)) (q (w 0x67c45f85911076 0x244ba8003021a 0x1b54705401b8a66 0x2e1c38689fd1236) (w 0x227c0308571003a 0x25dc04e80190036 0xfdc4a7800302aa 0x285c299800912ea))) (q (q (w 0x20645588a131036 0x19c41187dd0f5a 0x6b40d880128033 0x2cc00b401b8006) (w 0x27408a815f1076 0x2064558800302aa 0x19c40d87e518d6 0x2c9c12083310bfa)) (q (w 0x6c03388191562 0x6c554806112e6 0x640ed854f0056 0x25d4744894f12da) (w 0xcdc00480cb0006 0x253a00bc2cd067e 0x3544091401994c2 0x177c44f8569021a)))) (q (q (q (w 0x208c3ee8591193a 0x7644be852f0dee 0xb60018551035a 0x2b84387823905e5) (w 0x206450b81131562 0x17f437b887b1036 0xa5c0ab40318cca 0x15cc6a88a83109e)) (q (w 0x36b438786fb0ad2 0x25dc0aa809d15c2 0xd600189730cca 0x284024826f04cd) (w 0x70418b831f0472 0x20c43b587e7029a 0x1a0c01a88371056 0x55404e8245147a))) (q (q (w 0x7644ba85fd12ee 0xb455480610cca 0x107c4b9809b035a 0x15444be80091d0a) (w 0xadc19840398006 0x2cc083810f02be 0x4ca01dc94f0006 0xd437d827d057e)) (q (w 0x2745708dad0e1e 0x24742897502aa 0x26c2a881ad03b2 0xd600189730cca) (w 0x204c02486fb04cd 0x70418b831f0472 0x20c43b587e7029a 0x142401a88371056))))) (q (q (q (q (w 0x91401c850b0a0e 0xec3b687f11016 0x25ec42b86650062 0x7c0dd8dbb00c2) (w 0x22fc01681db1552 0x6b42fe81d90032 0x253c4be8e8512e6 0x32c4ba897712fe)) (q (w 0x154420f83370012 0xcfc00180170136 0x6600a816e802f 0x15440a280db01ed) (w 0x15c467c401f8136 0x4a465c889d117a 0x1ea018c003053e 0x34c012861117f2))) (q (q (w 0x1adc5f986d50a2e 0x15bc69f827f1b5a 0x2c1c011842b08be 0x258c0e884b902c2) (w 0xc0aa809d0062 0x244ae83f712be 0x206c50b87e50a66 0x1eb440c8ab11426)) (q (w 0x208440788230fba 0x15a41f1402580ce 0x20ec48d8587170e 0x5040098091022a) (w 0x940ed82190a9e 0x14cc03388191426 0x2574226896712aa 0x5c19b80090196)))) (q (q (q (w 0x314c43040258006 0x3272018c9ad1156 0x5f445288c50b22 0x7640188a8b022a) (w 0x1cb465c80c50456 0xc00483950252 0xd614f86f71032 0x315408a81fb10d1)) (q (w 0x67c4698b391076 0x5c08c81db021a 0xe600489e90006 0x2e1c4fe817513bd) (w 0x22cc2b88367003a 0x285c0018155013a 0x20645588a131036 0x1a9c37b88230f5a))) (q (q (w 0x244f489b707ee 0xec10680388077 0x1f740ed8035136e 0x2406586f71046) (w 0x5c01281191cb6 0xf4c4eb40358006 0x45409a88cb0b22 0x8601080090006)) (q (w 0x5a40d0820d0061 0x26b44f2802102ae 0x284c40d87e50012 0x208440781d71032) (w 0x5408c8e5b0dee 0x4e403882bb0106 0x379443740158006 0x1bdc40c83f71076)))))))) (q (q (q (q (q (w 0x3e134800e8043 0xa740078b2b1149 0xa3428a885d0dae 0x8446289b30b22) (w 0x20645098115026a 0x396c37b88230fba 0xaec04183950232 0x54001813900e2)) (q (w 0x13c45940159516 0x740ec81f306ae 0x2c1c0118d3f0cd6 0xfdc0e884b902c2) (w 0x544f489b713f2 0x1f74407803503ae 0x1f9450b8ab10f5a 0x206c40c88231042))) (q (q (w 0x32c0aa809d0dee 0x396c0ed83370012 0xc00b80250232 0x2a2a00ac0091c22) (w 0xbf42998021022a 0x279c4b289fb136a 0x2406580150832 0x5600b83af066e)) (q (w 0x76c4ff8591179d 0x227404881b50006 0xc4b38b0f117a 0x179420e8902803b) (w 0xfac6a88569151a 0x2409c80710576 0x4640ed809b0326 0xc2a8801b03b2)))) (q (q (q (w 0x22cc41388688043 0x208c3ee80211672 0x6c10a80cb0dee 0x4640ed852f0aa2) (w 0x26c01b8193003a 0x5c0048337002a 0x188c00f40218006 0xcdc004801d0042)) (q (w 0x5404d8193006e 0x37a00ec003002e 0x6c10a801f046a 0x7421489650232) (w 0x542a8809b006e 0xcdc0048003002e 0x3a00bc0f1002b 0x8dc02d400f853a))) (q (q (w 0x31343328bfb1b5a 0x79c25b80510bfa 0x67c463800f10be 0x15c4df8155013a) (w 0x1c404181390f92 0x17425c86a7138e 0x2ac440d8a170fca 0x203c41187dd1032)) (q (w 0x65461586f71042 0x32c001833712ae 0x5c1d780270c5a 0x3e00480150146) (w 0x3c45382f900a1 0x30ac37b881b142e 0xc19b8957032a 0xebc013862d0196))))) (q (q (q (q (w 0x2400a80a3002e 0x10d2007c015138a 0x854546841d0e9a 0x64c1f58d510036) (w 0x20c353800f0aa2 0x15c03880270f92 0x255c00b83af0272 0xc19b8015138e)) (q (w 0x3afc3a5400f8012 0x8ec0d98a130eea 0x6741fb88190d12 0x257c22689550dee) (w 0x14bc2c7833712ba 0x240018155013a 0x2554749802a802b 0x153c0098115066e))) (q (q (w 0x5400281db0432 0xebc00780090196 0x56085800301ea 0xcdc45e8ca31139) (w 0x2440f640178a5e 0x1e419b802b12b6 0x5c00281db0202 0x3d41d780370326)) (q (w 0x5404d841f001e 0x25d200ac10b0006 0x3a6200bc009067e 0x3764160401d9132) (w 0x2cc440c856d03c2 0x14cc03385a30476 0x25b40148dbb07ee 0xc8c0aa809d12ee)))) (w 0x153c00d820f00c2 0x76c02a833f0006 0x3c0048017003a 0xbc003002a)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,52),(1,1245237),(2,56081535901736),(3,2089175),(4,15502581800),(5,65289927228422720554704936),(6,7969961819875551797288),(7,117656200323112),(8,968384433085423656),(9,972865490509013032),(10,963870381654319144),(11,64684910911771998438203432),(12,972861642218995846),(13,972878135563821096),(20,8301859027089036214302),(22,273618928188351075431593225057597064126495),(23,871568124267992608118648774684),(25,7379409268051517562933),(33,940940819941250607205258559565),(34,532361975218661571473181048865),(48,864776898751209525),(55,7121298999746992775321),(60,131954348261448),(64,596753596976899554611077095464),(70,972895729294164103),(76,8560036938458212630568),(77,110511187370024),(78,548888),(79,314474552489441284032781615133),(85,95044101696332306989392309949884281272656528949878804),(97,106115557081245),(101,15436791927),(109,574469467639090998014450401412),(114,65289927228423820066332712),(115,7969961819875954598024),(117,3914940856760319666265607539228760),(122,12886392885),(136,38388006895676051561898013),(140,1013416031312617512),(143,65289927228420520391245878),(149,38388006967746293205286972),(162,70126184003803229971349637),(181,314474553079777631738687561757),(199,285881048315881406196614146665901262418068792918056991),(201,905329638510895240),(202,7896075758891352981590),(203,15033114697),(207,6752224489640378671144),(226,38388006927210596144758815),(228,1013416029299187752),(237,123159664861280),(245,4686036001856762339390),(255,65289927048272686871511094),(282,132506789158952),(292,100617059360808),(322,55313042229327396019568727),(332,824242854582845526),(333,8301940157310250983464),(334,106114751537192),(335,132504104607784),(339,8560194564996805632040),(347,58034601211620937035071528),(358,12885917749),(359,8892235973168259457064),(361,104465886994472),(532,15436054633),(688,8377088290749750493726729583648841),(1006,3514721),(1100,55313042283370591749333065),(1291,3416445),(1301,3383679),(1383,14020097521897922011165),(1436,1144031963700273247),(1525,8560262142083443261573),(1557,117661166739545),(1578,106389051217824415410806801),(1612,725165861937610782),(1618,8486470657789723353222),(1751,14093884498193834369118),(1800,15436677225),(1855,7969862735186594308232),(1858,126456722956352)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2518449 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x3a1444f802d1931 0x14bc19f858f013e 0x6c0ec809b0012 0xa9a00ec0030aa2) (w 0x5bc08382b70132 0x25ec11a814501b6 0xa44b985a30256 0x1404d85510646)) (q (w 0x740ed829b00c2 0x5c00480cb001e 0x1619f80150006 0xa7c1e182d30185) (w 0x22ac0cf803313ca 0x285c3ee8acf005e 0x1bdc1ba881b1046 0x26b4297800303d6))) (q (q (w 0x92406140178012 0x5a00ec06f0656 0x26aa00bc0091c22 0x3ac462856b031e) (w 0x10c452820d033e 0x285c51587dd159e 0x1bdc40d88191046 0xa7c37c8155013a)) (q (w 0x163c297828500f2 0x384400180171132 0x36c00c40178012 0x6611a82cf028a) (w 0x27c455828500f2 0x26c0c9801b03b2 0x163c00b841f0aa2 0x1408c81db0a5e)))) (q (q (q (w 0x5400780090196 0x5e16680058006 0x26d42a8809b0031 0xa1440c89f70ac2) (w 0x76c297858f0dee 0x279c21480170232 0x32c0018015000a 0x202002c00f0012)) (q (w 0x7407582990ad2 0x217c1ba89c3053a 0x2ce462a81c51b5e 0x229c106819f118e) (w 0x285c51587dd159e 0x1bdc40d88191046 0x32c4d38c2b0c62 0x244de800f0e22))) (q (q (w 0x25bc19b8957032a 0x560028003067e 0x3e40a280db02dd 0x15c44e180ab046a) (w 0x7644638b3902d6 0x64c00d8e7f114e 0x5420f85510136 0x25bc19b8957032a)) (q (w 0xc0aa809d067e 0x26f44df800f0e22 0x144e28009000a 0x140058002800b) (w 0x8d45f5811e8017 0x165c252816b12c6 0x39c44e88bd0222 0x3d42a5809b0016))))) (q (q (q (w 0x1400389670006 0xcdc4b2800912ba 0x22742cb809e801f 0x65c0058045117a) (w 0x25542a2800d01ca 0xc07a8965001e 0x14003833712ce 0x4c40ff40078ba2)) (q (w 0x86400681c90026 0x1c4ac854901ea 0x1e0018005066e 0x1400380110005) (w 0x15140468ca48017 0xc003813d0012 0x41a0800b000a 0x0))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h60 h64 h106 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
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
  have good : Claims4 f s2518449 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3821,(R u1 Z5 1),(R u1 Z5 1)⟩,Z808,Z1785,(R Z2562 u58 58)⟩,⟨⟨Z174,Z3930,Z174,Z174⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1961 37),Z2812⟩,⟨⟨(R Z481 u42 42),Z4005,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1222,(R u122 (R u106 Z2163 106) 122),(R u57 Z3118 57)⟩,⟨⟨Z648,Z4079,Z648,Z648⟩,Z1569,Z2370,Z3524⟩⟩,⟨⟨⟨Z35,Z3862,Z35,Z35⟩,Z827,Z1824,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z261,Z3947,Z261,Z261⟩,(R u21 Z1085 21),(R u101 Z2000 101),Z2855⟩,⟨⟨Z525,Z4024,Z525,Z525⟩,(R Z1313 u58 58),(R (R Z2217 u105 105) u123 123),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z694,(R Z4100 u126 126),Z694,Z694⟩,Z1595,Z2400,Z3635⟩⟩,⟨⟨⟨Z87,Z3884,Z87,Z87⟩,Z936,(R u101 Z1890 101),(R u60 Z2664 60)⟩,⟨⟨Z309,Z3967,Z309,Z309⟩,(R u21 Z1133 21),Z2034,Z2906⟩,⟨⟨Z551,(R (R Z4042 u90 90) u114 114),Z551,Z551⟩,(R u60 (R u28 Z1409 28) 60),(R u106 Z2250 106),Z3327⟩,⟨⟨Z747,Z4128,Z747,Z747⟩,Z1652,Z2425,Z3716⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3911,(R u65 Z128 65),(R u65 Z128 65)⟩,Z989,(R u37 Z1912 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z403,Z3987,Z403,Z403⟩,Z1191,Z2057,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z593,Z4060,Z593,Z593⟩,Z1515,(R u101 Z2304 101),Z3427⟩,⟨⟨Z782,Z4148,Z782,Z782⟩,Z1728,(R Z2459 u64 64),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3826,(R u1 Z15 1),(R u1 Z15 1)⟩,Z813,Z1796,Z2594⟩,⟨⟨Z178,Z3934,Z178,Z178⟩,(R u85 Z1064 85),(R u37 Z1971 37),Z2823⟩,⟨⟨(R u106 Z492 106),Z4009,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1227,Z2175,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z656,Z4085,Z656,Z656⟩,Z1574,Z2383,Z3564⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 (R u1 Z847 1) 21),Z1842,Z2650⟩,⟨⟨Z285,Z3952,Z285,Z285⟩,(R u85 Z1105 85),Z2017,Z2860⟩,⟨⟨Z532,Z4028,Z532,Z532⟩,Z1384,(R (R Z2222 u105 105) u123 123),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z698,Z4105,Z698,Z698⟩,Z1599,Z2409,Z3654⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3896,(R u1 Z101 1),(R u1 Z101 1)⟩,Z967,(R u101 Z1895 101),Z2679⟩,⟨⟨Z343,Z3972,Z343,Z343⟩,(R u85 Z1156 85),Z2045,Z2910⟩,⟨⟨Z557,(R Z4046 u90 90),Z557,Z557⟩,(R u60 (R u28 Z1414 28) 60),Z2256,Z3341⟩,⟨⟨Z759,(R Z4133 u114 114),Z759,Z759⟩,Z1656,Z2429,Z3739⟩⟩,⟨⟨⟨Z141,Z3917,Z141,Z141⟩,Z1018,(R u101 Z1932 101),Z2766⟩,⟨⟨(R u1 Z408 1),Z3991,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1200,Z2061,(R u57 Z3010 57)⟩,⟨⟨(R Z612 u92 92),Z4065,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1520,Z2329,Z3449⟩,⟨⟨Z787,Z4153,Z787,Z787⟩,Z1751,Z2472,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R u65 Z22 65),(R u65 Z22 65)⟩,Z817,Z1801,Z2618⟩,⟨⟨Z182,Z3939,Z182,Z182⟩,(R u85 Z1069 85),(R u101 Z1985 101),Z2832⟩,⟨⟨(R u106 Z503 106),Z4015,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u57 Z1242 57),Z2191,Z3211⟩,⟨⟨(R Z668 u69 69),Z4089,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1584,Z2389,Z3596⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3876,(R u65 Z64 65),(R u65 Z64 65)⟩,Z883,Z1848,(R u60 Z2655 60)⟩,⟨⟨Z289,Z3957,Z289,Z289⟩,(R u85 Z1109 85),Z2023,(R Z2880 u64 64)⟩,⟨⟨Z542,Z4033,Z542,Z542⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2230,Z3310⟩,⟨⟨Z720,Z4109,Z720,Z720⟩,(R u28 Z1617 28),Z2414,Z3663⟩⟩,⟨⟨⟨Z113,Z3900,Z113,Z113⟩,Z971,(R u101 (R Z1904 u69 69) 101),(R (R Z2694 u114 114) u124 124)⟩,⟨⟨Z353,(R Z3979 u126 126),Z353,Z353⟩,(R u85 Z1166 85),Z2049,(R u57 Z2921 57)⟩,⟨⟨Z562,Z4051,Z562,Z562⟩,(R u85 Z1475 85),(R u106 Z2264 106),Z3380⟩,⟨⟨Z772,Z4137,Z772,Z772⟩,(R u37 (R u1 Z1666 1) 37),Z2435,Z3752⟩⟩,⟨⟨⟨Z154,Z3921,Z154,Z154⟩,(R Z1036 u92 92),(R u101 Z1936 101),Z2771⟩,⟨⟨(R u65 Z434 65),Z3997,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1213,(R u57 Z2080 57),(R u57 Z3014 57)⟩,⟨⟨(R Z616 u92 92),Z4070,(R Z616 u92 92),(R Z616 u92 92)⟩,(R (R Z1548 u90 90) u126 126),Z2345,Z3488⟩,⟨⟨Z793,(R Z4159 u126 126),Z793,Z793⟩,Z1765,Z2482,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3858,(R u65 Z27 65),(R u65 Z27 65)⟩,Z822,Z1813,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z186,Z3943,Z186,Z186⟩,(R u21 Z1077 21),(R u101 Z1995 101),Z2840⟩,⟨⟨Z518,Z4019,Z518,Z518⟩,(R u28 Z1291 28),Z2195,(R Z3234 u64 64)⟩,⟨⟨Z674,Z4094,Z674,Z674⟩,Z1588,Z2394,Z3619⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3880,(R u65 Z68 65),(R u65 Z68 65)⟩,Z903,Z1869,Z2660⟩,⟨⟨(R Z297 u69 69),Z3963,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1129,Z2028,Z2893⟩,⟨⟨Z546,(R Z4037 u90 90),Z546,Z546⟩,(R u60 (R u28 Z1401 28) 60),(R u60 Z2240 60),Z3319⟩,⟨⟨Z724,Z4124,Z724,Z724⟩,Z1640,Z2418,Z3670⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3904,(R u65 Z118 65),(R u65 Z118 65)⟩,Z982,(R u37 Z1908 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z397,(R Z3983 u90 90),Z397,Z397⟩,(R u85 Z1170 85),Z2053,(R u57 Z2925 57)⟩,⟨⟨(R u28 Z577 28),Z4056,(R u28 Z577 28),(R u28 Z577 28)⟩,Z1504,(R u37 Z2278 37),Z3415⟩,⟨⟨Z777,(R Z4143 u114 114),Z777,Z777⟩,(R u101 (R u65 Z1692 65) 101),Z2450,Z3760⟩⟩,⟨⟨⟨Z161,Z3925,Z161,Z161⟩,(R Z1040 u92 92),Z1957,(R (R Z2801 u114 114) u126 126)⟩,⟨⟨Z459,(R Z4001 u114 114),Z459,Z459⟩,Z1218,(R u106 Z2158 106),(R u57 Z3106 57)⟩,⟨⟨Z622,Z4074,Z622,Z622⟩,Z1560,Z2359,Z3505⟩,⟨⟨Z804,Z4164,Z804,Z804⟩,Z1774,Z2486,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3823,(R u1 Z6 1),(R u1 Z6 1)⟩,Z809,Z1787,(R Z2563 u58 58)⟩,⟨⟨Z175,Z3931,Z175,Z175⟩,(R u85 Z1060 85),(R u37 Z1962 37),Z2813⟩,⟨⟨(R Z484 u42 42),Z4006,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1223,(R u106 (R Z2165 u105 105) 106),Z3166⟩,⟨⟨Z650,Z4080,Z650,Z650⟩,Z1571,(R u106 Z2373 106),Z3525⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3863,(R u1 Z39 1),(R u1 Z39 1)⟩,Z830,Z1827,Z2647⟩,⟨⟨Z262,Z3948,Z262,Z262⟩,(R u21 Z1086 21),Z2009,Z2856⟩,⟨⟨Z528,Z4025,Z528,Z528⟩,Z1341,(R Z2218 u105 105),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z695,Z4101,Z695,Z695⟩,Z1596,Z2401,Z3641⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3885,(R u1 Z90 1),(R u1 Z90 1)⟩,Z954,(R u101 Z1891 101),(R u60 Z2665 60)⟩,⟨⟨Z331,Z3968,Z331,Z331⟩,(R u21 Z1140 21),Z2042,Z2907⟩,⟨⟨Z554,(R Z4043 u90 90),Z554,Z554⟩,(R u60 (R u28 Z1410 28) 60),(R u106 Z2251 106),Z3328⟩,⟨⟨Z749,Z4129,Z749,Z749⟩,(R Z1653 u92 92),Z2426,Z3719⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3913,(R u65 Z129 65),(R u65 Z129 65)⟩,Z995,(R u37 Z1913 37),Z2753⟩,⟨⟨Z404,Z3988,Z404,Z404⟩,Z1192,Z2058,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z596,Z4061,Z596,Z596⟩,Z1516,(R u101 Z2311 101),Z3430⟩,⟨⟨Z783,Z4149,Z783,Z783⟩,(R Z1734 u42 42),(R Z2460 u64 64),Z3775⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3827,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z814,Z1797,Z2600⟩,⟨⟨Z179,Z3935,Z179,Z179⟩,(R u85 Z1065 85),(R u37 Z1972 37),Z2824⟩,⟨⟨Z496,Z4010,Z496,Z496⟩,Z1228,Z2179,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z657,Z4086,Z657,Z657⟩,Z1580,Z2386,Z3569⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3873,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 (R u1 Z849 1) 21),Z1843,Z2651⟩,⟨⟨Z286,Z3954,Z286,Z286⟩,(R u85 Z1106 85),Z2019,Z2862⟩,⟨⟨Z533,Z4029,Z533,Z533⟩,(R (R Z1388 u89 89) u92 92),Z2223,Z3298⟩,⟨⟨Z706,(R Z4106 u114 114),Z706,Z706⟩,Z1600,Z2411,Z3656⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3897,(R u1 Z102 1),(R u1 Z102 1)⟩,Z968,(R u101 Z1896 101),Z2680⟩,⟨⟨Z346,Z3974,Z346,Z346⟩,(R u85 Z1157 85),Z2046,Z2911⟩,⟨⟨Z558,(R (R Z4048 u90 90) u126 126),Z558,Z558⟩,Z1447,Z2258,Z3349⟩,⟨⟨Z764,Z4134,Z764,Z764⟩,(R Z1657 u92 92),Z2430,Z3742⟩⟩,⟨⟨⟨Z148,Z3918,Z148,Z148⟩,Z1019,(R u101 Z1933 101),Z2767⟩,⟨⟨(R u1 Z411 1),Z3992,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1201,Z2062,(R u57 Z3011 57)⟩,⟨⟨Z613,Z4066,Z613,Z613⟩,Z1521,Z2332,Z3458⟩,⟨⟨Z788,Z4154,Z788,Z788⟩,(R u106 Z1753 106),Z2475,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3833,(R u65 Z23 65),(R u65 Z23 65)⟩,Z819,Z1808,Z2619⟩,⟨⟨Z183,Z3940,Z183,Z183⟩,(R u85 Z1073 85),(R u101 Z1986 101),Z2837⟩,⟨⟨(R Z506 u90 90),Z4016,(R Z506 u90 90),(R Z506 u90 90)⟩,(R u57 Z1245 57),Z2192,Z3231⟩,⟨⟨(R Z669 u69 69),Z4090,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1585,Z2390,Z3598⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3877,(R u65 Z65 65),(R u65 Z65 65)⟩,Z896,Z1865,(R u60 Z2656 60)⟩,⟨⟨Z291,Z3960,Z291,Z291⟩,(R u85 Z1110 85),Z2024,(R Z2881 u64 64)⟩,⟨⟨Z543,(R Z4034 u90 90),Z543,Z543⟩,(R (R Z1393 u89 89) u123 123),(R u60 Z2231 60),(R (R Z3311 u124 124) u126 126)⟩,⟨⟨Z721,Z4110,Z721,Z721⟩,(R Z1630 u64 64),Z2415,Z3665⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3901 u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,Z972,Z1905,(R (R Z2695 u114 114) u124 124)⟩,⟨⟨Z370,Z3980,Z370,Z370⟩,(R u85 Z1167 85),Z2050,(R u57 Z2922 57)⟩,⟨⟨Z564,Z4052,Z564,Z564⟩,(R u85 Z1481 85),Z2267,Z3399⟩,⟨⟨Z773,(R Z4139 u126 126),Z773,Z773⟩,(R u37 (R u1 Z1672 1) 37),Z2437,Z3756⟩⟩,⟨⟨⟨Z156,Z3922,Z156,Z156⟩,(R Z1037 u92 92),(R u101 Z1937 101),Z2776⟩,⟨⟨(R u65 Z437 65),Z3998,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1215,(R u57 Z2083 57),(R u57 Z3015 57)⟩,⟨⟨(R Z617 u92 92),(R Z4071 u114 114),(R Z617 u92 92),(R Z617 u92 92)⟩,(R (R Z1551 u90 90) u126 126),Z2349,Z3496⟩,⟨⟨Z795,Z4160,Z795,Z795⟩,Z1770,Z2483,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3859,(R u65 Z31 65),(R u65 Z31 65)⟩,Z823,Z1814,(R Z2643 u113 113)⟩,⟨⟨Z187,(R Z3944 u90 90),Z187,Z187⟩,(R u21 Z1078 21),(R u101 Z1996 101),Z2841⟩,⟨⟨Z519,Z4020,Z519,Z519⟩,Z1294,Z2201,(R Z3235 u64 64)⟩,⟨⟨Z680,Z4095,Z680,Z680⟩,Z1589,Z2395,Z3620⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,(R u65 Z69 65),(R u65 Z69 65)⟩,Z904,Z1870,(R u60 Z2661 60)⟩,⟨⟨(R Z298 u69 69),(R Z3964 u90 90),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1130 21),Z2029,Z2895⟩,⟨⟨Z547,(R Z4038 u90 90),Z547,Z547⟩,(R u60 (R u28 Z1403 28) 60),Z2241,Z3321⟩,⟨⟨Z730,(R Z4125 u114 114),Z730,Z730⟩,Z1641,Z2420,Z3672⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3905,(R u65 Z125 65),(R u65 Z125 65)⟩,Z985,(R u37 Z1909 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z400,(R Z3984 u90 90),Z400,Z400⟩,(R u85 Z1171 85),Z2054,(R u57 Z2926 57)⟩,⟨⟨(R u28 Z579 28),(R Z4057 u114 114),(R u28 Z579 28),(R u28 Z579 28)⟩,Z1507,(R u37 Z2281 37),Z3417⟩,⟨⟨Z778,(R Z4144 u114 114),Z778,Z778⟩,(R u101 (R u65 Z1698 65) 101),(R Z2456 u64 64),Z3761⟩⟩,⟨⟨⟨Z162,Z3926,Z162,Z162⟩,(R Z1041 u92 92),Z1958,(R (R Z2804 u114 114) u126 126)⟩,⟨⟨Z460,(R Z4002 u114 114),Z460,Z460⟩,Z1219,(R u122 (R u106 Z2160 106) 122),(R u57 Z3111 57)⟩,⟨⟨(R Z644 u5 5),Z4075,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1562,(R u106 Z2362 106),Z3506⟩,⟨⟨Z805,(R Z4167 u126 126),Z805,Z805⟩,Z1775,Z2487,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3824,(R u1 Z9 1),(R u1 Z9 1)⟩,Z810,Z1788,(R Z2565 u58 58)⟩,⟨⟨Z176,(R Z3932 u114 114),Z176,Z176⟩,(R u85 Z1061 85),(R u37 Z1969 37),Z2814⟩,⟨⟨Z486,Z4007,Z486,Z486⟩,Z1225,Z2170,Z3167⟩,⟨⟨Z651,Z4083,Z651,Z651⟩,Z1572,(R Z2379 u126 126),Z3545⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3864,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 (R u1 Z836 1) 21),Z1829,Z2648⟩,⟨⟨(R Z270 u5 5),Z3949,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1103 85),Z2011,Z2858⟩,⟨⟨Z530,(R Z4026 u114 114),Z530,Z530⟩,Z1358,(R (R Z2219 u105 105) u123 123),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z696,Z4102,Z696,Z696⟩,Z1597,Z2402,Z3645⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3886,(R u1 Z91 1),(R u1 Z91 1)⟩,Z956,(R u101 Z1892 101),Z2666⟩,⟨⟨Z334,Z3969,Z334,Z334⟩,(R u21 Z1142 21),Z2043,Z2908⟩,⟨⟨Z555,(R Z4044 u90 90),Z555,Z555⟩,(R u60 (R u28 Z1412 28) 60),(R u106 Z2253 106),Z3331⟩,⟨⟨Z754,(R Z4131 u126 126),Z754,Z754⟩,(R Z1654 u92 92),Z2427,Z3721⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3914,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u28 Z1000 28),(R u37 Z1915 37),Z2764⟩,⟨⟨Z405,Z3989,Z405,Z405⟩,Z1197,Z2059,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z598,(R Z4063 u126 126),Z598,Z598⟩,Z1518,(R u101 Z2317 101),Z3436⟩,⟨⟨Z784,Z4150,Z784,Z784⟩,(R Z1737 u42 42),(R Z2461 u64 64),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3828,(R u65 Z19 65),(R u65 Z19 65)⟩,Z815,Z1799,Z2615⟩,⟨⟨Z180,Z3936,Z180,Z180⟩,(R u85 Z1066 85),(R u37 Z1974 37),Z2829⟩,⟨⟨(R u106 Z498 106),(R Z4013 u126 126),(R u106 Z498 106),(R u106 Z498 106)⟩,Z1231,Z2181,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R Z665 u69 69),(R Z4087 u114 114),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1582,Z2387,Z3570⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3874,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 (R u65 Z862 65) 85),Z1844,(R u60 Z2652 60)⟩,⟨⟨Z287,Z3955,Z287,Z287⟩,(R u85 Z1107 85),Z2021,Z2872⟩,⟨⟨Z539,Z4030,Z539,Z539⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2228,Z3299⟩,⟨⟨Z718,Z4107,Z718,Z718⟩,Z1605,Z2412,Z3658⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3898,(R u1 Z103 1),(R u1 Z103 1)⟩,Z969,(R u101 Z1898 101),Z2683⟩,⟨⟨(R Z349 u69 69),Z3976,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1158 85),Z2047,(R u57 Z2919 57)⟩,⟨⟨Z559,(R Z4049 u90 90),Z559,Z559⟩,(R u21 Z1449 21),(R u106 Z2260 106),Z3352⟩,⟨⟨Z765,Z4135,Z765,Z765⟩,(R Z1658 u92 92),Z2432,Z3746⟩⟩,⟨⟨⟨Z150,Z3919,Z150,Z150⟩,Z1021,(R u101 Z1934 101),Z2768⟩,⟨⟨(R u1 Z417 1),Z3993,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1202,Z2063,(R u57 Z3012 57)⟩,⟨⟨(R Z614 u92 92),Z4067,(R Z614 u92 92),(R Z614 u92 92)⟩,Z1529,Z2339,Z3462⟩,⟨⟨Z790,Z4155,Z790,Z790⟩,(R u106 Z1756 106),Z2476,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3835,(R u65 Z25 65),(R u65 Z25 65)⟩,Z820,Z1809,Z2626⟩,⟨⟨Z184,Z3941,Z184,Z184⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1987 101),Z2838⟩,⟨⟨Z512,(R Z4017 u90 90),Z512,Z512⟩,(R u28 Z1289 28),Z2193,(R Z3232 u64 64)⟩,⟨⟨(R Z670 u69 69),Z4092,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1586,Z2391,Z3611⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3878,(R u65 Z66 65),(R u65 Z66 65)⟩,Z898,Z1866,(R u60 Z2658 60)⟩,⟨⟨Z292,Z3961,Z292,Z292⟩,(R u85 Z1111 85),Z2025,(R Z2884 u64 64)⟩,⟨⟨Z544,(R Z4035 u90 90),Z544,Z544⟩,(R u28 Z1396 28),Z2232,(R (R Z3312 u124 124) u126 126)⟩,⟨⟨Z722,(R Z4112 u126 126),Z722,Z722⟩,Z1634,Z2416,Z3666⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3902,(R u65 Z116 65),(R u65 Z116 65)⟩,Z979,(R u37 Z1906 37),(R (R Z2697 u114 114) u124 124)⟩,⟨⟨Z374,Z3981,Z374,Z374⟩,(R u85 Z1168 85),Z2051,(R u57 Z2923 57)⟩,⟨⟨Z565,Z4053,Z565,Z565⟩,(R (R Z1496 u89 89) u125 125),(R Z2274 u124 124),Z3410⟩,⟨⟨Z774,Z4140,Z774,Z774⟩,(R u37 (R u1 Z1677 1) 37),Z2439,Z3758⟩⟩,⟨⟨⟨Z159,(R Z3923 u90 90),Z159,Z159⟩,Z1038,(R u101 Z1938 101),Z2795⟩,⟨⟨(R u65 Z443 65),Z3999,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1216,(R u122 (R u106 Z2155 106) 122),(R u60 (R u28 Z3072 28) 60)⟩,⟨⟨Z619,Z4072,Z619,Z619⟩,Z1553,(R Z2351 u42 42),Z3500⟩,⟨⟨Z796,Z4161,Z796,Z796⟩,Z1771,Z2484,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3860,(R u65 Z32 65),(R u65 Z32 65)⟩,Z824,Z1817,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z190,Z3945,Z190,Z190⟩,(R u21 Z1080 21),(R u101 Z1997 101),Z2849⟩,⟨⟨Z521,Z4021,Z521,Z521⟩,(R u28 Z1299 28),Z2203,(R Z3236 u64 64)⟩,⟨⟨Z681,Z4096,Z681,Z681⟩,Z1591,Z2398,Z3632⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3882,(R u65 Z70 65),(R u65 Z70 65)⟩,Z921,(R u37 (R Z1888 u5 5) 37),(R u60 Z2662 60)⟩,⟨⟨Z305,Z3965,Z305,Z305⟩,(R u21 Z1131 21),Z2030,Z2902⟩,⟨⟨Z548,(R Z4040 u90 90),Z548,Z548⟩,(R u60 (R u28 Z1404 28) 60),(R u60 Z2242 60),Z3322⟩,⟨⟨Z736,Z4126,Z736,Z736⟩,Z1642,Z2421,Z3680⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3906,(R u65 Z126 65),(R u65 Z126 65)⟩,Z986,(R u37 Z1910 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z401,Z3985,Z401,Z401⟩,Z1180,Z2055,(R u57 Z2928 57)⟩,⟨⟨Z587,Z4058,Z587,Z587⟩,Z1510,(R u37 Z2284 37),Z3422⟩,⟨⟨Z779,(R (R Z4146 u114 114) u126 126),Z779,Z779⟩,Z1712,Z2457,Z3762⟩⟩,⟨⟨⟨Z172,Z3927,Z172,Z172⟩,(R u21 Z1044 21),(R u37 Z1959 37),Z2806⟩,⟨⟨Z465,Z4003,Z465,Z465⟩,Z1220,(R u106 Z2161 106),(R u57 Z3112 57)⟩,⟨⟨Z645,(R Z4077 u126 126),Z645,Z645⟩,Z1563,(R u106 Z2366 106),Z3517⟩,⟨Z806,Z1782,(R u57 Z2490 57),Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3825,(R u1 Z10 1),(R u1 Z10 1)⟩,Z811,Z1791,(R Z2567 u58 58)⟩,⟨⟨Z177,Z3933,Z177,Z177⟩,(R u85 Z1062 85),(R u37 Z1970 37),Z2815⟩,⟨⟨(R u106 Z489 106),Z4008,(R u106 Z489 106),(R u106 Z489 106)⟩,Z1226,Z2172,Z3178⟩,⟨⟨Z654,Z4084,Z654,Z654⟩,Z1573,Z2382,Z3551⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 (R u1 Z842 1) 21),Z1839,(R u60 Z2649 60)⟩,⟨⟨Z284,Z3951,Z284,Z284⟩,(R u85 Z1104 85),Z2016,Z2859⟩,⟨⟨Z531,Z4027,Z531,Z531⟩,Z1367,(R (R Z2220 u105 105) u123 123),(R Z3261 u125 125)⟩,⟨⟨Z697,Z4104,Z697,Z697⟩,Z1598,Z2404,Z3653⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3895,(R u1 Z92 1),(R u1 Z92 1)⟩,Z957,(R u101 Z1894 101),(R u60 Z2667 60)⟩,⟨⟨Z335,Z3971,Z335,Z335⟩,(R u21 Z1144 21),Z2044,Z2909⟩,⟨⟨Z556,(R Z4045 u90 90),Z556,Z556⟩,(R u60 (R u28 Z1413 28) 60),Z2254,Z3339⟩,⟨⟨Z758,Z4132,Z758,Z758⟩,(R Z1655 u92 92),Z2428,Z3737⟩⟩,⟨⟨⟨Z139,(R Z3916 u126 126),Z139,Z139⟩,(R u28 Z1006 28),Z1931,Z2765⟩,⟨⟨Z406,Z3990,Z406,Z406⟩,Z1198,Z2060,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z600,Z4064,Z600,Z600⟩,Z1519,(R (R Z2325 u105 105) u125 125),Z3439⟩,⟨⟨Z786,(R Z4152 u126 126),Z786,Z786⟩,(R u106 Z1749 106),Z2470,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,(R u65 Z21 65),(R u65 Z21 65)⟩,Z816,Z1800,Z2616⟩,⟨⟨Z181,(R Z3938 u126 126),Z181,Z181⟩,(R u85 Z1068 85),Z1983,Z2830⟩,⟨⟨(R u106 Z500 106),(R Z4014 u126 126),(R u106 Z500 106),(R u106 Z500 106)⟩,Z1232,Z2188,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z666 u69 69),(R Z4088 u114 114),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1583,Z2388,Z3579⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 (R u65 Z868 65) 85),Z1846,Z2653⟩,⟨⟨Z288,Z3956,Z288,Z288⟩,(R u85 Z1108 85),Z2022,Z2875⟩,⟨⟨Z541,(R Z4032 u126 126),Z541,Z541⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),(R u60 Z2229 60),Z3300⟩,⟨⟨Z719,Z4108,Z719,Z719⟩,Z1606,Z2413,Z3661⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3899,(R u1 Z104 1),(R u1 Z104 1)⟩,Z970,(R u101 Z1901 101),Z2692⟩,⟨⟨(R Z352 u69 69),Z3977,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1159 85),Z2048,(R u57 Z2920 57)⟩,⟨⟨Z560,Z4050,Z560,Z560⟩,Z1470,(R u106 Z2262 106),Z3355⟩,⟨⟨Z771,Z4136,Z771,Z771⟩,Z1659,Z2434,Z3749⟩⟩,⟨⟨⟨Z152,Z3920,Z152,Z152⟩,Z1022,(R u101 Z1935 101),Z2770⟩,⟨⟨Z429,Z3994,Z429,Z429⟩,Z1203,(R u57 Z2076 57),(R u57 Z3013 57)⟩,⟨⟨(R Z615 u92 92),Z4069,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1540,Z2343,Z3467⟩,⟨⟨Z792,(R Z4158 u126 126),Z792,Z792⟩,(R Z1761 u114 114),Z2477,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,Z821,Z1811,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z185,Z3942,Z185,Z185⟩,Z1076,(R u101 Z1988 101),Z2839⟩,⟨⟨Z516,Z4018,Z516,Z516⟩,(R u28 Z1290 28),Z2194,(R Z3233 u64 64)⟩,⟨⟨Z671,Z4093,Z671,Z671⟩,Z1587,Z2392,Z3613⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3879,(R u65 Z67 65),(R u65 Z67 65)⟩,Z901,Z1868,Z2659⟩,⟨⟨Z293,Z3962,Z293,Z293⟩,Z1128,Z2026,(R Z2885 u64 64)⟩,⟨⟨Z545,(R Z4036 u90 90),Z545,Z545⟩,(R u60 (R u28 Z1398 28) 60),(R u60 Z2233 60),(R (R Z3316 u124 124) u126 126)⟩,⟨⟨Z723,Z4113,Z723,Z723⟩,Z1636,Z2417,Z3668⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3903,(R u65 Z117 65),(R u65 Z117 65)⟩,Z980,(R u37 Z1907 37),(R (R Z2699 u114 114) u124 124)⟩,⟨⟨Z386,Z3982,Z386,Z386⟩,(R u85 Z1169 85),Z2052,(R u57 Z2924 57)⟩,⟨⟨Z570,Z4055,Z570,Z570⟩,Z1500,Z2276,Z3412⟩,⟨⟨Z775,(R Z4141 u114 114),Z775,Z775⟩,(R u37 (R u1 Z1678 1) 37),Z2444,Z3759⟩⟩,⟨⟨⟨Z160,Z3924,Z160,Z160⟩,(R Z1039 u92 92),(R u101 Z1940 101),(R (R Z2800 u114 114) u126 126)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4000,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1217,(R u122 (R u106 Z2157 106) 122),(R (R u60 (R Z3073 u58 58) 60) u64 64)⟩,⟨⟨Z621,Z4073,Z621,Z621⟩,Z1557,(R u106 Z2356 106),Z3501⟩,⟨⟨Z797,(R Z4163 u126 126),Z797,Z797⟩,Z1773,Z2485,Z3791⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3861,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z825,Z1818,(R Z2645 u123 123)⟩,⟨⟨Z191,Z3946,Z191,Z191⟩,(R u21 Z1081 21),(R u101 Z1998 101),Z2850⟩,⟨⟨Z522,Z4022,Z522,Z522⟩,(R u28 Z1302 28),Z2214,Z3247⟩,⟨⟨Z687,(R Z4099 u126 126),Z687,Z687⟩,Z1592,Z2399,Z3633⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3883,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z934 u90 90) u114 114),(R u101 Z1889 101),Z2663⟩,⟨⟨Z308,Z3966,Z308,Z308⟩,(R u21 Z1132 21),Z2031,Z2903⟩,⟨⟨Z550,(R Z4041 u90 90),Z550,Z550⟩,(R u60 (R u28 Z1407 28) 60),(R u60 Z2243 60),Z3325⟩,⟨⟨Z745,Z4127,Z745,Z745⟩,Z1646,Z2424,Z3689⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3908,(R u65 Z127 65),(R u65 Z127 65)⟩,Z988,(R u37 Z1911 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z402,Z3986,Z402,Z402⟩,Z1182,Z2056,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z592,Z4059,Z592,Z592⟩,Z1513,Z2299,Z3424⟩,⟨⟨Z781,(R Z4147 u114 114),Z781,Z781⟩,Z1724,(R Z2458 u64 64),Z3763⟩⟩,⟨⟨⟨Z173,Z3928,Z173,Z173⟩,(R u21 Z1045 21),(R u37 Z1960 37),Z2811⟩,⟨⟨Z470,Z4004,Z470,Z470⟩,Z1221,(R u122 (R u106 Z2162 106) 122),(R u57 Z3117 57)⟩,⟨⟨Z647,Z4078,Z647,Z647⟩,Z1566,(R u106 Z2368 106),Z3521⟩,⟨Z807,Z1783,Z2560,Z3820⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
