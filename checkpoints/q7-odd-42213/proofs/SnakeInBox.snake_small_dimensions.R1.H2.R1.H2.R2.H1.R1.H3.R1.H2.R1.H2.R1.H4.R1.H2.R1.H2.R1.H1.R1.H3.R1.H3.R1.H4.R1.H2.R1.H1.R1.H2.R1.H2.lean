import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s2743073 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 98966247473176) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875298439) (lf 1925325) (lf 139104127590573)) (node (node (lf 918828891648401540) (lf 11275165736) (lf 918828891648401540) (lf 918828891648401540)) (lf 132504104607919) (lf 1728659) (lf 8389566517)) (node (node (lf 100615985504407) (lf 17046683715) (lf 100615985504407) (lf 100615985504407)) (lf 8120705065) (lf 9298167940976811278492) (lf 8523620417)) (node (lf 18144022470681) (lf 106115557105825) (lf 135805324288167) (lf 3293515))) (node (node (node (lf 13221798021) (lf 86871887822876) (lf 13221798021) (lf 13221798021)) (lf 792726454291169416) (lf 15906480269) (lf 132507192058031)) (node (node (lf 44533509398537) (lf 15772057652) (lf 44533509398537) (lf 44533509398537)) (lf 12282405043) (lf 103367511432038389123694614) (lf 17114783975)) (node (node (lf 10330320810210796666888) (lf 139652339056726) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 106115557187765) (lf 140202833862815) (lf 3293443)) (node (lf 123708011454623) (lf 1613893) (lf 66527500755017) (lf 3514795))) (node (node (node (lf 13356032135) (lf 117658348077086) (lf 13356032135) (lf 13356032135)) (lf 15906250925) (lf 14966972559) (lf 132507192074417)) (node (node (lf 1220629) (lf 138550679928886) (lf 1220629) (lf 1220629)) (lf 1499191) (lf 2040009) (lf 9372081034554964132026)) (node (node (lf 981871590655615122) (lf 131956831289446) (lf 981871590655615122) (lf 981871590655615122)) (lf 7084401006900703232156) (lf 15101321425) (lf 3424537)) (node (lf 55528894341157) (lf 47833655336967) (lf 136904835915977) (lf 3482023))) (node (node (node (lf 110510650499205) (lf 15435874339) (lf 110510650499205) (lf 110510650499205)) (lf 11879702695) (lf 132505178595473) (lf 111830139851395718072385586)) (node (node (lf 12147990677) (lf 13423370312) (lf 12147990677) (lf 12147990677)) (lf 3691421737) (lf 9224371956933029675162) (lf 140203773386943)) (node (node (lf 34636696870935) (lf 139654889193596) (lf 34636696870935) (lf 34636696870935)) (lf 140200686117039) (lf 130307766132901) (lf 3522863)) (node (lf 1368103) (lf 12101532530700077023300) (lf 909419) (lf 83572547584016)))) (node (node (node (node (lf 1204359) (lf 13087473688) (lf 1204359) (lf 1204359)) (lf 1384489) (lf 1794243) (lf 9298240007368015970476)) (node (node (lf 17043571204103) (lf 138549740404776) (lf 17043571204103) (lf 17043571204103)) (lf 106114751766673) (lf 1728661) (lf 8121147479)) (node (node (lf 118209782145171) (lf 125357748158536) (lf 118209782145171) (lf 118209782145171)) (lf 94905178124558541550665754) (lf 69825498701911) (lf 8389533793)) (node (lf 53328528793617) (lf 869299194305052832) (lf 9076870068535266394278) (lf 3408215))) (node (node (node (lf 2617368583) (lf 105563585773596) (lf 2617368583) (lf 2617368583)) (lf 1044931881915957384) (lf 7449747535) (lf 140203773452495)) (node (node (lf 7674638256168252833928) (lf 139650057355316) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12282388627) (lf 118211661586583) (lf 16577781943)) (node (node (lf 88520954912905) (lf 15772418144) (lf 88520954912905) (lf 88520954912905)) (lf 139100906021045) (lf 122609976598687) (lf 3391749)) (node (lf 106113677861009) (lf 15369576645) (lf 66527500738633) (lf 3424613))) (node (node (node (lf 40133852209159) (lf 136350046027806) (lf 40133852209159) (lf 40133852209159)) (lf 12684992653) (lf 53331750412361) (lf 1085498367919587536)) (node (node (lf 29139004497941) (lf 109964048269376) (lf 29139004497941) (lf 29139004497941)) (lf 93696104730988573316399126) (lf 16711950489) (lf 139105067180253)) (node (node (lf 85837127663781805736280084) (lf 16108052592) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 9298023808193998979228) (lf 15101206689) (lf 3522845)) (node (lf 125905692598437) (lf 113812943986823) (lf 132506789388489) (lf 3187075))) (node (node (node (lf 110512261177481) (lf 16912449571) (lf 110512261177481) (lf 110512261177481)) (lf 12819226791) (lf 132505178579089) (lf 2023603)) (node (node (lf 47830433718291) (lf 15033983072) (lf 47830433718291) (lf 47830433718291)) (lf 4362526745) (lf 68725987057693) (lf 1148555359906676926)) (node (lf 88521357615247) (lf 140200551866527) (lf 1062977070778040484) (lf 3211577)) (node (lf 56628540137479) (lf 13490512069) (lf 2056427) (lf 105562780467216)))) (node (node (node (node (lf 1089541) (lf 125354526933016) (lf 1089541) (lf 1089541)) (lf 7046832169) (lf 5436448837) (lf 62129856897103)) (node (node (lf 96216999387271) (lf 12080144436) (lf 96216999387271) (lf 96216999387271)) (lf 132504104607913) (lf 1613973) (lf 8523800631)) (node (node (lf 6715326495144419672198) (lf 138551887888456) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 16845873339) (lf 69825364418639) (lf 8121098305)) (node (lf 53328528777241) (lf 565315) (lf 9076870067985174806694) (lf 3539287))) (node (node (node (lf 10134560903) (lf 136349911810076) (lf 10134560903) (lf 10134560903)) (lf 1532077) (lf 14027448519) (lf 9372026984762365821102)) (node (node (lf 82814444134824463330082835) (lf 109963377180726) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 93091568025196665124454420) (lf 1761481) (lf 2056315)) (node (node (lf 17044376608787) (lf 139653010145376) (lf 17044376608787) (lf 17044376608787)) (lf 139101174472885) (lf 9371954918371161194654) (lf 3326223)) (node (lf 8264866511433774596240) (lf 13758931077) (lf 66527500509225) (lf 3424615))) (node (node (node (lf 40133852274697) (lf 12080021539) (lf 40133852274697) (lf 40133852274697)) (lf 1433647) (lf 62128917192777) (lf 1085497268139327664)) (node (node (lf 10268876947) (lf 126456722931776) (lf 10268876947) (lf 10268876947)) (lf 135801968320663) (lf 6376087579) (lf 139105000063164)) (node (node (lf 103914654638229) (lf 16913358972) (lf 103914654638229) (lf 103914654638229)) (lf 69823216672799) (lf 15504023779) (lf 3227943)) (node (lf 99517413499013) (lf 127008023044231) (lf 136905372803273) (lf 3416479))) (node (node (node (lf 15944059559941) (lf 105564391079976) (lf 15944059559941) (lf 15944059559941)) (lf 16040583343) (lf 132506252353681) (lf 1859795)) (node (node (lf 47832447000599) (lf 15436636262) (lf 47832447000599) (lf 47832447000599)) (lf 8120623129) (lf 16980353243) (lf 8523849841)) (node (lf 122606352326799) (lf 140200551768223) (lf 1892455) (lf 3375433)) (node (lf 96218610196615) (lf 13490495625) (lf 68726792429645) (lf 131951059927056)))) (node (node (node (node (lf 11074084997) (lf 131951596797976) (lf 11074084997) (lf 11074084997)) (lf 128104984289447) (lf 14027432077) (lf 110620845065368920025317422)) (node (node (lf 113811198697607) (lf 123157382692916) (lf 113811198697607) (lf 113811198697607)) (lf 1466419) (lf 12617996332616565440534) (lf 17114800375)) (node (node (lf 7896026205551422750854) (lf 15772336214) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 16845856923) (lf 123710025195679) (lf 3195139)) (node (lf 106113677910173) (lf 1614019) (lf 57731273498697) (lf 3408225))) (node (node (node (lf 11208351879) (lf 92369580261406) (lf 11208351879) (lf 11208351879)) (lf 128655344124076) (lf 14966972615) (lf 132507192107241)) (node (node (lf 10403111059) (lf 126456051843126) (lf 10403111059) (lf 10403111059)) (lf 103366241173652) (lf 15101255833) (lf 16980599003)) (node (node (lf 102815008792731) (lf 136354743648356) (lf 102815008792731) (lf 102815008792731)) (lf 103915996946589) (lf 6510338129) (lf 3277077)) (node (lf 417827) (lf 1630279) (lf 128108608659625) (lf 3162479))) (node (node (node (lf 110510650499207) (lf 13422362659) (lf 110510650499207) (lf 110510650499207)) (lf 7449468967) (lf 132505178595529) (lf 1007715)) (node (node (lf 10268876933) (lf 136352327729216) (lf 10268876933) (lf 10268876933)) (lf 1107986125593821334) (lf 16846135515) (lf 8523735103)) (node (node (lf 6936696433977169445004) (lf 138554572243056) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115691372719) (lf 107598678076773038304280612) (lf 3522857)) (node (lf 810742502202318980) (lf 8486466154191170060422) (lf 9150666052579048063176) (lf 3441023))) (node (node (node (lf 112711552868493) (lf 117659019165736) (lf 112711552868493) (lf 112711552868493)) (lf 62125695639569) (lf 6107619411) (lf 8389599349)) (node (node (lf 47832447049751) (lf 16643981379) (lf 47832447049751) (lf 47832447049751)) (lf 3557105689) (lf 139103322218701) (lf 8523817057)) (node (lf 8191210140627843104910) (lf 1581121) (lf 108203214782563847118569510) (lf 3490121)) (node (lf 127004935774343) (lf 12175328519692063703106) (lf 139104396091597) (lf 85772107743256))))) (node (node (node (node (node (lf 1106053) (lf 100065759117336) (lf 1106053) (lf 1106053)) (lf 819750800968704134) (lf 1695939) (lf 130307497500845)) (node (node (lf 918828892453732493) (lf 15771959336) (lf 918828892453732493) (lf 918828892453732493)) (lf 106114751766697) (lf 14698602707) (lf 7852564533)) (node (node (lf 100615582834823) (lf 17047249022) (lf 100615582834823) (lf 100615582834823)) (lf 8120705049) (lf 1826911) (lf 8389599345)) (node (lf 18144022470673) (lf 869299194305052832) (lf 128108608413863) (lf 3342667))) (node (node (node (lf 7231862348606289805445) (lf 92369446043676) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1044931881915957412) (lf 8707854109071898083468) (lf 140203907735759)) (node (node (lf 7674638247921714299016) (lf 131953475846196) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12550840499) (lf 14967038151) (lf 17114783959)) (node (node (lf 10268893333) (lf 125359358771296) (lf 10268893333) (lf 10268893333)) (lf 106115557187741) (lf 140202699612375) (lf 3326211)) (node (lf 106113677893785) (lf 55530505183301) (lf 66527500754985) (lf 3539297))) (node (node (node (lf 7305658333200028598407) (lf 123155906297886) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12684992677) (lf 16040714383) (lf 132507057856721)) (node (node (lf 15944596496403) (lf 139650191573046) (lf 15944596496403) (lf 15944596496403)) (lf 3691405351) (lf 1646745) (lf 2072701)) (node (node (lf 981886983952629915) (lf 136354877866086) (lf 981886983952629915) (lf 981886983952629915)) (lf 9298023808194401697948) (lf 15101321377) (lf 3473689)) (node (lf 55528894275589) (lf 56630687948871) (lf 136904835915945) (lf 3391859))) (node (node (node (lf 92919001325701) (lf 1925155) (lf 92919001325701) (lf 92919001325701)) (lf 12819243183) (lf 132505178579145) (lf 2056439)) (node (node (lf 12147925125) (lf 14362001475) (lf 12147925125) (lf 12147925125)) (lf 3691421721) (lf 1810525) (lf 1148555360443678942)) (node (lf 86441664369572614550798358) (lf 140200686117023) (lf 128108474179749) (lf 3522869)) (node (lf 56628540153895) (lf 12101532526851584983048) (lf 1941739) (lf 92368640737296)))) (node (node (node (node (lf 1597575) (lf 109961363914776) (lf 1597575) (lf 1597575)) (lf 3288670247) (lf 1925339) (lf 9298226494919463764140)) (node (node (lf 25840603766799) (lf 139649252048936) (lf 25840603766799) (lf 25840603766799)) (lf 132504104607917) (lf 14161584277) (lf 8121147447)) (node (node (lf 100615985488007) (lf 126457259802696) (lf 100615985488007) (lf 100615985488007)) (lf 12819341499) (lf 53332690001951) (lf 8389533761)) (node (lf 53330676293663) (lf 106115624206496) (lf 8781695141208057757862) (lf 3424599))) (node (node (node (lf 4764852231) (lf 13087506460) (lf 4764852231) (lf 4764852231)) (lf 1044931881915941000) (lf 6375989319) (lf 140203773452463)) (node (node (lf 1204243) (lf 105565330604086) (lf 1204243) (lf 1204243)) (lf 837769598330101906) (lf 122609976533143) (lf 16577650871)) (node (node (lf 10805780629) (lf 131956428636256) (lf 10805780629) (lf 10805780629)) (lf 139100906021021) (lf 140202699579551) (lf 3547567)) (node (lf 123708011454617) (lf 13490495621) (lf 57731139051561) (lf 3506533))) (node (node (node (lf 40133315338245) (lf 138549069316126) (lf 40133315338245) (lf 40133315338245)) (lf 15906349229) (lf 44535523123217) (lf 1085498367919587504)) (node (node (lf 29139004465157) (lf 117660629778496) (lf 29139004465157) (lf 29139004465157)) (lf 105015642841255) (lf 16711753881) (lf 139105067180221)) (node (node (lf 85837127663781805736230924) (lf 16643981419) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1564735) (lf 1013431976714698912) (lf 3440927)) (node (lf 99517145063557) (lf 127007083520135) (lf 132506789388457) (lf 3219847))) (node (node (node (lf 110512261243017) (lf 17046683683) (lf 110512261243017) (lf 110512261243017)) (lf 11745419407) (lf 132506252353737) (lf 2056419)) (node (node (lf 30238650343447) (lf 15301640259) (lf 30238650343447) (lf 30238650343447)) (lf 8120705079) (lf 68725718491165) (lf 1148553160883421374)) (node (lf 105014166282395) (lf 105015642808479) (lf 1044961022799544484) (lf 3473723)) (node (lf 88858040197222780681601030) (lf 110514274869385) (lf 1941613) (lf 9664225296)))) (node (node (node (node (lf 78582687194285503361908741) (lf 126454038577176) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 89464347790445215167578120) (lf 100344827939109294114897932) (lf 62129856897071)) (node (node (lf 113809185431687) (lf 13087703092) (lf 113809185431687) (lf 113809185431687)) (lf 132503030800529) (lf 120960373522580) (lf 7986798679)) (node (node (lf 7895918115861830975622) (lf 139651399532616) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12819325107) (lf 52232641437727) (lf 8120967233)) (node (lf 53330676293661) (lf 581699) (lf 1908841) (lf 3391835))) (node (node (node (lf 11208302727) (lf 138548935098396) (lf 11208302727) (lf 11208302727)) (lf 1925293) (lf 14966989007) (lf 1974385)) (node (node (lf 10134659219) (lf 117659958689846) (lf 10134659219) (lf 10134659219)) (lf 103915996995749) (lf 2040023) (lf 8523849851)) (node (node (lf 32437673631771) (lf 126459138850916) (lf 32437673631771) (lf 32437673631771)) (lf 106115557073053) (lf 9371954918370892693662) (lf 3358995)) (node (lf 8265006124671624773784) (lf 125907840311429) (lf 132506789404901) (lf 3457383))) (node (node (node (lf 40134926016521) (lf 12214255651) (lf 40134926016521) (lf 40134926016521)) (lf 3288719375) (lf 53331750363153) (lf 958547)) (node (node (lf 10537312403) (lf 12885778496) (lf 10537312403) (lf 10537312403)) (lf 855784546461073558) (lf 6107586587) (lf 139104999932092)) (node (node (lf 121506840682645) (lf 17046683755) (lf 121506840682645) (lf 121506840682645)) (lf 106115691405495) (lf 1053968771944571074) (lf 3309863)) (node (lf 125906229502117) (lf 8486466157489772093634) (lf 136905372803241) (lf 3441021))) (node (node (node (lf 42333143965709) (lf 11274838056) (lf 42333143965709) (lf 42333143965709)) (lf 16040452239) (lf 8855446076609906966728) (lf 1859763)) (node (node (lf 47830836371475) (lf 1925187) (lf 47830836371475) (lf 47830836371475)) (lf 4362510377) (lf 14832853149) (lf 8523849825)) (node (lf 122606218076311) (lf 7084410014100092207262) (lf 108203214782563847118798918) (lf 3408201)) (node (lf 127005338443943) (lf 15638077641) (lf 139104396091621) (lf 136349106503696)))) (node (node (node (node (lf 13221568645) (lf 136349643374616) (lf 13221568645) (lf 13221568645)) (lf 128104447402121) (lf 15906480325) (lf 110621361578709332567638062)) (node (node (lf 113811198828687) (lf 125356405981236) (lf 113811198828687) (lf 113811198828687)) (lf 3691421747) (lf 12618104422856248672278) (lf 16712130791)) (node (node (lf 1253401) (lf 131955757547606) (lf 1253401) (lf 1253401)) (lf 9224227824150620029082) (lf 140202833862871) (lf 3227907)) (node (lf 106113677910169) (lf 1630403) (lf 57731273498665) (lf 3440993))) (node (node (node (lf 13355835527) (lf 98966650126366) (lf 13355835527) (lf 13355835527)) (lf 1417261) (lf 16040714439) (lf 132507192107217)) (node (node (lf 12013723795) (lf 15772074038) (lf 12013723795) (lf 12013723795)) (lf 99517749035156) (lf 1843401) (lf 16980598971)) (node (node (lf 120407194820755) (lf 138553766936676) (lf 120407194820755) (lf 120407194820755)) (lf 139100905971885) (lf 6510321745) (lf 3211543)) (node (lf 811043) (lf 47834058006599) (lf 136905372803303) (lf 3211631))) (node (node (node (lf 92919001325703) (lf 14362001443) (lf 92919001325703) (lf 92919001325703)) (lf 7449600047) (lf 114912858284177) (lf 1007699)) (node (node (lf 12147957909) (lf 138551351017536) (lf 12147957909) (lf 12147957909)) (lf 1107989974220062870) (lf 14832853147) (lf 115457101795695841518534718)) (node (node (lf 8117288054694580748428) (lf 139654083887216) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115691372703) (lf 107598382910851810972958756) (lf 3195179)) (node (lf 1026915284316102788) (lf 8486466157489704943750) (lf 8855486620552901755048) (lf 3506559))) (node (node (node (lf 112711552966797) (lf 123156577386536) (lf 112711552966797) (lf 112711552966797)) (lf 106114751783081) (lf 5839151123) (lf 8121131109)) (node (node (lf 47832446984199) (lf 16644595832) (lf 47832446984199) (lf 47832446984199)) (lf 8120606761) (lf 16980353229) (lf 8523817025)) (node (lf 8191210140627843072142) (lf 106115691421873) (lf 108203214782563297027211302) (lf 3539273)) (node (lf 100617059360903) (lf 1695949) (lf 139104396091565) (lf 86871619387416))))) (node (node (node (node (node (lf 1204357) (lf 105563317338136) (lf 1204357) (lf 1204357)) (lf 1035923583082487942) (lf 1794255) (lf 139104127393965)) (node (node (lf 918828892453707908) (lf 131952670539816) (lf 918828892453707908) (lf 918828892453707908)) (lf 97318390276241) (lf 14430134419) (lf 2023543)) (node (node (lf 118209782161559) (lf 117661166649416) (lf 118209782161559) (lf 118209782161559)) (lf 8120508441) (lf 53332690034775) (lf 8389599329)) (node (lf 53328528793629) (lf 106115624304816) (lf 131407143297191) (lf 3391821))) (node (node (node (lf 1105927) (lf 98966515908636) (lf 1105927) (lf 1105927)) (lf 8560081976655523119240) (lf 1695823) (lf 140203907735727)) (node (node (lf 7674638256168252850316) (lf 136351522422836) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12148170899) (lf 14967038103) (lf 17114783927)) (node (node (lf 88520954929289) (lf 126458870415456) (lf 88520954929289) (lf 88520954929289)) (lf 139101174472891) (lf 140202699612319) (lf 3350935)) (node (lf 106113677893777) (lf 55530236715013) (lf 57731273269289) (lf 3375461))) (node (node (node (lf 1122313) (lf 125354929586206) (lf 1122313) (lf 1122313)) (lf 11611185293) (lf 8781650092566125265038) (lf 132507057856689)) (node (node (lf 29139004465171) (lf 12885450816) (lf 29139004465171) (lf 29139004465171)) (lf 4228309031) (lf 2039961) (lf 8389501021)) (node (node (lf 981886983818403986) (lf 138553901154406) (lf 981886983818403986) (lf 981886983818403986)) (lf 9298023808194401632412) (lf 123710025113761) (lf 3490073)) (node (lf 99517413531813) (lf 56630687883271) (lf 128108608430249) (lf 3252619))) (node (node (node (lf 110512261111941) (lf 16107044899) (lf 110512261111941) (lf 110512261111941)) (lf 11879702671) (lf 132506252353741) (lf 2023651)) (node (node (lf 6641530511650192507012) (lf 14362894422) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8120623157) (lf 68725718605853) (lf 1148555360443678910)) (node (lf 86441664369572614550765582) (lf 105015911309471) (lf 130307497435301) (lf 3473719)) (node (lf 56627600613383) (lf 12101532530700077023240) (lf 1958123) (lf 98965710602256)))) (node (node (node (node (lf 1597587) (lf 117657945423896) (lf 1597587) (lf 1597587)) (lf 3288670245) (lf 1053962173398220994) (lf 1957999)) (node (node (lf 43432789811215) (lf 100067638165556) (lf 43432789811215) (lf 43432789811215)) (lf 132503030833297) (lf 1810629) (lf 8523800679)) (node (node (lf 118209782210711) (lf 131954818023496) (lf 118209782210711) (lf 118209782210711)) (lf 12685107379) (lf 69825498701855) (lf 8389402689)) (node (lf 18143888220177) (lf 106115489988768) (lf 9076843046387410583718) (lf 3473751))) (node (node (node (lf 79187223900077411688054791) (lf 123155772080156) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 10994736881380318609442) (lf 7449862223) (lf 140203773255855)) (node (node (lf 1543675923) (lf 12214362166) (lf 1543675923) (lf 1543675923)) (lf 1482805) (lf 9076798001593970114710) (lf 2039929)) (node (node (lf 10805780617) (lf 136354475212896) (lf 10805780617) (lf 10805780617)) (lf 106115557138605) (lf 140202699514015) (lf 3490055)) (node (lf 123708011454609) (lf 125907571875973) (lf 66528037642313) (lf 3359079))) (node (node (node (lf 40133852209157) (lf 139648580960286) (lf 40133852209157) (lf 40133852209157)) (lf 15906218125) (lf 53331750395977) (lf 1085498367919390896)) (node (node (lf 10182836931262867980292) (lf 123158187999296) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 100617327796375) (lf 1117015867253129368) (lf 139104127525053)) (node (node (lf 103914654638235) (lf 16644923512) (lf 103914654638235) (lf 103914654638235)) (lf 35738356211743) (lf 1859683) (lf 3522847)) (node (lf 125906229469349) (lf 127008023109831) (lf 136904835899561) (lf 3375485))) (node (node (node (lf 7379382255801213173892) (lf 98967321215016) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16040452263) (lf 123709085524113) (lf 2056403)) (node (node (lf 47830836387863) (lf 15302418532) (lf 47830836387863) (lf 47830836387863)) (lf 3691323417) (lf 15101305051) (lf 9408965512754617893054)) (node (lf 88521357582479) (lf 140200551833775) (lf 1062975421309026468) (lf 3350935)) (node (lf 88859811120685952352403462) (lf 128106595147913) (lf 68727060930661) (lf 109960827043856)))) (node (node (node (node (lf 9463472261) (lf 10201423896) (lf 9463472261) (lf 9463472261)) (lf 97318121824421) (lf 14832771277) (lf 69826438291535)) (node (node (lf 96217938927759) (lf 109963242962996) (lf 96217938927759) (lf 96217938927759)) (lf 132504104607889) (lf 1761367) (lf 7986798647)) (node (node (lf 7896026205551489900690) (lf 123159664394326) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 16845889723) (lf 69825364418591) (lf 7584096321)) (node (lf 53328528744465) (lf 680003) (lf 62129454243941) (lf 3318163))) (node (node (node (lf 13355786375) (lf 139648446742556) (lf 13355786375) (lf 13355786375)) (lf 1532079) (lf 16040730831) (lf 7584211053)) (node (node (lf 12013707411) (lf 123157516910646) (lf 12013707411) (lf 12013707411)) (lf 103915996881045) (lf 1761433) (lf 8389615707)) (node (node (lf 50029859676187) (lf 15772450916) (lf 50029859676187) (lf 50029859676187)) (lf 139101174472877) (lf 9371950412022486253726) (lf 3490067)) (node (lf 303139) (lf 15369543813) (lf 136904835916005) (lf 3506535))) (node (node (node (lf 40134926082057) (lf 12885426211) (lf 40134926082057) (lf 40134926082057)) (lf 7449485359) (lf 62127843385361) (lf 1007735)) (node (node (lf 12147925139) (lf 15772155968) (lf 12147925139) (lf 12147925139)) (lf 1107989974220161190) (lf 104576584825608357357961242) (lf 139104060407996)) (node (node (lf 121506840682637) (lf 17047576702) (lf 121506840682637) (lf 121506840682637)) (lf 106115691405471) (lf 1876069) (lf 3375401)) (node (lf 125905692565637) (lf 7896134315035445444742) (lf 132506789159081) (lf 3359103))) (node (node (node (lf 24740957888517) (lf 13087604776) (lf 24740957888517) (lf 24740957888517)) (lf 8781505959783715618958) (lf 8265082710607389065360) (lf 1728691)) (node (node (lf 47832446984211) (lf 16107044931) (lf 47832446984211) (lf 47832446984211)) (lf 4362510361) (lf 15101305037) (lf 8523849793)) (node (lf 122606218043535) (lf 9371810785588751483038) (lf 108203214782563847118798886) (lf 3424585)) (node (lf 100616656707719) (lf 14027399305) (lf 132507057823949) (lf 138548129792016)))) (node (node (node (node (lf 11074117765) (lf 138548666662936) (lf 11074117765) (lf 11074117765)) (lf 128104984289445) (lf 15906611405) (lf 140203907735783)) (node (node (lf 927837191354310790) (lf 126455917625396) (lf 927837191354310790) (lf 927837191354310790)) (lf 3557187603) (lf 12618104419007622332438) (lf 16712130775)) (node (node (lf 1677910025) (lf 136353804124246) (lf 1677910025) (lf 1677910025)) (lf 1548349) (lf 140202833862863) (lf 3252619)) (node (lf 106113677910161) (lf 1728707) (lf 62129454243913) (lf 3473761))) (node (node (node (lf 11208417415) (lf 100066161770526) (lf 11208417415) (lf 11208417415)) (lf 11879686309) (lf 13893165199) (lf 132507192107185)) (node (node (lf 14161207443) (lf 131953610063926) (lf 14161207443) (lf 14161207443)) (lf 846776247694688404) (lf 2040033) (lf 17114816731)) (node (node (lf 120409073901723) (lf 139653278580836) (lf 120409073901723) (lf 120409073901723)) (lf 139100905971869) (lf 12986944728738600452128) (lf 3375385)) (node (lf 1351717) (lf 56630151028807) (lf 132506789404873) (lf 3244399))) (node (node (node (lf 110512261111943) (lf 15033172003) (lf 110512261111943) (lf 110512261111943)) (lf 7449468943) (lf 132506252353743) (lf 811091)) (node (node (lf 99516339626117) (lf 139650862661696) (lf 99516339626117) (lf 99516339626117)) (lf 9076653868811560468630) (lf 16846151899) (lf 140204578824415)) (node (node (lf 8117414157133615939732) (lf 138555109113976) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 140200686117047) (lf 107598678058756990325784612) (lf 3244331)) (node (lf 1026919682362613892) (lf 1646665) (lf 9150634525732254580904) (lf 3539327))) (node (node (node (lf 774704907479523460) (lf 125355600674856) (lf 774704907479523460) (lf 774704907479523460)) (lf 132503030849705) (lf 1761491) (lf 8121131061)) (node (node (lf 84022336846697872777953286) (lf 16912449603) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 8120606745) (lf 14832738461) (lf 8523751521)) (node (lf 8191210140077751713934) (lf 106115691421857) (lf 131407277777095) (lf 3195211)) (node (lf 127005875364007) (lf 1679555) (lf 132507057627309) (lf 10200834072))))) (node (node (node (node (node (lf 1597573) (lf 10201096216) (lf 1597573) (lf 1597573)) (lf 1035927981531652230) (lf 1925327) (lf 8855504637150434525356)) (node (node (lf 1171471) (lf 136350717116456) (lf 1171471) (lf 1171471)) (lf 132503030833321) (lf 1810643) (lf 8121147495)) (node (node (lf 100615985488019) (lf 123158724870216) (lf 100615985488019) (lf 100615985488019)) (lf 11511308769138041061416) (lf 53332690001999) (lf 8389599297)) (node (lf 53328528793625) (lf 106115624304800) (lf 9076870068535266394310) (lf 3359063))) (node (node (node (lf 2617319431) (lf 100066027552796) (lf 2617319431) (lf 2617319431)) (lf 1044928033423917192) (lf 5436465223) (lf 132507191861423)) (node (node (lf 7674638256168252850312) (lf 138550545711156) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12550856883) (lf 14430036119) (lf 16577781975)) (node (node (lf 10805780631) (lf 15033262176) (lf 10805780631) (lf 10805780631)) (lf 103916399665309) (lf 140202699579599) (lf 3375365)) (node (lf 123708011454621) (lf 125907840344261) (lf 62129454227529) (lf 3391845))) (node (node (node (lf 40133315338247) (lf 131951999451166) (lf 40133315338247) (lf 40133315338247)) (lf 15906218149) (lf 1712209) (lf 132507057660081)) (node (node (lf 15944596496389) (lf 13087801408) (lf 15944596496389) (lf 15944596496389)) (lf 3691307031) (lf 16711950537) (lf 114852565098911132447113276)) (node (node (lf 1286173) (lf 139653412798566) (lf 1286173) (lf 1286173)) (lf 9298010295745849426076) (lf 15101304993) (lf 3522841)) (node (lf 95119098552453) (lf 127007486189767) (lf 136905372803301) (lf 3449251))) (node (node (node (lf 92919001391241) (lf 16643981347) (lf 92919001391241) (lf 92919001391241)) (lf 16040468655) (lf 123709085556881) (lf 2023635)) (node (node (lf 1237015) (lf 15033172035) (lf 1237015) (lf 1237015)) (lf 4362526761) (lf 53332555702301) (lf 1148555360443547838)) (node (lf 88521357615255) (lf 140200551866551) (lf 1062977070778040516) (lf 3522871)) (node (lf 56628540203047) (lf 12101532530700077006856) (lf 1925347) (lf 100065222246416)))) (node (node (node (node (lf 106662426886276) (lf 123155503644696) (lf 106662426886276) (lf 106662426886276)) (lf 3288670217) (lf 1679437) (lf 69826572574823)) (node (node (lf 9961593105863934074886) (lf 105565196386356) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 106114751733905) (lf 1810581) (lf 8523800663)) (node (node (lf 118209782145159) (lf 136352864600136) (lf 118209782145159) (lf 118209782145159)) (lf 12685107355) (lf 52232909938719) (lf 8121098337)) (node (lf 35736342732825) (lf 1597507) (lf 9076870068535266164902) (lf 3490135))) (node (node (node (lf 9597689991) (lf 131951865233436) (lf 9597689991) (lf 9597689991)) (lf 1433773) (lf 7449731087) (lf 8855513644349823500462)) (node (node (lf 1812111379) (lf 13087719478) (lf 1812111379) (lf 1812111379)) (lf 3557072917) (lf 1843415) (lf 16712122600)) (node (node (lf 720660063086346376) (lf 138553498501216) (lf 720660063086346376) (lf 720660063086346376)) (lf 106115557138589) (lf 8265145767599913156766) (lf 3293455)) (node (lf 7084274890716363292816) (lf 15369609413) (lf 62129453998121) (lf 3408231))) (node (node (node (lf 22541666230281) (lf 11274616867) (lf 22541666230281) (lf 22541666230281)) (lf 8707709976289488437388) (lf 44535388905489) (lf 1085498367650955440)) (node (node (lf 99516071190675) (lf 125357211287616) (lf 99516071190675) (lf 99516071190675)) (lf 105015642742935) (lf 6241869851) (lf 139105000063196)) (node (node (lf 121506840682651) (lf 16912449643) (lf 121506840682651) (lf 121506840682651)) (lf 69823350956063) (lf 6913040483) (lf 3211559)) (node (lf 125905424130181) (lf 127007486173319) (lf 128108474212521) (lf 3391869))) (node (node (node (lf 1155085) (lf 100066832859176) (lf 1155085) (lf 1155085)) (lf 12819226767) (lf 132505178546321) (lf 2056371)) (node (node (lf 47830433718279) (lf 15435874371) (lf 47830433718279) (lf 47830433718279)) (lf 8120623145) (lf 139103322218715) (lf 8523849849)) (node (lf 122606352326807) (lf 140200551833759) (lf 1062977070777794724) (lf 3547567)) (node (lf 100617059377319) (lf 14027399365) (lf 62129722662989) (lf 123154966773776)))) (node (node (node (node (lf 10000343173) (lf 15771828248) (lf 10000343173) (lf 10000343173)) (lf 128104447402149) (lf 15906513101) (lf 69826438291503)) (node (node (lf 113811198713999) (lf 117659824472116) (lf 113811198713999) (lf 113811198713999)) (lf 8855234388183685070992) (lf 12618104422856248672326) (lf 7986667575)) (node (node (lf 7896026205551489900678) (lf 126458199326806) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12550824091) (lf 140202833862875) (lf 14167666970339222224960)) (node (lf 53330676293657) (lf 811075) (lf 66527500755045) (lf 3375457))) (node (node (node (lf 10134610055) (lf 10603487262) (lf 10134610055) (lf 10134610055)) (lf 1925295) (lf 14027448463) (lf 7584211025)) (node (node (lf 14161191059) (lf 125356540198966) (lf 14161191059) (lf 14161191059)) (lf 103366241173668) (lf 16711950551) (lf 17114833147)) (node (node (lf 87421711769747) (lf 131956697071716) (lf 87421711769747) (lf 87421711769747)) (lf 139101174472861) (lf 1843297) (lf 3522835)) (node (lf 319523) (lf 8412634141899923931268) (lf 128108608659657) (lf 3539303))) (node (node (node (lf 92918464454791) (lf 1597475) (lf 92918464454791) (lf 92918464454791)) (lf 4228243495) (lf 62128917192721) (lf 974931)) (node (node (lf 99516071190661) (lf 131954281152576) (lf 99516071190661) (lf 99516071190661)) (lf 1107989974220161174) (lf 14967087323) (lf 2089087)) (node (node (lf 121508719763613) (lf 136355548954736) (lf 121508719763613) (lf 121508719763613)) (lf 140200686117051) (lf 107598678076773038304280644) (lf 3506473)) (node (lf 125906229436549) (lf 8486430125394151096454) (lf 136904835670185) (lf 3383707))) (node (node (node (lf 112709673787525) (lf 109962437656616) (lf 112709673787525) (lf 112709673787525)) (lf 1450033) (lf 1728595) (lf 1126035161941164210)) (node (node (lf 47830836371463) (lf 16107724912) (lf 47830836371463) (lf 47830836371463)) (lf 8120705077) (lf 16980386013) (lf 8523817073)) (node (lf 8191210140627843104918) (lf 9371806279240076607646) (lf 108203214755541699262988326) (lf 3457353)) (node (lf 127005875314855) (lf 8560226109437932765320) (lf 132507057823917) (lf 139647641436176)))) (node (node (node (node (lf 11074183301) (lf 139648178307096) (lf 11074183301) (lf 11074183301)) (lf 128104447385737) (lf 14832738445) (lf 132507192058063)) (node (node (lf 1187857) (lf 12080472116) (lf 1187857) (lf 1187857)) (lf 3691405331) (lf 12618104422856248573974) (lf 16712130743)) (node (node (lf 1677893641) (lf 138552827412566) (lf 1677893641) (lf 1677893641)) (lf 68723570810909) (lf 123710025097375) (lf 3260675)) (node (lf 123705863954577) (lf 1859779) (lf 62129454243881) (lf 3490145))) (node (node (node (lf 13355901063) (lf 105563719991326) (lf 13355901063) (lf 13355901063)) (lf 12685025453) (lf 16040845519) (lf 132507192074449)) (node (node (lf 7748434236364146507923) (lf 136351656640566) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 103366241058964) (lf 1843353) (lf 17114816699)) (node (node (lf 837756402579759250) (lf 15435915366) (lf 837756402579759250) (lf 837756402579759250)) (lf 139100905906333) (lf 15101321437) (lf 3408153)) (node (lf 55528894308389) (lf 56630687899719) (lf 132506789404841) (lf 3285391))) (node (node (node (lf 92918464454789) (lf 15301640227) (lf 92918464454789) (lf 92918464454789)) (lf 91277957943850287122137102) (lf 123709085573265) (lf 679987)) (node (node (lf 10537312389) (lf 13422362691) (lf 10537312389) (lf 10537312389)) (lf 4362526773) (lf 16846119067) (lf 140204578824383)) (node (node (lf 1302559) (lf 139654620758136) (lf 1302559) (lf 1302559)) (lf 106115691307167) (lf 130307766132933) (lf 3309867)) (node (lf 1026919682631049348) (lf 44535120437257) (lf 9150666052579047833768) (lf 3178881))) (node (node (node (lf 918820095555379332) (lf 126455112319016) (lf 918820095555379332) (lf 918820095555379332)) (lf 106114751783057) (lf 1794259) (lf 8389566565)) (node (node (lf 100615582834835) (lf 16913031292) (lf 100615582834835) (lf 100615582834835)) (lf 4362412057) (lf 16980353181) (lf 8523751489)) (node (lf 1318945) (lf 106115691323553) (lf 131407277777063) (lf 3244363)) (node (lf 127005338427527) (lf 1794253) (lf 139104127590605) (lf 92369177608216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x125a4b1c3f308e5 0x19a416d4965877e 0x1f1c3cd42d385a6 0xa8416b42db8e82) (w 0x3740e582be92cf 0xd5c1b0823881bb 0x1e9e3e887a692d3 0x126624f86570931)) (q (w 0x1f5c3c3449f8a16 0x12644b5c7710caf 0xefc2d283e312db 0x1f3e3e887ce92df) (w 0x25c633486730b11 0x103404280930145 0x25d632b873c92e7 0x25de28e85170819))) (q (q (w 0x1f524bcc6b70d9d 0x3b424f47d58fae 0x25ee33186ce893f 0x25f61aa835f0471) (w 0x22524bfc54f0ae5 0x23224c0c8a50982 0x243a4c1c8d90982 0x202a4c2c4c50986)) (q (w 0x261440d89878982 0x262e26188949313 0x23624c6c6b70da5 0x263e49688490342) (w 0x233c4c8c5f312f1 0x66c421499391ae 0x12fc43d49958356 0x2666198898c932f)))) (q (q (q (w 0x1b4a4cdc7d70f2d 0x241a4cec6b70676 0x268625f899f8986 0x1e324d1c7cb0eb5) (w 0xb4a4d2c7b30f82 0xdbc16b49a786de 0x130c46449a98d4a 0x266e4cd87869357)) (q (w 0xb5a3cfc7a10f3d 0x26a445549ad8d56 0x1adc36849af91ba 0x26ce26188b09363) (w 0x3f24dac5971245 0x133c29e40fd8e76 0x19a415c44cf89a2 0x1cee141823889a3))) (q (q (w 0x1b524dbc2910719 0x19bc36849b98be6 0x1d7c3ca87809377 0x8e23afc22d07f2) (w 0x26f62f287818c4a 0xb624dfc325066a 0xa9415c49c183ea 0x35400749c381aa)) (q (w 0x271e1488384938b 0x1b4a4e4c1c5057d 0xd8c1c549cb8662 0x1a9416b49cd8336) (w 0x27461b1817a939f 0xcc40e289690709 0x275619e86d293a7 0x8e24ebc68f12bd))))) (q (q (q (q (w 0x8f411c49d98d76 0x277647d800e93b7 0x8e24efc1ef05a5 0x1a6435749e186ce) (w 0x22640d5888e93c7 0x24540d588ca93cb 0x1eb63eb87ac93cf 0x1a9416c49e98f4a)) (q (w 0x17140fc822893d7 0x27be388881893db 0x19424f8c2910715 0x27424f9c5fb050e) (w 0x1b4a4e8c1a10a42 0x1aac16c49f58cc6 0x27e6123864a93ef 0x27ee2ea82910451))) (q (q (w 0x27f60d183370719 0x15aa4e2c0e31389 0x1f1c3ba49ff8752 0x280635b86e28eeb) (w 0x1c6a501c0530fc1 0x2816000875d0f8a 0x8e2503c6c10ced 0xae4504c3290676)) (q (w 0x28360e882ba9417 0x1aba507c2a10575 0x284e2c18a118d36 0x8e250ac5ff0acd) (w 0x1c8a195c32b067e 0xa9405f47238e4a 0xd9412182388e4b 0xa844b382bb0572)))) (q (q (q (w 0x28661538676942f 0x8e23c7c7a10f1d 0x1ae433b4a1b854e 0x287e1a98386943b) (w 0x192c21885fd0819 0x1922510c39b0c9e 0x19da511c64f0482 0x1afc11c4a258626)) (q (w 0x28a63798920944f 0x1d1a515c7a10ef1 0x17ac32547478e56 0xe2c199897c945b) (w 0x2517c199071a 0xe1238dc71d0e36 0xe2238ec26904c2 0x182a518c26904c2))) (q (q (w 0x28ce325864f082e 0x193a51ac5ab07c5 0x15451a4a37888e 0x7f450d82d6946b) (w 0x28ee15082b69473 0x1d9a3acc72b0eb1 0x7cc11c47678e56 0x11442d783e4947b)) (q (w 0x1d8a520c055147f 0x2814116472b8e56 0x28160e98a3a8ec7 0x8b2521c45107c1) (w 0x1dfc1fc475d8eba 0x291619082388eff 0xc9e19c83270471 0xae219cc7a70ee5)))))) (q (q (q (q (q (w 0x90c15c4a47803e 0xbd4174888c9493 0x22ac171888e9497 0x1f043bb4a4b9496) (w 0x1fb2526c7430eef 0x15a2527c45108ae 0x6444144a518c02 0xd743724197832e)) (q (w 0x289e2f48a2694a7 0x21ba52ac19d0705 0x21c252bc8ab05fe 0x295e52b82e905da) (w 0x1b9252cc2a70635 0x3b441e4a5b8d6e 0x297e37e88d694bb 0x232a530c0c9105d))) (q (q (w 0xa845054a638e2a 0xed42b542038406 0x299602280a69417 0x299e43c85091115) (w 0x29a624082a90ced 0x4de0698137017d 0x19da3aac7d70ea9 0xf8218bc319062e)) (q (w 0xcb452243198ee2 0x7f4536c2b914d7 0x29c6121834494df 0xd0e1a182310691) (w 0x24aa1a4c70b1199 0x12f44974a73897a 0x29de385892a94eb 0x192a53cc7d70f49)))) (q (q (q (w 0x27253dc64f082e 0x28345224a7d84d6 0x7c0074a0d8572 0x29ac51d82b90166) (w 0x1041cd81fd0542 0x15cc32c86da948b 0xefc28a849894ff 0x127432e85729503)) (q (w 0xe1c13f8a6a9507 0xa244b44a858716 0xada543c387071a 0x904368866f047a) (w 0x25d64ba81209513 0x11541f24a8b9502 0x2a3e0608120951b 0x10340a2809b02f1))) (q (q (w 0x124c27a84ed0a7e 0xae40108235065e 0x6844e282bb141a 0x41c0858667001e) (w 0x25341ad82d305aa 0x28a506c2a111f6 0x21c48787f308da 0x5940228055009e)) (q (w 0x1f1c39e874b0242 0x11b63c3878b0fae 0x183c4ab846b0c99 0x12ec487478b8c1a) (w 0x3b42368a811523 0x4d43af4a938a2a 0x9145494a958266 0xd7411c895f047a))))) (q (q (q (q (w 0x25341a5835306b2 0x6040608a3b1286 0xa8415c80e11062 0xbe445282ed117e) (w 0x1545454a97860a 0x1a944af84bb121e 0x20c40c08a9705aa 0x250c15c80c101c2)) (q (w 0x283442480ed0542 0xbe445282ed117e 0x99c2224a99860a 0x151c206838b04ca) (w 0x124c27a84ed0a7e 0x4841f280c1088e 0xe843eb873d0ee2 0xefc540896f0f0e))) (q (q (w 0x60407680550b4a 0x1bc44ab42658a2a 0x2a761328a909537 0xb5433386a512be) (w 0xcbc535883106b2 0x253450688491532 0xa844a188d911f6 0x12f445f82f9114a)) (q (w 0x28ea54cc2ed060a 0x29ac11c8a9f83a2 0x4241a9835913ba 0x1aac16c82d5021e) (w 0x22fc1508a99123a 0x12f44a688d9114a 0x2a66176830505f2 0x2a861458639049d)))) (q (q (q (w 0x43c0848a9f13b9 0xd6411c8a6b05b2 0x1aa416a8353129a 0x1f1c3ec4a9f8542) (w 0x8b44d1874e9547 0x84c099825d03da 0x1d5c0b281630db6 0x1e8432d874b0fb2)) (q (w 0x1d043a2849b0f8e 0x252c0c0812108da 0x7b628a868f10ce 0x16ac0f680e11061) (w 0x44c487802500aa 0x30405984bb1272 0x8f412282b903a6 0x2a7c48e8a3b037a))) (q (q (w 0x29ac11c895f0476 0xd4c1ac835d1092 0xb54073834b06b6 0x22fc15086a905b2) (w 0x46c4a688d9114a 0x16ec35741ed8ae2 0x44a3abc69b04bb 0x4524d1c0050006)) (q (w 0x90c15c82a50542 0x7764d181dd03b6 0xa5a54fc62b0471 0xe2c1c38267047e) (w 0x2a6425e81ec954b 0x7b6176830505f2 0x291e1508a471475 0xf454cc10913b9))))))) (q (q (q (q (q (q (w 0xe3411e82be954f 0x2aae257891c9553 0x2712556c305097a 0xae447d8a970402) (w 0x29ac150835b1092 0x253417c88a504d2 0x150c3754a97860a 0x12ec487826512be)) (q (w 0x6844c781130902 0x253424a811b0a6e 0x250c1c588d911f6 0x20c4136826103fa) (w 0x271415c832f14d6 0x23ec4a682d7007a 0x2122557c2a111b2 0x20c447d894d153a))) (q (q (w 0x2a740d0838a953b 0x271413082b9065e 0x250c47d8209040a 0x2ac60d08386953b) (w 0x2a0410987550f0d 0x12ec48780550b4a 0x6f4558884901da 0x2a740fd8a6b1476)) (q (w 0x250c150894d03c2 0x199c35286a912be 0x23644528a97155e 0x2ab40f6830505f2) (w 0x15402787ec83db 0xcc44a88a6a809f 0xc8c19982388eab 0x2a5e29086e68fdb)))) (q (q (q (w 0x7b24d7c9af107d 0x269424e41ed897a 0x3b44d74aad8af2 0x12f445f49af81ce) (w 0x2ace17683051563 0x8c415181db056d 0x2ade0d3838c956b 0xbb418281ed1561)) (q (w 0x10e428d83da83db 0xf413681fd0dd6 0x1a941ae896705aa 0x12f44a6895f0472) (w 0xc14150832d0642 0x229255ccab30736 0xbe455c8abb897a 0x2aea55cc1ed060a))) (q (q (w 0x81255ec30505f2 0xb5401e8261148a 0x1a941ae8967070a 0xa8425e894d12be) (w 0x7b41828209157a 0x29340904a459572 0x29145584a4d87ca 0xae2522c2ed060a)) (q (w 0xfc558ca6b138a 0xe6c16a82d906b2 0x7f45584ab98542 0xa841cd8ab90082) (w 0xb62558c4bd129a 0x259a55ec03f0082 0x8140eb8359154e 0x2af44a68ab90576))))) (q (q (q (q (w 0x12a45034aa78542 0xd6438e89670662 0xa8455e8205046a 0xe6c55385531572) (w 0xf6420289c5129a 0xe6c1048ab107ae 0xf741508abd097a 0x281e21d86308953)) (q (w 0x2acc36b83050951 0x185430b875e8953 0x2a9e32e85768ebf 0xc1425e84a91521) (w 0x2712254c1ed148a 0x6042364ab18736 0x384122823d1062 0x29ac15c8a3b0182))) (q (q (w 0x3b428a8a810472 0x21241a5835306b2 0xf640208a0d05a6 0xa841cd84bb121e) (w 0x12f448e8943129a 0x2afe25d83d89573 0x1aa43558ab9007e 0x2acc1cd83050952)) (q (w 0xbe455d81ed148a 0x15442c441ed860a 0x291625e88d88953 0x12820f6c1ed060a) (w 0x1d943c682c90cbe 0x197e4f485588943 0x1fb23b2c2810715 0x27a61c5838d06b2)))) (q (q (q (w 0xa0411c87ed143d 0x1b1a50fc9e90516 0x14542504ab38c6a 0xaea250c35101f2) (w 0x1f1c3d44ab981b6 0x1b6c55187b08f53 0x125a55dc5731547 0xa2c4be4ac18f1a)) (q (w 0x1eca561c387071a 0x19041c547b38f82 0x1d8a3e0c35d0dca 0x4cc09880890116) (w 0x60e0c1816302ca 0xd74372857f05a9 0x258428a884a8ec7 0x39c16c4ac5923e))) (q (q (w 0xc2c5384ac783c2 0xae2538c2bb0572 0x9841c54ac981b6 0xcb4535897d1597) (w 0xe34144897c959b 0x25413a4acf870e 0x29ac566897d04fe 0xe3204acacf065a)) (q (w 0xd844b48a6b0512 0xae2566c1ad150a 0xa2c11c4ad18cde 0xe1c1c6835306b2) (w 0x2b560fe82d495a7 0x1bac56bc5430715 0x1a9416a826d04c2 0x2a9c24e4ad986b2)))))) (q (q (q (q (q (w 0x2b76377881e95b7 0x205c53582a115b2 0xcc440e82ef1006 0x2b7e40d82fb1002) (w 0x1b4a570c6ef1039 0x1bbc40e8ae389ee 0x198c352881f15cb 0xd6438e82d515cf)) (q (w 0x200417788030542 0xd4c11c4ae985f6 0x2b963318ae495d7 0x2074576c4f70da9) (w 0x28ec12386ef15df 0xbbc40182fb1002 0xd4c57488170472 0x200c1508ae505aa))) (q (q (w 0x2b9617d880105de 0x2bc6352835d05a9 0xa845788ae5103d 0xbec40082ef1006) (w 0x2b7656e881a95cb 0x8e451d824715de 0x200c1ae8353102e 0x2ba417d880105de)) (q (w 0xafa577c81b15be 0x572579c0170032 0x2cc4b34af58272 0x2bde102800f0d52) (w 0x259a57ccae1103d 0x7c57b803d15ce 0x2b945778a3b0572 0x200c1508adf15d2)))) (q (q (q (w 0x206c17d82ef1002 0x7b41048809100a 0x168c48541ed897a 0x17cc36845a38b62) (w 0x2b96368895095bf 0x2b9e48d83bf1219 0x276a3c3ca790f0d 0xd42c649db84c6)) (q (w 0x2aa61968aa894f3 0xae415f82a313b5 0x1de41f24ae9871a 0x19cc15b47798f42) (w 0x2bde22a83e695df 0x1b9257dc6730575 0xa9415d4afd84ce 0x1724235864e95ff))) (q (q (w 0x2c0e21080849603 0x257a391c7230001 0x14c1f34b058de2 0x2c261408a6a960f) (w 0xb52585c6ef1185 0xb62565c3591596 0xd645354b0d8402 0x15e2587c38d0716)) (q (w 0xc2c1ba4b11877e 0x189430e820486eb 0x2c4e35286e505aa 0xd124f0c36d13c1) (w 0x75c15d4b15846a 0x2c6613682d4962f 0x1a9435b836d0dca 0x259c13482d89637))))) (q (q (q (q (w 0x1aec11c8b1d8542 0x153c2ba4b1f8cc6 0x2b563548ad49643 0xdd64b38b1d06e9) (w 0x2c8e32685f503b5 0xaea592c6f711ad 0xc08c4a499492 0x27844b34119800a)) (q (w 0x2ca62a78576964f 0x285c1ba4b2b877e 0xdd615082b9163a 0x2caa50bc6a5164d) (w 0x91c36a4b278d26 0xd4c1ac823909ee 0x2cae1988385056e 0x205c5708b2d8542))) (q (q (w 0x25dc4d18b22965f 0x1bac15d851b0a8a 0x29ac13c826d1032 0xe143f081a1065a) (w 0x1a945788acd161e 0x824597881f06ba 0xa8440b880904ee 0x9b428d86ea84f3)) (q (w 0xf40d08a6b0226 0x1a945788b0f070a 0x2cc597881f06ba 0xa8440b827704f2) (w 0x205c13b8b2a84f3 0x9dc1c245458542 0x15162a28ae092ef 0x2b361ae86a512cd)))) (q (q (q (w 0x9e613c8545103e 0xd7456c8a6b0709 0x9e440145458542 0x7b418282ef100a) (w 0x2c6c5044279897e 0x289c3724ae18542 0x291613c8a449647 0x2aba595c4bd1035)) (q (w 0xf416881fd157e 0x2abe1ac88fb092a 0x243c132803f07b1 0x1aa442489430976) (w 0x2abc16a8a0d0cce 0x20c447d82a1092a 0x25345358359065e 0x12fc59584bd1556))) (q (q (w 0x2c82132ca4504f2 0x2a523c5c78b1546 0x58c2ac82530be2 0x19743a587ab02ca) (w 0x126c3e387a10776 0x11b43a087450932 0x24e40c0867f0242 0x9140e9890f1062)) (q (w 0xadc25d80c101c2 0xa8434785150572 0x23e44a5881b01ce 0x9dc596895d10ce) (w 0xd6411c823b0696 0xd6c424894d06a6 0x99425e8aab12ee 0x7b4108820d041e)))))))) (q (q (q (q (q (q (q (w 0x8365228279097e 0x12f44a6854512bd 0x7b413b8a45041a 0x19da106c279097e) (w 0xf6454e40b7816e 0x1aac0fd891d0976 0x2c7416986670d52 0x206c1508a6b06b2)) (q (w 0x2a4a107c8fb129a 0x80441889430302 0x30412289c501c2 0xa8413b82b9056e) (w 0xd6c424834b11f6 0x25dc1ac83530472 0xa8416c8aab129a 0x11b454042539036))) (q (q (w 0x604359878b121e 0x384571883112ba 0x74c07685151272 0x24740608245048e) (w 0x1aac15c82b71286 0x94c33186850d52 0xd4c1ac88490472 0x83c4bb834b06b6)) (q (w 0x253440d82a104ee 0x291425e8acd12be 0x7b41058211041a 0x20120f6c279097e) (w 0xbb445f420b94ae 0x452107c81b041b 0xe2a08ac1170012 0x8460d0811792fa)))) (q (q (q (w 0x9e40f684bd041d 0xc0459541ed897e 0x7b60f682ff097e 0x44c129c03d05a9) (w 0x1ec213bc0b304cb 0x99c51342798f8e 0xcd4192823888db 0x1d0637788a68a8b)) (q (w 0xd1a3a5c5911285 0x1d2a3c5c22f046a 0x99c52d474b8772 0x19bc37247b18a8a) (w 0x23ee4b583e48f8f 0x22323a6c76f0e99 0x22fa4bbc8a505de 0x283617d89c585c2))) (q (q (w 0xc14452497792ee 0xbe440d4a459002 0x29165228a9385f6 0x7b60f684bf097a) (w 0x289a4ebc68913ad 0x2a7637586e70c4a 0x2aae37d871112b5 0x2abe383871112b1)) (q (w 0x2afe15081011351 0x2b8e5878b0915a5 0x2c26196828b0719 0x1b9a595c66b0ad9) (w 0x2cb6513823906d2 0x2ba433785e30da1 0x2ba619883870572 0x2cbe38186f712c1))))) (q (q (q (q (w 0x1ba637486630dd5 0x1bae00e824503b5 0x1b0253ec03914f9 0xe6c1ed46c18bd2) (w 0x18be2f2862e87b7 0xf5a1e9c39b07a5 0xe7c2a943d78736 0xf561cd83d48aa7)) (q (w 0xf621dbc399076d 0x179431843d98736 0x181e2f186068c63 0x182a304c5e30c11) (w 0x1a7c4b3460b8bc6 0x2cce34f86ae9663 0x7aa503c5e5140d 0x178430d41eb836e))) (q (q (w 0x18662f086188c37 0x2c9a4f6c05d13d9 0x1a4c4b24b278b32 0x2a060768a8092cb) (w 0x1282544c33b1511 0x1aa451c44a18d22 0x8ce1198a208d23 0x2b3a4d7c0f1135d)) (q (w 0x1a4c5564a21833a 0x29fe3468a7e9473 0x1d8a3e0c6a50f81 0x17843af47638d4a) (w 0x2560ce80948ebf 0x24b9c00b12e5 0x1c6400047218e42 0x638f80008e33)))) (q (q (q (w 0x4a38fc7290025 0x1cb401640138e4e 0x1c9e39980b0805b 0x2c2394c7350161) (w 0x1d6c11640b18e6e 0x97e3b0825e845b 0xfe2184c76b0611 0x1e0c1fc472d8efa)) (q (w 0x104e3c2841287f3 0x198226ac79309a9 0x1f5c39346618f86 0x1c7e3e8871e8e4f) (w 0x1352209c7d10825 0x1f4433044d58fa2 0x1cce3d087448cc3 0x1ca2016c7a10059))) (q (q (w 0x1dbc3a447298f42 0x2c63b780b08e6b 0x1ee212fc76f04bd 0x1f2c38c47378f92) (w 0x8b63e5822c8e33 0x1d42396c7cb0e59 0x1efc00047458f8a 0x1cbe3ca872e8003)) (q (w 0x1cc2390c7950e41 0x100c00747318eda 0xe761ce800e8807 0x3a1ccc399001d) (w 0xe3c007474990ae 0xe6e1cd800e871f 0x3a1cfc39f001d 0x102400743fd87fa)))))) (q (q (q (q (q (w 0x1d4643a800e8813 0x3a3adc8ed001d 0x231c007476191c2 0x1db647f800e8ed7) (w 0x3a3b7c903001d 0x2394007477d91ee 0x1e16457800e8f07 0x3a3c9c8f1001d)) (q (w 0x23a400747959012 0x1ee6449800e8f43 0x1032007c82b001d 0x1c206400d801a) (w 0x2e005840c800f 0x1ec2206c69105a5 0xc4b9469186f6 0x292400c81da8f63))) (q (q (w 0x344ee47bf8576 0x1f0e4a680070016 0x7dc3e2c6a90b19 0x145c28e800a8f93) (w 0x1f4612586d28f97 0x8f40ef47d78c0e 0x7e42e289ed044e 0x29241a282b89013)) (q (w 0x2bfa415c66f0d7e 0x27844e74857839a 0x22541df889c90eb 0x16fc30e864a9127) (w 0x1b9c1388372915f 0x1c6a463c6b71402 0x126c24c847b0782 0x1cc227841291c3)))) (q (q (q (w 0x1ce2f884eb0746 0xa84209c1cb0575 0x1c1c37d8960889f 0x1f5e3eb86ce89d7) (w 0x276a393c1310e4d 0x8a411382d506ce 0x1a9430e85bf12e2 0x16fc4b848e583ee)) (q (w 0x3fc3dc48e98c3a 0x8fc23648ed8206 0x23c627f86d488db 0x1a4447bc3610715) (w 0xa2457548ff8a8a 0x240e1c6838704fe 0x9fc4b9c3590715 0x124a4f6c9030a8a))) (q (q (w 0x23fc1c34aad8742 0x2b3e00f82b691ff 0x8e455acab50546 0xe341c38a8904c6) (w 0x1bcc4af4aff95d2 0x2cde1238606966b 0x1b4c15b8b39883a 0x2cee33186690da2)) (q (w 0x1b54369824113b1 0x2cf635b86e693b3 0x76a57fc33115fd 0xadc15c801f048e) (w 0x2cfe36a86d30cde 0x2ad61518ab50571 0x2d06144827f0471 0x1b8a590c1e31641))))) (q (q (q (q (w 0x209a5a1c60d0a06 0xb5a5a2c7e7034a 0x1a8c59e4b4786b6 0x230c1b1883c9693) (w 0xd6c1ae884c9697 0x148c3e14b4b9696 0x2d3e35d86d2969b 0x2d4629583631691)) (q (w 0x76a000c0010e71 0x78c2bb4739847a 0x2d5620e86d296a7 0x1b4c20e84f10f85) (w 0x1c825abc6b71362 0x343b54b598186 0x1dba5adc0070016 0x2d764aa80070016))) (q (q (w 0x15ca5afc3630711 0x2d8e2a78b618c1e 0x6d40dd855910bd 0x2d9e087876e96cb) (w 0x2a625b4c5ed0aad 0x1c244ae4a99821e 0x2db62fd89b096d7 0x2cf25b7c2a10571)) (q (w 0xe4451a4b7186de 0xcb454e4a358726 0x3325b9c35d070a 0x1d5415f40018002) (w 0x2dd62168572819b 0x193a5bbc33116dd 0x153c2ab4b798c3a 0x2df61988a3a96f7)))) (q (q (q (w 0x1ba25bfc35d0709 0x26644804b818c3a 0x2e1623e84929707 0x2ca25c3c46f07ed) (w 0x1541f24b298d0e 0x2e2e22483e49713 0x76a5c6c0210731 0x1be449e4b8f8bf6)) (q (w 0x34005875a9723 0x1aac4b3475b800e 0x2e56071876c9727 0x2d6a5cbc6f911b9) (w 0x1c1446d4b5b91aa 0x188c5004b998e26 0x13c43518b5b0a4e 0xcec5b64b9b89f6))) (q (q (w 0x2e7620e89b096db 0xe225cfcab50471 0xd8c0cc8a9d0516 0x18840fe85889743) (w 0x2dcc1458a9c9747 0x1e0a5b9c6a506ba 0x246400680070016 0x2e961ac83849233)) (q (w 0x1bb25d3c35b0709 0x11f42564ba98cd6 0x2e7e5048b9e9757 0x2a72590c6951641) (w 0x25a45914bad92d2 0xf8a591c28b0502 0x3845b74baf874a 0x13ec3e14bb1865e))))))) (q (q (q (q (q (q (w 0x161c13682389767 0x17ec33586bb0b1a 0x1f0a5dac6d50da6 0x25725dbc45908c6) (w 0x1aec3684bb98de6 0x28041388b2c9777 0x76a5decb6d1692 0x1b425dfca3b148e)) (q (w 0x8e45048bc18bf6 0x2f161d083e29787 0xeda5e3c00b1719 0x1c044614bc9800e) (w 0x2f363b387b69797 0x2d725e7c3711539 0x256a5aec955001a 0x1c544864a419482))) (q (q (w 0x13ec0054bd19192 0x2a141388a6a97a7 0x2560ce8a21012a 0x2f5614582810471) (w 0x17942f486e312a9 0x2f665b6896897af 0xe125edc66f0575 0x18ac3744bdd97aa)) (q (w 0x2f7e1968a6b12d2 0x1df25f0c7a70aad 0x2f8e4a4800d0016 0x23045f2c7091179) (w 0x154e2f3855297cf 0xae22f3c6f311b9 0x1c344ac4acf959e 0x1c2446b4be98e2a)))) (q (q (q (w 0x18ba5f5cbe911b6 0x2d245008bed84e2 0x2d565aa89b097df 0x22f25f8c6f312b1) (w 0x1b025f9c8ab0e2a 0x18943724bf589b2 0x17e427d897897ef 0x246a5fdc91917f3)) (q (w 0x77443a4bfd8e2a 0x2ffe1508a0f1492 0x300631283710dc9 0xae25dfcae1177d) (w 0x28ea601c0e1064e 0x2b845df86d1048e 0x3540894bbf8d6e 0x3ac4204bff97fe))) (q (q (w 0x2f7655a8bdc980b 0x1b445678b8f056d 0xafa5c7c6630cd2 0x30261238c07891e) (w 0x1adc4d88b550c0e 0x303637e89209817 0x155a5bac3bd16e9 0x17c633f83a30be2)) (q (w 0x15ca607c41b076d 0x1daa213c429084e 0x186a214c05700be 0xdb416a4c118f76) (w 0xf8446f4c1383de 0xb5260ac3930722 0x284c2c44c1783de 0x12ac1ea4a138b0e))))) (q (q (q (q (w 0x2212255c03f0872 0x222a60cc70904ba 0x142c28688790d46 0x29c00a80849837) (w 0x2b7c5c74015814a 0x78407382d2983b 0x110401b809c983f 0x308621c83da8883)) (q (w 0x296a554caa912d1 0x17cc3674c238d4a 0xd7435288fe984b 0x15145ea897291ff) (w 0x265a613cad3064a 0x12f444349978a6e 0x2c363548b0c9853 0x30ae350861d1645))) (q (q (w 0x194253cc03314f1 0x1bbc4454c2d8bea 0x30c63778888985f 0x126432e82c70aed) (w 0xb1e32b87ad092e 0x222a3afc44d0ebd 0x30d64438c338df2 0x30ca61bc4b310f1)) (q (w 0x18f44d84c338d4a 0x296c3128545070a 0x30cc61dc35d1873 0x1c3c4458889110a) (w 0x30ce44186f90e0a 0x10413685850409 0x18441de8572987b 0x26c42f98bdc877b)))) (q (q (q (w 0x2224442833117b2 0x25a41c346119116 0x2e3c59d4c3f9612 0x31063898886971f) (w 0x76a22dc45b0145 0x15aa621c0210ac6 0x18444384c4595f6 0x1c4c37c870f0e0a)) (q (w 0x29240ed46119106 0x1a9461d4c478576 0x312623f84929877 0x21ec2628c33110d) (w 0x2a9c4b24c33932e 0x17dc0e98568954f 0x131430888869897 0x221a626c99710f6))) (q (q (w 0x313443682e5098a 0x20e2619cc3310de 0x2a1c1b187e30312 0x6260bf8883070e) (w 0x265c43d84c51881 0x1aba4cbcc3310e2 0x15442b34c338b8e 0x9c458c4c418b6a)) (q (w 0x38c06a87509633 0x1a7c1298b30989b 0x2b843694c4f8542 0x171c5df4c518d6e) (w 0x1abc4458889110a 0x1a7c380870d0e2a 0xc0c52b886d110e 0x220c1bc8c5385ea)))))) (q (q (q (q (q (w 0x18ba62ac9970ffe 0x2c6c2bf8c57887e 0xd7452d8c39167a 0x2ffa62ccaf10d4a) (w 0x2b8c5b9816f094a 0x222438488851866 0x221c6278b3318b2 0x220c30889670542)) (q (w 0x1846352835d132e 0x14bc24983fb076d 0x12940a881571346 0x1af454e878b145e) (w 0x1c7456582810cda 0xf41028b13045e 0xd744418af105ae 0x1a9435785d11866))) (q (q (w 0x1ffc43682fd110e 0xc40514157932e 0x12940d884410226 0x1eb45934b1382de) (w 0x14ac29e88790f2e 0x28c3f181b108a6 0x78410280330072 0x9242748b1305a6)) (q (w 0xe143f682391046 0x2f54312863f02fe 0xaa437286e70f82 0x21dc0ab866f054e) (w 0x1abc61985d110fa 0x21c41ae85371106 0xbf444386a518aa 0x22244cb87ff10da)))) (q (q (q (w 0x1c2460c888510fe 0xbf444386a51112 0x3154438861110da 0x6c23e0c9970ffe) (w 0x1a440428bff8146 0x258c4c68335066e 0xdc01883ff09ae 0x129408989a30a5e)) (q (w 0x15fc317469182de 0xaa434882d304da 0x10fc3578c3918b2 0x1f0452d88ff167a) (w 0x184443682fd110e 0x1ffc441835d0d4a 0x31544388537132e 0x9045a082968d23))) (q (q (w 0x220c52d838504ce 0x1f0460489688f83 0x266419888830546 0xadc2b08b368f83) (w 0xcc44d88b550f82 0x221438488890d6e 0x30e23e0c6990d5e 0x11a4005496397b2)) (q (w 0x38462681b108c2 0x19dc36f86bd0c9a 0x292415b82470912 0x25a45358bd51612) (w 0x14dc1b0836306ae 0x30cc35785bb0aa6 0xbc444386990f82 0x1a4443782e310da))))) (q (q (q (q (w 0x315443889970ffe 0x111c3264c099106 0x1b1c29e85eb1833 0xb1a3e6c7cd0f2e) (w 0x1f342598879077e 0x13a40c886e50d62 0x29ac41182810c4a 0x164c5ee831d065e)) (q (w 0x21fc34a85d110ee 0x222433f86af0b76 0x30cc43e888312c6 0x21b462a88710f82) (w 0xbc4443869905c6 0x265c3ff869110de 0x58c0f38a948f9b 0x1d9c3a684490592))) (q (q (w 0x1e943c8853d0be2 0xefc163849f0f2e 0x30dc075854f0d2a 0x221c4408873109e) (w 0x30de4cb87ff05e2 0x21e4626c3bf0931 0x14f43cb84b30cae 0x208c0d287e308a6)) (q (w 0x221c62a8871186e 0x265c3ff80eb05e2 0x156416387a4986f 0xafc43c81bd077e) (w 0x1b1441180e10966 0xa640c48c3709d2 0x29ac41c823b1612 0xd841b189691812)))) (q (q (q (w 0x222433f87cd0696 0x21dc34a854f12c6 0x30cc2e8887f10fa 0x1abc2c987c10b76) (w 0xb8c443886d0d32 0x220c348886f05e2 0x315443889970ffe 0x1a463e38af08313)) (q (w 0x8123e6c1fd0c56 0x2d045174c09807a 0x13fc4c64c378646 0xf43a84c59866e) (w 0x316e16b82d50166 0x284a61ac1891869 0x317634d85b50aa2 0x317e34d85b50d5d))) (q (q (w 0x8e4171835910dd 0x17ec35d886d070a 0x1b543698b3f0c8a 0x1916322838498c3) (w 0x238407480ef0e45 0xe12077c77f07f2 0x26942b94c638482 0x25ec6194c658932)) (q (w 0x19fc5b4497b8be6 0x220c6304b698a9e 0x1262630c9970ffe 0x28ac3c783e5023a) (w 0x5b401b8112823b 0x18e43658a6904ea 0x1b2e33786ce82db 0x78416982d502da))))))))) (q (q (q (q (q (q (q (q (w 0xd6408e87b50aee 0x2f54171886f184e 0xcc4192854510da 0x12cc43c83bf18c2) (w 0x1ffc44184e30a76 0x164c62a8871132e 0x153c2e888770aa6 0x21fc3468c3310fa)) (q (w 0x1bcc44486af0b76 0x222c61a86fd110a 0x26942bb453b8312 0xb5407381e10932) (w 0xb340b64c6785ae 0x112426980ee82db 0x4740a48965089a 0x1ed400887350f1e))) (q (q (w 0x7ec2bb87510f6e 0x1b3c0b682d303c2 0xd64633866f0552 0xb8c064886f184e) (w 0x15144368bd51046 0xc741988325066e 0x21cc427888318c2 0x315443887ff1102)) (q (w 0x21f42a785530b26 0x265c29d868d1866 0x16ec43f8879077e 0x222435785d110ee) (w 0x222c37e88850de6 0x472077cc350312 0x15dc32687b5088e 0x5b61df81e104da)))) (q (q (q (w 0x15cc29e860d1831 0x1e3432b87b30f2e 0x5b416980e70932 0x2f541c285450d9a) (w 0x5b61df8c67054e 0x14f409981350ebd 0x1ecc3cb81630ae6 0x1e443c686570e9a)) (q (w 0x20e411d8a8101da 0xd4c1ac835b0472 0x213c441816d0696 0x315443887ff10e6) (w 0x30cc43e854f0b26 0x21e41df853b0d1a 0x208c43b85bb10fe 0x1abc2e880ef09fe))) (q (q (w 0x265c61a86fd110a 0x62444586f31112 0x76c57980a282db 0x1f8c2fd82cd84de) (w 0x111c22986d11786 0x14f44ed86eb0cde 0xafc5ee8ab50572 0xb1c43687970662)) (q (w 0x123c0b6886f05c6 0x220c43c83bf01de 0x315443889970ffe 0x174443b85931866) (w 0x1abc2dd887f0d1a 0x1bf444286f31112 0x14ec0c4888b186a 0x3072077cc350966))))) (q (q (q (q (w 0x21bc171886d0662 0x221407786630d3e 0x1ffc37986fd1112 0x222c62a8871132e) (w 0x2882077cc350312 0x20e43f18823186e 0x3bc0c381950322 0x1ffc4418c5510e2)) (q (w 0xb8c43740ef932e 0x1f041ae886d02db 0x1c3c44488871692 0x265c3ff88850e12) (w 0x222c28588790a06 0x221a0c4c0ef0a1a 0x21bc17884d38966 0x21e44cb87ff06ba))) (q (q (w 0x5b229dc0ef0a16 0x19bc30e886d02ae 0xe1437386e914d6 0x8bc145853b167a) (w 0x1ffc4418c1b175a 0x3bc2818537132e 0x1b9c337815682db 0x14dc3528611167a)) (q (w 0x20e41b186e90c3a 0x55e077850302da 0x1a645358c3317b9 0xbc4171888710da) (w 0x1ba4312815710de 0x220c0b6883906c6 0x3bc28189970ffe 0x5b634c8b3c82af)))) (q (q (q (w 0x20e4444888706c6 0x22140c487090e1e 0x55e077850302ae 0x222c53386f909a5) (w 0x21c2077c0ef02ae 0x1ffc44180ef18a6 0x2c6451340ef932e 0x55e4f086e90dce)) (q (w 0x2c64578857f0409 0x1abc37386e90cde 0x316c5b741898d3e 0x21ea269c2a1159e) (w 0x21bc15080ef15b2 0x29ac4cb87ff05e2 0xcc4618453b9106 0x2bda29dc53b1116))) (q (q (w 0x1eb4541461180a2 0x14ec614475f8cae 0x134a29dc0ef10f6 0x30a23e0c35d0d4a) (w 0x1f043f1c86f05e2 0x3bc43d89970ffe 0xd4c4ed47c18a76 0x20e613082049047)) (q (w 0x21f607784bd10f5 0x221a411c8231475 0x1dc41f2488190fa 0x265c3f187fe9443) (w 0x30c23f1c0ef10f6 0x91c25e888715da 0x28ec1ac83530472 0x222c29d88830fc6)))))) (q (q (q (q (q (w 0x1f8e077887b0f82 0x27d23e0c7c1185d 0x21bc44484d309ee 0x21f444382f10f82) (w 0x21ec4cb87ff0fc6 0x2a32269c53b01de 0x6b44f6453b80a2 0x21b417e8c288f83)) (q (w 0x21ec4cb87ff09a6 0xc0c44040ef81de 0x265c3ff80ef10e2 0x153c2ca855881df) (w 0x5bc0b9815a89a7 0x5ce078849c82b7 0x1f8e1c28ba515d5 0x21ca43ec2e31121))) (q (q (w 0x16ec2e988ef16a6 0x164c1f0845111ea 0x1ddc1cb83910726 0x131440348818f66) (w 0x27b631286e8932f 0x1c3c48088f506c2 0x9cc0bd49f58df2 0x12fc4734a678dd2)) (q (w 0x2b661e385869507 0x1b8a575c1cd057d 0x1ba2579c6a10c3a 0x30763118c1b8a3a) (w 0xe3e0068007071d 0x30a6473870511f9 0x1b52617c24703b1 0xe4c5a94c31866e)))) (q (q (q (w 0x2e0c47e4b53872e 0x1ba25c1c7050df2 0x14b43744c358a42 0xcd43684c378c46) (w 0x315630086b718a7 0x238a600c6b71801 0x131447c4c5b8966 0x1a542d28b5298c3)) (q (w 0x237c4408ac098d3 0x1a5c1ca83930b82 0x12f447385090d5e 0x1b9a560c8e30d36) (w 0x1a645f6c6e317da 0xe541c9817298d7 0x265e4cb8c6d8d2e 0x1fac47a82930c9d))) (q (q (w 0x111c22984510c1a 0xe441c983e10ae6 0x16c11447eb872e 0x31c64be838298df) (w 0x152a639c6230dd1 0xbc44564c758a42 0x31e6148865098ef 0x31ee63b84bf100d)) (q (w 0x2eea1c7c00b071d 0x23cc1c74bbb8be6 0x31f6131864c871f 0x138263fc24d0c11) (w 0x1ba2640c5170d7a 0x2d4a641c433086a 0x92c3044b538d2a 0x23bc2ce8b60990b))))) (q (q (q (q (w 0xe4c34c869b1202 0x12f447c4b61872e 0x114460a4c7b98f6 0x164c63d88e707ba) (w 0x2d4c4774c878eee 0x237c2eb85c110e6 0x164c45687b3190e 0x12cc4cb88e296a7)) (q (w 0x265e5a9878d115a 0x265c3d68b610d5d 0x23ba5a9c8ad0d2e 0x1dc460a859d1422) (w 0x239c46f845116a6 0x316c260899718f6 0x15ac24882ba932f 0x23ac5b0c1cd16a7))) (q (q (w 0x1a6c47787eb0b32 0x21f435786650cd2 0x1e3444087b30eee 0x1314403869718da) (w 0x31ec47384c111be 0x2b0448047eb915a 0x23bc4758c5d0c3a 0x1fac4398c69146a)) (q (w 0x31b43c687770f66 0x265c47a88ad092a 0x130446f84c5100e 0x2f843c447eb98b6) (w 0x238c47784970b2e 0x1ba435186a10a06 0x25a433d862314b6 0x17ac2fd88eb071e)))) (q (q (q (w 0x26c456f84fb09e2 0x23cc1c986b7131a 0x1a2c1cb8391072a 0x21ce45687eb11f2) (w 0x23e243ec4590c9d 0x192a440c7eb18ee 0x8242ee48df8c4e 0x28d6641864c932f)) (q (w 0x1b342a2828106c2 0xe3c439862311e6 0x240447e84f109f6 0x1be438288c511ea) (w 0x31ec47387130e1e 0x30a21c7c7eb11f2 0x2b063f588f918f6 0x23d438988c510e6))) (q (q (w 0x239c37c89010e1e 0x21ce3f588f918f6 0xe5c1c885970aad 0xe442f988ea8723) (w 0x1e2447785eb0f4e 0x1b9424b86a112f2 0x27d41b086250a06 0x224433e88730a8a)) (q (w 0x23d44808b830d6e 0x1c4c38786f9118a 0x239c1ca88f30726 0x1fac47c868b18f6) (w 0xe3e560838f115a 0x238c44084b5100d 0xaa416c438f871e 0x15ac61785668723))))))) (q (q (q (q (q (q (w 0x7dc11343978ce2 0x21ce35582dc8fd7 0x2206262870f11f1 0x23f44628c3b1201) (w 0x23cc38287130df2 0x220463088f5071e 0x22b61ae82d29103 0x2a0a471c4f712f1)) (q (w 0x7dc16c48819102 0x23be33982d891d7 0x26c2479c0db16ed 0x33c15d48fd98c6) (w 0x183452d40cf839a 0x15ee0f0857a93eb 0x15aa541c1cd141d 0x1941134ac18922))) (q (q (w 0x1c2c4ae4b838b8a 0xada5f0c95711b2 0x1cea60ac1cd0546 0x9f4114473b84f6) (w 0x1aa416a4c2983e6 0x316e3508586985f 0x16242c586a707a9 0x31863548a188d4f)) (q (w 0x318e30e86a10b1d 0x90c634c02103b1 0x233a636c5690ace 0x1ddc0e683e50b32) (w 0x82c060878d0576 0xefc09084991496 0x3c408d805108a6 0x7aa63bc1951156)))) (q (q (q (w 0x31ee2b9857704b2 0xaea643c5510f91 0x28ea644c2a101c2 0x1adc57086d10ac2) (w 0x16741de4c8b9666 0x2c0068794877b 0x1c92646c817000e 0x308a647c48101aa)) (q (w 0xc2c11c4c2393c2 0x324636986cf0496 0x28241958a611145 0x1c5f14a619292) (w 0x16e46434be39292 0x9cc221862e990f 0x32563378aca9927 0xb5264bc4bd10b9))) (q (q (w 0x1aa443182a114de 0x2c9c4d2849894df 0x130442c4c99877e 0x21742848c991937) (w 0x8e264ec1b7097a 0x87435d8247174a 0x123c36986d5167e 0x2ddc19886af16fa)) (q (w 0x1d2264fc69f10c6 0x328652382b90166 0x313c16a81ef1412 0x1a7c15088631662) (w 0x216464c88609947 0x170c28a885f194b 0x8a442d85cd0bae 0x39c0db8031021e))))) (q (q (q (q (w 0x175c2e18ca4994f 0x12cc42d4ca5836e 0x32ae06b8b169953 0xa8408180ff0e92) (w 0x32be380885c995b 0x21544358cb1897a 0x2efa659c35906da 0x282415b89e1038a)) (q (w 0x32d615088631966 0x1d242a98315016d 0x7140fa81f70472 0x2de34f82a110c6) (w 0x215265bc0d50e91 0x32d44358c9f1962 0x32c637f8854993f 0x8e44f0835310d6))) (q (q (w 0x327c61981d310ca 0x218c6598a09056e 0x1d2264fc69f0542 0x32d60598cb381c6) (w 0x32e664f8b31189e 0x219465c8b771961 0x21aa658c69f1866 0x322e4318cb11916)) (q (w 0x2efc43584c7195d 0x327c65188631916 0x32be17f884e898f 0x32c642a8c9f1946) (w 0x217442d850d1931 0x4042648105106e 0x1ff265cc0e7036e 0x131c42c8cb91962)))) (q (q (q (w 0x80c42a81fd10c2 0xb546278b3116ee 0x2efc435885f0542 0x327c65188631916) (w 0xcc465842038d3e 0x48c3a487fd148e 0x2cc462782030166 0x329c4354123993e)) (q (w 0x218c0e2821d13c2 0x42c41b803d189e 0x12f4386885c8407 0x2192263c12310d2) (w 0x5bc5874c8b8e12 0x77464e886b0312 0xf416780e710be 0x29ac0fe886104c2))) (q (q (w 0x62624a8a0f10c6 0x216c0c485c71915 0x7b442e8b330966 0x82408d812310d2) (w 0xf465a84c710aa 0x626150803d1942 0x2bc443586f3192d 0x48c43482a10312)) (q (w 0x8a20c4c4c710aa 0xc401e82031046 0xadc0598749189e 0xa844318a470572) (w 0x80e1ac8c1683bb 0x62442781dd14d6 0xa8443184c710aa 0x35453841898d3e)))))) (q (q (q (q (q (w 0x218c5358b31064e 0xa840c48123163a 0xb640fa8cb30d3e 0x29ac150832714e2) (w 0x62458e8b310246 0x215465788630d3e 0x1a7c58e886314d6 0x85c65741dd8312)) (q (w 0x2de0e680b6864f 0xadc16c83270d5d 0x62434f82a103ba 0x1bcc0f6885c864f) (w 0xc9c42a8acd10d6 0xae415b80b7109e 0x2c7416c81dd148e 0x1a7c15081891662))) (q (q (w 0x2b8a05bc12310d2 0x21ac4328acd024e 0x1c34379870910aa 0x21a443184c910ba) (w 0x2de05b87fd0246 0x15da091c4c50ff9 0x6ec0db8693077e 0x77630785748313)) (q (w 0x2702193c0e30825 0x1bbc4334413821e 0x278416a44c7816e 0x218c15d8a49042e) (w 0x2152264c6a50542 0x1d240fa8af10606 0x132406d80d50ffa 0x21ac05b88670542)))) (q (q (q (w 0x1c1c42a4577898e 0x2702587caf11383 0xa84587803d159a 0x1ff2587c0b710ce) (w 0x285c07f8c17860a 0x2c3c3a480d51492 0x2dc43382a110c6 0x15dc42784c710d6)) (q (w 0x2c3e382885c8aef 0x322e05b88670976 0x27842ee8a6f1381 0xa844318a49162e) (w 0x38c26480b710ce 0x322c263886b0aee 0x132637c886a898f 0x2df40e2821d0fc5))) (q (q (w 0x131c43488630662 0x270638988548aef 0x29be05b88670aee 0x2c6c5b68adf173d) (w 0x1adc150886315c2 0x322e3878864973f 0x29bc2638869173e 0x219c26480b710ce)) (q (w 0x7b442744c9816e 0x15de264885d0aee 0x308a537c6fb10d5 0x21ac4ce89790c72) (w 0x13dc38886fb10ca 0x21a405b886710c6 0x2154264885d098e 0x35c22744c78aee))))) (q (q (q (q (w 0x40c07f8748889f 0x15de1508ab88993 0x3544cec3270e91 0x2e7e15082d903ea) (w 0x325e0e58017044d 0x2784537ca6f10a9 0x8a415a81c51046 0x325c3a48031044e)) (q (w 0x2dc4338863059e 0x21a264ec0b3098e 0xf44ce4c9f8e0e 0x2e7c0598c9d05aa) (w 0x1bdc432499d8542 0x8a437d88550522 0xb4464b87490062 0x1a9443584c70166))) (q (q (w 0x131e05b8867133a 0x1bdc43282910fc5 0x219c43182b5038a 0x2674352886b016e) (w 0x1f8e1ac89de8e93 0x218c3a482b714d6 0x2152263c4c70542 0x21ac26387498df6)) (q (w 0x2dc433899d0d4a 0x218c5048c9e898f 0x44a4cec0b710ce 0xae205cc1f50172) (w 0x304c26382a1133a 0xa8437d886b0d4a 0xc9a4cec0b710ce 0x218c5364b9f8542)))) (q (q (q (w 0x267442a84c70542 0x2bc4377886a94db 0x2ddc4348a6d03de 0xa84263899d10aa) (w 0x21a2263c0b710ce 0x1a944358b770dde 0x21ac3a480b710ce 0x1d2605b88670d4a)) (q (w 0x26761ac836d14dd 0x29b664c84c310b1 0x29b2537c1b70a2a 0xb540fe8861036e) (w 0x216c656885f133a 0x219c58e80e7020a 0x1ba2536c2a1016e 0x2c645368c138a06))) (q (q (w 0x7f44308a6f10d6 0x2dc433899d05aa 0x20dc082885b0542 0x39c656885f0202) (w 0xc143fe8749163a 0x2dc43384c7109e 0x12a60fe84a8820b 0x35c1ac84c905a5)) (q (w 0xc1418087fd10aa 0x131c42780b710ce 0x38c65b44c9820a 0x41608284c903f6) (w 0x2152264c0db16dd 0x218c5358a09193e 0x132408280b710ce 0x219c263884f182e)))))))) (q (q (q (q (q (q (q (w 0x36c57440b7816e 0x131e27b86ce820b 0x13e4264c6070da1 0x12fc17887fc8e93) (w 0x214a41bc0b710a6 0x219a4cec0b705e2 0x326241bc837097a 0x1a6c43588610a12)) (q (w 0xb22536c1b70d32 0x1edc0b687670696 0x140c2848b2710d6 0x1abc2e18ca510c2) (w 0x6e60dc81b714da 0x1abc332866916a5 0x6e442f85cd039a 0x217405b885301e2))) (q (q (w 0x6e664d8ca9106e 0x1a5435785c310c1 0x6e40914a6f8d0a 0x6e605b885314de) (w 0x1e3c24c80f10245 0x16941df81890f6a 0x216c4308c9b0a12 0x1a6434e869b10d6)) (q (w 0xbb4427469d8d5e 0x6e605b88530372 0x48a537c19b070d 0xbb43fe41b98372) (w 0x305e3508a5a96a7 0xa445ee4c978c3a 0x218c198838515be 0x270435b886317b2)))) (q (q (q (w 0x219c41b885d10d6 0x20dc42e86f90372 0xe124e0c1b910ce 0x27046454bdd8662) (w 0x20dc42e81b910ce 0x20de3068c128373 0x2d4a4e0c5d30d5d 0x214c2eb884f0996)) (q (w 0xbb40914b53816e 0x622609c0b710a6 0x21842f6867f0cbe 0x17342e1886510be) (w 0x2164609884f0ba6 0x6ec0da859316a6 0x12cc42d81b910d2 0x6ec0db81dc836b))) (q (q (w 0x29b45b0885e8377 0x216c260885901e2 0x1abc33486650966 0x12f442e869d109e) (w 0x48c05b8853036a 0x2dc3838866816f 0x21a20dac1b910d2 0x2dc43381b90e06)) (q (w 0x217c2f68b6483bb 0x162c21886a68cbf 0x1a9e30e8a328d3b 0x3052536c19b18e1) (w 0x26744334b538642 0x25a43b2499d816e 0x1d9661f8b0914d6 0x1c14435885d0356))))) (q (q (q (q (w 0x218c0ee88650dde 0x2dc43381b910d2 0x6d442a899d0ffa 0x6d61ae89f0816f) (w 0x217443588650356 0x6e638286ef0e06 0x131443384bf161d 0x2d942f6886483bb)) (q (w 0x164c2e685d310be 0x1abc05b88510d02 0x2dc42882f9109e 0x197a4cec69f0f4e) (w 0x197e05b88510d02 0x1572587c3a90925 0xbf44334aad955a 0x21440ee87fd133a))) (q (q (w 0xb8c429499d816e 0x21440ee87fd133a 0xbdc428499d816e 0x188c43e4b61816e) (w 0x214c0dc87fc90fb 0xbec17282fd109e 0x2d8442a80b710a2 0x21ac0dd88608373)) (q (w 0x21820ddc6990d36 0x130442c81890eae 0x6e4433899d0f5e 0x21940dd86ae96c3) (w 0x1ebc0dc886716c2 0xbe442741bb933a 0x21440c488610b86 0x6ec64d8189816e)))) (q (q (q (w 0x26743d781dd0ffa 0x21420ddc1b910ce 0x214a0eec0b705c6 0x6e443381dd1666) (w 0x219c09181bb0b26 0xa9c16a41b98372 0x214c17187fc8377 0x2144357869f098a)) (q (w 0x19b424941dd816e 0x2d2c0b6886a933b 0x47424f85030a12 0xefc59387b50f1e) (w 0x2194430885d08a2 0x170c25e885910be 0x213c2eb85cd0ba6 0x1ff417a82f910aa))) (q (q (w 0x21440db82c1098a 0x164c0dc8869016e 0xb8c09141b783ba 0xe2a0eec0b710a2) (w 0x77442945d78336 0x18942a241b7836e 0x21ac61d886483bb 0x1c4c42a86f90e1e)) (q (w 0x1aa4254485f90c6 0x26c43e685448953 0x2d86354886306ba 0x1ff425f885f10b9) (w 0x219c17282fd10a6 0x21440dc8869036e 0x90430341b7816e 0x1abc1c28b550b6a)))))) (q (q (q (q (q (w 0x1adc64b854516c2 0x219c1ae87cd10c6 0x21ac34b88530d12 0x1a1434988610d1e) (w 0x62409141b9836e 0x197c42c87a50f5a 0x1abc2c985b50b82 0x219c34988610d0a)) (q (w 0x6e443481b70d12 0x48c12e88648247 0x219c34988610d0a 0x213a091c1b70d12) (w 0x2dc42885c305e6 0x1a24433812310aa 0x1abc0db869310c2 0x6dc34488670d0a))) (q (q (w 0x216a0c4cca90247 0x1b52091c123096a 0x119432841b78bf6 0xbf43fe41b98bf2) (w 0x219c05b88510246 0x220440340b78312 0x5d60ba84408247 0x9720c4c42118fd)) (q (w 0x165c594425d8d42 0x170634d8a128883 0x104a32fc6990dcd 0x16fc61444138d56) (w 0x201e2ca8b628ffb 0x2d52415c6b71055 0x1a5c0b9484f8d6e 0x2026001880882e7)))) (q (q (q (w 0x1f32428c6a317dd 0x1a4c3af47cd8d52 0xb1e34a82c68ebf 0x2c4a0abc6a502ad) (w 0x101429948538a86 0x19942c745318a62 0xc0407745338b16 0x163e34c8c328b17)) (q (w 0x2c82067c2a5019d 0x1a3440348558b36 0x201e02e88088d1b 0x2ef23e6c36d0f99) (w 0x49c42948098d46 0x221c02e89dc90a7 0x216e0e28b7c90b3 0x217605b80c716b1))) (q (q (w 0x275242fc00d178d 0x13fc070833d15a2 0x13c501880a867b 0x17ec1468650809f) (w 0x2db46008b2c851b 0x142c46e883f0d32 0x218646a85030a12 0x2cfa431c4b31195)) (q (w 0x1d1c5474865891e 0x12640ed8791141e 0x2c741b580e71346 0x1a7c24a8a090676) (w 0x21a624782b890cf 0x21846338867167e 0x1a7c15088cd032e 0x201402a820b03da))))) (q (q (q (q (w 0x153c2c9833d11aa 0x218c1df8693119e 0x23442e385d310e2 0x13142e888c90b76) (w 0x1744599820a8ba3 0x73459388ce8417 0x218e114822b03c2 0x31941f2860d146d)) (q (w 0x215c467854f0b32 0x218c022842901aa 0x1ecc63b87e90526 0x1e443c687470eee) (w 0x232446883bf0932 0x1abc26086690d36 0x218434b80f10416 0x12f425988cd1196))) (q (q (w 0x20142e88b331156 0x3a424e420b898a 0x3a634983bf08f6 0x2dc2214c5d31665) (w 0x16c1ce45d18d4a 0x1efe33a80190f7e 0x215e34486931285 0x153c2b9c3bf0ae5)) (q (w 0x2564377895a90c3 0x2e444914863965e 0x1d6e49a875a90cf 0x1adc435c6a50ced) (w 0x17ec19d86d49103 0x9e01381ea926b 0x280e02d81f5044d 0x2482509c70f12b5)))) (q (q (q (w 0x1e7c29e850b096a 0x24f42a785590f56 0x19bc3688adf0bd6 0x36c15f82b9037a) (w 0x2374198870f12b6 0x1e7e38289610e26 0x2b8c51bc2f11185 0x25543cf881f0362)) (q (w 0x256c38988dd0a6e 0x114c04f815f0e1e 0x68c2df87f7128e 0x1c3c4ad8c6f0352) (w 0xbc440f479f82fe 0x25f4426879f151f 0x7c439d8385071a 0x255415181c50472))) (q (q (w 0x230c15281cb0ede 0xefc24e479f8542 0x17bc2ab4b138d26 0x17be32e86530746) (w 0xfa655883e90925 0x2c8635184830959 0x2ca60cd86e50a61 0x4bc597c0e71931)) (q (w 0x2ca628189151652 0x24c425085d71085 0xefc59386ed0f66 0x249425a89151652) (w 0x7840f9826d04d2 0x241c535873b0442 0x18c4948923116a 0xa8c150866f0cd2))))))) (q (q (q (q (q (w 0x130c06d81cb057e 0x107c04145d7864e 0x247a041c48d0046 0x12844224a299452) (w 0x1ed4593893d116e 0xefc1f08a2b0eee 0x211637989128943 0x1bcc4a34b299222)) (q (w 0x28a459484a1128a 0x1b942ec864d088e 0x164c0f081f304da 0x1b943778b5c8943) (w 0x1794203840b129a 0x182c2508a6b0eaa 0x124c1d083b50762 0xe04110822b0106))) (q (q (w 0x18c0d4819b06fa 0xcb4150866f0cd2 0x72c15f832f0662 0xc9c33a84c301b6) (w 0x2532041c4c5096a 0x1b9439d829110c6 0x25521d8c3310716 0x25f44a8894d0dde)) (q (w 0x9b411044a186c6 0x28a62f28a6b0e76 0x28a433786690761 0xa8408c84a10546) (w 0xafc1968331064e 0x172c0c441198396 0xed4505856d0046 0x20c08c812e8763)))) (q (q (q (w 0x12d426283b10bae 0x72c15f8afb0662 0x124a041c0db00c6 0x10241cc81198a02) (w 0xedc24943b187fa 0x175e382894c8943 0x2482594c6ef1425 0x2132286c50d0a16)) (q (w 0x143628688410a12 0x2ca4420c70f12b1 0x255c582895c9653 0x1c3c4a44b299652) (w 0x2dac4ab4b59929a 0x2106382884096c3 0x1d9459a4b6396c2 0x2d96198894d12ba))) (q (q (w 0x1d945b8c6f912c1 0x2d943828b9192a2 0x49c19884c516c6 0x29ac2eb875496cb) (w 0x4bc1c0822103e2 0xaec33a83b100b6 0x20c06d80cf039a 0x2d941978331098a)) (q (w 0x178c23a864c8baf 0x17645358401080e 0x88411581f903e2 0x4bc51481a90702) (w 0x19d415283b100b6 0x130c04180db0576 0xcbc1908331098a 0x4bc1be86e49453))))) (q (q (q (q (w 0x199c24089550f7e 0xedc28084930dde 0x10042058951129a 0x130c06d85e90bca) (w 0x2ef61978331098a 0xcc45e3c70516e1 0x2fbc59a895c97df 0x304e19886e517df)) (q (w 0x10c2be843b07a5 0x7c46378c1304e6 0x15f6333866d073a 0x9cc31383d30085) (w 0xffc26b84a09827 0x1ba45f74c298a5e 0x304c13a80991852 0x2660f883310bb2))) (q (q (w 0x31bc04c87fd16c5 0x130c2be83b103e2 0xcbc19884c5096a 0x20c5de873b14d6) (w 0x66c2eb8a290642 0x36c5b2812f06fa 0xffc26d84a08133 0x15f62408c8f0286)) (q (w 0x36c097819b0132 0xcbc19084c30106 0xec204cc5d716ca 0x462097c0db0f7e) (w 0x1a2c4594119876e 0x45c2be468b8d12 0x264096805b025e 0x175c5148bbd0e76)))) (q (q (q (w 0xcc4190832f16ca 0x130c04180db065a 0x22fc34b891c8133 0x13c45e9412f8d16) (w 0xe6c1e78b291396 0x4b411485d90b22 0xe141c6827112d2 0x130c11b871d04f6)) (q (w 0x19bc3348aeb098a 0x71415c82a50ce6 0x8e21e7c0db057e 0x131404183cf16b2) (w 0xafc0e282b90546 0x2b921e7c0db0132 0x19bc4a685e30e0a 0x131406d80990572))) (w 0xbaf 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,163423802475829895813851561988),(3,1053962173398220933),(5,1053962173398220935),(6,1053962173398220947),(7,702641815212294172),(9,124521868339641412000743429),(10,515044718053547161499015979150),(19,10846928735012546469897),(22,129659876868988179732037639),(39,900803498021822473),(57,126035128835749417312296977),(65,8265010639267106594949),(74,1053948427824783505),(76,67706967192911532388458593),(88,130869245464505973024653331),(91,35),(92,529893651406141811864989008023),(102,7121258459652959666300),(103,1031423831812808851),(110,846776247090651269),(116,12618036865012607426579),(119,1376296),(126,118476722705714804257079302),(130,1139516820744831129),(138,963870386419859607),(139,8633945517992719941791),(140,41875306811277514382897298060581437572),(142,1062183989246545999232332513305),(145,548888),(151,136353804632183),(155,7748434239113395355795),(171,9408893441962749083820),(173,67405731727066671241920652),(182,1148557009912316094),(185,12617964804669589348377),(186,122607224676495),(193,3189150858733221330172583010611119795462086660),(196,138554573168781),(203,864776896871931929),(218,9408924951217222000800),(219,1139543211641372845),(220,9335137996365679403184),(221,1107989974488637606),(238,77078356138432824461500605),(245,10846928735012546469894),(246,1843241),(257,9076667379610442653865),(261,9335174030108285902912),(262,1116992771199410201),(263,1116992773347541033),(264,8634089642526913167519),(278,14499618255385133416482),(281,72846562326915467196104877),(297,9076653868811560345735),(302,140204444623079),(303,130870278536229392593764366),(306,4990002658265853808802149428289682),(315,4990002658265853808802149428289685),(316,3449191),(326,9335137996364538290321),(355,124825428261900238379860023),(358,2542568099300901199494519804879232591740412044),(361,104465886920854),(365,2892057),(388,128150638163960843855085594),(395,1108009767241474203),(396,15200585535083281694788),(403,99517749076101),(405,1139539361270186141),(412,2924873),(414,16980025501),(417,1135012671898681500),(420,1008911878036791392),(442,628947897528820497584986701972),(455,1491011),(456,1107986124788383891),(459,70126147096801536703266948),(460,108311694327940),(461,109411205955716),(462,116008275722372),(463,124804368744580),(472,623989487394065231656483078276),(475,1026932878649892996),(478,108203214796074095909396553),(487,72543814187517017588965473),(489,1035945575865450695),(490,963883583378350214),(491,1035941177416278150),(492,1035945575462789254),(493,1035945575865442438),(500,8117513258868225253510),(508,15053020595190753755202),(510,112709740839044),(513,113809252466820),(516,120406322233476),(518,8634116662475879710870),(521,968374537145360519),(531,108203214755541699263078479),(532,136905372393641),(544,13208413748962578186278),(551,824258248953766021),(557,62569327548887949571621000),(566,1148555909729329329),(588,1540282755446259734),(591,12618009843414641926169),(592,68916889231294380517785732),(596,8781695141208258961583),(597,122608969900183),(611,139105000063201),(612,76473782543651418662207660),(615,12986944727088527310875),(616,135802303979668),(617,107598678099293235598630948),(618,126035018123768025208995866),(629,139654889152577),(646,1144031963700273247),(664,1144037465621446814),(665,1071984270166769830),(669,99136086640974748803342353),(674,1139539361538744494),(681,15436906723),(697,886400735498763035597200875593),(699,100617461989529),(701,108205022599515166208704582),(702,37887054822359237049216086208270196868),(709,11275280449),(711,140204444623077),(721,1035937873579024425),(736,1121527164670107874),(744,1148557008100057247),(747,71032656912998731120582753),(755,1144019866857775168),(759,107598567378292547061915721),(760,107599010100150317097787465),(771,1080994217999302828),(772,1135039063399170220),(773,1135037413527748780),(776,99136086640974748669124625),(780,13503521126143398363182),(781,13503584177088541343790),(791,1080995317645164718),(792,1144046262788145326),(802,8892398124745748889788),(811,3383639),(815,1148555360644874430),(816,126035018231867610875183154),(838,13208440776058035019846),(840,77078097870479701925355686),(846,589329584920792349826102902918),(851,5172638443557390542735124527972524),(864,1144052860663316666),(869,139104060407987),(884,140203706269886),(885,125355601207437),(908,14499438098204019703812),(909,14647012050793696116740),(910,106115489980583),(911,126033025614159698469126149),(912,14942159955973048942596),(913,15089733908562725355524),(914,7748447747163028619411),(915,1022563257273840241868556894227),(916,129660319644891343849947155),(917,3547445),(918,14499618272979467206722),(919,3318031),(920,3350799),(921,3514649),(922,3547421),(923,3187055),(924,1026918033095172228),(925,1053948428160475305),(928,1135006070667681844),(930,3252519),(931,3547417),(932,626473226597592433227891966124),(933,614092617205122999913261350983),(934,3547423),(936,756685010740740136),(938,869298644079460476),(939,16712081639),(940,3547433),(941,1026940575633997924),(942,14610298719827390726178),(943,124825649627337670324174870),(944,900800198816596040),(945,77078245421935184387170482),(946,9408924973757881557152),(947,3547447),(949,864771401797632064),(950,1134987379439861884),(951,1143994578694602878),(954,3449161),(955,3481929),(956,15827774833589406449672),(958,1080944183911415920),(959,14610298737421724516418),(960,9408924976509412130988),(961,963850593599782998),(962,819735405523927094),(963,2924887),(965,1135011022027219100),(967,3514711),(969,1035908187637710950),(970,684627416702812184),(975,190082996391626009563437513294095195801088067338207305),(976,1008886589873487968),(979,3416421),(980,3449189),(982,3383655),(984,38884340957047103400135936313234882695),(985,3481959),(988,810728206269186100),(992,9335106467317849448593),(993,1117012568181407864),(994,8560329705973257527462),(995,1148553160883159219),(996,8560329705973257527465),(997,9408893443614701092999),(998,1148544911525994671),(999,3416445),(1000,1139548160584810669),(1002,3383679),(1003,9335178533160573698252),(1009,869295345141883030),(1013,8560329682331811217544),(1014,1053948428361777309),(1022,1085494515534733448),(1027,8523422693281852891271),(1028,631425893486019173394882666655),(1041,70729281750959153810415793),(1045,9408969986663605567636),(1051,140200484135007),(1052,1035925232349929606),(1056,138554572218465),(1058,1144024264904286280),(1063,140204712763580),(1064,77078356133924276226678990),(1065,4523492377869821477881241731743884),(1066,13208364209366676987945),(1067,136354877857879),(1068,74960817064825511073480744),(1069,9334921796642577686697),(1070,14942159953224739758086),(1071,8634058124478226407589),(1072,886400735498763035597402202185),(1073,139654890127481),(1074,9335079425378314682517),(1075,1144039664711049316),(1076,121508652818610),(1077,9408965501757622247602),(1081,7932955736241568268438),(1082,9408893420521936748694),(1086,9408924972659309617328),(1088,9408979012556504359090),(1097,8486403092793753395252),(1110,1148524020133838998),(1111,9408924974859943280809),(1123,631425893670432554441829171358),(1135,8892393620597305114799),(1136,65969876167093161302309371872576454660),(1137,140204713017569),(1138,77077913385045456571408520),(1140,9408924972107674493094),(1141,9076838516396282683542),(1142,6752319063033396625460),(1143,1108010315185176726),(1144,139104060145821),(1145,1139516820879220889),(1147,1148524019664150688),(1149,12654934852911363571720),(1150,9408978994413220364461),(1151,9408979016953410019488),(1153,8633945524590527905937),(1164,981902380337037398),(1178,1139543211641315501),(1201,77078356160951922109980853),(1202,12618036868861838114889),(1203,1107989974220185750),(1204,1148546560793501868),(1205,2810185),(1206,1481735960290443286),(1207,255044061059611549399232200712),(1208,1071984270166614182),(1209,869295345209041056),(1210,12654610563498200170504),(1211,136351657132073),(1212,140204713017564),(1213,1139547611097506012),(1214,1053948428495978655),(1215,108203214782563847118823494),(1216,98964100153396),(1217,105561169920064),(1218,10268639304),(1219,136899398795288),(1220,8053653528),(1221,98966314745908),(1222,140204712886460),(1223,9150310206077084893214),(1224,1148557009375502556),(1225,77078356043831385575424064),(1226,869283249036984350),(1227,9150634525732254580777),(1228,1148557007965921461),(1229,2892119),(1230,138003474841748),(1231,123155570753608),(1232,10268442696),(1233,963857191877664901),(1234,2941271),(1235,1148518521434792086),(1236,1148518522240098454),(1237,105563384512576),(1238,968378385771675798),(1239,58035006949893827085934615),(1240,140204713017532),(1241,100065826373686),(1242,8412724170455587283040),(1243,1085473625686220960),(1244,1139543212245614780),(1245,139104060145843),(1246,1148550412171165868),(1247,9408979020804787806397),(1248,136905708413097),(1249,12617949331),(1250,1116992771199508521),(1251,1085473625820594345),(1252,846776247359185044),(1253,1139548159443738805),(1254,1148524019664019609),(1255,1148522370866495638),(1256,9408852893621573304462),(1257,631425893227580086235621040293),(1258,1139548159443640477),(1259,139654620700759),(1260,9335106464568734785710),(1261,1053947328648847525),(1262,1116972980930379896),(1263,855784546259771542),(1264,1148546560659218604),(1265,17114800360),(1266,6641553030194527731764),(1267,7895931627206777421888),(1268,8633945521841279074461),(1269,1148518522240155798),(1270,1148550411030347951),(1271,1080947481573335064),(1272,1085473625820438688),(1273,9335137996364538290345),(1274,1148557009710727279),(1275,968374537145335958),(1276,8892402627794479456421),(1277,8892235973167320187016),(1278,1139516820409262233),(1279,1044961022799585444),(1280,1148557009711120606),(1281,8560113501852780404871),(1282,1031427681043259565),(1283,1144046262788087982),(1284,1139539361270243502),(1285,1044961022799282309),(1286,136351656091689),(1287,100617461989524),(1288,16712007911),(1289,1144046255204147297),(1290,9335097462319832735940),(1291,9408893420522138075286),(1292,9224480046622017282231),(1293,1053942930132549804),(1294,9335160511064878760114),(1295,8892384591955962888349),(1296,15200585535083281694728),(1297,1085498367650955437),(1298,9224480046622017315003),(1299,140204578291884),(1300,4624944045107825187933300284661910),(1301,3514697),(1302,1085498367650693229),(1303,1053948427489239197),(1304,869298093920936096),(1305,623994626362167588914137006252),(1306,77077913403062605470744752),(1307,1144014369366941721),(1308,272378244514514778272773226518),(1309,103366375415972),(1310,8634116660276118233255),(1311,99136086609449551411879944),(1312,6653259296077903065507973193605145),(1313,99136086640987943144570948),(1314,136351522684969),(1315,103366375415941),(1316,99517749108884),(1317,105565331554329),(1318,2109568691251538281200733216997384),(1319,900799097895395409),(1320,9335097462319832473764),(1321,9408965512754617655479),(1322,7121298999746992791697),(1323,105565331456025),(1324,9224227824150620070042),(1325,1148557009711120574),(1326,6715326459403781218327),(1327,1080969472208805952),(1328,76473413379056670485979157),(1329,963875880957648982),(1330,7674638256168252850185),(1331,77077212210581484134981782),(1332,1126035161940942995),(1333,1053948428361834670),(1334,70729281737441757120159897),(1335,869299194304913561),(1336,76169411045732989051043988),(1337,136905304703072),(1338,138555176222816),(1339,1080987064260624449),(1340,9076843046387410083975),(1341,1085498367650930864),(1342,113260906135695),(1343,7748766872050519959116362566647870),(1344,103367843513964111937658905),(1345,1031424932129874068),(1346,8633945525689905315985),(1347,9408893426020165877905),(1348,139100369068205),(1349,21103583736698346516996984514950627336),(1350,99136086640974748803276808),(1351,1143997876692525111),(1352,136354542321736),(1353,136349642825769),(1354,17613853160286055090968586459025743899),(1355,9408965512753745215647),(1356,9150553435095270719608),(1357,1117024657507065976),(1358,9408947495606255337644),(1359,9408915966561176993964),(1360,596759340850327303037004316812),(1361,108505778332911723763974206),(1362,72544367589844176610787472),(1363,59489889687644719326842746525016703014),(1364,77077654945958849548648596),(1365,139654083846209),(1366,7221082575991346526734764930252836),(1367,138554572218433),(1368,109413554888838),(1369,940872213290279999756806357052),(1370,1026924081684324520),(1371,1013416031648350365),(1372,99517749035161),(1373,21103969179244283554915497800689565758),(1374,1107994922022486151),(1375,1148518522441425049),(1376,1044961022799282325),(1377,8892384591956298432671),(1378,9372081014208897974367),(1379,1107986125592780823),(1380,103366241173657),(1381,9076667379610442653856),(1382,1148524020133961878),(1383,103366241173637),(1384,138001327235220),(1385,8892384591956298621088),(1386,1040435979809603759),(1387,1013432524658426032),(1388,74357719601440902302261449),(1389,7261949424761318277198634274832406),(1390,1144050654995521560),(1391,1139548160853319868),(1392,9408979016953141584053),(1393,8892384591955963060384),(1395,8855401035659521876039),(1396,1139516820744831124),(1397,1031427680908943508),(1398,139104060448956),(1399,124807187701924),(1400,1148524020133937318),(1401,1148555360108077278),(1402,66497856896837421320347796),(1403,99136086640974748669059080),(1404,1144052854018744344),(1405,124806717800596),(1406,9408965512751396298927),(1407,76473192193778621430956192),(1408,8892402626148500578480),(1409,1067447680156934276),(1410,1144050653183541361),(1411,99135754491495030840434705),(1412,1085473625216491680),(1413,1144014369299832886),(1414,1040432131183132807),(1415,1031445275041407124),(1416,886400735498763035596462563366),(1417,12618036865013211799574),(1418,9298023808193663434908),(1419,1031423832416747653),(1420,1108016912255041711),(1421,1148557005482770607),(1422,1107986125795221654),(1423,76473819410093227761827990),(1424,9408839397120100843670),(1425,77078097884015242771964081),(1426,1080969472209002560),(1427,13208332683068834390054),(1429,1130533264211607716),(1430,77078097852481245260644511),(1431,45640750174646680762785830),(1432,1121500773102297238),(1433,16712007863),(1434,1144050653183541345),(1435,1080994217999302821),(1436,1080994217999442085),(1437,9335165022361691324597),(1438,1148557009710989502),(1439,9335079442970970595496),(1440,1053948428160475281),(1441,1148555360442638431),(1442,7121262956098378498064),(1443,9076667379610442522774),(1444,1148557008100319422),(1445,869299739899117598),(1446,77078171589914098054824056),(1447,139102986404027),(1448,1148557007630377119),(1449,1031430430090764457),(1450,1148557009979285692),(1451,9408979024650863870072),(1453,981897982156210240),(1454,1144034165945630846),(1455,9408708775685859311775),(1456,1135043461646319713),(1459,76774722469722402436710526),(1460,107599010140684363347304516),(1461,1135043453593198689),(1462,1148557009375109293),(1463,103366375415956),(1464,1144052852139696225),(1465,9408924967160811806901),(1466,886400735277397600364078424137),(1467,1139516820879220884),(1468,9408924972660920287408),(1469,107598678076773038438522948),(1470,1139516820879220900),(1471,1148524020469522608),(1472,1148550411634589886),(1473,8523301078498788278405),(1474,120960709066900),(1475,72846340826363998915141768),(1476,99135754491495030974652441),(1477,99135754568059523376398344),(1478,108312969494662),(1479,9335165015761937146024),(1480,623994624701721891910628352097),(1481,968378385771700374),(1482,9297974246605583335548),(1483,1144019866589339712),(1484,138551350992993),(1485,77078356138422927581773888),(1486,1148557008033128636),(1487,100617462030469),(1488,631423777865780788653567762589),(1489,74357830281905344559374511),(1490,869298094457880751),(1491,869298094457880735),(1492,9408947493957323702462),(1493,1108007568553853078),(1494,77078097884013042943402156),(1495,99135754586070623149162501),(1496,106115154485405),(1497,9335169515515287289976),(1498,5132058769069615777323930699219132),(1499,9150670547930928717944),(1500,1135043454063018081),(1501,1139543212245352635),(1503,77078356106901576333303976),(1504,1139548160852983981),(1505,76473782548158315616444590),(1506,12101951378659562012680),(1507,139654889152609),(1508,70730573144651400432124101),(1509,1144014367420325942),(1510,2941239),(1511,77078097884006442719346847),(1512,1080973874617393224),(1514,1085496166010273969),(1515,135255702618238),(1516,77078356138430072930951349),(1517,138000857333908),(1518,1139516821348982960),(1519,77077655117112678624501941),(1520,1135043461646909560),(1521,1080983771162443888),(1522,1080963974516449334),(1523,1135039059707306038),(1524,138554572021825),(1525,138554572800097),(1526,77078245480486929828659406),(1528,1135039056016441441),(1529,1080969475899793462),(1530,1144052860663341242),(1531,9408965512754818957487),(1532,140204713058509),(1533,77078356138421278247338070),(1534,1080981564823355457),(1535,37222603058978762911321896711393214600),(1536,9408979023553700946079),(1537,1053941830553813149),(1538,7895918079571503816727),(1539,121508652818596),(1540,1035923583082487959),(1541,77078356133923176647721141),(1542,1144031960680374358),(1543,1067478469435760772),(1544,14462814868921438027822),(1545,40047841438432966402568670886589694087),(1546,1031427681311695017),(1547,1148557009174192318),(1548,1085498367919128657),(1549,1148548761964372158),(1550,1148550411231813822),(1551,104465885880343),(1552,1035950524204638342),(1553,9408979019155184738476),(1554,1139548160853319900),(1555,9335137997463043367072),(1556,37887541691807263153122813111151263876),(1557,9408924973760431792305),(1558,8892375604549595537584),(1559,1040435979809603750),(1560,1139540462862344349),(1561,136905708413157),(1562,1148548761964232863),(1563,1148550410023714975),(1564,77078356160951922109980862),(1566,131404995559591),(1568,1121526065091354820),(1569,1049447026616762533),(1570,8560320682280187363476),(1571,8412530547011919970436),(1572,120960977502356),(1573,8892375604550803300525),(1574,12618036868861838041110),(1575,1121500773102297223),(1576,9408979016955221958837),(1577,1139548160517480621),(1578,1148557008569901229),(1579,1080995317645303982),(1580,140204712665245),(1581,9408911461862038323398),(1582,136905171460325),(1583,16711999717),(1584,9224412492627606724791),(1585,9408924972660920205478),(1586,2393596711475411674350242536931350),(1588,887308094182588581),(1589,77078245493997728710770894),(1590,71335183677961894706446504),(1591,8560081976655523029127),(1593,1148550411030487230),(1594,9408852908468268695711),(1596,8892393620597372362921),(1597,59488916131983744046680402108340305926),(1598,8892402629995650343087),(1600,9408852908469007302810),(1601,140201759989950),(1602,1135039063399170237),(1603,1040457421293019305),(1604,100617461989533),(1606,981897982155882520),(1607,99516138307731),(1608,9335178529861501706414),(1609,131957436235919),(1610,9261373516625682489504),(1611,1148557009375518910),(1612,31133566520765789206003734),(1621,1031423832416788613)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743073,get4 s2743073 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743073 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4661fd84050231 0xec61d8804307a6 0x219c489867b0f3d 0x266c24c43d38df2) (w 0x1e7e1df868b8a7a 0x250c3f9845301f2 0x21244c288bf123a 0xec44e584e307a6)) (q (w 0x8a43fe850d0b26 0x49c096896904de 0x1c740bf81a30352 0x8e453689b7070a) (w 0x7141e782910bae 0x19bc33a82a50546 0x2bac15c8b6f057e 0x130c04180db0132))) (q (q (w 0x249204cc4c5096a 0x1e9c3fe85590a9e 0x13ec3c485eb0c0e 0x24bc24c89cb0da2) (w 0x10c28a86ef0772 0x24a44b4826f1262 0x49c0f889230cf6 0x210c07c8385071a)) (q (w 0x1cec11c805b14da 0x6f40e285a90f42 0x19bc15282a3116a 0xae45b782bf1246) (w 0x24a404180db15d6 0x12d448a84c3120e 0xec62628099125a 0x1b9c23f862d0a5d)))) (q (q (q (w 0x17621e7c6770dca 0xf4e1968bdf153a 0xf3a08cc1191851 0xf4c08c866d0ce2) (w 0xf3e535832f0662 0x4642ec8c130dd1 0x24c41e786670d42 0x1e840f88c6f0dde)) (q (w 0x36c514857d0566 0x24b425a84c30106 0x24bc535832f098a 0x24a4190873b0662) (w 0x49c1d8837d0132 0x7c41104119825a 0x46406781cd0f42 0x1cec5358083025a))) (q (q (w 0x26449483b10642 0x46637789308107 0x24b4041838b12d2 0xcc4497832d098a) (w 0x24a41d883210e76 0x49c16940838132 0xf4e1ac81ef079f 0xc8439d832d022d)) (q (w 0x24a41d880830336 0x1c0c49540838132 0x45e377892e8133 0x2a7a1d8c70912ad) (w 0x15f635085910bca 0x115e22b84531219 0x2a5a2ebc35b05a5 0x143c24d47bf86c6))))) (q (q (q (q (w 0x19c4249486781da 0x60e05b81829453 0x1c62536c0b71529 0x2dc3914719816e) (w 0x1c6e05b871a8e47 0x1d72390c0b70e41 0x2dc116475d816e 0x238605b88e0845b)) (q (w 0x14ba000c0b70001 0x111c32840b789ae 0x206c25a891c952b 0x2b96262880c953f) (w 0x2a7e54f8b298966 0x200a5acc4c51031 0x3ba5b1c4c50852 0x2bc0b14b6585e6))) (q (q (w 0x1c6c3de40af815a 0x2f4e5998802977b 0x15440fb85b90b11 0x244422987f497bf) (w 0x1abc34c88c297df 0x1d140f54c299666 0x1a6450047458eba 0x24c438a895a9877)) (q (w 0x1bfc380892a987f 0x2c3d04c3f987e 0x319e494800d000e 0x2ada637c72307f1) (w 0x271c3ff4ab78fda 0x135c21f8c8c98e3 0x10745d68a5b18ef 0x2f6419889b11332)))) (q (q (q (w 0x8245c78b6d102e 0xcc440b8bd918e2 0x296c63b8b3c98e3 0xcc44d88999083a) (w 0x1adc56f8c7098ef 0x1c3c4074c718662 0x31c440c899909ee 0x31c663b86991036)) (q (w 0x25a41238c071331 0xcc44d8881718e2 0x7760ee8a5a980f 0x31c611480190445) (w 0x14ca522ca4501dd 0x7542b74c77947a 0x3f638c80fc83ab 0x31fe11782350681))) (q (q (w 0x322e28385050efd 0x286a12ac2550c31 0xb4c16b861983de 0x186443a4a1b8d3e) (w 0x2784376461985a6 0x1c4438188da9937 0x23ae35488ea993b 0x1b4264fc0e30925)) (q (w 0x2f7a650c5e30bd2 0xd41ea4bdf8d52 0x32962d985889947 0x25545eb83630a5d) (w 0x22ea5ebc40b080e 0x178c2634ca785e2 0x1bf463344c78bd2 0x32b634c86e49953)))))) (q (q (q (q (q (w 0xb5a657c20505a9 0x32ba658c2d51812 0x32be34f8c4f0542 0x205a659c9a512c9) (w 0x1d546504cb5898a 0xb52650c23712a2 0x302615089671812 0x323265bc4bd1251)) (q (w 0x101c20084c505f2 0x13042ed44018816 0x32ee3878c669973 0x15b265ec6a10dc9) (w 0x3d424d4cbf876a 0x33060f680ee81eb 0x2552661c7131251 0x1bec4a64cc58e02))) (q (q (w 0x332615082d4998f 0x1c4c4a884c71251 0x2a9a263c8d50e0e 0x3ec56d4aa7877e) (w 0x19a415b43c5878a 0x195c3d68aa695b7 0x332e38588d4954f 0x1a64666c6f312a9)) (q (w 0xb8c34f88ba999f 0x334665088a10d5e 0x33443578ccf196d 0x32d2667c4c5102e) (w 0x235434f88bb05d2 0x8aa65ac6af199e 0x1c843a94ccf837a 0x32b2668cc7b0e43)))) (q (q (q (w 0x17942f4895517ae 0x32b42598bd699a7 0x2f5e2f285e912aa 0x32d42e18cc10d36) (w 0x24a42dd89490dfa 0x335665a85c31982 0x220c65084011141 0x3332200ccb50ba6)) (q (w 0x228445d8caf06ba 0x131440b82f905da 0x220c66089290802 0x32d411b89490ba6) (w 0x1bf4669423799aa 0xb8c25988bb0d3e 0x14dc11b8ca11142 0x255434c8bd6846f))) (q (q (w 0x205c11b86f30a6e 0x24a211bccb7098a 0x101c635853f0e2a 0x25242e1823711aa) (w 0x178c3678cb50ba6 0x1bfc4aa44018bd2 0x252411b88d50802 0x332a200ccb50ba6)) (q (w 0x25242008951046e 0xf82200ccb50ba6 0x220a19cc5570672 0xb9c45d44018802) (w 0x1b94371852f06de 0x101c2f285e90d32 0x100411b88d50816 0x8dc46a8cc50a6e))))) (q (q (q (q (w 0xf5a11bc4b3196e 0x1a9452944018076 0x329c203c5e50bd2 0x3282205c237129a) (w 0x253420589550dde 0xbf4450440b846e 0x253440b88d50816 0x114667440b846e)) (q (w 0xaa408381368bcb 0x1c1c20541378902 0x331a2f4c237129a 0x238c4aa4817846e) (w 0x102c2f48951102e 0x25342058cc30bc6 0x11ec38d440b846e 0x17a601f83d48bc7))) (q (q (w 0xe2a40bc3a307c1 0x12fc205488386b6 0xfb41f5856e8817 0xfb6205892887d7) (w 0xf92205c4710c99 0x131c4a648d580a6 0x1c1465044c7846e 0x22ee17288ba9253)) (q (w 0x25521e2c1e90789 0x8dc4a686f9080e 0x18c110440787da 0x8dc494894c9293) (w 0x22ea1f6c4c707da 0xfb445084c7080e 0x88211bc237129a 0x14842e843ed837a)))) (q (q (q (w 0x209c5668828880f 0x1a944a344c7906a 0x2a72450c2d90d52 0x228a45dcba10666) (w 0x229c454889b1322 0x2536198838c9253 0x254645e8abf108d 0x200440e8c07103d)) (q (w 0x294e1ae82d692ab 0x2afe4b08acd1181 0x163258fc237163d 0xd6411c4ba18402) (w 0x2f5e11b82d706a6 0x200c45a81ab15d1 0x18842c84ca196ee 0x1bec37788da994f))) (q (q (w 0x18742a88c5a995f 0x1a945294cb58b66 0x32de35282dc94a7 0x2782611c2371845) (w 0x330e65b89e1846e 0x33162f985c90add 0x24c444c8999125d 0x264e4c988da998f)) (q (w 0x230a263c4c71049 0x332e4b088a916ee 0x2a74500830b0f01 0x33142b382430cca) (w 0x1adc56f85f30b92 0x1ae45ae4781846e 0x1a941ae8b3c999b 0x22ac2e8883e999f))))))) (q (q (q (q (q (q (w 0x335630e8cbc99a7 0x1a842a8861d1949 0x1a941ae86e6994b 0x33660f1857899af) (w 0x22d44668b7d1131 0x40c3d04cdb925e 0x4c4079872899bb 0x3fc081876c8e53)) (q (w 0xa8458b8a49142e 0x207449d88c112c2 0x159a66fc237114e 0x19942b34ce18cd6) (w 0x1a843158a0099c7 0x339e2d9856699cb 0x8dc0d58aa9070d 0x339e2a88ce69553))) (q (q (w 0x8e24b4c23712d1 0x8dc3d84239846e 0x25f611b897c8f63 0x10324e9c23713a5) (w 0x8dc517440d846e 0x28ce11b8a32945f 0x29aa195c2370655 0x8dc3f64a6b846e)) (q (w 0x27a611b89e88fdb 0x2b8a561c2371585 0x8dc4ed4ae3846e 0x2b4e11b8ad293b7) (w 0x1512108c2370421 0x8dc5044545846e 0x2cb611b8b2c9413 0x2b821bac23706e9)))) (q (q (q (w 0x8dc50b4ae1846e 0x2a1611b8a84942f 0x239243ac23710e9 0x8dc00348e5846e) (w 0x2bfe11b8afe800f 0x2a1a481c2371205 0x8dc4ec4a87846e 0x2d0611b8b4093b3)) (q (w 0x32005c2370015 0x8dc3e5400d846e 0x202611b88088f97 0x2c8a5dac2371769) (w 0x8dc5e14b23846e 0x2eb611b8bac9787 0x300a5e4c2371791 0x8dc4b14c03846e))) (q (q (w 0x30e611b8c3892c7 0x2f5204ac2370129 0x8dc5df4bd5846e 0x314611b8c50977f) (w 0x2f623b2c2370ec9 0x8dc6154bd9846e 0x309e11b8c269857 0x287a47fc23711fd)) (q (w 0x8dc0ab4a1f846e 0x1f0611b87c082af 0x3242411c2371045 0x8dc39d4c91846e) (w 0x217e11b885e8e77 0x286a353c2370d4d 0x8dc55b4a1b846e 0x326e11b8c9a956f))))) (q (q (q (q (w 0x28f263bc23718ed 0x8dc0ee4a3d846e 0x8de11b861883bb 0x3f230cc0ff19b9) (w 0x1fea056c123015a 0x3f64ca880f0342 0x1a941ae8acb1961 0x6ac41649958542)) (q (w 0x1c3dc4ce98346 0x33b608582d299d7 0x1e12663ccc71199 0x1db2677c007001a) (w 0x2c3c94cf1801a 0x2c23c9c007001a 0xcb44b440b18262 0x33d61c5838d19e7))) (q (q (w 0xa0c5358969070d 0x311267accf504f6 0x33aa622c1cd0b96 0x25a2675c00d0016) (w 0x33de1c3838d0506 0x172c0e485f70ad1 0x7242fb856e99f3 0x19bc3734cfb8b96)) (q (w 0x1a94080836f1352 0x1a944f08a9c8203 0x25f439d838299fb 0x274c151873a99ff) (w 0x340619882bf0572 0x271a681c3250e75 0x343a84d0597b2 0x1cec1c54751800e)))) (q (q (q (w 0xc94684c9691a0f 0x3412685ccf7066a 0x1aec3a44d058662 0x2a2439d89d916a6) (w 0xcc44a689b704f6 0xe1c1a9873a8e93 0x1cec4b9494d871a 0x25ce4a683250a8a)) (q (w 0x2824686c37113d9 0x34462a785589a1f 0x231a689cae116dd 0x2cb268ac6690546) (w 0x71420e86071802 0x26c436986691a2a 0x1adc57582b9057e 0x59c05c4d179a26))) (q (q (w 0x8e4153831b05aa 0x33c205cc6a5046e 0x28220b3c0070016 0xf0424e4cf18c4a) (w 0x1ba4649817a9a33 0x2cb411c86a106d2 0x5ec1b88a6682f7 0x299e07d8d1882f7)) (q (w 0x346618182eb1005 0x8a2687cd0f1319 0x285a149c2930baa 0x18660e281cb0c32) (w 0x34224f5c1f513d5 0xc8e67b83230666 0x33de13e82870471 0x200c40e8ccf1009)))))) (q (q (q (q (q (w 0x346e0e68a3a9a13 0xd961b583650471 0x20121b5cd031105 0xa0c05c488392aa) (w 0x2e61ae838504f6 0x1b8a55fcabf114d 0x340e1ed84390876 0x2cf452d843f0a5d)) (q (w 0x8de4f082369a3b 0x347e292852d16b5 0x1c006800b001d 0x34860de8558801f) (w 0x235a691c63509a5 0x28243694d25993a 0x135635a84d49a4f 0xada35ac2a113d5))) (q (q (w 0xa8450b86190676 0xaec0598cdc93d7 0xa8430c89eb089e 0x11ac2ea864e889f) (w 0x2c614e80b08c33 0xe1214ec5450709 0x2d2c4e749eb866a 0x26be07680e7135e)) (q (w 0x23aa4f5c28313d5 0xa1c3254a178552 0x1d4266ec5bf0c3a 0x2c67747518016) (w 0xd4e1a9823899df 0x34a647586730f91 0x30ba695c5eb0ab1 0x4e467f4d2d83ee)))) (q (q (q (w 0x2020aec15d0273 0x5641c1841f051e 0x20609c897d02ba 0x4e645a8b77125d) (w 0x25320acc1f519d9 0x2b444e5415d86d6 0xd944ef436b8662 0x572568c33b1412)) (q (w 0x784164415d8342 0x173c39d822a99db 0x25f267fc1cd16a6 0x29bc1c68d2f8506) (w 0x34c639d821094df 0x77a1a9c35906a5 0x34ce11082290b96 0x1e8269ac5cb0c95))) (q (q (w 0x152a69bc1070216 0x16fc6944d3988ba 0x172c2f98ce09a53 0x77c1114ce1984a) (w 0x34a44684d3b98e2 0x2f541c44d3d91ae 0x27a413d87ec9a7f 0x41c4ee4d41929a)) (q (w 0x26945934d438216 0x26945894d459626 0x2274449869312fe 0x17344f1497f87ba) (w 0x29245eb83749a8f 0x69c6a04d498542 0xa841018a6a9a83 0x352e65182288407))))) (q (q (q (q (w 0x2942508c5c31421 0x1a41494d4d8392 0x3744e480808527 0x18842c44081865e) (w 0x117c23387c281bb 0x9f40f882289393 0x354628f87c29a9f 0x1f0a6a9c51f1a71)) (q (w 0x355636a86b90bf2 0x19326abc215056d 0x1b3413e8d598c4e 0x14943e14d5b9412) (w 0x357e01989dc9abb 0x35862f985cb0ad1 0x30545778a510471 0x89c11582611412))) (q (q (w 0x305638d8c8a94a3 0x322e42786071361 0x2182528c1cd14a1 0xefc19c49a5934a) (w 0xa8c0e282389ac7 0x1aba6b2c2b9057e 0x197a6b3c9cb0cc6 0x18626b4c83b06c6)) (q (w 0x33dc11c87c30c4e 0x1b5435d86b90bf2 0x175423589f30da6 0x35ae31187c288d7) (w 0x27725e7cbcf1659 0x2b444244d6d83ea 0xe7a6b7c0e701da 0x29446b0806300b6)))) (q (q (q (w 0x33e0e680cf0b96 0x29462fa83a70add 0x358628b851d0f85 0x24aa6aec52d1ab9) (w 0x2b6a6b8c92f0de2 0x1a644e04d73839a 0x1c345f489611aeb 0x35de6b98b3a97d3)) (q (w 0x1fb419986251465 0x140c2858d689af3 0x13bc27c8cea9ad3 0x10ec67b8d4a89f3) (w 0x23ac69482a712e2 0xefc34648eb83ee 0x14441e18c648d1b 0xf0463743c38d1e))) (q (q (w 0x25c61b28a1a8a23 0x3482694c6650ad5 0x6f426947a98f52 0x26964d289649a43) (w 0x1db26a5cabd0735 0x1faa6bdc1070216 0x1d7c51047eb8b72 0x27726bec60f077e)) (q (w 0x118c3284d7f8552 0x360e2e68b329b03 0x22e26c2c0ff05b1 0x1aba6c3c6930d2e) (w 0x69c1914d898b9a 0x174c2e189408647 0x22e412e88c29b17 0x68c3f6838c9b1b)))))))) (q (q (q (q (q (q (q (w 0x2a562f58a949b1f 0x36461dc8c871285 0x342a6c9c71512ad 0x365640d88d90336) (w 0x1a84315837114b5 0xc944be8d069b2f 0x29be0cd8a6f066a 0x257a683c6011361)) (q (w 0x36662818515199e 0xa442fd83530709 0x367622983e49b37 0x362e6c58b331171) (w 0x367e2148d83126d 0x3686292852d19dd 0xe1a6d1c32b0da5 0x34bc1c34da592fa))) (q (q (w 0x2762697c1a1071a 0x317c49149d984c6 0x114c5834da7924a 0x36a662a8968960f) (w 0x19045914dab8dce 0x1b9421f8b3c8c83 0x32cc66c4dad8d6e 0x1b9459e860d0a06)) (q (w 0x32ce1df86930d6e 0x2d0266cc2f901dd 0x674481838b064a 0x74c1a94daf86b6) (w 0x36ce1988b8e9b63 0x36d616a871d1961 0xae26dbc26d05a5 0x19bc35b88a90662)))) (q (q (q (w 0x1e1e3c385589b73 0x18ba2b9c6930ae5 0x17ec4b44dbb84da 0x36fe19a81de9b7b) (w 0xe146e0c5fb12f9 0xcc46344dc38da2 0x31a62b38569066a 0x26c26e2c20b111d)) (q (w 0x372664b8dc79b7a 0x1f0a6e5c61f0c9d 0x263420e8dcd89ae 0x36b431585451362) (w 0x31544b48b3d182e 0x24e42d389569b9f 0xeb40eb856a9ba3 0x374e13d8384875b))) (q (q (w 0xe9c42f84590ca1 0x15a42b386b917aa 0x375617d80ee90bf 0x8a4035812511d5) (w 0x1cec1144dd783ee 0x2eec335885e9bb3 0x305a42fc5f315be 0x135c68e4c178c56)) (q (w 0x1a846d4898d167a 0x377631585889bb7 0x30ba6efc06b0451 0xa840fb885b06a6) (w 0xcd44b48c169bc3 0x172442f4c178a8a 0xd7458d8c0890bf 0xd4a604c2a10d4a))))) (q (q (q (q (w 0x25f469f4de390b6 0x379e018806c9bcb 0x34003800b0ec1 0x24f442f89128ec3) (w 0x34ee0f78d3a90bf 0x33725ddcbbb17a9 0x28f46ee4cdd8bf6 0x28526eec6a10472)) (q (w 0x11646e54a15874e 0x1f0c1e38bb49b97 0xf1e33186b90d92 0x1aec2e086210471) (w 0x2d722e0c5fb0cd6 0x8e25dac61d0c3e 0x2e8c36a8de98bf6 0x37ae369866b0d76))) (q (q (w 0x2b626f6c3690471 0x9843254ad98c3e 0x37c62fc8b5c9bdf 0xcac19f86251845) (w 0x34462cd8d109be7 0x1b9a6f7c26d1bdd 0x308c4f086231b9a 0x26c436985fb0bf2)) (q (w 0x17426e6c6a50d6e 0x18e46114df59aba 0x19946368ade9bef 0x31b62e385f30cc6) (w 0x8e26fbc5fb1bed 0x37e633586bb1746 0x2f8a6fdc62f14b5 0x37f62e885250a5a)))) (q (q (q (w 0x365e3698d970655 0xd026fdcdad1bf5 0x18ac2544dff8616 0x2c862918b209c03) (w 0x2942655c2a11955 0x169c2f74a518b92 0x2e8e3548ba28bdf 0x202256cc5bd15b1)) (q (w 0xdec41148098a56 0x208e23c886686f7 0x326a430c69310c1 0x11ec39448678d4a) (w 0x326e0d38a1e8e53 0x299a058c0c50161 0x16ec2e040c58d2e 0x299e3498aa68b83))) (q (q (w 0x34521e2c6970789 0x1c045f446978542 0x2fa63498c64954f 0x22ea609c6211825) (w 0xb044d748bb86c6 0x23ae2df88ea935f 0x218205cc0b91299 0x66404048618b32)) (q (w 0x25361368c128103 0x35e24d7c6d7135d 0x340468b4c13866e 0x2cf46728c9098cb) (w 0x2b8468389e099cb 0x1a7c58d8cb1177e 0x158436a4b1b8542 0x34560f08a669a0f)))))) (q (q (q (q (q (w 0x345e2d785a51281 0x37a2614c5d31851 0x35e636986d50d76 0x1d5c451432b8656) (w 0x14646a84de9913a 0x23ac21d85e89aa3 0x350a2f4cbdf190e 0x7bc13e88eb98e2)) (q (w 0x308a568ca0915a2 0x2f7e5b68dcd19e2 0x37d2678c5211a1d 0xfda5aac6b716aa) (w 0xca455a4e038066 0x325c1348ca49c0b 0x2c6c2da8b329c0f 0x38265048d649637))) (q (q (w 0x382e332867305ad 0x337664b8cdd13c1 0x383649e8597128d 0x1dba4dac9b51249) (w 0x2d3c11c4e0f8216 0x165c4854e119412 0x16844994e138b52 0x31da484ce131212)) (q (w 0x8d431087fd1946 0x34003839e9947 0x19ac3694e138016 0x19cc1538ddc9c2b) (w 0x385e0fb89e1185e 0x386638887131255 0x386e43685ab1135 0x365a70ec4bd120d)))) (q (q (q (w 0x1ae43eb4d978d6e 0x3bc17f88009c3f 0x13ec3a84e2196ca 0xd746d64e2389e2) (w 0x389e25e88b49c4b 0x30c2397c72f0ea5 0x6944f44e2989fe 0x38b660b898c9c57)) (q (w 0x1f4635b87d112f1 0xcdc19582810711 0x38c60fe82389c5f 0x38ce2a885b713fd) (w 0x27661c389d90719 0x77a2e1c5c31665 0x38d61118c71048e 0x8e25d9c4f11765))) (q (q (w 0x17043694e3784c6 0x31c42e284cc8b83 0xb546a182a70e76 0x7dc354835b0bae) (w 0xa446cd86509c73 0xcd469d85449c77 0x12ec6f582910bd2 0x281a2f4c4f70d52)) (q (w 0x19bc2c487c91632 0x7dc35486d31c2a 0x31c40188d7e9bd7 0xe046ec89df05aa) (w 0x37ac192854506fa 0x38b40fb86a90bd2 0x17a62e1897309ee 0x3e27884fb001d))))) (q (q (q (q (w 0x1f261cf839b0f91 0x238423c85ef0efd 0x370471745ef8936 0x13fc6cb4d7f9c52) (w 0x370626089069b2f 0xe626d1c4ff1b45 0xed41d7800b001a 0x341ce84929bd7)) (q (w 0x2f2600580071792 0x38a617e82f511b1 0xf9c1f283a30a21 0x104620883e287cf) (w 0x13fc19b85c11861 0x17060788a5c8a23 0x14ba52ec52d1875 0x33aa717c3fb07fe))) (q (q (w 0x126a71ec4f109f6 0x3dc4704e3f88f2 0x11ec07a40f78e36 0x285e07f8a1681eb) (w 0x34606880d90f41 0x375e2df82911bad 0x3792720c3530819 0x1b4c36a86bb0bf6)) (q (w 0x9a42a24de59092 0x3562721c38b071a 0x39162a286cd0702 0xe1432885fb06a5) (w 0x39263528e249c8f 0x13446d6824712d1 0xcc44d88b57057e 0x1c5437e88d912be)))) (q (q (q (w 0x228c37e88a89c97 0x393e38a88a29c9b 0x206438a86fd1105 0x394e38088a89ca3) (w 0x38bc68e84f10fad 0x1adc3528ccf06ba 0x14dc24a89771cab 0x1bf44af4e57855a)) (q (w 0x1be45094e5992ae 0x1c4c6c94a139cb2 0x6f402282269b27 0x1e9c3bb84d307ca) (w 0x18d43c4878d03c2 0x3e45f484991932 0x3954341854f117e 0x14dc24a89390bb2))) (q (q (w 0x11446c988d91426 0x255c2ce88490a16 0x39664878943077e 0x396e0cd88ff12ed) (w 0x22fa72ec2e51179 0x125472a8e5f85c6 0x37ec0b789de9cc3 0xd8c3528973199e)) (q (w 0x399617e88189cc7 0x1a946e6835d03b9 0x372660b8dc89ccf 0x188c5d984e10f85) (w 0x1adc59e86e90cce 0x10cc3264e6997f2 0x2ecc3118a011cd7 0x278464885fb047e))))))) (q (q (q (q (q (q (w 0x39b66e686a50d6e 0x39c645f8e6f86da 0x36f64d88dbd0709 0x14944c689bf0dd1) (w 0x30dc5fc87511c46 0x4f41a0475186c6 0x13c427087d10da6 0x30dc3738b5b0cce)) (q (w 0x2fe468f8d0d1b46 0xa446de49bf8d6e 0x189461188029ce7 0x39cc19a854505fa) (w 0x306429e4e759baa 0x14ba60cc4e30d9a 0x1ba427886cd146a 0x34343528da0946b))) (q (q (w 0x36861b1854503ba 0x2804366823f1cd5 0x34743118c9113c2 0x39ae35286b716b6) (w 0x1b6a73bc06b13f5 0x2fa43c786590fb6 0x39dc48783bf0932 0x206a32cc60d04da)) (q (w 0x39e65378e7785c6 0x243a73dc2ad1489 0x1e5c2c982751a2a 0x3064325843708b2) (w 0x2ecc36686271c8a 0x39f61928bd50a8a 0x1e345338c1f0931 0x218260fc7770ee2)))) (q (q (q (w 0x243c49c87d904f2 0x18342ea85cb0db6 0x126213cc64d13e6 0x164c32b8a67158e) (w 0x243c3258797077e 0x111c22c84350a7a 0x1ac41a5835304f2 0x138c5d986630cde)) (q (w 0x1b54368817f070a 0x14241488d9b12e6 0x10d60cd8c2684f3 0x38e43ecce5f1035) (w 0x27ce29b849514de 0x17cc16481e11c69 0x187c3d1864b0ece 0x16fc2718bb30a7a))) (q (q (w 0x60c07987189c73 0x9541d283c10f76 0x84c36d8b0707ca 0x1d643a687d50eea) (w 0x1e5c3cd81e1037e 0x14f42c889390f46 0x10c42c985b300a6 0x1934325890f088e)) (q (w 0x1ac4212861f15b2 0x1b442718bb30cd6 0xd4c11d85fb0daa 0x22fc35483850696) (w 0x14242b8818505c2 0x60e31988f91296 0x84e2cb85a110bd 0x114c72385d51225))))) (q (q (q (q (w 0x15d212ac291088e 0x19743a2822d1822 0x126c015808b0266 0x6140b281630932) (w 0x175422c8e3a8057 0x7845338913045b 0x1eb401580e705b2 0x1e8c3cb874d0cae)) (q (w 0x2d7421282550a7a 0x13c427d86630cde 0x1b54368823b09c6 0xb944618d9b06a6) (w 0xd2c1c681a90fee 0x61417e881f138e 0x125428689530c66 0x84c1488209109a))) (q (q (w 0x192c2f98e348057 0x230a109c5bf147a 0x207c1c68dd705ca 0x956148849505fa) (w 0x29bc2bac2fd103d 0x257c38088d88e8b 0x1d643898b968eb3 0x16641d083388eb3)) (q (w 0x114c24986830a9e 0x1fcc33389390bd6 0x4ac61c899112f2 0xefc1be8e7d0352) (w 0x206c4c48d0b1b7a 0x20c4285818505c6 0x250c73388bf18b2 0x2d5a3eac2911b92)))) (q (q (q (w 0x357461b8d0d0a8a 0x221a42fcbf906c6 0x21243ea8a3d92ee 0x1f561568e6710be) (w 0x7bc0d880690451 0x398445f85cf12e6 0x125440d84cd05c6 0x1cec2a28c590a6e)) (q (w 0x11fc68e485f864a 0xe8427184930cce 0x1ddc3cb83e10a7a 0x3e424c878d0cae) (w 0x4ac0938237117e 0x342c228859d077e 0x250c4b4885f130a 0x14dc24a8c17066a))) (q (q (w 0x21240c2850b12ae 0x397a42fcc591062 0x1adc24a881b0172 0x195c07c8498960f) (w 0x14f411b8797117e 0x11441df812718aa 0x130c4c28d0b1cb2 0x142c4ab8943160e)) (q (w 0x31644188849030a 0x1f5442f898d09c6 0x8843b38cec960f 0x342c29e812d0f46) (w 0xb8c40d898908a2 0x904123829b01f2 0x3894303834b117e 0x2c1c3508dcf1b5a)))))) (q (q (q (q (q (w 0x26c45ab84e309f6 0x1f544ab885f131a 0x20c442481850a16 0x373c72a485f98b2) (w 0x217c3428857025e 0x1a163ea8537092a 0x365460b8e631cbd 0x2d5472f485f86f2)) (q (w 0x1a1442f83791b2a 0x49c6db46858faa 0x39ec4bb88ff1846 0x217e44382ad0a8a) (w 0x2d5c6d686a512ed 0x395c6d48c5510be 0x1a1444387d5055a 0xab472d8e7a8fab))) (q (q (w 0x1a163ea8685110e 0x1f5673282e51ce9 0x26cc2a784531ac5 0xb9445c88b70fce) (w 0x124c2f589090742 0x199c51a89791322 0x14dc24a8c390c4a 0x25a42a284c30cfa)) (q (w 0x4ac0d483250e76 0xcd46858127046e 0x342c09382371cba 0x397233ec7d5066a) (w 0x13ec7398be31c92 0x375433e898d09e2 0x376c72a8e5c8cfb 0x125433e8dc9182e)))) (q (q (q (w 0x78c533467d8a6e 0x217e1728da08fab 0x2e427882e519dd 0x1254537885f131a) (w 0xd8c61b8bf90d6e 0x29bc6ea40b99baa 0x1c3c33e80b91cca 0xd4c1e740b98d0a)) (q (w 0xb94461897303de 0x20d401583350a8a 0x37542ba829113fa 0x3752015c94713ae) (w 0x1be4509802b0e8a 0x1884109402b8172 0x95419a83250a8a 0x284c1568dd50522))) (q (q (w 0xae01580b90df2 0x138c1a9837d036d 0x1e740f0853d05a6 0xf943b8877714ce) (w 0x49c3f9845300a6 0x25dc613817f0352 0x29144c283bf0b4a 0x6de28482ad110e)) (q (w 0x4a12ac3d312e5 0x23c06583a50096 0x1cc439180750382 0x4d409883f914da) (w 0x4c22688168027 0x24e42f98d3480eb 0x196453f861500ea 0x195c128894b11f2))))) (q (q (q (q (w 0x1f6c3c687b30eee 0x1d340b281630f1e 0x14241df84990f22 0xa444fe8831030a) (w 0xe2c138864a80eb 0x376449c812d0be6 0x7a403a85930b32 0x1e443b382c903c2)) (q (w 0xa6c1a880f90932 0xc942a28255117e 0x26141df82910a12 0x26e4009893880eb) (w 0x7a404684e309ce 0x58c0b2853d03ce 0x1d9c3a687970592 0x126422987910cae))) (q (q (w 0x6a414d80f90fe6 0x9e41c6834b117e 0x20c40c28075138e 0x23e44c289fd077e) (w 0x6dc14885091296 0x7bc14981b08027 0x151417188bf12e6 0x1d640d8537066e)) (q (w 0x133403a82791cbd 0x12540db80131036 0x1032009c8490a6e 0x22fc6138359024e) (w 0x1884109888705c2 0xcd4192854517aa 0x1032046c943055a 0x1fcc0c1828b06fe)))) (q (q (q (w 0x68c0d481271062 0x250c17088bf184e 0x60e4248013011a 0xa6c07c8e39169d) (w 0x1ff445f845306ee 0x6a40968dd70fe6 0x271c1c6834b02fe 0x2340c188870522)) (q (w 0x14241568495130a 0x257c00989431092 0x17e41e3408d93ae 0x372c5d986d50da6) (w 0x16f473d829100ea 0x4c4a1808d099a 0x257c4eb8537092a 0x11dc32e8aac8027))) (q (q (w 0x29bc21a8a3c80eb 0x175a046c013055a 0x39ec0f785d511d6 0x15145ea82e3117e) (w 0x22fa0c1c81b064a 0x27cc4a18e7904f2 0x23426681831cf6 0x284c015895f0026)) (q (w 0x14dc24a80b913ae 0xae18688808027 0x26443e885530682 0x39ac046c4f108fe) (w 0xb944558df318fe 0x2e65fc82ad092a 0x33740c1c2e51155 0xbf440240b98172))))))))) (q (q (q (q (q (q (q (q (w 0x14dc05c8dd4836f 0x308c0c140b991ae 0x17ec2788b5b0c46 0x1adc05c89b10da6) (w 0x334a05cc8d717f2 0x2e40af8d1f05ca 0x1c4c38788d717f2 0x8e205cc0130eb2)) (q (w 0x26443e885530056 0x39b468e84f108fe 0x22fc3528df318fe 0x2364156849505be) (w 0x39c416f88d88057 0x22fa015c02b192e 0xac6e6818385be 0x39a2015c8d90a6e))) (q (q (w 0x1f446488239061e 0xe945de41c18d6e 0x2fe46fa81828427 0x2e446c8d930056) (w 0x592009c0130eb2 0x9d43a68087058a 0x326424c81e10f22 0x193a015c0f9077e)) (q (w 0xbc440040b987de 0x24a4015898b0307 0x18943528a35111a 0x8e4285818503ba) (w 0x209444e896917aa 0xcc419a83251076 0x372462c85370d86 0xbbc4364279892a)))) (q (q (q (w 0x50400281db019a 0x2f5468e86690636 0x36f44b482910502 0x1adc56f84950d86) (w 0x50629b89b10bf6 0x1a940a084d11119 0x123c2fd89691a3a 0x9e44c689b109e2)) (q (w 0x50624a8c590a6e 0x22f413cc2ef1109 0x1c3c4518b771a02 0xbc472488bc8537) (w 0x2f8c14d80db1ca2 0x228c4cc84f109f6 0x1be400986c30282 0x198c65341418e1e))) (q (q (w 0x272c49a8e151c22 0x20c547429b8662 0xbbc445431b8a6e 0xc6e454831b06ff) (w 0x378c1e3c3051115 0x6c440f8295070a 0xc6c4618ae311e6 0x22a4509833d0662)) (q (w 0x1be400985370282 0x26ac17888048283 0x21c413e86250056 0xae504883f05de) (w 0x17ac30d82130aad 0x58c4bc842f0262 0x1e943a68c1902ca 0xb1c0f487910f2e))))) (q (q (q (q (w 0xefc64c849917d2 0x153c07c81850a16 0x23242ea8dde8427 0x9a417888830426) (w 0x21c413e802b0696 0x1b0c33d859705de 0x20a40c2850b118a 0x1894128883f067a)) (q (w 0xae46b888f1412 0x28d413e82ef10e1 0x2322109c625092a 0x1e5c2e48657189a) (w 0x84c1318c190c96 0xac46789930be6 0x61428585370d86 0x20fc07c833d1052))) (q (q (w 0x235c4478a090c4a 0x328c03588828057 0x31dc21c82f10ffa 0x2bcc17788710b7e) (w 0x2824312802b11a2 0x2db424a86c30652 0xae44786b711ae 0xbc426880db1105)) (q (w 0x23241df82c680d7 0x193c2ac85d50f4a 0x359415f827d037a 0x10cc178888301b6) (w 0x153c438806b1402 0x17ac361859705de 0x2b7c467867b1362 0x13c45ad86230d6e)))) (q (q (q (w 0x1ae5fc888f131a 0x14cc32786731aad 0x21c42df821398b6 0x2bcc21c843305de) (w 0x2d6c311806b11a2 0x1adc015898d09e2 0x223c28588d717f2 0x13c4708402b907e)) (q (w 0x27846118d1d0c4a 0x2db401588ab0d4a 0x504447875911ae 0x1c4c0098537092a) (w 0x3432015c70f0df2 0xc9467582390a4a 0xd8c61b8331066a 0xbbc604878480d7))) (q (q (w 0x340038d050ea2 0x2634278800b19d6 0x2fe46e48c3700d6 0x155459d406b86c6) (w 0x2d4c13c41418662 0x50449b8c550472 0x36b445e86e90c5a 0x13ec5f18dfd0a5a)) (q (w 0x1ac451899909e2 0x271c1bf406b86c6 0xada0a0c8a90662 0x19bc1bf8279838a) (w 0x25f41aa835f1786 0x50645483310282 0x370c4be866f04f1 0xc6e1988291138e)))))) (q (q (q (q (q (w 0x76a0a0c06b0281 0x38c1bfca891776 0x230c6658b7d174e 0x284c198831b0282) (w 0x4c361806b1152 0x1ae015870f0df2 0x2d6c0a0c369186d 0x343c68684f11786)) (q (w 0x235c35b8bf91a3e 0xac035888f0eb2 0xae00987130e1e 0x2b7c035cb8f1b59) (w 0x2f64682833116ae 0xb9c44343cf8d6e 0x23644528bdf117e 0x124c2618c0e87a7))) (q (q (w 0x2e21f7c0db064e 0x2e624984cd0baa 0xfbc21ac2e91035 0x199c334899112f2) (w 0x22fc24a8a5b146a 0x18941948cf717be 0x2612226c8a51412 0x303a273c499077e)) (q (w 0xfbc26182b31292 0x31ba2bac0db0926 0x156c48783a3074a 0x353c21285930baa) (w 0x1f0c0de802500b6 0x11fc55c832713ba 0x4d42ba86750902 0x1d343d381630262)))) (q (q (q (w 0x17ac27387910f12 0x20c44a588f912f2 0x22fc07c8bf9067a 0xca467b8a0917be) (w 0x229406789390a9e 0x195c626890e819f 0x30646ad879708b2 0x20c40c2850b1766)) (q (w 0xc9e1948cf7067a 0x139e3f98051121d 0x61419380cf0869 0xd3407c833d1062) (w 0x9a43128bdf117e 0x142c46c83d3089a 0x229450485371092 0x2e415a8222819f))) (q (q (w 0x23a4366867107de 0x381c2df88af1bba 0x113413480cf1286 0xca45048cf70c4a) (w 0x22945b68537092a 0x1a2a05cc3d311b2 0x243c3f983bf08a6 0x193c02d85d50f62)) (q (w 0x72c21982a513ba 0xafc63282b904fa 0x61428580db1aca 0x2db45fc833d1062) (w 0x10145ef88bf01f2 0x26342718b570c46 0x2f7c45f8435114a 0x10cc10940cf914a))))) (q (q (q (q (w 0x250c57985bf0872 0x2e45ab8623019e 0x21241e788d907a6 0x1adc0158013114a) (w 0x33e06d8e4a8173 0x221c2b88c09041d 0x1a84712820e8427 0x2d5c44382131286)) (q (w 0x33c6c988d90662 0x4c01588a512ae 0x93422d85d88427 0x8844b48da903f2) (w 0x24c4e983850456 0x6c44ee828f00ae 0x340467a80d501c6 0x26c45ab80cf0426))) (q (q (w 0x364c4ab88d90662 0x229419e85370172 0xf9a05cc02b0026 0x1dd40b180f5026a) (w 0x1e6c008874d0cae 0x16ac0ed87a30f2e 0x14c49c85fb0a7a 0x2b7c368842508a6)) (q (w 0x243c1a880f90fe6 0x6a433784e31766 0xdac26182bf117e 0x36c4798ae90572) (w 0x614285894b11f2 0x221c198833d1062 0x28c02c85dc8023 0x2ecc23080931c8e)))) (q (q (q (w 0xd4c49a81d3048a 0x6c44ee8295070a 0x2df457180d501c6 0x15c417688bf16ee) (w 0x206c4438331067a 0x118430f864c80b3 0xa6c1a98bb30bf6 0xa541008abd070a)) (q (w 0x35407181b113ba 0x2ddc1508ae30d52 0x1644a182ed117e 0x14dc44380111036) (w 0x46198833d1092 0xcc45d98d551395 0x24e02b87b080b3 0xdac06a80e313ba))) (q (q (w 0xfec148833d126a 0x3d602c8461080a 0x2774109c0350f61 0x9bc15281cb088a) (w 0xae415f822f04e2 0x91620283fb1aca 0xa6e117823106ed 0x38c4ee80570f62)) (q (w 0x1014230824501aa 0x6c46f1805907f6 0x20c14889b7138e 0x14c44af83310022) (w 0x2e44eb8a130eb2 0x229419e8537092a 0x8e2008c0130056 0x343c6868bb30282))))))) (q (q (q (q (q (q (w 0x2e65fc8b6d1aba 0x36b41078d77110d 0xcc41b18b5716aa 0x364c4ab88d9019e) (w 0x4c01588a50172 0x66c08240b98022 0x2e9c567837e819f 0xcc418d8b7d0542)) (q (w 0xc6c44380cf041e 0x4405c8a130eb2 0x46009802b114a 0x4e19a896903b9) (w 0x13c44b4852f1539 0x4c4d8898d0bf6 0x4c6e3402b8d32 0x12540158dad0d32))) (q (q (w 0xae00886990a6e 0x2c463839d1449 0x1adc297800d000e 0x303c24940b99a3a) (w 0xaac1a0800501a6 0x1f444bc8677061a 0x154c05c84f108fe 0x1adc3ab84c10b1e)) (q (w 0x347205ccbf90d32 0x2d6a046cc97011a 0x32442788e2305e6 0x2e46f98c7f011a) (w 0x1a645fc8537092a 0xc3433b408d8d6e 0x1f442a983410173 0x3474278847f1322)))) (q (q (q (w 0x232067c6b7192e 0xb8c3c2408d9aea 0x1c0058c8d13c2 0x17ec2788d1d001a) (w 0x125404689b10da6 0x2fe434c86b70a6e 0x8fc326408d898a 0xb7c43841058bf6)) (q (w 0x22aa0a0c5d305c2 0x193c2e9814116ca 0x37cc0a0c37304c6 0x36b418581050682) (w 0x188c61d84330d32 0xc4c0a041dd811a 0x1d5c2a984870cee 0x30ec21986991b5a))) (q (q (w 0x1b4c56f808d0c46 0xac00886b703ba 0x23434c8dad13c2 0xac0ee89b10bf6) (w 0x368c067408d8022 0x296c27886250da6 0x412067c6b71a3a 0x188c61d81058866)) (q (w 0xd0464884f119d6 0xc2c5fc86b718fe 0xdb42fd8da31362 0x33c52586b713c2) (w 0xac262808d1002 0x4434c8537092a 0x23617187fe8057 0x232067c2e31025))))) (q (q (q (q (w 0xbe4437408d85c2 0x28a046c08d1006 0x268c0898031010a 0x2bc416981b10552) (w 0x2160b68e2f11fe 0x11cc0428d890119 0x324c13682670982 0x38b43e887d71bf6)) (q (w 0x34746d68e2f09e2 0x14dc24a816d195a 0x1a642628c590d6e 0x77617080ee8283) (w 0x504262835d0119 0x202c228879e848b 0xb7e17188191026 0xbce07c80f10ff5))) (q (q (w 0xb6c29e42df85be 0x3b406484510242 0x20f440188271162 0x20f216dc2df117a) (w 0xb6c28587fb05c6 0x241038221008a 0x121c0bf86770556 0x284468585530982)) (q (w 0x138c1238241048a 0x36a42a28c911362 0xd741b0835712d2 0x131462c86b70282) (w 0x362443641418d32 0x21432e888d1966 0x224c239859d17d2 0x13041368267112a)))) (q (q (q (w 0x1f5c6fd889d1926 0x18342788e2d0fa2 0x32b468e8dad1c5e 0x316429b849502da) (w 0x3b445186b71ad2 0x1a6426286d712aa 0x2160a0883b0d86 0x9161ae82ed1119)) (q (w 0xefc29e899b093d 0x284444e898108a2 0x3244271824510da 0x228c0c3808506c2) (w 0x5046b4883b12aa 0x1b5c35686c3098a 0x1c5440c40858d6e 0x1c544684141900a))) (q (q (w 0x1c5442342459282 0x33640a04267907e 0x4404284c505b7 0x360c52542df8056) (w 0x13140a082df0627 0x347471784f10fae 0x1adc29b849502da 0xac00880850d32)) (q (w 0x8bc1188372864f 0xdce2628010869b 0x14dc71789e1118d 0x322a1bbc30b0d32) (w 0x1c54414437f9bfe 0x2d6a1e7ca610192 0xb6a1e9cbe30e2a 0xb8c5f942db86e6)))))) (q (q (q (q (q (w 0x1b4c1bb87d71b06 0xc9c35b84950fa2 0x4404283730282 0x127a1bbc2df0056) (w 0xefc1f7c73d0cae 0x1144c1844d8242 0x90c1e7822105ea 0x8bc0c380ed047e)) (q (w 0x260c064844c879f 0x88402282f51052 0xf3c4d882470482 0x9142a988810596) (w 0xdfc1a685c3090e 0x61c07683270d5a 0x21413383730282 0x13fc16f802b0022))) (q (q (w 0x50416f831306ee 0xac008808506e6 0xc4e727888e85bf 0x44015808505be) (w 0x1a641b18c388057 0x8e41ce80b8810b 0x154c00680070016 0x5b464b8c370a4a)) (q (w 0x324434c8c010d6e 0x1adc4c887d10da6 0x2e634c8c0117f2 0x297216fcb65137d) (w 0xdbc15543278c46 0xb8c646434d86d2 0xb7c21484c519de 0x1a641ce8677069a)))) (q (q (q (w 0x1adc003800b073e 0x2e42788327001a 0x13c41938ceb17f2 0x445fc80850172) (w 0x33c45c40858056 0x130471685da8173 0x39424942df93c6 0x34003800b073a)) (q (w 0xaaa193c5ff1bd6 0x2d633b8493016a 0xd3640889a51311 0xb8c45b89a51161) (w 0x11dc05c86ad069a 0x164c7318d87016a 0x28444f185530982 0xc9c3eb82df0836))) (q (q (w 0x31644bc898d064a 0x140c34c8dad098a 0x32b4306816d0a4a 0x1d6a05cc6b706c6) (w 0x28446c4879310c2 0x14f43cb87ad19b2 0x644260876108a2 0x13ec0078be3191a)) (q (w 0x131462c80b909c6 0x149428186991b5a 0xd8c656860d02da 0x5bc4d3400f8d6e) (w 0x2e61b1816d11fe 0x3c423b897f1301 0x165405c888d016a 0xc9c20d889b0aa6))))) (q (q (q (q (w 0x305c4bc826d113a 0x213c27d83250a8a 0x3c4aa88a319d6 0x32b46d685250c1a) (w 0xd8c62c84c502da 0x1adc36b86ad0d86 0x1c54442400f8d32 0x24dc38a88ce85bf)) (q (w 0x1adc1b88c90864f 0xb7e16f8870869b 0x44015800f05b5 0x28446fd42db810a) (w 0xff21b4c69918fe 0x564534815b01be 0x365c2a98a4b046e 0xb6c262814106d2))) (q (q (w 0x14941e985ff0842 0x1b4c1a6816d1b5a 0x1a6435b87d112f2 0x44015800f0626) (w 0x292c0a042db810a 0xf4c29685d1098a 0x3c16d84f109f6 0x3e008802b010a)) (q (w 0x232015c6450da1 0x78459740858d3e 0x3912046c2d505ae 0x13c427d8c8d08c2) (w 0x19343068aba85b7 0x13ec3588c8d08c2 0x17ec36a86d109e2 0xc4e1c2834b06a6)))) (q (q (q (w 0x25c53381e104e9 0x18e46888c8d0f4a 0x1b2c27085eb0bf2 0xb6c33a866f0b26) (w 0xdf404682a9027e 0x6c414a83250a8a 0xa541898537184e 0x6fc2a783bf0362)) (q (w 0x202c2c98c270d06 0x1abc40f88111006 0x14343498cd90982 0x3bc29b84950a62) (w 0x204a16dc08503ba 0xb6c66c83138eae 0x200c1a98db485b7 0x1b4c2fd866f19b2))) (q (q (w 0x13fc28883371862 0x21604281dd05b6 0x21416dcc6d1865 0x6646bf4085898a) (w 0x32c056436989fe 0x299c158849903ca 0x1dec3b8872b0cae 0x114c01583e5063a)) (q (w 0x1f8402782990cde 0xd6c6d783bf011a 0x142434181bf0d3e 0x200c189880b0b26) (w 0x2f4c40f87f91022 0x57c0778cd90982 0x1314042836903ba 0x4d4637402b85b6)))))))) (q (q (q (q (q (q (w 0x4840b180af0002 0xe8c1d287470e9a 0x1e440f286d90c2a 0x2a0464c8be912de) (w 0x224c2a7859b00aa 0x1d5c2608de9112a 0x18cc00880ed030e 0x22a42848891113e)) (q (w 0x307c5c44001801e 0x224c2cd87e508a6 0x37a41ad8daf112a 0xbb444687570982) (w 0xdcc40080011076 0x21b444d88a90a12 0x3c00882db0056 0x2f2c45540018c66))) (q (q (w 0x2163bb8b888057 0xdcc66c8b651009 0x394c44740ad8002 0x3c00080ad02bf) (w 0x31c46df86d08003 0x2042056ce350446 0x207a0f2c8b705c6 0x1562158c8c305c6)) (q (w 0x114c2f583e50bca 0x6742a287e11bde 0x1e9407c87fb1b86 0xefc5338c990ee2) (w 0x1ab45b189890b32 0x7844e08663098a 0x153c14885d31c86 0x67422987e68627)))) (q (q (q (w 0x32643da85c1023a 0x22c42cc83bf164e 0xac4284831305c6 0x78472181e50d06) (w 0xa442608429015a 0x270433184c50ba6 0x25ec246856683cb 0x33c6c543138be6)) (q (w 0x1314508863303ca 0x174c4e086650626 0x14240788c98819f 0x22346f488951002) (w 0x784067889b1152 0x198c3328313015a 0xa4426089c1098a 0x2b621485d30c66))) (q (q (w 0x421484c50561 0x2012067c00f0022 0xac067870105c6 0x13140078429015a) (w 0x37aa015c0110002 0x33e6128ce10d72 0x12346f586b91849 0x17cc62e8c410c3e)) (q (w 0x2b4015815e83cb 0x600780110002 0x44015c4c5103d 0x2432056ccd9001e) (w 0x336440c415f8982 0x4405686fd098a 0x27ac4b840ad8002 0x3b44268b4b06d3))))) (q (q (q (q (w 0x134a1b9c8c301ce 0x18d40f087ab07da 0x14345f48c99023a 0x1443fb8daf051e) (w 0x11442ce8495008a 0x1d7a08ec54f077e 0x1dc415787a71a46 0x4741f28a4d0ee6)) (q (w 0xdcc0bf893d0d06 0xac417189731b06 0x244c2ce8451077e 0x251c262881f0982) (w 0x444ad88dd1422 0x39340568537187e 0x2d6208ec00f0002 0x393408e86fd05c6))) (q (q (w 0xdce0088001001e 0x3b4423835b06d1 0x11ec058436981ce 0x1d3c6d78719108e) (w 0x13402880270fe2 0x23d406481210092 0x3672013c747117a 0x20bc0d287f100a2)) (q (w 0x1e3430b8777004e 0x126464c8be90f22 0x5fc2c9854f06d2 0x22f44b98b331b3e) (w 0x24345738b5906e6 0x235c50884c11282 0x82408e85090dfa 0x461f8e4d015a)))) (q (q (q (w 0x4429b8495001e 0x1b0c26289548003 0xb9c26287fe801f 0x2b658d8bbe804f) (w 0x82c26280271006 0x131440f82ad001e 0x9e34c8962801f 0x9c2c78bbf14ad)) (q (w 0x21946654027801e 0x171c17f820b0662 0x222c17688c31666 0xab4361800f004e) (w 0x176a007c0110002 0x123c26082bf0ac2 0xcc44cc89e31362 0x39442b88a57004f))) (q (q (w 0x41568011098a 0x302a058c2c10d86 0x26644f1811d8b6a 0x69616f887f0662) (w 0x26644f1811d004d 0x13ec1e940278662 0xbb40d2411d89e2 0x442628e510162)) (q (w 0x2c600086c3055a 0x9c05880ad17e5 0x1b42013c0010022 0x36e415f80ad966e) (w 0xab459f84fb091e 0x123c68340b18662 0x332c5998b7d034b 0xcc405882ed1186)))))) (q (q (q (q (q (w 0x9c4458c3f11ba 0x14dc361800f1ca2 0x4400084c5055a 0x190c16681b0801f) (w 0x1b446e18bc30bf6 0xae415f866f0dd6 0x1abc5ea848f070a 0x2bfc6d98e05167e)) (q (w 0x9e19884c5067a 0x171c61986650625 0x2b2058c20b004e 0x123c15c82bf0cde) (w 0x2b61988b3f09f6 0x1a7c5be8db11b69 0x317c17688bd0542 0x235c4428331015a))) (q (q (w 0x1c0437e80b11ca2 0x14dc36184c5001e 0x3e00082ad0022 0xb3619888691acd) (w 0x207c16fc2e911b9 0x1c0410543139852 0x270433482cd0626 0x42e984c51aea)) (q (w 0x2ffa105c011001e 0xd7c1378421082e 0x8e4303821f070a 0x1aec13c82b70e76) (w 0x272c36a89d90cde 0xc4e1988b3b0d5e 0x35946dc822f0991 0xab418984fb091e)))) (q (q (q (w 0xda60418331067a 0x2bac2e6848f1acd 0xda6198836906e7 0xd365f4834d13e9) (w 0x3c463585030a5e 0x1f5c5f983fb07fe 0x153c29b849518a2 0x1a6435b8245064e)) (q (w 0x14f422b87e886ef 0x195c00a879705d2 0x231c285849f0866 0x8bc11a82670366) (w 0xdc4131826f17e6 0x123c6d68d131c12 0xddc27184fb023a 0x16641df85370d32))) (q (q (w 0x2f445088245064e 0x39440cb800f0982 0x82c1568011098a 0x476000833d0d86) (w 0x4720cbcc3f11b9 0xda40cb86991b12 0x4008800f0a6e 0x19bc264411d8416)) (q (w 0x123c70482b9045e 0xcc419e831309f6 0xcc41b981978106 0x47438086fd11ae) (w 0x44000800f0416 0xbec43d40018a6e 0x207a007c899125a 0x47617e8011897e))))) (q (q (q (q (w 0x3e6608001001d 0x35620d9c43f0c99 0x82e192854517aa 0x1a9461181051401) (w 0x145c57941058c46 0x13c40358c66848b 0x2fe4198899917b2 0x98e0f18b2680d7)) (q (w 0x1ac133c3011199 0x3282035c92d10f6 0xc14177880f01b6 0x1ac49886fb119a) (w 0x443d892d001e 0x2b24182880e80d7 0xc061988adf0cde 0x99a189c52d1a19))) (q (q (w 0x24b443d806b0602 0x354a007c00f0002 0x3792035c7fb01fa 0x3a133c379131e) (w 0x147c0be400f9982 0x194c03a43018136 0xc9e17288b480eb 0x35e212ac89904aa)) (q (w 0x95612a83698a8a 0x9541b8c2fd101d 0x1e8212ac92d1132 0x38c63384610126) (w 0x1ae40d885f901aa 0x272c4db86d506d6 0xcf419880830636 0xa441b4822f04aa)))) (q (q (q (w 0x9d421b8e448127 0x25cc0f78353138e 0xc9c313822f0522 0x226427d84f118ce) (w 0x26d46e5890684ab 0xdce49185930b52 0x1eb424c8ac7164d 0x25921bbc3bf0cae)) (q (w 0x1c8c3c783f908f2 0x326422080f30f6a 0x11c09382d903c2 0xf841f283a50746) (w 0xdde1bb8771077e 0x19343068aa310c1 0x14543448377088e 0x19bc358822d120e))) (q (q (w 0x375c36889250cc6 0x125417288b51b36 0x210c212892711ce 0x24c44e3834b14de) (w 0xe340d487ef1b7a 0x248c12a85450522 0x13ec2788c6706e6 0x30da116c8990522)) (q (w 0xb8c45a425586c6 0x2264116837086e7 0xbc445a422d8002 0x271c4078de306ef) (w 0x24c11683310106 0x24e000892d001e 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979337303),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,1139547061341192279),(8,139653077254168),(9,9408979023553701093565),(10,515044718053547161499015979150),(19,626472924403031017166382473384),(21,139654687866904),(22,129659876868988179732037639),(39,900803498021822473),(44,76473708761166628085211256),(53,4888617853996288893424409937952792),(57,126035128835749417312296977),(58,107602515179684354985713700),(64,7121258456903845126292),(65,1008912431551160473),(66,128452205617149788461277209),(70,4989943235028163120981304092057673),(73,76473708761178724793589847),(74,106115020087441),(76,1080987064260829280),(86,9335133490564881096872),(87,86441664369572614550757395),(88,76473745654664670303551552),(90,5071211535724672334564730135298228),(91,8265145769249180598430),(92,77078356174436329290252447),(98,12617964804669790674951),(102,7121258459652959666300),(103,9335137994716076425385),(104,1008890439170834528),(110,74357830281905344559308966),(116,12618036865012607426579),(119,1376296),(122,5132063720829256234343089747140728),(123,65969876167093161302309371872375095300),(126,869283245211238424),(128,1148539963052384409),(130,9408979020802640289975),(138,963870386419859607),(139,1135030259923492960),(140,1144037459044016224),(142,1144038008866938933),(145,548888),(151,136353804632183),(155,100615985537171),(156,67706967156864590407270454),(160,1080969473886527512),(171,1148539963052540076),(172,855784545857036423),(173,67405731727066671241920652),(174,9335065917328345866399),(175,136905304703048),(179,1135026966690889852),(182,1148557009912316094),(185,12617964804669589348377),(186,122607224676495),(189,77077876437481676487254166),(193,810731503931023412),(196,138554573168781),(203,626472924366137529018963370153),(210,9335101965916909641877),(217,8892393615649570152624),(218,9408924951217222000800),(219,864774699459543093),(220,9335137996365679403184),(221,1107989974488637606),(224,5172640921553347507196261110759544),(234,8707908163811694452869),(238,11274739765),(242,1139547611097522405),(245,10846928735012546469894),(246,1843241),(257,9076667382909313130665),(261,76473450484232698465886397),(262,1116992771199410201),(263,1116992773347541033),(264,1013416030843011231),(265,4422080338314966267830386014953607),(281,72846562326915467196104877),(283,1148518521837527190),(284,12483674284),(290,9408965510005369086171),(297,9076653868811560345735),(298,1148550410023739551),(302,140204444623079),(303,130870278536229392593764366),(305,108202661339699891323461673),(306,4990002658265853808802149428289682),(307,5132063720829256234346934749102110),(315,4990002658265853808802149428289685),(316,846776247694762153),(326,9335137996364538290321),(329,1085478022457639057),(333,1144019320927789214),(334,1139516821348941998),(344,1144014371111813173),(355,124825428261900238379860023),(358,9335174025160550686898),(361,104465886920854),(365,9335174030110768922792),(367,1144019866924539929),(377,711652309847171095),(384,68009715161149553970987158),(388,128150638163960843855085594),(393,1148550410023592095),(395,1108009767241474203),(396,15200585535083281694788),(397,9335137974922249576607),(401,1148541612990996637),(403,1008906380210077749),(405,1139543211641258141),(412,2353026940507877404997256078737476),(414,16980025501),(417,1135012671898681500),(420,1008911878036791392),(422,2843689419446201834466163838682313947345371158),(425,106115691372716),(434,105015642783903),(436,1139543211641413806),(437,1139531664957284500),(440,1008889887535661109),(441,1008906378532003865),(442,76775866208404963610247316),(443,1008906380210077721),(445,869299743725363377),(455,1491011),(456,1107986124788383891),(459,70126147096801536703266948),(460,108311694327940),(461,109411205955716),(462,116008275722372),(463,124804368744580),(470,8560320698774204096645),(472,1117024657372807265),(475,1026932878649892996),(478,108203214796074095909396553),(481,314470019275912684101796749334),(482,108211478896886720403791879),(483,1144006672785547289),(489,8855419053362740985953),(490,963883583378350214),(491,1035941177416278150),(492,1035945575462789254),(493,1035945575865442438),(499,29961965646353279914391515904291907012083186728964),(500,8117513258868225253510),(501,8707894637619850805385),(503,10367507066422076629017),(508,15053020595190753755202),(510,112709740839044),(512,1035941177416278159),(513,113809252466820),(515,1148557008301383839),(516,120406322233476),(517,8892402629996791070865),(518,1040435979809554582),(520,99135754496000829826842632),(521,968374537145360519),(531,108203214755541699263078479),(532,136905372393641),(538,1116976278525190199),(551,631425892858600168764686409824),(555,1080973868241920017),(565,5132063720829440823392013173203064),(566,1148555909729329329),(588,1540282755446259734),(591,12618009843414641926169),(592,68916889231294380517785732),(596,8781695141208258961583),(597,122608969900183),(611,47153641555681391724101660),(615,12986944727088527310875),(616,135802303979668),(618,126035128804232467466305562),(627,9150485859658302169097),(629,139654889152577),(636,9335065932723052249140),(646,1144031963700273247),(664,1144037465621446814),(665,1071984270166769830),(669,99136086640974748803342353),(674,139101174472878),(681,15436906723),(697,108202919607636519910301769),(699,100617461989529),(701,108205022599515166208704582),(702,77077544414117043620905126),(709,11275280449),(711,140204444623077),(721,1035937873579024425),(736,819741999438700567),(737,136904701305001),(753,14647106653327127003140),(755,1144019866857775168),(756,42041541457722319791396022831302385784),(759,32522225018673593348898117115159058527139943071748),(760,107599010100150317097787465),(771,1080994217999302828),(772,1135039063399170220),(773,1135037413527748780),(776,99136086640974748669124625),(780,8892402623947866505385),(781,13503584177088541343790),(791,1080995317645164718),(792,1144046262788145326),(800,9408947495606993559729),(811,3383639),(815,1148555360644874430),(816,126035018231867610875183154),(838,108203546837467422882717769),(840,77078097870479701925355686),(843,77078356052838589461323934),(846,589329584920792349826102902918),(851,631425591254555267487008948396),(858,9408663735840825065607),(864,1144052860663316666),(869,139104060407987),(884,140203706269886),(885,125355601207437),(909,1787965337157812228),(910,106115489980583),(911,126033025614159698469126149),(912,1328598175166021636),(913,1842008532686258180),(914,7748447747163028619411),(915,1022563257273840241868556894227),(916,129660504112334830194294803),(918,14499618272979467206722),(919,2416911),(921,3514649),(922,3547421),(923,3187055),(924,1026918033095172228),(925,106115355779241),(928,1135006070667681844),(931,3547417),(932,9335065917328211648672),(933,614092617205122999913261350983),(934,3547423),(938,869298644079460476),(939,16712081639),(940,139654621298785),(942,1783483730447679532),(943,124825649627337670324174870),(945,77078245421935184387170482),(946,1148550409084117152),(949,864771401797632064),(950,1134987379439861884),(951,1143994578694602878),(955,3481929),(956,15827774833589406449672),(958,1080944183911415920),(959,14610298737421724516418),(960,77078356138427326098120900),(961,963850593599782998),(962,819735405523927094),(963,103669669163025493486485540),(965,1135011022027219100),(967,3514711),(970,684627416702812184),(976,1008886589873487968),(979,3416421),(980,127245530462460982172885090),(982,3383655),(984,4422080338314117699579800034803847),(985,3481959),(988,810728206269186100),(991,9408965512753745240223),(992,1139534413736370321),(993,1117012568181407864),(994,8560329705973257527462),(995,1148553160883159219),(996,70126220757662196286144644),(997,1148541615004549255),(998,1148544911525994671),(999,3416445),(1000,140204712886445),(1002,1022569908321486752808014635049),(1003,9335178533160573698252),(1004,1116992773347541045),(1009,869295345141883030),(1013,8523427186985137373320),(1014,106115557081245),(1027,8523422693281852891271),(1028,9408979020803177095327),(1041,12618104421206980812825),(1045,9408969986663605567636),(1051,140200484135007),(1052,1035925232349929606),(1056,138554572218465),(1058,1144024264904286280),(1063,140204712763580),(1064,77078356133924276226678990),(1065,4523492377869821477881241731743884),(1066,13208364209366676987945),(1067,136354877857879),(1068,74960817064825511073480744),(1069,9334921796642577686697),(1070,14942159953224739758086),(1072,13208364209366677250121),(1073,139654890127481),(1075,9408965508355497320620),(1077,9408965501757622247602),(1081,7932955736241568268438),(1082,1148518522240204950),(1086,9408924972659309617328),(1088,9408979012556504359090),(1089,5608377720134768689176),(1097,8486403092793753395252),(1104,6752310062980900307046),(1110,1148524020133838998),(1111,9408924974859943280809),(1117,77078097884006443927199901),(1130,99135754491495030974652433),(1135,8892393620597305114799),(1136,8052963399303364416785811996065796),(1137,140204713017569),(1138,9408924972107942928520),(1140,9408924972107674493094),(1142,6752319063033396625460),(1143,1108010315185176726),(1144,139104060145821),(1147,1148524019664150688),(1149,12654934852911363571720),(1150,9408978994413220364461),(1151,1148557006153900192),(1153,869298094457749649),(1156,1035953272043544681),(1164,981902380337037398),(1178,1139543211641315501),(1190,596759340149382546285063635079),(1192,77077876252823643182514206),(1194,7121127828872801714200),(1201,9408979023553701093557),(1202,12618036868861838114889),(1203,1107989974220185750),(1204,140200686117036),(1205,2810185),(1206,1481735960290443286),(1207,255044061059611549399232200712),(1208,9187302802008508194966),(1209,1139516820879122592),(1210,12654610563498200170504),(1212,140204713017564),(1213,1139547611097506012),(1214,106115691282591),(1216,98964100153396),(1217,105561169920064),(1218,10268639304),(1219,136899398795288),(1220,8053653528),(1222,140204712886460),(1223,9150310206077084893214),(1224,1148557009375502556),(1226,77077507372001861825790112),(1227,9150634525732254580777),(1228,1148557007965921461),(1230,138003474841748),(1231,123155570753608),(1232,10268442696),(1233,963857191877664901),(1234,2393596711475411687861041419141193),(1236,1148518522240098454),(1238,968378385771675798),(1239,77075773310452154306338839),(1240,140204713017532),(1244,1139543212245614780),(1245,139104060145843),(1246,1148550412171165868),(1248,136905708413097),(1249,12617949331),(1250,1116992771199508521),(1251,1085473625820594345),(1252,9150598490336890331256),(1253,1139548159443738805),(1254,1148524019664019609),(1255,1148522370866495638),(1256,9408852893621573304462),(1258,1139548159443640477),(1259,139654620700759),(1260,1139531664957341856),(1261,105015844151461),(1262,1116972980930379896),(1263,855784546259771542),(1264,140200551833772),(1265,17114800360),(1266,6641553030194527731764),(1267,7895931627206777421888),(1268,869295345208918173),(1270,1148550411030347951),(1271,1080947481573335064),(1272,1085473625820438688),(1275,968374537145335958),(1276,8892402627794479456421),(1277,8892235973167320187016),(1279,1044961022799585444),(1280,1148557009711120606),(1281,8560113501852780404871),(1282,1031427681043259565),(1283,1144046262788087982),(1284,139100905971886),(1285,1044961022799282309),(1286,136351656091689),(1287,100617461989524),(1288,16711999657),(1289,139654621692001),(1290,9335097462319832735945),(1291,1040432130579177619),(1292,9224480046622017282231),(1293,9187334333253415149718),(1294,9335160511064878760114),(1295,1085473625350602909),(1296,15200585535083281694728),(1297,1085498367650955437),(1299,140204578291884),(1300,124809335308436),(1301,3514697),(1302,1085498367650693229),(1303,106114684543133),(1304,869298093920936096),(1305,76171219038349435975631020),(1307,1144014369366941721),(1308,272378244514514778272773226518),(1309,103366375415972),(1311,99136086609449551411879944),(1312,6653259296077903065507973193605145),(1313,99136086640987943144570948),(1314,136351522816152),(1315,103366375415941),(1316,99517749108884),(1318,2109568691251538281200733216997384),(1319,900799097895395409),(1320,1085493418036633764),(1321,1148524020133937302),(1322,7121298999746992791697),(1323,105565331456025),(1324,9224227824150620070042),(1325,1148557009711120574),(1327,1080969472208805952),(1329,963875880957648982),(1330,7674638256168252850185),(1331,124825428261900238379884582),(1332,1126035161940942995),(1333,106115557138606),(1336,76169411045732989051043988),(1337,136905304703072),(1338,138555176222816),(1339,1080987064260624449),(1340,9076843046387410083975),(1341,1085498367650930864),(1342,113260906135695),(1344,103367843513964111937658905),(1345,1031424932129874068),(1346,869299193835159697),(1347,1148524020469334161),(1349,21103583736698346516996984514950627336),(1350,99136086640974748803276808),(1352,136354542321736),(1353,136349642825769),(1354,1085495065357164625),(1355,9408965512753745215647),(1356,9150553435095270719608),(1357,1117024657507065976),(1359,8053768216),(1360,596759340850327303037004316812),(1362,72544367589844176610787472),(1363,1135044006637215809),(1364,77077322904563873509220500),(1365,139654083846209),(1367,138554572218433),(1368,109413554888838),(1369,940872213290279999756806357052),(1370,1026924081684324520),(1371,1013416030843027613),(1372,99517749035161),(1374,1107994922022486151),(1375,76169447754543311553478708),(1376,1044961022799282325),(1377,1085473625686147231),(1378,9372081014208897974367),(1380,103366241173657),(1381,9076667379610442653856),(1382,1148524020133961878),(1383,103366241173637),(1384,42041866001036893701632496304359989368),(1385,1085473625686335648),(1386,1040435979809603759),(1387,1013432524658426032),(1388,9076883578784056991945),(1389,135802303979684),(1390,1144050654995521560),(1391,1139548160853319868),(1392,1148557005885464757),(1393,1085473625350774944),(1394,136903559659544),(1395,8855401035659521876039),(1396,1139516820744831124),(1398,139104060448956),(1399,124807187701924),(1400,1148524020133937318),(1401,1148555360108077278),(1402,66497856896837421320347796),(1403,99136086640974748669059080),(1404,1144052854018744344),(1405,124806717800596),(1406,9408965512751396298927),(1408,8892402626148500578480),(1409,1067447680156934276),(1410,1144050653183541361),(1412,1085473625216491680),(1413,1144014369299832886),(1414,1040432131183132807),(1415,1031445275041407124),(1416,886400735498763035596462563366),(1417,12618036865013211799574),(1418,9298023808193663434908),(1419,1031423832416747653),(1420,1108016912255041711),(1421,77078356174456120499675304),(1422,1107986125795221654),(1423,9335183005420965167254),(1424,1148538315932745878),(1425,9408947495607329104049),(1426,1080969472209002560),(1427,13208332683068834390054),(1428,16710811672),(1429,1130533264211607716),(1430,9408947485157673500831),(1432,1121500773102297238),(1433,16712007863),(1434,1144050653183541345),(1436,1080994217999442085),(1437,9335165022361691324597),(1438,1148557009710989502),(1439,9335079442970970595496),(1440,106115355779217),(1441,1148555360442638431),(1442,7121262956098378498064),(1443,9076667379610442522774),(1444,1148557008100319422),(1446,77078171589914098054824056),(1448,1148557007630377119),(1449,1031430430090764457),(1451,9408979024650863870072),(1452,136905304703000),(1453,981897982156210240),(1455,9408708775685859311775),(1456,1135043461646319713),(1458,11274821685),(1459,76774722469722402436710526),(1460,107599010140684363347304516),(1461,1135043453593198689),(1462,1148557009375109293),(1463,103366375415956),(1464,1144052852139696225),(1465,9408924967160811806901),(1466,886400735277397600364078424137),(1467,1139516820879220884),(1468,9408924972660920287408),(1469,107598678076773038438522948),(1470,1139516820879220900),(1471,1148524020469522608),(1472,1148550411634589886),(1473,8523301078498788278405),(1474,120960709066900),(1475,72846340826363998915141768),(1476,99135754491495030974652441),(1477,99135754568059523376398344),(1478,108312969494662),(1480,623994624701721891910628352097),(1481,968378385771700374),(1482,9297974246605583335548),(1484,138551350992993),(1485,77078356138422927581773888),(1486,1148557008033128636),(1487,100617462030469),(1488,74357498236005667501957255),(1489,8892375605650314944687),(1490,869298094457880751),(1491,869298094457880735),(1492,9408947493957323702462),(1493,1108007568553853078),(1494,9408947495606255362220),(1495,99135754586070623149162501),(1496,106115154485405),(1497,1139547059999326328),(1498,8892407130847169839230),(1499,9150670547930928717944),(1500,1135043454063018081),(1501,9335137994714264338609),(1503,9408979013654204031144),(1504,1139548160852983981),(1506,12101951378659562012680),(1507,139654889152609),(1508,68916889267324277317238932),(1510,2941239),(1511,9408947495606255190175),(1514,132504104681649),(1515,9076667379610442629270),(1517,138000857333908),(1518,1139516821348982960),(1520,1135043461646909560),(1521,1080983771162443888),(1522,1080963974516449334),(1523,1135039059707306038),(1524,272378244514564324466885181462),(1525,138554572800097),(1526,77078245480486929828659406),(1527,9298059812248247607377),(1528,1135039056016441441),(1530,1144052860663341242),(1531,9408965512754818957487),(1532,140204713058509),(1533,77078356138421278247338070),(1534,1080981564823355457),(1535,37222603058978762911321896711393214600),(1537,99517749117085),(1538,7895918079571503816727),(1539,9408978994412616089624),(1542,1144031960680374358),(1543,1067478469435760772),(1544,14462814868921438027822),(1545,631422266376491898638158921885),(1546,2150175607069896720337864199553028),(1547,1148557008704118973),(1549,1148548761964372158),(1550,1148550411231813822),(1552,1035950524204638342),(1553,1148557009173799084),(1554,1139548160853319900),(1555,1139543209829392544),(1557,1148550411634352305),(1558,8892375604549595537584),(1559,1040435979809603750),(1561,136905708413157),(1562,1148548761964232863),(1563,1148550410023714975),(1564,9408979023553701093566),(1566,131404995559591),(1567,139654084689985),(1569,1049447026616762533),(1570,8892362075606959333524),(1571,8412530547011919970436),(1572,120960977502356),(1573,8892375604550803300525),(1574,12618036868861838041110),(1575,1121500773102297223),(1576,1148557007965839541),(1577,1139548160517480621),(1579,1080995317645303982),(1580,140204712665245),(1581,9408911461862038323398),(1583,16711999717),(1584,9224412492627606724791),(1585,9408924972660920205478),(1587,1008926177124515936),(1588,626468995062080380993931813032),(1589,77078245493997728710770894),(1591,262470492037476332790507159556),(1592,1044931881915957381),(1593,1148550411030487230),(1594,9408852908468268695711),(1596,8892393620597372362921),(1597,59488916131983744046680402108340305926),(1598,8892402629995650343087),(1600,9408852908469007302810),(1601,140201759989950),(1602,1135039063399170237),(1603,1040457421293019305),(1604,100617461989533),(1606,981897982155882520),(1607,99516138307731),(1608,1139548159443722414),(1609,131957436235919),(1610,9261373516625682489504),(1611,1148557009375518910),(1612,31133566520765789206003734),(1613,1085491218207924381),(1614,138551350993009),(1615,990907379897245829),(1618,1148550411634647206),(1620,8265123243004034801777),(1621,1031424932129742981),(1622,1148555360645005502),(1623,138551351042169),(1624,74357424264358147099312296),(1626,1148550411634647238),(1627,9408695262138332397718),(1628,9187559540726467166376),(1629,8265123243004034752625),(1630,1148555359906750654),(1631,1062975421308764293),(1632,1843368),(1633,9408663734191759081622),(1634,9335137994714801275044),(1635,67707963033333395198836788),(1636,1107989974220185766),(1637,76773910655343426886090804),(1638,9372085538152712339582),(1639,1148557008100139191),(1640,3991994021096221501340137090413146846458331140),(1642,1148555360108077246),(1643,1148555358832697527),(1644,11274723353),(1645,67705896988974545163960372),(1647,623966514704295407736429379608),(1648,9335137994716076343465),(1649,1112518865903722692),(1650,77078356178969069197443292),(1651,1085497268072390852),(1652,869283249036984348),(1653,981897982156111924),(1655,981897982156128310),(1656,77078356138425126940483743),(1657,1148524020670898357),(1658,1148524019999645856),(1659,132503634845865),(1660,1085493419445690537),(1661,1085493417432424617),(1662,1148550411030290604),(1663,8449514115399096279176),(1665,77078245480481431196590214),(1666,9408979020801700700329),(1668,77077212039416654305083416),(1669,1148557006153785504),(1670,1148550411030225055),(1671,77078356138423477673042079),(1673,1148557005482795156),(1674,124827752556162073682960457),(1675,1080990361453142057),(1676,100065759666241),(1677,1031427681043259561),(1678,631425893670441575936614187166),(1680,107600485893726007131431013),(1682,1135039060378591296),(1683,1139548159443640494),(1684,1112516666678870180),(1685,107603142224867673034735652),(1686,1040435979809603753),(1687,1013416031648293023),(1688,8301904130163506225311),(1689,596741507091464576815783280772),(1691,8264965591174996852832),(1692,8892344075504718569632),(1693,574473093752453557095543177385),(1694,490282290748621612846049706048),(1695,8892199942722309013664),(1696,1013416031312748701),(1697,9150409306713055330424),(1698,31133566489237843035340822),(1699,140204444524713),(1700,9372053975570247237780),(1701,9076694401208206639236),(1702,9335097462319832473769),(1704,9150598493085333971064),(1710,9408956492908697215096),(1711,9150337241971252297848),(1712,9408956494009484279928),(1714,846776247426293908),(1715,9335174025162362724533),(1717,77078171670992086292332664),(1718,74960153085638142573183096),(1719,42041865872276319979451679392716234775),(1720,1135039062526124128),(1721,1112515014659842217),(1722,140204444623017),(1725,9297983259302731743356),(1726,2576145825548512370900123770863624),(1728,8892393620597171101872),(1729,136904567087273),(1730,9076622340864584392851),(1731,126456051982423),(1732,136905708314793),(1734,9187564016281567674422),(1735,869291496783978649),(1736,74961850249144416401670215),(1737,136355548766273),(1740,626472620400485963268558086175),(1746,869298093719552159),(1747,1121519459363487840),(1748,1148557008569901247),(1749,77078356178969069063225537),(1750,1148557009710866622),(1751,1139516820879040657),(1754,609136019684333936175377432744),(1757,1080995317645164711),(1760,136904230830152),(1762,9335174030108284944436),(1763,9408979020801700782268),(1764,1148557009375518913),(1768,9150666049822886010953),(1769,869299194305044649),(1770,11275280437),(1776,9335092938926110187689),(1777,9334921801040758481065),(1779,7379382259649973657732),(1781,125908712800453),(1782,1148522920018280607),(1784,76776124683528066582560894),(1787,9408979020804653916343),(1788,626473529050466816413817823404),(1789,77078356160951372085706926),(1792,9408884439714383716527),(1793,70125372288515545213755527),(1796,1139510223205376148),(1797,124807321936022),(1798,9371981942711529709673),(1799,76773541770015293968515198),(1800,1139531664151920812),(1801,124809201172684),(1802,139103456428220),(1803,9408884439711296618665),(1804,131956428709953),(1805,8412526037910505988148),(1806,136902620217416),(1807,9335133490566693347532),(1808,98967322034241),(1811,136901412257846),(1812,136352327180313),(1813,869295345208893585),(1814,1148557008704340161),(1815,1008928926440464542),(1816,1040433780786299047),(1817,127008962584740),(1818,71637415128336662732808358),(1819,105015844151468),(1822,1139532215585505332),(1823,12618104422856517148694),(1824,1040437629076996246),(1828,1148557007093506231),(1839,1116992771199508505),(1847,77078356169959118478958712),(1851,1116976278525108277),(1853,136350717378613)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743073 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8b646682f71131 0x8b422782eb1169 0x203a116c931119a 0x8b449688cd0606) (w 0x3c04988cd0df6 0x319a049c001125a 0x33c116c4f109f6 0x33dc46f823886ff)) (q (w 0x17cc33586bb1a9a 0x237c2a243cf8b96 0xc2c67b43ed8522 0x188c324864b1906) (w 0xfb446686fb1262 0x172c1bf83cf15be 0x449680930be6 0xb8c6774093801e))) (q (q (w 0x1ba428b8c8d19d6 0x4c31283610d4a 0x12fc5fc8d05131a 0x37c21bfc4f706d2) (w 0xcc44e58aed0d72 0x13dc1bf811d1152 0xdfe1b08c1a823b 0x22a41788b7d1185)) (q (w 0x1e9c2ac82fd037a 0x19ec2a788610f5e 0x24f440f8913128e 0x17ac2c985bf06fe) (w 0x186c30c864d0c9e 0x474212845d0c4e 0x1b0c38b87df0e6e 0xa441bc86330002)))) (q (q (q (w 0x13dc1b48251097e 0xb9425f8182823b 0x12fc17e88028307 0x268c6f38d32886f) (w 0x34ec0f789df0baa 0xa440ae87c106a6 0x10dc4464441845e 0x13dc1b484410306)) (q (w 0x24c0c1c495097e 0xbc46774437801e 0x2e9435c85f9191a 0x10dc19889cb15da) (w 0x13dc1b484bf0522 0x156221bc00f0126 0x14542a782c70f4a 0x204403588130cf6))) (q (q (w 0x1e1c540406b85e2 0x22e441e867b0a9e 0x1ac40188b71162 0x6f410f80430772) (w 0x35407182b70806 0x1c7408a866f04de 0x272c4e38ba506d6 0x16fc0c183310636)) (q (w 0x193c30c85eb0b26 0x10dc22e86270c9a 0x424a8369023a 0x12fc007829109ee) (w 0xb8c452406b8126 0xda42208e5e823b 0x12fc40d849509ee 0x195c5404183914a))))) (q (q (q (q (w 0x4842df873d1286 0x243c06080510c9e 0x1fcc0bf845d0c4e 0x99c5d2836b0b82) (w 0x1d2402c895f08d6 0x3414198831b01ea 0x1ac40d83690306 0x3c0008291097e)) (q (w 0x200202cc09309ee 0x2cf2035c2e5097e 0x1a944f08c8d0a2e 0x207c4018bf90fa2) (w 0x1ae03584bf09ee 0x3d617e8303111d 0x354250406b80d6 0x32040c1c13f000a))) (q (q (w 0xc0c3ca426788fe 0x2f24005800d01b6 0x33c41338b5b000e 0x384411a833d17f2) (w 0x207a18dc4f7126a 0x237425f84378606 0x1ae03584bb0636 0x6de44784bf036d)) (q (w 0x1140188a8b1a79 0xad43b58221006a 0xedc24980c101aa 0xbc44558b9f03de) (w 0xc6e46480ed0302 0x2e7c1b281590ed5 0x138409d82f11156 0x1b4c18d883f0a32)))) (q (q (q (w 0x18cc1ff86b908fe 0x384413e833d1052 0x22aa09dc4f7126a 0x193433182f11632) (w 0x17e423286cf0d96 0x12fc402813b16b6 0x6dc49a8e1104fa 0x1ac37d84bb09ee)) (q (w 0x4ee172880280d7 0x200440f898d020a 0x41627b84bf01ea 0x566222821307b1) (w 0x1ba469c81af04de 0x10141fd851d19e2 0x24d4708862708ba 0x84c21b88dc8427))) (q (q (w 0x9f4313864f0b7e 0x24d422e84951c22 0x13dc082833d097e 0x4c463741058976) (w 0xe941d18029026a 0x1b642ab816502c6 0x32645f4874d0f4e 0x3b40c087910f12)) (q (w 0xefc2a785151502 0xc6e17888aa8263 0xf640f8827506ca 0x20fc28f809b088a) (w 0x17ac2df88d10262 0x9f4313864d0c9e 0x12fc7088829100a 0x16a40db833d126a)))))) (q (q (q (q (q (w 0x109427b84951192 0x19ec46288d308ba 0x1ac08286fb119e 0x190c2a5406b8976) (w 0xc3c1a0814d1c6a 0x41419e8266820b 0x189468686e904d2 0x32040e0830f04fa)) (q (w 0x1f443e1847f0a2e 0x13dc5fc88e3131a 0x4c617a881a820b 0x206c46c82f51149) (w 0x2174090414d897e 0x7ac3f9875300a2 0x21c01482e9002a 0x1e443a3874d02ca))) (q (q (w 0x16fc4a18a811932 0x20c40c788f90412 0x2fa200ac0ed069e 0x153c2cc81b7877e) (w 0x193c30686211286 0xffc2a18541002a 0x24e4424853501da 0x206c4af890f11b2)) (q (w 0xcf424a8105097e 0x24d4708827d04a2 0x13dc02c806b029a 0x706281800f0126) (w 0x2fa40788d6f117d 0x18344a1854f077e 0x2bb432685930b7e 0x35442fc84650372)))) (q (q (q (w 0x243c49c85030382 0x384413e84bf1036 0x164035814d126a 0x706007809309ee) (w 0x1ae423f818309c1 0x153c0db41838f86 0x164c2df860d1286 0x17e423281b90c9a)) (q (w 0x212428a80ed0306 0x8d419e890f1272 0x13dc49a8e1104fa 0x99e17488be8307) (w 0x5a40b5827503de 0x5ae568826682d3 0x9f40b4854b0c86 0x5aa134c9351c22))) (q (q (w 0x1b3c36982690c72 0x13dc35c847f09c2 0x108c64f807c82d7 0x1ed451583e30742) (w 0x153c1df857300a2 0x18340cf89430fe6 0x152c2c985bf0cda 0x11940dc86cf0c9a)) (q (w 0x60c0b587c30bf2 0x24d4708827d0382 0x12fc40d814d067a 0x13dc487810512be) (w 0x24c03588d91272 0x24c25d8059001e 0x164035814c820b 0x31ea0b5c00f0126))))) (q (q (q (q (w 0x594014808f0e5e 0x1d343d9809f05d2 0x32643c8878d035e 0xd3c0768a81002a) (w 0x824281851f1092 0x63c22e842507f6 0x164c40d88d91062 0x250c1df854f10ae)) (q (w 0x25c0ac40158b7e 0x99a04bc40507f6 0xf6401f830106ca 0x6bc04d8169088a) (w 0x257c00a8d39012e 0x189c32785bf0426 0x384440d825104fa 0x5ac19e8935097e))) (q (q (w 0x24e427b8495121e 0x164007806b11b2 0x12ec049810508ba 0xf3c06740158126) (w 0x24c27b8015184a 0x3754663400f801e 0x16649686c3002b 0x24b42ec8d3b064d)) (q (w 0x151413d8e2d1332 0x130c407406b931a 0x1f4402c806b05fa 0x233449886c3198e) (w 0xbbc45a4059925a 0x1641168e4900d7 0x1bdc4988e19119a 0x4496800f1256)))) (q (q (q (w 0x25e72483268127 0x38644668059045a 0x3c49586f71262 0x203a04dc001125a) (w 0x2264041809f85e2 0x22d4049887b0136 0x233402c822d1c92 0x24ac37b89311c32)) (q (w 0x166000892d001e 0x18344b2865d0ae5 0x1b0c11680148127 0x22d4177887a802b) (w 0x24c400a8e490137 0x4ac2494015919a 0x4b411540cf88fe 0x342c067855f0aca))) (q (q (w 0x319c13d82fd101e 0x25e44c685ff0a8a 0x24c4361822d198e 0x2332067c015119a) (w 0x35ca04bc931012e 0x25c44c41058662 0x540678dad020a 0x233449880591b52)) (q (w 0x24b44958e190dee 0x1f5a00ac00f0002 0x1bdc40c4059999a 0x2c9446e4097903e) (w 0x18b41bf40cf9556 0x4ae27b898d0a8a 0xcc40acc2fd1145 0x5ae660801482d3))))))) (q (q (q (q (q (q (w 0x200c684854312e5 0x255417283790d86 0x31ba0c1c6d70d86 0x2c4c07483bd08f2) (w 0x25cc2a18cce833f 0x223417e8182835f 0x13dc4cc82f1035e 0x25a0c1c4bf0306)) (q (w 0x5ac0c184bf05e2 0xff20dcc00f002a 0x2c7c06a8b3b04a6 0xa846f1885b173e) (w 0x230c66583311396 0x16636180591152 0x2c7c59d80d504c9 0x378c42d8b7702ba))) (q (q (w 0x22f419889cb0542 0xbf402c86f71146 0x12fc04b84f70372 0x540b58183092a) (w 0x19bc15b4059801e 0x57619889cb039a 0x25c0dcc2fd1151 0x5740078183097e)) (q (w 0x13dc0b580590383 0x1bdc0ac4213802a 0x12fc04b821304a3 0x1640ae800f0306) (w 0x16600a84f702d6 0x230c4548de317b9 0x12fc04b82f105fa 0x13dc3eb86bb0e76)))) (q (q (q (w 0x5402c812b07f6 0x5620c1c16b001e 0x5a4576860704f2 0x1f5c33781830dee) (w 0x5ac095809707f6 0x5427b8059097e 0x5ac0e08159801e 0x574128801509ee)) (q (w 0x5ac095809702b2 0x5427b8059097e 0x27bc4024059801e 0x223c38888a2812f) (w 0x12fc17880968257 0x5660078059002a 0x5425f80f5012d 0x22f204bc00f00b2))) (q (q (w 0x25c57088ab0e22 0x164067898d02b2 0x16600a84f7001e 0x3302021c0910085) (w 0x206c17188bf035e 0x13dc4cc88a5097e 0x10d204bc01500b2 0x16404b88d9097e)) (q (w 0x2cc0724159802a 0x60e714881a82d3 0x153c25d81b7121d 0x534504862b1286) (w 0x140c25f881b01da 0x2784424860d0dce 0x22fc35284071846 0x1adc02c893902b2))))) (q (q (q (q (w 0x5427b87d1131a 0x278459e4097812e 0x35840ac88bf0d4a 0x238c02c80970bfe) (w 0x25e00a84f70fa2 0x255c49c85a71521 0x250c3508ce4829b 0x358425d890f0b3a)) (q (w 0x238c04b814d0bfe 0x255c00a84f70d6e 0x2bb204bc00f00b2 0x19bc19882790c0e) (w 0x5ac08e84f70fae 0x1bfc46c84bf1036 0x3c04b895712be 0x39da08ec059002a))) (q (q (w 0x5402c814d897e 0x35f43a58a4c82b3 0x14422a871d04e2 0x1cec3f98239070a) (w 0x5fc0d686050182 0x385459d836b0d76 0xcc44e5874915da 0x243c6608159114a)) (q (w 0x13dc078811d0976 0x1bfc46c84bf1036 0x5404b895712be 0x2bda08ec059001e) (w 0x195c3bb85ef074a 0x1cf43a183bb0f4e 0x3240908a4d0e7e 0x35f44a18de1114a)))) (q (q (q (w 0x3664076805108aa 0x6b44c788310fe6 0x5ac4b98d4102fe 0x252c47c8001121e) (w 0x12fc40d893913ae 0x255c4af86ff11b2 0x22fc0078015012e 0x5425d8059023a)) (q (w 0x5740a688a4823b 0x36420a6c4f711b2 0x14422a8a4d1afa 0x20c43f980ed0192) (w 0x35040bf81ad131e 0x22fa0acc8d912e6 0x5744528159029a 0x243c25f881b02d6))) (q (q (w 0x236400a84f70002 0x255c04b895f0dfe 0x12ec08e8059001e 0x397c452411d802a) (w 0x250c49c815d0bd2 0x16742d3881b110e 0x125448784bf0b5e 0x164c46c895709ee)) (q (w 0x257c37f811d0976 0x5402c8957012e 0x4c3eb400f801e 0x5635b8699131a) (w 0x22642628cd9101d 0x2262013c02700b3 0x22d4407809785c6 0x174c21484c51ace)))))) (q (q (q (q (q (w 0x9e000800f004e 0x2b408eccd91131 0x9c0a6c4c5101e 0x15120acc001001e) (w 0xd6c1c282d503de 0x2a0442182e3116a 0x249434687b50f1e 0x65c508873b1132)) (q (w 0x1aec262880f02b2 0x24ac3eb86630cde 0x3c00a8931004e 0x560008923120e) (w 0x203c13680b906e5 0x131468e854514b6 0x1a643e8898d12d2 0x12543618931198e))) (q (q (w 0x5661bc8001001e 0x9c05681dd1131 0xb8c40740ad8002 0x2b40cb8899098a) (w 0x2b60008027001e 0x1fba0aec2f91131 0x2a044218daf0a76 0xefc3da8a2b0f1e)) (q (w 0x5ae50889250d1a 0x22d4262880f029a 0x564013892b015a 0x241c007801507fe) (w 0x3a00ac0011246 0xb9c43d4027898a 0x536174880e815b 0x203c0acc2e91199)))) (q (q (q (w 0x40078015098a 0x1f5c35b8c3e835f 0x131417f880e836f 0x70645a842910f6) (w 0x3c0db81af835e 0x6de0008015119a 0x5446681af001d 0x314471041af8002)) (q (w 0x2b605688b5098a 0x31ac281834d1c5d 0x12542b8854f077e 0x84e34c86b707f6) (w 0x3c41098a111249 0x2494073821284a3 0x22d44f085c31436 0x2b4262880f04a2))) (q (q (w 0x6dc0d78c3f0fa2 0x241c0078015119a 0x21ea00ac0011246 0xb3404b40ad85da) (w 0x2b42e989c10cd2 0x6be46684c5101e 0x21ec058815d101d 0x6bc45a8429098a)) (q (w 0x5320aec001001e 0x5740e08001004e 0x25a013c001001e 0x400780ad032e) (w 0x2ddc0b5811c815b 0x22d47248931091e 0x3c262880f015a 0x9c495822d1246))))) (q (q (q (q (w 0x2b60008907002a 0x123c68982f51131 0x13144078159116a 0x9c05688cd187e) (w 0x56000800f002a 0x2b7a013c0b105b5 0x8b401383cf07da 0x171c2f988cd12f6)) (q (w 0x2b65b28898804f 0x203c058c2ed1169 0x171c43d84c51666 0x476000800f002a) (w 0x10a4262814d1169 0x40078027023a 0x1314407411d802a 0x402c800e829b))) (q (q (w 0x336c0d28b3280b3 0x203c17688b50272 0x16415684c50662 0x5400786c310f6) (w 0x25a02cc001119a 0x1abc45a880f020a 0x1642e68d83098a 0x400a800f119a)) (q (w 0x2c6c52b880e80b3 0x5400080ad098a 0x47402c8c3f06f2 0x30fc34c8d89001e) (w 0x3c00a811d00b2 0x249200ac00f0982 0x169c2cc892b0eae 0x16600a800f0002)))) (q (q (q (w 0x16bc49281e51255 0x369a04bc87b0b4a 0x248c013892b0b3a 0x22d4262880f05d2) (w 0x16449180971b06 0x370400a800f0002 0x2012000c00f0002 0x167c4854015898a)) (q (w 0x2013cd17121a 0x3482000c00f097a 0x24d4708400f8f4e 0x18342818be880b3) (w 0x2b631b875e812f 0x41661b83131bd9 0x30944dc866b18d1 0xe5424b411d8be6))) (q (q (w 0x6a41c541398726 0x5761008c2e82b3 0x3da0b5c60d10c1 0x228a079c8e101e6) (w 0xeec2f740f792a2 0x1784430893e834b 0x1cb412c8c10835f 0x6be0d78861164e)) (q (w 0x20d445480e10101 0xfda040c84d11ba 0x15ca0dbc5cf0752 0x378c4e341c18c1a) (w 0x41c70741e58662 0x22742d088948427 0x42e085839e84a3 0x2eba129c0e30f29)))))))) (q (q (q (q (q (q (q (w 0x3a46684265809a 0x120405f4269877e 0xb6e1478a54859b 0x1620d2c1a50931) (w 0x1aa466442e7846a 0x75c65f42f583ee 0xbb40ee88008603 0x12c38f41dd81de)) (q (w 0x70c1d280cb00e2 0x161c119823880e3 0x19ac35e86bf1746 0xd7430e8c2b197a) (w 0x70e0718b168197 0x15841238df70c0d 0x2b8451d89b1109e 0x8541c242339666))) (q (q (w 0x8441908bd4842b 0x1b1a189cb091586 0xbf409d4341945a 0xd3600088ca8277) (w 0xd3e40682fd112d 0x1ae44ea8001095e 0x41a7436b89de 0xe4e37d892086ff)) (q (w 0x24821cac7111235 0x1c4437d891b1a1a 0x1ae427786d31412 0x303c6128394873f) (w 0x4fc00280d50926 0x12ec23f84e1073e 0x1b4c36783290002 0x1ae41bf89cb069a)))) (q (q (q (w 0x12fc257836b09de 0x4fe181831a800b 0x1b5218dc04105b9 0x335a194c5fb066a) (w 0x12f448e436b8a2e 0xd3e1a7891c86ff 0x38421cfc001097a 0xcc442d8de31ba6)) (q (w 0x12bc27b8cc1073e 0x31c40368228873f 0xef621d864c876f 0xf3e2a88e310b21) (w 0x28021cfc4bf073d 0x45dc43ed8d46 0x10d6384892c880f 0x316a1ecc4a707b1))) (q (q (w 0x29a21bc629079a 0xd6c4d640a7835a 0x32d40208ca48883 0x75c57d8a0a888b) (w 0xcb41908d30889b 0x2fa227ccc11a5e 0x2fe24282a90212 0x19bc165857f0dc9)) (q (w 0x289c18687628597 0xe2c1c3823f0472 0x29e222dc35d0f9a 0xa9c5ea446b91de) (w 0x1216658838b08e7 0xd74569878b036a 0x12365338796890f 0x195c3af8b430931))))) (q (q (q (q (w 0x69c3f683868943 0x13260598112894f 0x89c50180630f91 0xd4a269ca1703ee) (w 0x2e4c150820304f2 0x14465358d6489df 0x37ea28cc001112d 0x17fc2b6451f8d32)) (q (w 0x11543bc87b48ab7 0x188c1eb84ac8abf 0x1a8c37386e90cda 0x12bc1e98c668aeb) (w 0x10241fe840306f2 0x1bdc4ee43d38c66 0xa8453582b88b2f 0xb5410a8a3a8b53))) (q (q (w 0x319a10ac2a10406 0x12dc65445ab897a 0x12de20483fd0806 0x170e19883210d81) (w 0x32ea25bc4b70b2d 0x100c25b876f0a36 0x12cc4ee840907fa 0x2d4466781108b2f)) (q (w 0x1c0c633876d0972 0x27742cb84ad0e1e 0x12dc3b786a30966 0xe6c20483d316b6) (w 0x4461ce83fd0806 0xd7466b866f05ad 0x11b41c343d38d32 0x16aa25bc6e90716)))) (q (q (q (w 0x1db438187c30e12 0x100c08889190002 0x21aa25cc40907fa 0x1eb40cf45978542) (w 0x15ca0cfc6930cae 0x196c24e45ab8c1e 0x137c00645cf8caa 0x17462a883cd0cee)) (q (w 0xc5e6478481062d 0xd122ebc00112b9 0x1766185822f06c2 0x2f822f2c1f50441) (w 0xf457845e98002 0x1ad22f5c2a1159a 0x3fc3c145ef8206 0x7145cf85ef046e))) (q (q (w 0x225c1c982a11572 0xbac17b880d1166 0x12e211bc3030b16 0x230a175cbe3000e) (w 0x9a21c9c69f05da 0x248434983bf04ca 0x82448088c30826 0x1fda134c0250a9e)) (q (w 0x48446e8051012a 0x644078873305d2 0x67e0cf81ae8bdf 0x1eac2ae83a3074a) (w 0x194c23c850d0bde 0x1d7c0b98499085a 0x24044a986570f5a 0xefc2cc854f0ae2)))))) (q (q (q (q (q (w 0x25822f7c92101e2 0x256c0cb86058e12 0x65e25e89310ba6 0x8e4286835505b5) (w 0x7840f88c9914d6 0x1fdc14781970452 0x48446e804500a2 0x942f7873d05d2)) (q (w 0x3c42608913127a 0x24c40c884b31242 0x25428642db897a 0x18341368be9076e) (w 0x2584384895b1466 0x65c288833104f6 0xefc49e85990a9e 0x130448984b31242))) (q (q (w 0xae416f84bd1262 0xb6c3b780d5054a 0x12cc490881f01e2 0x133c21781ae832f) (w 0x58c0b283df0bda 0x4842f8855d0ab2 0x1e9c3d98797058a 0x32645f487470e9a)) (q (w 0x1e443c4878d0cae 0x2040c3849f0a16 0xcf44b0867f154e 0x22a44808197106a) (w 0x153c2b884bd1262 0x244c1df893d0b32 0x248440f80f10982 0x14345f441638966)))) (q (q (q (w 0x174c32780950c1a 0x1144229895b0fee 0x65e49083bf088e 0x157406383a3033d) (w 0x2dd432984790102 0x5cc24c849f078a 0x1dc43d386570f5a 0x65c08f83e50ee6)) (q (w 0x254c46e851104f6 0x12f449888a91202 0x24f42cc854f0ae2 0x130448983bf0d26) (w 0x304259892101e2 0x20640f816305d2 0x23a08fc21312e1 0x12402881eb0e5e))) (q (q (w 0x7ac0578720811f 0x1ddc014812104ca 0x594217808f0e8e 0x1e341a582590e9a) (w 0x23464c8be90f22 0x14340c380ed093e 0x1a7c150811f109a 0x16641df80811186)) (q (w 0x82440f89010a9e 0x1304489893d1152 0x12cc49084bd1262 0xa450889468053) (w 0x6f40e681cb038a 0xa64af84c51152 0x2064b0870912b5 0x248449880010b76))))) (q (q (q (q (w 0x1a6c25984bd0d5e 0x170a057c95f011f 0x327c33b88dd09b2 0x154c6a2847705fe) (w 0xb5458b81e1127a 0x352407383650426 0x47e4a382ed1186 0x1e3461987771481)) (q (w 0x21344d1849f188e 0x230c6218d49023e 0xefc1c982ed0d5e 0x12cc49084c11226) (w 0x2bc4a384bd1262 0x257c12182b50566 0x2132057c88b103e 0x39c109812107de))) (q (q (w 0x58e39e8120823f 0x213428680ed14ce 0x1c344b041739242 0x5cc1ad88dd0002) (w 0x64408f82d903c2 0x3843b78835189e 0x291c15c89c30182 0xe4c17688c30542)) (q (w 0x12f449885a5077e 0x244c02a84b31242 0x251a08fc88b0982 0x2bc40f811f011e) (w 0x257c45484c50052 0x23e66c881e8053 0x30ca057c70d1261 0x17d42b3411f8d3e)))) (q (q (q (w 0x65e13f87ec82e7 0x23e4af84c5011d 0x24c20cfc4c512bd 0x10a425e895b0e12) (w 0x44b082e31186 0x257c40f84b31242 0xa6014819f011e 0xc1445481cd1115)) (q (w 0x1c144b0408f85fa 0x84e382893083d7 0x2d9a12cc3530eb1 0x12d440f427f8212) (w 0x13f427980068567 0x222c18282b2858b 0x7ac49842db8052 0xd5627588dc85bf))) (q (q (w 0x13ba159c2f10565 0x237445481cb04fe 0x12d440f830305fa 0xb6c15988c30d56) (w 0x7d43b7427f8052 0x80c16a82b39386 0x151c57142db8542 0x256c38289310727)) (q (w 0x44b084930e06 0x70432643b79242 0x12ec2a48913181e 0x1eb43828ae31262) (w 0x157438187a512b6 0x144413d83b70742 0x44b086790166 0x251c2a78e0d1242))))))) (q (q (q (q (q (q (w 0xb6c333893d05ea 0x9a448941c186a6 0x195c3d68a2b13f6 0x1c0c3d287ab12b6) (w 0x9a62a786790aba 0xad44e3870312b5 0xe8400089610926 0xedc1c98862876f)) (q (w 0xd4c16d86670002 0x9a410981cb038a 0xb440e0876f0062 0xbd44a38e0d05b6) (w 0x7140e582a106a6 0xbf4445893d1152 0x25840de8305011e 0x9fc16089210002))) (q (q (w 0x29ac159408f8052 0x72c1a989df05a6 0x23c0dc83c7038a 0x23e0148a370052) (w 0xd520dcc00105bd 0x9fc4908001011e 0x12fc0dc408f8052 0x207c13f89210052)) (q (w 0x17f46c04029811e 0x6e6139809c811f 0x33aa0e0caa50dc9 0x1c2444c421389ea) (w 0x229c259851884d3 0x9fe138823884e7 0x33aa159c00301c9 0x9fa168c45d08ca)))) (q (q (q (w 0xc2c328864f0496 0x125428c874084ff 0x2264379827285b7 0x9a216fc8a5097a) (w 0x228a134c273097a 0xb7c45482691aea 0xbc04e4269914a 0x193405280a90c46)) (q (w 0x25a41b0824b0492 0x6a44e6838d0716 0xcc05142df852a 0x214c169820514fa) (w 0x8e4124843f05eb 0xa9c15486e70dca 0x1e2c0ce8cb10cde 0xd747158487070a))) (q (q (w 0xa5416f81dd111a 0x1b0c22384530fca 0x1a6425e889904e6 0x92417a42df84ba) (w 0x1abc11c843f0c7e 0xa9c15486e70dca 0x1e2c0ce8cb10cde 0xa54715838b070a)) (q (w 0xbd61ae825d0d32 0x2f5c04684a5112d 0x33f437285030cde 0x1a643f683330c4a) (w 0x97444e858f1136 0x34543cb433386ba 0x5bc29e889705a6 0x19bc37385030a56))))) (q (q (q (q (w 0x1e2c0d884e91962 0xe2c1c28333104a 0x22742c78e1b0d32 0x1f940ca835d04ba) (w 0x226413986c305ea 0xa9c65841959002 0xd740ca8bd50502 0x1a6425e81dd111a)) (q (w 0x65626282df04ba 0x654451870904e5 0x22a20cac4bd1132 0x12f444c81950de6) (w 0x2604452826904e6 0x7763f68388832b 0xe1212ec52b1175 0x23dc6c7426988e6))) (q (q (w 0xa043f642df8346 0xbd651781991586 0x65e4f481971205 0x2eea199c4631859) (w 0x339a1c9c2810a8a 0xf1e6f583b78bea 0x22621efc705114d 0xfbe45184af0e1e)) (q (w 0x22a44478dc9114d 0x226437c87130e0a 0x12b21f7c3ef095e 0x6e2217c10d0d56) (w 0x12438d41b98886 0x11141ea4049809a 0x1a945d6404d996a 0x9cc38888a48887)))) (q (q (q (w 0x226223bc70b08e7 0x36a46d644878df2 0x1a8c6d544cf8d46 0x13be258851889d7) (w 0xfb2286c713111d 0x2eb21f6c6230a4e 0x42416c45478d46 0x6da2a4c6ab0552)) (q (w 0x124a0dbc05d0792 0xf261d4848101a6 0x1dfa205c2950815 0x1c1c44745598bc6) (w 0x16ee38688988abb 0x228a2e1c70513c9 0x1be438788a907da 0x6a414a80a88bc7))) (q (q (w 0x121e24388a48bdf 0x121a159c0090565 0x2fb2243c4b3095e 0xed45c246078d7a) (w 0x32441388a00876b 0x219a30bc6b70dce 0x1c1c4534619937a 0x84e27682128c4f)) (q (w 0x38da316c2710c61 0x2062185c30b047e 0x15c40d746318e06 0x18d60008aae835f) (w 0xf2e35483cb1741 0x182426c8ad902cd 0x159c0e98493083a 0x38cc24080d514d2)))))) (q (q (q (q (q (w 0xeb43b686a90752 0x16de2db85510796 0x7f4254827105b9 0x3545b744a98d52) (w 0x1aa424086770622 0xaf231bc2a10aa2 0x15a4125863981aa 0x15440fe823903a6)) (q (w 0xb620fec6370542 0x1aa40fe82a10166 0x15a412582bc8c87 0x1ae4006464583a6) (w 0x2fd41f44653942a 0x2f41ea86770ca6 0x8e470084a90212 0x162421d86430c8a))) (q (q (w 0x2431b81fd0f8a 0x2f615085510d52 0x11fc6f581730015 0xfc16e83150cee) (w 0x8e4150858507aa 0x1aa42a88ba31896 0x1bbc4ee41738c3e 0x75c014876d03fb)) (q (w 0x282c1cc43e98402 0x2ccc1f443998ad6 0x8041cc861d0be6 0x154405e81730b1a) (w 0xe645c685670d52 0x15440b9858d0402 0xe620b9c6a9017a 0x161c100839b03ae)))) (q (q (q (w 0x1aa405e85510b12 0x12e625c877c87d3 0x15aa2c2c39903ae 0x19dc0e986450916) (w 0xb7450386df13c2 0x8043e2803f0952 0x2f415085510b0a 0x1e82245c3e90d52)) (q (w 0x17cc2db84bb0de6 0xea471980290ace 0x5cc30e83cb075a 0x2f42a883e90916) (w 0x1db459981fc82e7 0x10246fc8587176a 0x75c0e9839b07fa 0x19dc05e83990b0a))) (q (q (w 0x1544150817308fa 0xf445d040bd8d52 0x15440b980bd0d52 0x17fc4f086c0817b) (w 0x5ce1ff83150c06 0x7f65578881019d 0x156a18ac4831439 0xe660eb80070766)) (q (w 0x2af416c835b0225 0xeb615086a9185e 0xa846558d851a95 0xf2e38888ca8767) (w 0x41c1cd43e9923a 0x74c1b282dd007e 0x255a1b2c2a103ae 0x2f42d985b50c6a))))) (q (q (q (q (w 0x30bc1ac8a6a8907 0xeb615083ad1386 0xeb448d848311ad 0x16cc2c186a90766) (w 0x1c442f44483817a 0x1aa41d983ad0b6a 0x120c05e85b30b06 0xecc1d685b507d2)) (q (w 0x120c05e85830d52 0x23641a68c9c87d3 0x16d41d6848307d2 0x1aa405e85830766) (w 0x136420e8006875b 0x50a1d9c3b50602 0x124c2b684fd06ca 0x174426f83af02e6))) (q (q (w 0x424647831710e6 0x2ac433b83b30736 0xeb41e883cd08fa 0xa842a886a90b06) (w 0x14ac0a14173817a 0x124c27d84fd0d82 0xd9626f847d075e 0x50c19f860111e1)) (q (w 0x149c29483cf0d82 0x137c1b2800d087e 0x4246478317095a 0xa8423e867702e6) (w 0x1df218bc6a90aa2 0x107464241118222 0x75c18082bd0d92 0x1b74316433f876a)))) (q (q (q (w 0x12b42c88873087e 0xd96354810f0402 0xc5a19fc0e3067d 0xd9419f811101aa) (w 0x1544354847d0cee 0x5cc05e85b30542 0x29ac58c83ce8223 0x1aa45b78a490642)) (q (w 0x247218bc1730542 0xd34692433f8bd2 0xc5c0fec33f03fa 0xa842a8848101aa) (w 0x44405e85b50b66 0x255c182881886cb 0xd4c5358a048737 0x206c2c58804875b))) (q (q (w 0x210454b892a8767 0x32dc1cc89a3193a 0x278465e857f0c52 0x92c067866d08fe) (w 0xc5c15e833f03fa 0x38c65581d70602 0x16d415085510d52 0x33e08880bd0b66)) (q (w 0x75e64e8aaf11ad 0x2c641d641fd867e 0x8042c882a102ba 0x5760b985510d52) (w 0x7f400083950699 0x33c25c815d067e 0x16d42d9811106ca 0xf2c48d40bd817a))))))))) (q (q (q (q (q (q (q (q (w 0x75c5f040cf923a 0x292443a83748223 0x1c0c497415d8542 0x75e6f5856682e7) (w 0x24b20fec0d504a5 0x13d43e142538e1a 0x13dc11642bd89da 0xc0601f83d8845b)) (q (w 0x9e20fec0db03f9 0x38c2264279865a 0xd9635e836a862f 0x11021b5c69f168d) (w 0x17241994375821a 0xe561ac83ac8667 0xb2a065c6a50195 0x16742d542cb8b02))) (q (q (w 0x9fe185827e8733 0x26921d6c6150785 0x16746be43b58d26 0x3ce09c80f28787) (w 0x251209cc1390349 0x22e20d2c9110b42 0x20721e5c8b10b42 0xd4c69643cd8c62)) (q (w 0xede1d383b6879f 0x6ea122c6bd0489 0x9842c441bb93c2 0xf46350866b144e) (w 0xf6648885b11111 0xb521f4c22f1629 0x35c15f444186a6 0x120e0008916889b)))) (q (q (q (w 0x277c245ccf90471 0xa9c24544a99c16 0xa9c254448b8ce6 0x441944a985ae) (w 0x137e1b5884a89b3 0x289a276c0510fe9 0x81457845298c56 0x156e081845b1596)) (q (w 0x137a2c0c4b3123d 0x236a26fc0e701da 0x6b426645838606 0x1bdc4ac82930716) (w 0x2bc44b0828f0d5a 0x160c08d82d50d56 0xa4e16a869f12ba 0xa5a2c1c1cf0455))) (q (q (w 0xe1c11f81c1192a 0x1b9a0e0c35d0716 0x81211fc6bd0a4a 0x236a14bcc3d1c06) (w 0x12f44978083154e 0x162625f892e8b0f 0x257446d858b8e26 0x12fc04145878b0e)) (q (w 0xbbc46045878b0e 0x9d22dac2a10b57 0x16cc0ff85330076 0x299c0f18cde83ff) (w 0xefc1f287710df2 0x25644a681fe8b6f 0x15542db89450e1e 0x311c3aa838106fa))))) (q (q (q (q (w 0x12543b685b50572 0x4b41ec811b055a 0x6a43fa805317de 0x142c26189111112) (w 0x12fc497819b1096 0x74472085aa825b 0x19bc3728b7083ff 0xaec1be86210cd2)) (q (w 0x25640ff82bf019a 0x24bc2c388890e1e 0x98c55f40cd897e 0xf943b886f90f5a) (w 0x25620ffc3bf0b6e 0x158c2b2870f0ca2 0xffc26d84751892 0xc3c0a18381080a))) (q (q (w 0x1c944e182bb188e 0x3340968481054a 0x14c28581ff128a 0x66c3fa8bef1096) (w 0x222408d82ad0352 0xf6448884bf125e 0x2562066c5870986 0x334096c70f1722)) (q (w 0x2572066c4bf125e 0x49c06681ff898a 0x7fc25f892f025a 0x20741828888819b) (w 0x98e182881c83ff 0x25721ecc7551475 0x4b22b2c4c50b16 0x159446d80cd0346)))) (q (q (q (w 0x13144ae858901b6 0x27da066c4b5123e 0xc42f2412d8542 0x156a2b2c7e30eda) (w 0x1abc093838b0432 0x294c578835d0d4a 0xcd619a88fc8ab7 0x161e12684210c15)) (q (w 0x26322c4c7050329 0x178c4518e3d0026 0x1a8c2c488a70e1e 0x4e0ca84871152) (w 0x1cb4024841107c9 0x104630d87bb0f7a 0x14622c4c5190c4d 0x22622c5c8a70026))) (q (q (w 0x229c28c839f0026 0x16ac239888e8b57 0x9cc17788a488e7 0x1c2c239c473111a) (w 0x223c38181948b57 0x225a239c4730b56 0xeec5c54487890e 0x16d658c8cb08b57)) (q (w 0x223c13984bd0b75 0x2e0a0cac6ad032a 0xb6c4544273838e 0x22a42438195114a) (w 0x16e40e484d285b7 0x2294456812a890f 0x1b5c45088e9032a 0x134e0fb82db0ae2)))))) (q (q (q (q (q (w 0xfac036801b03a9 0x88c3f582850482 0xfc70b81c9090e 0x6e0fb8c870b72) (w 0x229414182870255 0xcd4453412b832a 0x1c44447835d0e06 0x4ac11185bf1146)) (q (w 0x7dc16d8195114a 0xaa457880f48257 0x65445280310f72 0x223a07ac8ed1002) (w 0x2394451847716fe 0x71c121823d01ea 0xb6c26981f70256 0x18ac25586ec81eb))) (q (q (w 0x19cc15382390afa 0x3d44f08d2d0cde 0x134c0fb82db0d52 0xaa4578855c81eb) (w 0x229c70b82730f72 0x3d427785c5100e 0x65445284d30036 0x229200dc1f705b6)) (q (w 0x116a07ac1950b12 0x146445382db0b86 0x29144478195114a 0x228c07a888f0196) (w 0x6c43682db08e6 0x289c630401b832a 0xfbc45240f58472 0x185a00dc01b032a)))) (q (q (q (w 0xfb4352851b09f2 0x229c45488990a32 0x1c1c37d87131146 0x4ae0ca88a50e22) (w 0x225a0eac45311a9 0xb5a120c893095e 0x160a139c7e30916 0x12ec128428580ca)) (q (w 0x9460ca88a50036 0x70216dc0ed0931 0x177a0cbc323032e 0x7062b3856d039e) (w 0x228c109853f18e5 0x1bbc454835d0e06 0x654452839f114e 0x108a109c12b111e))) (q (q (w 0x1d7c6758771178a 0x924306862300a2 0x1ba444a82410496 0x6c44e84bb19fa) (w 0xd94168825106ba 0xa445bf81ad0fca 0x1bbc45487031146 0x654452839f114e)) (q (w 0x84c257889701da 0x68441d81ab1002 0x33042a1812b111e 0x6c0da8cc08037) (w 0x1bbc38188a91146 0x654452839f114e 0x162a00dc12b111e 0x223c00d88990e0a))))) (q (q (q (q (w 0x6e0ca88a50256 0x229428c80130a19 0x229444c83df032a 0x9345814013832a) (w 0xa442df8b788257 0x4e25f80128427 0x2292120c033040d 0x6c446819505e2)) (q (w 0x6c00988008037 0x6e20286068027 0x2f520cac43d0801 0xa441988393156a) (w 0x9464dc8b3e849b 0x2452168c4c51239 0x82c36843238de6 0x266417e80128727))) (q (q (w 0x245425f880d09ee 0x247c1efc6f71242 0x1ab4067870f0e06 0x147469c40cf9236) (w 0x2fec28b800487d7 0x1606784f707d6 0x33021f5c7650025 0xb9445943ef93e2)) (q (w 0x33d40da80130803 0x1c1c46580cf1982 0x4a002c005123e 0x15145e041b594d6) (w 0x101635b836112d2 0x21e417788ff1165 0x1c14465891f1a16 0x1600289150e26)))) (q (q (q (w 0x177221ec39f0801 0x34e432784390b22 0x34fc48c827108ba 0x198c35c82811462) (w 0x385402c82e70bf2 0x2bb425d89cb1372 0x4c3a4833109ee 0x232c48a891f087a)) (q (w 0x248437d86f90dde 0x1635680cf000a 0x6ac02cc2f11019 0x33e1cf88b3000a) (w 0xda43128c230801 0x24844cc80130fa2 0x9c606789150df2 0x320c1c986cd138d))) (q (q (w 0x13ec27889190d6e 0x245437c892104e2 0xbbc43c42e7819e 0xdf46e342e785ce) (w 0x1be4490800505ce 0x2462173c0cf122a 0x392466784d709f6 0x248413882e71166)) (q (w 0x33e06789150df2 0x33c48d870f07bd 0x1c144f38058819f 0x141bc80cf123e) (w 0x9c65a9801280b3 0xa445bf8203069d 0x16445986a51982 0x246c37789210d5a))))))) (q (q (q (q (q (q (w 0x24541bc89e70e06 0x14067891f0e0a 0x1411b88ca800b 0x80e198801280b3) (w 0x2e7c1ec80d50ac9 0xb9e5a9873b1506 0x406682f11039 0x14444e18b94869f)) (q (w 0x12ec0d8439394d6 0xa4c5d882910716 0xb4c6bd80cd103a 0x2e7c150827906a6) (w 0xf7c37b895887bf 0x23041508af112c2 0x23021efc001069e 0x40e6834f05ce))) (q (q (w 0x1d54043827485cf 0x1d344e3829102ca 0x1e44431860d0db2 0x2b140c68a8117d2) (w 0x39c6bd87f51096 0x25841a982d30526 0x2ec4578827909b2 0x207424a82a1173e)) (q (w 0x24441df81a5019a 0xb9c49d854f07be 0x2302043c001128a 0x2074043816585e2) (w 0xf3a043c001019a 0x20740b282a104f2 0xe4a0b2c001019a 0xd3c46081ef03ea)))) (q (q (q (w 0x21e0008165010e 0x7fa0b2c0d51729 0x38bc28041ff819a 0x158c35e81570926) (w 0x12f45d889e3195a 0x2582149c2a10576 0x256414982e78dfa 0x44c6238481023e)) (q (w 0x24bc24a82a11346 0xa4e0b280cd097a 0x2341a7c4c11221 0x24bc34f82a10a12) (w 0x5bc1c54393897a 0x24ec1c9896102ae 0x25141498d7b0386 0x2c7458c81fb04c2))) (q (q (w 0xa84117835915aa 0xd3a130c95d0d3e 0x2514284893b1932 0x313c1008961072a) (w 0x9842d481650bd6 0x24bc15084df03c2 0x33440e895d097a 0xefc2238a4c8403)) (q (w 0x6c448880a300aa 0x6442cd838d0982 0x24bc1ad8833103a 0x1d5c4ac4261897a) (w 0xc413089450dfa 0x59449d86eb006e 0xe541bd83d90182 0x2584117832d1492))))) (q (q (q (q (w 0x2bc422082d505b2 0x1a7c26f892f0402 0x22240ff895d097a 0x2ec415080cd103a) (w 0x257201bc5811182 0x20744448037060a 0x74c15f4037819a 0x7fe1af897d14d6)) (q (w 0x33440e82ed1111 0xb9c4ac4037806e 0x2bbc56082be8403 0x2ba424789d884c3) (w 0x448242938662 0xd7e2938b4c85cf 0x4a1bdc82b0025 0x1bcc488439399b2))) (q (q (w 0x12f41498907079f 0xe32149c7651226 0xa4a1ecc331049a 0xa4e009815f0982) (w 0x211200dc5230035 0x1e2c488848506ba 0x2b4c2148c270eae 0xf7e156869f143e)) (q (w 0x22c2200c4b31209 0x57c1ef843d85c6 0x2622149c2930982 0x387414983df8d5a) (w 0x10a421e42938982 0x13144c384c119b2 0x11ce000881c887b 0x12f44838001079d)))) (q (q (q (w 0x44c06a8c46879f 0xa8456685eb1346 0x121617688b088ef 0x35d42c7887708ee) (w 0xf3c24a89871226 0x10f400984c50982 0x5bc4b38484890f 0xd8c1c2832d175a)) (q (w 0x35d43208877090e 0xf3c489869913c6 0x10f400989870982 0x1002149c4c50526) (w 0x57c14983cf8982 0x4258891a82bf 0x210425d892a8527 0x57c4ab890d0526))) (q (q (w 0x438289588527 0x266459c82be8803 0x4a21ec3311362 0x42425c4485973e) (w 0x35425c4487821e 0x9a61348db48917 0x245a20ec41d0c15 0x23a255c6890d0e)) (q (w 0x2b8c009428b8516 0xcc01882d289a7 0x137e08483fc89b3 0x244a277cb730025) (w 0xd4c10a86a50dde 0xbf400982a104f2 0x24440d5880b1982 0xbf44054215873e)))))) (q (q (q (q (q (w 0x85457184bf0026 0x32a10ac2930976 0x1c14488427988b6 0x241c25a82e709ef) (w 0x2ec400942e7842a 0x21dc0f2801289f3 0x1436405830505fa 0x7960f2833104a1)) (q (w 0xa045ea87ed15e9 0x143427b42518332 0x854483829305ce 0x247c043803685cf) (w 0xcc6066881c810f 0x45a0e8c1d10899 0x20e2226c2150df2 0x13de1c289c71856))) (q (q (w 0x38bc03081090f41 0x17242c3860b0146 0x1436237864f0c9a 0x9ac28681270361) (w 0xcb453583810c4a 0x2bc40b784f7065e 0x1d945b98acd0bd6 0x1436150893106ba)) (q (w 0x28c717806109bd 0x19342e485870c16 0x49c0d8846f0c9e 0x1d945b98acd02de) (w 0xc845ea832d065e 0x29ac136826b03f6 0x7aa030c50d03d6 0x1434150806115e2)))) (q (q (q (w 0x1840148a3a80c3 0x7ae149821505ce 0xd742f584f715e1 0xa4c226806103d6) (w 0x4c15082e7042a 0x2ddc24781e480c3 0x186149801300c2 0x1600084b10009)) (q (w 0xb9a067c001019d 0x448a4005800a 0x12cc00088b283d7 0xb9e37988c284d7) (w 0x3d2226c4c51039 0x35c449840f59c02 0x143625e891489bf 0x22f425e87091169))) (q (q (w 0x144413588c08a23 0x65e0d3819684d7 0x16a4374816f0991 0x1f34578845b0afe) (w 0x2b344f185eb06ba 0xdb456a445b8542 0x125422d8bea8a23 0x28ea28cc11b1256)) (q (w 0x16a45358487003e 0x246c17f88d7159a 0x22145df85110a32 0x2b52288cb590542) (w 0x2c34245451986b2 0x16a45358a47090e 0x246c17f88d70a32 0x121e5ac82a1110a))))) (q (q (q (q (w 0x121c495800117e1 0x12f41c9851112b6 0x2d6462f8a1104d6 0xcd61ae8334890f) (w 0x2442245ca1119b1 0x1c2422645118e12 0x12cc2458ae50002 0x1bf4302448b890e)) (q (w 0x116a29fcc0d0002 0x2fac22dc2a10ab6 0x122c009853f177e 0x9ac5088c5f0966) (w 0x116c1a4448b890e 0xd2437889308693 0x116e000892e8693 0xe4c25989150692))) (q (q (w 0x9ac24384c5101e 0x1d5c24584bd1422 0xd2659988b484d7 0x236a1c9c9f91465) (w 0xa9431c44878e02 0x14fe2828e3e8917 0x3ee07d83c10931 0x24520a6c4bd0299)) (q (w 0x2a121e0c001096a 0x207224cca8719e6 0x1c2440c455b8e12 0x1314000881d0eae) (w 0x4a0a6cb29029a 0x36c009455d991e 0x15960008b2881b7 0xe722bec0f11809)))) (q (q (q (w 0xbb443c457f800e 0x3400582ea8b03 0x18a42938a0085d7 0x16263d487d28b07) (w 0x162e48d8709123d 0x28442c8c2ed01dd 0x1fc20a6c14d04d6 0x25b42d5426b88ae)) (q (w 0x4a22bc5070776 0x384009433d867a 0x15fe005857e81c3 0x213c36984d705d5) (w 0x13ec175459b8d6e 0x16de71685ab89e2 0x16ee37a86f31199 0x24322e1c15f1191))) (q (q (w 0xcbc00945c58e12 0x82e230820a865f 0xada2e8c3ff1c3d 0x2da22eec1d3065a) (w 0x13c42e845958b2a 0x177e56780128ba3 0x178e3128c7d0dc9 0x4a2f2c52b179d)) (q (w 0xa9400946019662 0x18161b7823e854b 0xaaa0e2c1c50025 0xadc00942ab855a) (w 0xaee15d8012856f 0x4a303c9670025 0xc8400942b98572 0xcb619680128643)))))))) (q (q (q (q (q (q (w 0x39215fc2bf0025 0x35400940e5855a 0x35e06b801281ab 0x4a071c0e30025) (w 0xa8400941cb8396 0xd1e15683468543 0x4a151c2a30025 0x74c00941cd839a)) (q (w 0x76615681d883a7 0xd0a0efc2ad03bd 0xad40094343855a 0xcee19d8012856b) (w 0x4a30aca3b0025 0x2c24009461b941e 0x189e56680128c3f 0x4a314ca490025))) (q (q (w 0x2824009462b94e2 0x18c657080128c5b 0x4a31acaef0025 0xab43c5463795f6) (w 0x190e5bb80128c73 0x4a322cb7d0025 0x2024009465396da 0x19665b780128cab)) (q (w 0x4a338c7550025 0x300c009467b9332 0x1a0e4b180128cfb 0x4a04ac0950025) (w 0x272c0094685989e 0xe5e15683968d0f 0x4a268c4d10025 0x20c009468b9912)))) (q (q (q (w 0x1a3660380128107 0x4a349cadb0025 0x3524009469b9552 0x1a5e34b80128d6b) (w 0x4a35dcd0f0025 0x33fc00946c1932a 0x1b2e62280128d93 0x4a368cd1b0025)) (q (w 0x359c00946d999ea 0x1b7e56480128dbb 0x4a05ac2ad0169 0xc5c00946eb9c12) (w 0x113e2278012862f 0x4a189c3130025 0x349c00942338466 0x5a615681688ddb))) (q (q (w 0x4a2cbc5970025 0x270c00945a98b52 0x17ae2f580128e03 0x4a05ec0bd0025) (w 0x5740094395872a 0x16162c2801282bb 0xaca0fec1fd0025 0x70c00942ad855a)) (q (w 0x4b609680128387 0x4a066c0cd0025 0x15dc00942b397b6 0xcc619880128aef) (w 0x4a1ecc3d90025 0x7fc0094087810e 0x986130801283ff 0x4a245c48b0025))))) (q (q (q (q (w 0x59400941d183a2 0x936126801282cb 0x4a0f2c1e50025 0xdc009447788ee) (w 0x10f621e8012806f 0x4a24cc4990025 0x1c2448a40138bba 0x1bcc28645dd897a)) (q (w 0x1afc15186768e23 0x1c6631b856a8e2f 0xd142ec838104e9 0x40664235846a) (w 0x1c6e3518baa868b 0x1c7626b84150f85 0x438fc70d12b9 0x1c9658588c08e43))) (q (q (w 0x1cae1788d191009 0xfaa149c29311ad 0x148c371472f8352 0x3262398c6a30d7a) (w 0xaea399c0f90a16 0x17242b347378cd2 0xe121d3c3a70bea 0x2bf41c2473b8502)) (q (w 0xb423a0c9690472 0x271c134474580b2 0x189466c81b484d3 0x336423b4749901a) (w 0x1ba433782d702de 0xe141c58749195a 0x35d4357864106ba 0xb5e34c880d0b1e)))) (q (q (q (w 0x21e416b82ed1165 0x203402c891d1aea 0xb5e48d88cb0e8a 0xc4a23bc2e31165) (w 0x160445943138342 0x1d2600080588b03 0x1d243a5c0011239 0x1d3e20a85008e9b)) (q (w 0x2621d8c3b11259 0x1c1c46647518e0a 0x384c2f981d68ea7 0x1be401447558a02) (w 0xa140b482728eaf 0x33ec2e484c306a6 0xd52139c2910752 0x33ec43a4355995e))) (q (q (w 0xedc1ed475b99b2 0x11640db43b787f6 0x12042bf8397073a 0x23020dbc5c90752) (w 0xc1407743978e0a 0x2f1c08c892e873b 0x17042be88b28233 0x1d863a9892e8afb)) (q (w 0x23643b1c9690dd1 0x1d96203870d0052 0x1d9e4ae892d123a 0xde38280371731) (w 0x130426180ef1526 0x338a3bac4b10e92 0x1de63748bad0c76 0x1d523bec969138d)))))) (q (q (q (q (q (w 0x2c3a3aac4ff09e2 0x135c29281b102a2 0x25a43be87790716 0x130c08c8b990522) (w 0x33ec23784bb0b92 0x11640b383a90eea 0x12c43a4870508c6 0x120423f857e8eeb)) (q (w 0xc0c36488cc8aff 0x130c40783f505fa 0x118c22c857f0eea 0xe7440743f58976) (w 0x118c22c857f0eea 0xfd61fa84c30976 0x189411c82fd04e1 0x1c1c46682910c9e))) (q (q (w 0x203c1fa85c90232 0x12c40f5892f0986 0x9c61d48cfb0976 0xb723bac2910665) (w 0xb761fb80330062 0x1b9208bc1eb022d 0xfc18d477993c2 0x17dc0e9856e8637)) (q (w 0x203c138839c8efb 0x7f2138c4c30976 0x1cac36586c900ba 0x130c1d4813b05e2) (w 0x38451446cb8582 0x417280368e57 0x10fc3aa403784e2 0x2fe43c089910c92)))) (q (q (q (w 0x12ec2e483a90be6 0x12c401b80588eab 0x1e063328ba8806f 0x6da01bc6cb006d) (w 0xd0c52c41b788fe 0x135c26d84430c32 0xd0e4f086bd09e6 0x59a221c4bb0231)) (q (w 0x21f438288c10686 0x9c42e484430eea 0xa441d48cfb006e 0x11fc2f98c7888ff) (w 0x1d2223fc3f50b92 0x11fc26dcb990962 0x188c709447f84e2 0x4644f083430dca))) (q (q (w 0x15bc2fb83970cd6 0x34a45288cc513fe 0x9c425d85c90752 0x10e467e46cb806e) (w 0xedc2218343000e 0x764001801907ee 0xfd425885c90752 0x19421dbc47f0d96)) (q (w 0xedc2fb8439847a 0xede36583f50b92 0xedc00282f70699 0x16258863307ba) (w 0xd364598001072d 0xdc13884b1000a 0x9c437c88c2800b 0xe741d943b7806e))))) (q (q (q (q (w 0xedc0308758873b 0x9c4260863307ba 0x1845cc43b3800a 0x14138863307ba) (w 0x161fa83b30eaa 0x141fa8755072d 0x161d98271006e 0xdc13884b10699)) (q (w 0xd363828270806f 0xd3461b823f02cd 0xdbc35283f50eaa 0x4f430c4167806e) (w 0x4f635e852509c2 0xe9c70580b30215 0x42e01b836f02ce 0x59e61086230f01))) (q (q (w 0x29444ff83f7000e 0xc00f80171c66 0x17241d4813d0216 0x122400283f50962) (w 0x15ba085c03706de 0x17241d485f70872 0x42e085813d87ea 0xfda16ec31b05b9)) (q (w 0x7bc02e82750076 0x8e40ec862504fa 0xb7433982a713fe 0x1a941fa85c90752) (w 0xee01b813d13c2 0x278435284a903b1 0xec2648037027a 0x76626184b10216)))) (q (q (w 0x27fa0b3c16707b5 0xec26481d91c16 0x42c25885c90986 0xee01b813d13c2) (w 0x5c4ff816707ed 0xea401d8003003e 0x27841fa84b10b92 0x3d201dc037027a)) (w 0x172409e803b0aa2 0x1d5c01dc489006e 0xf584e2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2072663),(2,1085493419110375545),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,126036604642849102045700197),(8,139653077254168),(9,1031430429486719028),(10,136902083084312),(13,9408947495057036632279),(19,1080990367828746281),(20,17047003262),(21,139654687866904),(22,129659876868988179732037639),(27,1085493417768042617),(29,77077913362510963478044725),(33,59848285179029953738506375),(36,14647043593583743614985),(38,77077913371533560258347208),(39,900803498021822473),(44,14362288214),(48,7121267437711665987636),(53,1008906380210077737),(56,126034243265919892595023877),(57,126035128835749417312296977),(58,107602515179684354985713700),(64,1144052859924365409),(65,1008912430745722932),(66,128452205617149788461277209),(67,9298122889581065871412),(70,4989943235028163120981304092057673),(71,8892375591354986004653),(73,886468440103921425847780302921),(74,106113543577652),(75,591802740230241978953385951254),(76,1080987064260829280),(77,1008906383364399200),(79,1008889887535661111),(83,68009752068149049088393352),(86,1022572628441514906268260155414),(87,1144037459111157825),(88,1008906378531905561),(90,5071211535724672334564730135298101),(91,8265145769249180598430),(92,77078356174436329290252447),(94,127008962437172),(95,968374535534575763),(98,12617964804669790674951),(101,9408924972660920164535),(102,138548733771828),(103,139102583791737),(104,1008890439170834528),(106,10000425012),(107,84122639835188),(109,10268876852),(110,74357830281905344559308966),(112,10537312308),(113,10000310324),(114,5756068780064155664437),(116,12618036865012607426579),(119,1376296),(121,983027758704023976658424029188),(122,72846230145881411561660469),(123,77077876126700309735440414),(125,12617996332615961337863),(126,869283245211238424),(128,1148539963052384409),(130,1148550410023567519),(136,138555110064320),(138,963870386419859607),(139,1008923972798980192),(140,139654889996409),(142,76473450466229845700911272),(143,136905372770487),(145,548888),(149,130302598029444),(150,968374536339898420),(151,136353804632183),(152,1116976278525190197),(155,100615985537171),(156,484618917385840316845448570179328858570756),(157,100065759666229),(159,105565331071001),(160,1080969473886527512),(166,2040039),(171,1148539963052540076),(172,869299193499558033),(173,67405731727066671241920652),(174,9076662876008936013876),(175,136902150586440),(177,15200261245670118293512),(178,1134989028707237940),(180,5756068781163868618805),(181,13208945173718608044105),(182,1148557009912316094),(185,1135030259520774240),(186,122607224676495),(189,77077876437481676487254166),(193,1116998270905679925),(196,138554573168781),(202,126457260597391),(203,77078097879504493567467677),(207,139648245416056),(210,9298194951023394496617),(215,487305287043602413890328299680920874065986),(217,8892393615649570152624),(218,106115557081140),(219,72846230190938851801858101),(220,131402243891334),(221,9408947465916823994534),(224,5030631864259581138656470505128069),(225,125906027847732),(226,95119098552372),(229,92919806599220),(230,125905424130100),(232,846771847970201652),(233,125905692565556),(234,99135754568056224639950865),(235,8707908163813708087502),(238,7121298993149788815517),(239,1026915284114505781),(242,9335137989766461972532),(245,139103255052384),(246,1843241),(254,81922609283096),(255,8449478085501089120308),(256,1144052859924349025),(257,139101174472756),(261,76473450484232147770515601),(262,1116992771199410201),(263,1116992773347541033),(264,1013416030843011231),(265,9408924972109620846761),(266,8301904128510815764552),(278,139103053660256),(281,1148557009911996468),(282,42374254122180900571708623038769758350),(283,117655865049153),(284,12483674284),(287,1148553159608090783),(288,1035927981531652233),(290,1148550411634614491),(294,1139543209829343284),(296,72845898068465885511917716),(297,1117015861279785025),(298,1148550410023739551),(300,9372062987167682887777),(302,77078097884002595636502685),(303,130870278536229392593764366),(304,1044961020249145396),(305,1134990677303566377),(306,99135754586070623149301765),(307,1116992771199606809),(308,74357830272877252167827639),(309,8855337954478413062225),(312,1085493417767542880),(313,40878649498137936780771503513906880565),(315,4990002658265853808802149428289685),(316,9408924972108614131872),(319,1085495067505320125),(322,8560320685028630929541),(325,8892375591354986143917),(326,9335137996364538290321),(329,131948912115776),(331,4848070368971887026478075889385639),(333,1144019320927789214),(334,1139516821348941998),(336,12282388532),(337,12550823988),(338,12013690932),(341,837769598262722613),(342,702645114753835061),(344,1144014371111813173),(345,137999716352052),(346,103914923008052),(347,103366039732276),(348,103366039601204),(349,97867541938228),(350,1117016417478754424),(351,103365100077108),(354,121509860581509),(355,124825428261900238379860023),(357,9408888943310924046503),(358,801725406134829203),(360,117658012811350),(361,104465886920854),(363,1148535560240545856),(365,12617996332615759814681),(366,4990047229548098434626918186107015),(367,1148524019664003225),(371,1144014369299636278),(373,131956026753228),(377,711652309847171095),(378,132504104460445),(384,126457260597399),(388,128150638163960843855085594),(389,12819341489),(393,1085491218207727668),(394,9335160511064878801074),(395,127558717841460),(396,15200585535083281694788),(400,106115557187636),(401,1008923972799012950),(403,1008906380210077749),(404,1139543211641413805),(405,1139543211641258141),(406,106115557072948),(407,106115556941876),(408,138546787024920),(409,1085493418036633776),(410,1148557006153900205),(412,2353026940507877404997256078737476),(413,139100905906228),(414,16979828788),(415,1117024663346086008),(416,63143218449827566906698596972170543164),(417,631425591254505721291018174517),(418,84120961736756),(419,9298010295745312423989),(420,1121523865597247542),(423,138555176222792),(425,106115691372716),(426,139654889734265),(431,9408956492909435781240),(434,1148541614736023735),(436,1139543211641413806),(437,9187347844052699832470),(440,1008889887535661109),(441,1008906378532003865),(442,968380035039117471),(443,1008906380210077721),(445,9408969986661927780404),(447,123709420404822),(455,1491011),(456,1107986124788383891),(457,76171219038349435975631013),(458,1031430430359216180),(460,108203546837467422681391177),(461,1117024659184681001),(462,1116998271979683961),(463,139103321989303),(467,1085493419445952713),(470,38387232159456451411697686),(472,1117024664016625784),(474,272378244514577835265767391305),(478,8892393607403165769904),(480,139103254552672),(481,314470925933311839435676106760),(482,108211478896886720403791879),(483,8892371100950639263949),(484,1031445274437066899),(485,8486403093895547002934),(486,1135039057694236696),(487,16710811720),(488,77078282337941882249027756),(489,9408960995957830770838),(490,963883583378350214),(491,1035941177416278150),(492,1139543209829204020),(495,16710696984),(499,29961965646353279914391515904291907012083186728964),(500,1135012671898640540),(501,1148550409083945012),(502,1148557009375387855),(503,1085491218207981728),(506,1085493418305069177),(508,15053020595190753755202),(510,112709740839044),(512,1080930438539386967),(513,113809252466820),(514,1148557009375207615),(515,1116962534630105175),(516,120406322233476),(517,8892402629996791210129),(518,1040435979809554582),(520,245450249541189327434943200290576215602118263505625106),(521,968374537145360519),(526,1135037413527888044),(531,108203214755541699263078479),(532,136905372393641),(535,8191322758108935544991),(538,1117015861279785073),(539,9408884439714182652111),(542,77078356133923174768345140),(544,9076667379610442629286),(546,1148550411634647175),(550,138555176222744),(551,123708011438132),(555,31435650370187261385031688),(557,123153624596567),(565,609136625549164755797656281223),(566,1148555909729329329),(569,83571205922840),(571,963870381587210265),(577,139103657705574),(578,100616656429108),(579,1135012667737473121),(581,103365100068916),(582,106691540967680800759291942),(588,1148524018590162996),(591,12618009843414641926169),(592,8377266591295115421459993787416598),(595,1013416031782551709),(597,126458199482487),(603,9408970003157085569184),(604,131951194325124),(611,47153641555681391724101660),(612,7895918115861831000198),(615,9408979014206107541697),(616,135802303709236),(617,1085473625350602804),(618,126035128804232467466305562),(620,104465886683271),(621,110513804484705),(623,1144052859925168224),(627,9150485859658302169097),(629,77078356178959722744570049),(630,9297807599670575439881),(631,9408924967160811806772),(635,77077913200375332196376710),(636,106115154288692),(646,136903559741526),(648,1135017064844238920),(652,1040437629077045423),(655,77078356174462170967818414),(660,1148555909729673388),(664,1144037465621446814),(665,1071984270166769830),(669,99136086640974748803342353),(671,12618104424505784590358),(674,139101174472878),(675,9408924967162288283820),(676,118209782268051),(681,15436906723),(684,2150158273491347520844867620093956),(685,1134990676565172248),(686,84672462872628),(687,108505261742988124907249672),(690,16980582424),(697,108202919607636519910301769),(698,5172611205551537461992838841680006),(699,100616321048628),(701,108205022599515166208704582),(702,963870386418819095),(703,14161658060),(704,963870387090407449),(705,9408979023553030185167),(706,72544109497576520995094580),(707,138554371768461),(708,115156272266314690425823330),(709,1135039061854789718),(711,140204444623077),(712,11274739737),(714,13134644792563942072388),(715,9408965501757622247476),(717,9408979020253958357180),(721,1035937873579024425),(724,869295345074602036),(725,139104328851662),(730,74357756485899307592335528),(731,9408979020254495228097),(733,123158188253309),(736,819741999438700567),(737,1121506265894813760),(738,1080973870121099336),(743,1540298698364862486),(744,139104328909019),(747,136347764326487),(748,9408974489714014150812),(750,1121513963348959318),(751,103366039478324),(753,77078245480487479987011759),(754,9408947495605785428127),(755,1144019866857775168),(756,1117024661869101143),(757,1148524020133584948),(759,72845455346594921403482248),(760,107599010100150317097787465),(768,1121500773102043188),(770,1148553159608033439),(771,1107989974219931700),(772,1135039063399170220),(773,1135037413527748780),(776,99136086640974748669124625),(778,103366375276596),(779,1148557009710989532),(781,100616321007668),(783,1085473624679514164),(787,1148524020133707828),(788,97868145918004),(789,76169411045731338307141684),(790,139100905914420),(791,1080995317645164718),(792,1148557005885464628),(794,124807187562548),(795,124805576818740),(796,1135011021691519029),(800,9408947495606993559729),(801,1139516820878950452),(802,1139516820879081524),(809,1148557009375043636),(810,9408979020803176914996),(811,3383639),(812,103366375145524),(815,1148555360644874430),(816,126035018231867610875183154),(824,869298643609288756),(829,1148557007965921332),(830,97868213100596),(833,9408979023553701093428),(834,1121500773101920308),(835,1139548159443738676),(837,100616321081396),(838,9408978994410669113368),(840,77078097870479701925355686),(841,135802303840308),(843,77078356052838589326934068),(845,77077322904563871630131252),(846,589329584920792349826102902918),(851,631425591254555267487008948396),(858,9372053975568166846516),(861,77078356138423477672861748),(864,77077507372001860953309236),(868,8449514115398290702388),(872,1031427681043161140),(876,1148524019194265652),(878,9335174025162362724404),(879,103366039642164),(884,140203706269886),(885,1139506374578962484),(886,1139548159443583028),(896,12617670708),(904,1121513963483275350),(907,9408947487359112798260),(908,8560320682279046381620),(909,1148539965200187542),(910,9150589484786903531640),(911,1135043453593067585),(912,1116958684795822145),(913,1842008532686258180),(914,1144052856032010294),(915,1022563257273840241868556894227),(916,129660504112334830194294803),(917,1022438074846781492),(918,14499618272979467206722),(919,9408924951215208538164),(920,140203706245335),(921,255046177048793809618980880415),(922,3547421),(923,135800693096500),(924,1026918033095172228),(925,1085473625820594351),(928,77078245480461088486539436),(930,14362550358),(931,3547417),(933,139104865665144),(934,16980574422),(935,9298167940976811319452),(936,131956428742777),(937,1008911878036856928),(940,139654621298785),(941,5172611205248346632270063262408729),(942,1783483730447679532),(943,124825649627337670324174870),(944,1135030264285569120),(945,1148548761762930860),(946,5030626908266043517885711630737495),(947,5111781310319057903783291628331128),(949,864771401797632064),(950,1134987379439861884),(951,1143994578694602878),(954,8892362080556104032425),(955,3481929),(956,9408965512754617573548),(958,8892375604548789968948),(959,14610298737421724516418),(961,963850593599782998),(962,819735405523927094),(967,3514711),(970,684627416702812184),(976,1008886589873487968),(979,3416421),(982,3383655),(984,4422080338314117699579800034803847),(985,3481959),(991,9408965512753745240223),(993,1117012568181407864),(995,1148553160883159219),(997,1148541615004549255),(998,1148544911525994671),(999,3416445),(1000,140204712886445),(1002,1022569908321486752808014635049),(1003,9335178533160573698252),(1004,1116992773347541045),(1014,106115557081245),(1041,12618104421206980812825),(1051,140200484135007),(1056,138554572218465),(1063,140204712763580),(1064,77078356133924276226678990),(1065,4523492377869821477881241731743884),(1066,13208364209366676987945),(1067,136354877857879),(1068,74960817064825511073480744),(1072,13208364209366677250121),(1073,139654890127481),(1075,9408965508355497320620),(1082,1148518522240204950),(1086,9408924972659309617328),(1089,5608377720134768689176),(1104,6752310062980900307046),(1110,1148524020133838998),(1111,9408924974859943280809),(1149,12654934852911363571720),(1153,869298094457749649),(1156,1035953272043544681),(1194,7121127828872801714200),(1202,12618036868861838114889),(1204,140200686117036),(1205,2810185),(1207,255044061059611549399232200712),(1210,12654610563498200170504),(1212,140204713017564),(1214,106115691282591),(1217,105561169920064),(1218,10268639304),(1220,8053653528),(1223,9150310206077084893214),(1224,1148557009375502556),(1227,9150634525732254580777),(1230,138003474841748),(1231,123155570753608),(1232,10268442696),(1233,963857191877664901),(1236,1148518522240098454),(1239,77075773310452154306338839),(1245,139104060145843),(1248,136905708413097),(1250,1116992771199508521),(1252,9150598490336890331256),(1254,1148524019664019609),(1255,1148522370866495638),(1256,9408852893621573304462),(1261,105015844151461),(1262,1116972980930379896),(1264,140200551833772),(1265,17114800360),(1268,869295345208918173),(1270,1148550411030347951),(1272,1085473625820438688),(1277,8892235973167320187016),(1279,1044961022799585444),(1280,1148557009711120606),(1286,136351656091689),(1289,139654621692001),(1292,9224480046622017282231),(1295,1085473625350602909),(1296,15200585535083281694728),(1297,1085498367650955437),(1299,140204578291884),(1300,124809335308436),(1301,3514697),(1303,106114684543133),(1305,76171219038349435975631020),(1308,272378244514514778272773226518),(1311,99136086609449551411879944),(1313,99136086640987943144570948),(1318,2109568691251538281200733216997384),(1319,900799097895395409),(1320,1085493418036633764),(1321,1148524020133937302),(1325,1148557009711120574),(1327,1080969472208805952),(1329,963875880957648982),(1330,7674638256168252850185),(1331,124825428261900238379884582),(1332,1126035161940942995),(1337,136905304703072),(1338,138555176222816),(1339,1080987064260624449),(1340,9076843046387410083975),(1341,1085498367650930864),(1342,113260906135695),(1344,103367843513964111937658905),(1347,1148524020469334161),(1350,99136086640974748803276808),(1352,136354542321736),(1353,136349642825769),(1354,1085495065357164625),(1355,9408965512753745215647),(1356,9150553435095270719608),(1357,1117024657507065976),(1359,8053768216),(1360,596759340850327303037004316812),(1369,940872213290279999756806357052),(1371,1013416030843027613),(1377,1085473625686147231),(1387,1013432524658426032),(1388,9076883578784056991945),(1390,1144050654995521560),(1395,8855401035659521876039),(1400,1148524020133937318),(1401,1148555360108077278),(1404,1144052854018744344),(1408,8892402626148500578480),(1410,1144050653183541361),(1415,1031445275041407124),(1416,886400735498763035596462563366),(1417,12618036865013211799574),(1420,1108016912255041711),(1424,1148538315932745878),(1425,9408947495607329104049),(1427,13208332683068834390054),(1428,16710811672),(1429,1130533264211607716),(1430,9408947485157673500831),(1433,16712007863),(1434,1144050653183541345),(1438,1148557009710989502),(1440,106115355779217),(1442,7121262956098378498064),(1444,1148557008100319422),(1451,9408979024650863870072),(1452,136905304703000),(1453,981897982156210240),(1455,9408708775685859311775),(1456,1135043461646319713),(1461,1135043453593198689),(1468,9408924972660920287408),(1469,107598678076773038438522948),(1472,1148550411634589886),(1474,120960709066900),(1475,72846340826363998915141768),(1476,99135754491495030974652441),(1484,138551350992993),(1485,77078356138422927581773888),(1486,1148557008033128636),(1490,869298094457880751),(1491,869298094457880735),(1494,9408947495606255362220),(1497,1139547059999326328),(1499,9150670547930928717944),(1500,1135043454063018081),(1510,2941239),(1514,132504104681649),(1522,1080963974516449334),(1523,1135039059707306038),(1524,272378244514564324466885181462),(1525,138554572800097),(1526,77078245480486929828659406),(1527,9298059812248247607377),(1531,9408965512754818957487),(1532,140204713058509),(1534,1080981564823355457),(1535,37222603058978762911321896711393214600),(1543,1067478469435760772),(1545,631422266376491898638158921885),(1546,2150175607069896720337864199553028),(1547,1148557008704118973),(1550,1148550411231813822),(1552,1035950524204638342),(1553,1148557009173799084),(1555,1139543209829392544),(1557,1148550411634352305),(1559,1040435979809603750),(1562,1148548761964232863),(1564,9408979023553701093566),(1574,12618036868861838041110),(1577,1139548160517480621),(1579,1080995317645303982),(1580,140204712665245),(1585,9408924972660920205478),(1587,1008926177124515936),(1589,77078245493997728710770894),(1594,9408852908468268695711),(1601,140201759989950),(1602,1135039063399170237),(1609,131957436235919),(1611,1148557009375518910),(1612,31133566520765789206003734),(1613,1085491218207924381),(1622,1148555360645005502),(1626,1148550411634647238),(1628,9187559540726467166376),(1633,9408663734191759081622),(1634,9335137994714801275044),(1639,1148557008100139191),(1642,1148555360108077246),(1643,1148555358832697527),(1644,11274723353),(1648,9335137994716076343465),(1652,869283249036984348),(1661,1085493417432424617),(1662,1148550411030290604),(1665,77078245480481431196590214),(1669,1148557006153785504),(1670,1148550411030225055),(1676,100065759666241),(1684,1112516666678870180),(1685,107603142224867673034735652),(1691,8264965591174996852832),(1697,9150409306713055330424),(1699,140204444524713),(1710,9408956492908697215096),(1711,9150337241971252297848),(1712,9408956494009484279928),(1717,77078171670992086292332664),(1718,74960153085638142573183096),(1731,126456051982423),(1734,9187564016281567674422),(1737,136355548766273),(1746,869298093719552159),(1750,1148557009710866622),(1754,609136019684333936175377432744),(1757,1080995317645164711),(1762,9335174030108284944436),(1768,9150666049822886010953),(1770,11275280437),(1781,125908712800453),(1797,124807321936022),(1804,131956428709953),(1811,136901412257846),(1815,1008928926440464542),(1817,127008962584740),(1828,1148557007093506231),(1839,1116992771199508505),(1847,77078356169959118478958712),(1851,1116976278525108277),(1853,136350717378613)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743073 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xec07a8cc50231 0x46201dc4bb0752 0xfdc610843b10ce 0x17dc56c80030032) (w 0x19b42bf81b70be6 0x27fc2b383a70cce 0xea401d8a29161e 0xfd425d84b10b92)) (q (w 0x136a002c037000a 0x9c401b800500c2 0x962002c63307ba 0x12ec49682dd13c2) (w 0x141d48d290efa 0x17244ff86730982 0x164442c86c8806f 0x101c4af403b841e))) (q (q (w 0x1c3446c896900c3 0x17243be84bb125a 0x12c4260891d0752 0x130c01d40f5800a) (w 0x130445f83dd1312 0xee0018009000a 0xec085c70d1305 0x12ec49683dd006e)) (q (w 0x42a01bc4c1000a 0x1304002892d07ba 0x35415d403b8976 0x27720b3c673027b) (w 0x1401b8167062e 0xde2e489ff0982 0x34a407a86e500c1 0x18ec33584b1123a)))) (q (q (q (w 0x1304002892d0ade 0x17244ff80370976 0x101c48e40378752 0x12ec49684b101eb) (w 0x1caa0b3c0050982 0xfac46c41d989e6 0x33f46ae87210362 0x130c0b3895f03b2)) (q (w 0x17243be84bb125a 0x11bc258891d0752 0x13040028bb708c6 0x2e9c17f898282cf) (w 0x1d9c26e85970a62 0x262444386c3056a 0x2c3c38e876483b3 0x159c323863b03b2))) (q (q (w 0x11645db857f02ce 0x12ec49683dd08c6 0x12c42608005123a 0x7341d485c90efa) (w 0x141294167806e 0x193a0ecc4bb0982 0x257c35285b51646 0x76446c8395080e)) (q (w 0x73425d892d0b92 0x247405e82a1006e 0x59c26084b1000a 0x7341078886817b) (w 0x130400280bd006e 0x1448e85d70986 0x1d2a01bc4b10982 0x2f625884c1000a))))) (q (q (q (q (w 0x2eb437284d71ad5 0x1c3446c806112d2 0x27fc2b7866b0bee 0x17241d48d2914a2) (w 0x12c448e84bb125a 0x130400280bd12ba 0x1c7466b8e5e82cf 0x159c328887d0cd6)) (q (w 0x1841d485f7047a 0x12c448e803702ce 0xf744c484bb125a 0x59e2e484c1000a) (w 0x39ea0ecc3431cbd 0x39ea107c5010eea 0x13f43e1887d0522 0x1840b381d9041e))) (q (q (w 0xf744c485c90986 0x12c448e84bb125a 0x130400280bd006e 0xf7405e895d0216) (w 0x130400284bb125a 0x28a41d3857e817b 0x59e05e83a9161e 0x1448e803b0bad)) (q (w 0x47201dc4b10982 0x1d6c59a411d99c2 0x5441a38169061a 0x22fc1a983850716) (w 0xccc0db8b0f05c6 0x24b41ee89890986 0x2f408e895d0976 0xdc26080050b92)))) (q (q (q (w 0xa440e783a919f6 0x130c73d411d8076 0x476260811d006e 0x189431e87ed0709) (w 0x189414b41518dca 0x22fc4b486e51986 0x2cc37982e312be 0xfdc681895e8167)) (q (w 0xab407280170de6 0x1844b48150802f 0x5e48e80b3002e 0x257c059c9690dc9) (w 0x262400b863b080e 0x247425d892d07ba 0x25747198d290962 0x17dc339866b198a))) (q (q (w 0x4744ff8a290ade 0x130c05e83a90b92 0x42c00284c1006e 0x257425d892d07ba) (w 0x4742608005198a 0xf246b640178752 0xd4c13982d5050a 0x34a401b80050982)) (q (w 0x2f44ff8a290ce6 0xea408e856f0bee 0x397c00b82910b92 0xdc1ee89890076) (w 0x175a002c4c1000a 0xde48e80178e12 0xda01dc0171259 0x5c4ab40378962)))))) (q (q (q (q (q (w 0x39601d891c817b 0x144ab84b10976 0x47625d892c8217 0x185a0a8ca9b12b9) (w 0x12bc3a541698d32 0x6de25780cf097a 0x73e4878c4d1239 0xbaa0ecc4bd0e95)) (q (w 0x12f43a6420f8bfe 0x104c0fe815c847b 0xe7417b86ab0542 0x7f64028d190d5a) (w 0x2072129c4850f29 0x203412cc0010e0e 0x20120fec80503fa 0x424129425984b2))) (q (q (w 0xe7412c82370826 0x346417b82a10d5a 0x206a0fec1fd100a 0xe7c40785650df2) (w 0x2b7211bc35d103e 0x94e11b881d06ba 0x94c25e86f3101d 0x8dc40e835d103e)) (q (w 0x94e36880ee846f 0x1a7c10183951b69 0x203212cc2a1029a 0x9c635682d105fe) (w 0x22ca139c48f0da5 0x9c4077842905d2 0x9c635682d1101a 0x198c1a989c10b01)))) (q (q (q (w 0xb4440686d3070a 0xda414083290d5a 0x11da13ac2711196 0x9d41018cd90852) (w 0xb4440682711196 0x80c15c42758d5a 0x19a424782e3050b 0x203421489c11166)) (q (w 0x9c446586ad05a2 0x3364406429784ea 0x160216ec6ad05a2 0x232c16e848f0c86) (w 0x1ab4168880d04e2 0xe2a138c29704ea 0x22ca13acb41033a 0x164440640b98172))) (q (q (w 0x96214bc6ad05a2 0x1ab4168880d19b2 0x1abc65c82971166 0x53414b88b30d3e) (w 0x9c45fe425984e2 0x96628682591196 0x1ab416882e31019 0x245438a88cb0172)) (q (w 0x1b94136891b152e 0x9c40a6851f0d6e 0x174429740b98d32 0x96413881b71a8e) (w 0x1c540ec8914852f 0x76635682711236 0xb444068e4908ed 0xb760ec88cb0d5a))))) (q (q (q (q (w 0x166c14b837d0171 0x232c68582dd18d6 0x964138814d03b2 0x80c53140b98d6e) (w 0x246c6d6816d0b36 0x1a6411e891504e2 0x123c375416d8172 0xd8453141d98dda)) (q (w 0x8f448a816d03b2 0x9c448d86b70172 0x41c26440b984b2 0x5b634286010972) (w 0x1bf446581b71229 0x2484138891b0dfe 0x12d43a240b98172 0x8f6341843c83b3))) (q (q (w 0xafa115c22b01dd 0x2e7433d4259865e 0xacc37242718406 0x7360e680ee852f) (w 0xaea16ec2810719 0xcb40e842eb854a 0x9ae527826a83a3 0xe341c382a313b5)) (q (w 0xb265e682c885ef 0xafc0cd87390719 0xc6c0ff83868637 0x3692041c0830336) (w 0x20e0cd808303a2 0x176a0e8c66f0571 0x132c3a081d3038a 0xec151814d13c6)))) (q (q (q (w 0x1a6c0e884d103b2 0xee36f8633057e 0x250c0f182c910a9 0x11d20ffc60d0c3a) (w 0x193471784330986 0x24e407781ff0dc6 0x74c12381c50696 0x2f5407c8741070a)) (q (w 0x255c09788bf0e5e 0x76424a80831092 0xafc34d81d109a2 0xa8415182990076) (w 0x10cc23a403b8dbe 0x20e371864d1c5e 0x33201dc4c50075 0xec26886830e0a))) (q (q (w 0x1d040e280ef00d6 0xa8426881d10546 0xafc34d803b0dbe 0x744268874083ff) (w 0x33218dc6df0546 0x74c11e83438ea2 0xafc34d84d10636 0x76201dc1ff0076)) (q (w 0x24b20e9c0cd0002 0xbdc36f41ff8dde 0xa437981fe85ef 0x7641a282bf0076) (w 0x7fc498403b898a 0xec0d582f683ff 0x59c23a403b857e 0x28cc53d864f1906))))))) (q (q (q (q (q (q (w 0x6d44b4872f0c4a 0x12fc01d8203065a 0x59e01d832117aa 0x38bc64183f308e9) (w 0x158439b829685ef 0x38bc17b864d0c16 0x25a4397862513da 0xcb40ec8495036a)) (q (w 0x59c25f803b0406 0xec1908bd5139a 0x59c101834282cf 0x13141d884bf0076) (w 0x59c25f8203019a 0x13140ff41678076 0x7fe382895e83b3 0x3340ec84c50de6))) (q (q (w 0x59c25f803b0406 0x33636c86c08077 0xea02dc05b01dd 0x12dc32f403b81b6) (w 0x76608f892282cf 0x2a113c22701dd 0x3ba14bc4fb09e2 0x27c449542f793f6)) (q (w 0xec17d870301de 0x193a18dc4c5125a 0x18740268c2b0862 0x2bca026c5b3196a) (w 0xd0e29384370cd6 0x84c2df841718ce 0x18743988c2b115e 0x1ae1ae806a8427)))) (q (q (q (w 0x26e0a6809b1259 0x37541c285190369 0x1b9404d83458cde 0x5344968c2b0d42) (w 0x3bc035861d0426 0x1ae0a6892d0426 0x26e172803b013d 0xd7445a814d125a)) (q (w 0x2de46418c668427 0x1b9435e8c2b14f6 0xd1e30e86a10426 0x24b435083450dc9) (w 0xec2664345829a 0x30ac1a288b505ca 0xd1c2de861d0426 0x16fc0a6892d00d6))) (q (q (w 0x17ec629406b868e 0x16742d689428427 0x14b4162815a868b 0xb16281808c82b7) (w 0x62e0c9818b1041 0x1e820c9c1a118e9 0x43c143478e0a 0x25a434c8c38869b)) (q (w 0x30e21c3c6b70426 0x25a400087830d46 0x1db425c86b70426 0x6dc37c87a08427) (w 0x84e109876f0eda 0x84c3e184b30699 0x1db41fe84030812 0xd3638989dc8427))))) (q (q (q (q (w 0xd321cbc0010ed9 0x1dac25787a10966 0x84e1cb87830426 0x3ba1a6c5d501dd) (w 0x405c43979382 0xe7e01d868c873b 0x101a1d3c03b12a9 0x1c3c00b43a98df2)) (q (w 0xec63528604802f 0xf1a00dc6a30035 0x1a842c143b387f6 0xf1e1b0873a876f) (w 0x13aa1e4c36117ed 0xa8422043db8d6e 0xfd635185e487e7 0xed21fbc6a50ef1))) (q (q (w 0x16943ea43b58b32 0x37e06f815a87fb 0x3ba0adc22f0469 0xa0c077422f8ba6) (w 0xa0e14380ee846b 0x3ba0e3c1c701dd 0x9ec07741c5838a 0xa1e14780ee84f7)) (q (w 0x3ba147c29101dd 0x172c07742918b9a 0x101e2dc80ee8807 0x3ba204c5bf01dd) (w 0x874077427d84fa 0x86610c80ee843b 0x3ba033c06701dd 0x18c077406980d2)))) (q (q (q (w 0x17e02f80ee80c7 0x3ba02bc05701dd 0x72c077405d80ba 0x86e10d80ee8397) (w 0x3ba0f7c1ef01dd 0x7cc07741f183e2 0x7e60fc80ee83e7 0x3ba0fbc1f701dd)) (q (w 0x19407741c98392 0x87e10f80ee80cb 0x3ba10bc21701dd 0x88c07741f583ea) (w 0x88611080ee8447 0x3ba114c22901dd 0x82410240ef844a 0x76e10481da840b))) (q (q (w 0x1042104c2090bb5 0xe5430342258bc2 0x104e379876e8823 0x1e82214c7050425) (w 0x15aa214c429095e 0x12cc4ee4433839a 0x1c3410944298852 0x110614782288873)) (q (w 0x110e18282fd0865 0x2e1a22cc1f70b19 0x1daa231c34d00d2 0x8aa23ac8ab03ea) (w 0xd7413441298252 0x1a941ae869088ef 0x1a943e382d488ff 0x84c25f8346890b)))))) (q (q (q (q (q (w 0x84c0d583468953 0xd1e15086de8357 0x277222cc6a908b1 0xe2a254c4a9098a) (w 0x8bc59944b7851e 0xbe44ee87850997 0x1e5425c82fd05c6 0x91c11144d18952)) (q (w 0x18340f0864b1466 0x8bc4f1841289af 0x1e5417682130972 0x12f43d044138952) (w 0x10e43d044138826 0x5bc0894439897a 0x1bcc3b7862709de 0x84c21c876b09a6))) (q (q (w 0x134425e87a1092a 0x12a425c84130f0a 0x12cc3c1441393ba 0xfba209c9dd0826) (w 0x44a1f7c1a106b6 0x1e843b78627089e 0x1e143b587050dde 0x1e5410982f10606)) (q (w 0x10a420984d10952 0xc0c04388da8427 0x1524214443985fa 0x131440944298032) (w 0x9f411c44a9829a 0xe44109427d8506 0x86e031805b0436 0x243c48e83bf05b5)))) (q (q (q (w 0x136e0fb8af08973 0x13762fa83af0add 0x448887031219 0x138625d84af120a) (w 0x194414787071191 0x11941d985f50b46 0x2414000891109c2 0x164c25d84af07fe)) (q (w 0x13ae147865089c3 0x120c0d2870711a2 0xffc23283b30bea 0x16842c984bb095e) (w 0x110a0d2c4e10b62 0x6944a088190aa2 0xebc27085a10b5a 0x10320d2c593097e))) (q (q (w 0x11641a983d5007e 0x206c25783fb1cbe 0x15ac0e68603097e 0xffc1d989570b5e) (w 0x15442b384bb121e 0x69425e83af0b26 0x15442b385ff0222 0xebc2c983ff0766)) (q (w 0x13ac0c1403f897a 0x119426e85f5039a 0x250c1a285a512ae 0x164c0d2890f007e) (w 0xfe25e84bb097e 0x69614784030ca1 0x15cc4af860d0165 0x9dc70540b38732))))) (q (q (q (q (w 0xb8c10888bf06a6 0x9de33986651036 0xece3f984e71519 0x9dc3da82871456) (w 0x153451481c90166 0x75c2b786650cd6 0x206c01f83ff07f6 0x24744a183bf097e)) (q (w 0x243c27a83af095e 0x10640d289570976 0x157a0ebc4bd0842 0xa1c05987f309ce) (w 0x199448783bf046a 0xe32059c54d0cd6 0x115452680ed131e 0x20c43f984e7031a))) (q (q (w 0x9dc03d80790492 0x14dc51480c10166 0xefc25f881b007e 0x13d41d784af123a) (w 0x255c1bc84bb121e 0x12f42108419034a 0x69c4f48e5e80f7 0x25a429a40b380fa)) (q (w 0x2cc0d6854b0716 0x70410e81c90422 0xffc1fd807b0ada 0x12bc4a184bf1036) (w 0x69425d84f5075e 0x75c25e84210832 0x2ce1d9890e80f7 0xe0a0e0c1931609)))) (q (q (q (w 0x70404e863904de 0x2574240849301a6 0x17d42ff821312ae 0x294211805f00ae) (w 0x6b414384670152 0x12f427a83af07f6 0x140c306876281a7 0x2a0416d875f12be)) (q (w 0x75e32b83bf01da 0x105c2ff81c112b9 0x78416988be8383 0xf0c2bc80e701e2) (w 0x250c1df88570c1e 0x1834073875e8423 0x8444af8c3502f6 0x25f40e084230a82))) (q (q (w 0x14dc0eb898f1092 0x18cc1bc8943077e 0x257a0bdc7ad08aa 0x19942a68bed0732) (w 0x108c2b68b2b0a82 0x1eb40bd86030392 0xfec31980b30ee2 0x1fcc4878943077e)) (q (w 0x17d40d2417b89ce 0x15c05341a588ca 0x9ec03e84130122 0x70c0da832f01aa) (w 0x19cc31a86370026 0x108c03d81cd0ada 0x5ea03dc3af09ea 0xffc03d89c90832)))))))) (q (q (q (q (q (q (q (w 0x247425f881b007e 0x12ec27a83af095e 0x1ee25e81a512ae 0x25f40c9821112bd) (w 0x1dc43d681d71092 0x1fcc27380b308aa 0x1f64878943077e 0x84c24080d50925)) (q (w 0x34c054805f00ae 0x180c03e81ad050e 0x1ec20b85ff0312 0xfc25d81a512ae) (w 0x13d41d784af123a 0x7b425e84bf1036 0x15bc0c181cc807f 0xebc25f85f50806))) (q (q (w 0xcfc0f6803f097a 0xfe25e84af007e 0x29203dc379067d 0x1b9a017c0a9005e) (w 0x96203ec6e90a52 0x71c110409181c2 0x7d408782d2814f 0x34e1ae838a8153)) (q (w 0x5ee38388cd051e 0x1c1c495806b1199 0x3fc10941838e06 0xe7453a41898206) (w 0x7ac0c1892e8383 0x8762d0899e8423 0x22b212cc4690145 0xafa081c10303ea)))) (q (q (q (w 0x88206bc0d70396 0x7bc11c427783e2 0x21d44f082a705a6 0xe66141822a8707) (w 0x8e21d9c1cd0c35 0x125408b43c384f6 0x8a208bc4c5125a 0x1d821eac1f70812)) (q (w 0x1314496849503d6 0x24c424a821087f7 0x846262892d022e 0x24b43448b11133d) (w 0x1b140a443ff898a 0xe840b082af16f6 0x8c64c849700ea 0x6ac3118503016e))) (q (q (w 0x19bc15480830dce 0x86c12582430492 0x1a2424a838314a6 0x1a942c9834b0cf2) (w 0xbec147834d0206 0x6a40cd817f0076 0x49c041c3bf063a 0x241c07e8ce91246)) (q (w 0x5ec201826901a2 0x1a944958103069a 0xb9445a870305f6 0x1ed439a87a70f1e) (w 0x24941ff87b70f5e 0x24bc08d85930422 0x1314496849503d6 0xfec01d81171262))))) (q (q (q (q (w 0x52612d82570696 0xaa411580630355 0x49c1c18a530486 0x1a9414782690206) (w 0x1c0c18d88b51256 0x7ac49782e505f6 0x24c4262892d092a 0xfec0b0c03b022e)) (q (w 0x24bc0c181490696 0x1314496849503d6 0x24b20a4c1171262 0x6ae01d84c505f6) (w 0x49c529421b87f6 0x1b941c5866f04af 0x1834309892b051e 0x874492425b8d4a))) (q (q (w 0x22d41ae8160843b 0xfec01d816185ca 0x131449681171262 0xf8c05083e0855f) (w 0x84c12f80230742 0x90c12482a903c2 0x49c1c18a53115a 0x21843db87b51456)) (q (w 0x52415784031246 0xefc12d810301a2 0x249410e84c3120e 0x22c1c586a504d2) (w 0x22d41ae81590fde 0x1314496803b05ca 0x45c49889cd1086 0x22e1fd821b051e)))) (q (q (q (w 0x1e84050c2a914a5 0xe2c0458063024a 0x22d4081835d051e 0x1314496803b05ca) (w 0x86c1fd81171262 0x24b40f5892f0132 0x24bc0c18495098a 0x1254262892d03d6)) (q (w 0x126a045c1171262 0x5ca04cc49d0856 0x1314496849503d6 0x22b4093831a8293) (w 0x12540f5892f06ba 0x24b20b9c1171262 0x60e01d84c505ca 0x86e495828f1399))) (q (q (w 0x7840b981831169 0x24c4108816082e7 0x1314496803b022e 0x1d74099830882c3) (w 0x140c4b280f30cb6 0x8ec14c866f19ae 0xe0c529808300e2 0x56409380d10fde)) (q (w 0x1a941ae810304d2 0x1e3c17288b502f6 0x1ed43d987350f4e 0x248c59387b70f5e) (w 0x22c34489270806 0x84449289a102e6 0xc7c319821b1086 0x24c40d582df105a)))))) (q (q (q (q (q (w 0x7ac497803b022e 0x20e24a84c5125a 0x582045c0ff0141 0x524495828f0106) (w 0x1a940dd40838356 0x3462ae82128143 0x7ac49780830ea5 0x20e24a84c5125a)) (q (w 0x3ce16c80310441 0xbfc11782e90691 0x20c4078303125a 0x40e06a821281ff) (w 0x3fe22d80ff14ed 0x88a08bc22f13c5 0x319a099c2d50616 0x333c42781498a46))) (q (q (w 0xc9c0f58c17076e 0x584116868682c3 0x1bdc49886b7076e 0x24bc0f58e19119a) (w 0xdda0b0c92b0e06 0xe7c1388c671c92 0x1c0c1e0892e82e7 0x6c0b983711256)) (q (w 0x24bc49881eb02c2 0x386438186f7119a 0x10c41de401b9256 0x5ce18281ee82c3) (w 0x58423081b30959 0xd4c18281c482c3 0x80c322824d070a 0x6c17888b505fa)))) (q (q (q (w 0x5ec1e0880e82f7 0x60e25a837082f7 0xcb40da817307e5 0x12d440786a30306) (w 0x5ce25a880f06ee 0xb520c1c6a304b9 0xd7415085eb09ee 0x1ac35184768357)) (q (w 0x26e0b9809b116a 0xddc03586a508ed 0x27a035c083101e 0x7bc1f9409f8106) (w 0xbf40b9c32d036a 0x1a940358083101e 0x26c48a809f116a 0xc140bd81190036))) (q (q (w 0x26c48a8083101e 0x1ae00d817b0232 0x1b3c31684150bc5 0x26e35b85f9109e) (w 0x2fe411681490c2d 0x24bc0f586a307da 0x233438386fb1262 0x185a00dc01b00d6)) (q (w 0x2e6c5fc8b5b0a46 0x185a035c3ed0d46 0x27e351852309e2 0x148c2a384f10651) (w 0x84c0358bf9001a 0x2fe4003406b87da 0x16403583ed013e 0x1ae00d87130002))))) (q (q (q (q (w 0xa5c30b85230015 0x1ac1f686a317f2 0x25a2035c00100b2 0xd74054409f838a) (w 0xd340fa84408293 0xb94460417b80ba 0x8e40e2822a8367 0xcc20ddc1f10066)) (q (w 0x7ae2f588c105e2 0xd740fa84d90451 0xa3c0f582e51182 0x20720f5c7051732) (w 0x52446082f1096a 0x88412181de8423 0xd7423b81f509b2 0x21c17288c10d4a))) (q (q (w 0x15c414780030422 0x1c145cc81eb0806 0x91c01a80ee83d7 0x7e4353864b18c6) (w 0x251430e84450812 0x2e64382828f03d6 0x7ae25a826281df 0x17aa0fcc11b0999)) (q (w 0x2e6417788c105f6 0xe9a077c0ef0e0a 0x3ba108c43905f6 0x842077c01b00d6) (w 0x1c140358b990df2 0x1ac38281eb0036 0x7bc24241eb8036 0x27c15f42118c4a)))) (q (q (q (w 0x1294068409f870a 0x148c15981430396 0x19c41fa85470792 0x27c190832f065a) (w 0xbf40b280870d46 0x7ac14780ef0e0a 0x34600d806b1732 0x6ca0a1c639078d)) (q (w 0x86e5cc835d0e0a 0x17f412784190c99 0xe9c10d8384843b 0x7ac14780d10df2) (w 0x1ac00d87051732 0x84c04581b28437 0x8b63828b9900c6 0xefc1d08a670631))) (q (q (w 0xb5c06c80230a16 0x56425a821317de 0x784103835d0116 0x2514488822d0442) (w 0x1c4c2c98409069a 0x50c4e6884b0e1e 0x2e64382828f05be 0x8c116822a8047)) (q (w 0x8e5cc828f0492 0x18c09282cd0425 0xe0a06cc22b0252 0x8841038125824e) (w 0xc3406c8409045a 0x25a411c838b061e 0xa3c16f81430046 0x2840d940239732))))))) (q (q (q (q (q (q (w 0x81c11440a1842e 0x2841c58125045a 0x50c5138cd50472 0x90c4b4828f05be) (w 0x3441d3881d0046 0x86c07781eb0df2 0x6c382806b1732 0x46425a80ce8047)) (q (w 0x1be4011871311ba 0x19bc139406b8036 0x28610182bf056e 0x1c4c46e802905fa) (w 0x8c035881f0232 0x372011c01b0df2 0x25e2035c40903e6 0xf6c2d58523041e))) (q (q (w 0x12941c140d1899e 0xe7a06ccccf066a 0x19ea06ec2f105ca 0x392406c85ab05f6) (w 0x2d206ec0dd117a 0x25e4369841b064a 0x2d635b867b0fae 0x33a077c3b70b6d)) (q (w 0x256c46b884101ba 0x1be4389870f0046 0x265c13e401b8036 0x162011c6490c9a) (w 0x33e00d8001095e 0x37620181cd0add 0x6a08cc4af0035 0xc0c2394125897e)))) (q (q (q (w 0x46402c81250e0e 0x84c23a80f2824f 0xa0c0e280e301aa 0xbf415081ed0c52) (w 0x1ab4088801b19fa 0x201409f86a50582 0x33c1aa8125024e 0x37ac2fa80dc81e7)) (q (w 0x27842fe802281bb 0x2184046860d06ce 0xa840f680dd119e 0x11943c687b305fa) (w 0x145c41f8b5b05b6 0x3cc28185210a3a 0x20141df813f0d4a 0x49409388c911a2))) (q (q (w 0xd5435681110036 0x37608c8059019e 0x374094c4bb0035 0x6ce25f881c81bb) (w 0x18745bc8a2307a1 0x12fc09f880483d7 0x102451181eb07ee 0x14745ad84650c3a)) (q (w 0x374122812701e6 0x1ab4088801b06aa 0x37600d81ed019e 0x1262079c2e31181) (w 0x33c1e64111835a 0x496092813a824f 0x21c38182f11179 0x49401d8127095e))))) (q (q (q (q (w 0x4ee06780dd0036 0x132209fc2ed1181 0x181c2f586590342 0x49c17e8173019a) (w 0xd74352801b097e 0x7b406e80cf10c6 0x33600d813b095e 0x8e4373823515ad)) (q (w 0x136c3e6866f054e 0x49a0d0c35d0d42 0x49e00d84bf05fa 0x6d438085df0425) (w 0x49c2f582a10f9a 0x33c43180cd0276 0x150c4f640cd81ba 0xa3c1c2838b036a))) (q (q (w 0x374092801b019a 0x1442508162824f 0x22e43f385c1077e 0x4ee1e588031162) (w 0x1b8a0b1c1bb0445 0x1fe03f87cb1542 0x1c8c1d2804b07c5 0x143c289872907f2)) (q (w 0x12845f487b50ee2 0x20441df854f10c2 0x202c3fd87f90fc2 0xbcc17888151026) (w 0x103c10e860d0b26 0x4ec0b1840300fe 0x84c14c866f004a 0xadc0bf80c101c6)))) (q (q (q (w 0x444349809f0916 0xcb40e2861f156e 0x25a41ab836306c2 0xa3c25f8125024e) (w 0xe3c06680dd0036 0x6c0f6811900b2 0x2c00382128097 0x29ec22e8007801a)) (q (w 0x914204828f16f2 0x360f6800b8c3a 0x33406e801b0096 0x19342fa89968097) (w 0x6d45ea862514f6 0x1a940d5832102e6 0xf8c023872280ff 0x144c3b8807107f2))) (q (q (w 0x2343af87af0a1e 0x3f440883bf1622 0x205440987f90fc2 0x44c05582fd0246) (w 0x39c01e81e10742 0x9244e78af10846 0x2eb4337860d0bfa 0x85429b8cd70dd2)) (q (w 0x11940c9840f0c66 0x1641b28c1d000e 0x1a941ae8c9b0956 0x150c00d80dd035a) (w 0x1c27a84bf034a 0x3741b2835d183a 0xe141c589090036 0x119403f84af034a)))))) (q (q (q (q (q (w 0x3341b28c1d000e 0x374025835d0d5a 0x119403f82fb0036 0x3341b28c1d000e) (w 0x374025835d0d5a 0x7b414740478036 0x33400d80dd008e 0x33406e801b001a)) (q (w 0x11e0678af8801b 0x11a025c0cf0e49 0x12c092803b05e2 0x6a025c00d01ba) (w 0x16617e80cf0366 0x16437780110035 0xd4a008c2fd001a 0x5cc1c28615038a))) (q (q (w 0x12bc0434059851e 0x37400880cf0036 0x7bc26c82208037 0x38c06a83050426) (w 0xaec1be8381036a 0x1bbc2698029056e 0xec15080470036 0x33406e804b0022)) (q (w 0x1544519400d801a 0xe340da862100d6 0x4614784090c3e 0x1a7429980350451) (w 0x9fc332862103e6 0xe2c1c68011036a 0x32008c28f0812 0x18c268400d8252)))) (q (q (q (w 0x71430a401b80b6 0x7d4087812c806b 0xd619d8034808f 0x1fb2025c0831229) (w 0x16e1ae84770422 0x1afc035c2350785 0xe62038c6e70712 0xc2c110407f838a)) (q (w 0x148c0034083859e 0xe2c13d84a6813f 0xfc42b740ab834e 0x151c0e485f70456) (w 0x21f419980070a46 0x1a066c34d051e 0xd8c1fa823f011e 0x1942047c6a310fa))) (q (q (w 0x11bc03480a30b0e 0x23c066809d0362 0x23e1a6828f10fa 0x1c23785250361) (w 0x28cc53d864f1602 0x6d42ec862513da 0x80c01d887d07d6 0x203a066c32d065e)) (q (w 0x119400340cf8096 0x2bcc33581eb086e 0x1a06ec2450a36 0x3f630e87310686) (w 0xfb404d8731000d 0x102453d80fc821f 0x321207ec28f0c3a 0xd740ac41138836))))) (q (q (q (q (w 0x22ac01d88028233 0xfb404d809e8247 0x236a04fc6a31692 0x2042092c8c106ba) (w 0x1a093c8cf0076 0x2ec155412989e2 0xd5c21d8677095a 0x133c59e8a010aa6)) (q (w 0x2ee23e86a30d6e 0x2062096c0450441 0x51209dc80f0ab6 0xc041eb817d0012) (w 0x102406e4009832a 0x56602f80a281bb 0x2205dc0bb10a1 0x2eb4118842f0306))) (q (q (w 0x2e0466b86bd0d46 0x261ae86e90c46 0x3bc06885530169 0x11f43518bf909f6) (w 0x20a40c2883e816b 0x36405a417d8316 0x2a61ad80a8816b 0xd7a0c1c1ef0a89)) (q (w 0x62e351861717f2 0x1aba0cac4070ad1 0x119c00341a58522 0x36ec37241ab88be) (w 0x6ce4e782d30cde 0x2e920ddcc930dd1 0x1bcc49641c984f6 0x1443f841eb92ba)))) (q (q (q (w 0x46c24a8a9e83e7 0x2d406887d6840f 0x255c37e895f0d6e 0x22fc06c8a12816b) (w 0x366032822a81a3 0x24b45b080b51259 0x284c29380ba816b 0x24b42d580d10582)) (q (w 0x3bc50940b5816a 0x24b45b5892d016a 0x60c1c240b592ae 0x4341ad80bb85a6) (w 0x17ec0b08bb281a3 0xa3c05d83530652 0x82a077c47d0d56 0x845c28bb30d9a))) (q (q (w 0x15140f78221003e 0x3bc54c805f051e 0xd4c16780a6803f 0x2a6402f801f070a) (w 0x3440d8828f01de 0xa7200fcc27051e 0x110414681ef06a6 0xa3c1a6846f00d2)) (q (w 0x257c29580088043 0xd3406c40098de6 0x104c11c81c70012 0x19d415482a703de) (w 0x2a41ad837505a6 0x562004c28f021a 0x149c2098469013a 0x15d4154824906be))))))))) (q (q (q (q (q (q (q (q (w 0x28a034c9cf0706 0xd7c0ba846900ee 0x6e412c87c280ef 0x1ba435e82490c46) (w 0x17c03b8cd70a8e 0x23c0d880691532 0x11dc0a4835d0286 0x24379895f01a6)) (q (w 0x7c4ae86ab051e 0x206c49682e3117e 0x34472f4009816a 0x7e05a881b051e) (w 0x88c0d880570851 0xa3c0fb83d5184e 0x206c00f8e5f0812 0x257c5dc80b50012))) (q (q (w 0x2d4496800901fa 0x84c0fa82d88013 0x93c05f81c71532 0x54c0aa814f1376) (w 0xe141a983290bf6 0x39dc45f86ab184e 0x2405a828f066e 0x13f42798006803f)) (q (w 0x1aac07e805a80bf 0x257473b88bf166a 0x24b405a8009003e 0xfb45d9818a8013) (w 0x1c343ac895d003f 0x24b400488d91b26 0x102a004c4af1526 0x92c01780a50372)))) (q (q (q (w 0xe2c1ad83530492 0xbe23881ad1206 0x3692004c2070011 0x16e5178199046a) (w 0x24ca004c4b30011 0x2442034c59d0b4e 0x90411540778b8a 0x1c34407408f8446)) (q (w 0x24030891c813b 0x24b40db8150814b 0x29e4af88d9014a 0x1fcc273818d0241) (w 0x2d62eb891c8153 0x1bfc05340bf8012 0x682053c95f12ae 0x250c40d8e5f1526))) (q (q (w 0x247400b892d014e 0x5e46c89570012 0x3464ab800901c9 0x27440bc81070289) (w 0xd9429b8849131e 0x1a941ae86e70d7e 0x2d0453240d991b2 0x2a409081ad0356)) (q (w 0x3b40c0875f0e7a 0xefc41880c901b2 0xd944878009123a 0x183435286e70d7e) (w 0x65c46c835d0dd2 0x15c440d86e91926 0xd7448789570b3a 0x29c00b80d10d4a))))) (q (q (q (q (w 0x121206cc7d911b2 0x2184593860d03c2 0x1e343d9803f1272 0x14846b088490972) (w 0x206c06880d90a06 0x5c004891d0ae2 0x29c3ec835d121e 0x2f448e401791b2)) (q (w 0x12ec00b403f8012 0x1ea00bc03f125a 0x65200bc0170012 0xfbc45f407b8aa2) (w 0x257c1d4892d1cee 0x2448e88d9002e 0xaf42328192814f 0xec43e184cd04aa))) (q (q (w 0x29c12a8e77117e 0x29e00488d9002e 0x2f600485370999 0x77205dc28f0175) (w 0x19422040d18332 0x15146a1806583de 0xd3446c835b0176 0x2cb408388528177)) (q (w 0x194414584210706 0x1a9411f8bb70f86 0x18e4379895f04aa 0x12dc1c280bb12ba) (w 0x2364147834d06b6 0x2ee3ec80a7002e 0x4dc06880650425 0xa3c1a6835b0176)))) (q (q (q (w 0x29c46c801702f6 0x3d2032ca930fb2 0x19408e40bb8012 0x7241954065814e) (w 0x6c2053c33709fe 0x25740538c270042 0xd744af402191b2 0x14f2053c3a9070a)) (q (w 0xc7c27486c7152a 0x304c4af40d18d02 0x20c406cc3a9014e 0x1e8c24d865b01a2) (w 0x1cf43a387cf0cae 0x206c0c380ed0e7e 0xa3c1a688490a16 0x8446c891d10ae))) (q (q (w 0x14dc05e8e77117e 0x346004801700ca 0x90c23183ab03bd 0x114069822b0362) (w 0x1bcc090895f014e 0x61c07688310192 0xd3448e88491036 0x14dc01088d9051e)) (q (w 0x2f4002800900ca 0x127c1dc80d9002e 0xa3c1a688491036 0x39dc45f88d9123a) (w 0x14068800900ca 0x2ffa053c017017a 0x1bc223844114fa 0x14f4022887d01a6)))))) (q (q (q (q (q (w 0x13a4090895f0296 0x20c406486f3063e 0x142c40d818701da 0xa3c1a6891d1092) (w 0x14dc05e802111b2 0x364004801700ca 0x1e4432b87350f2e 0xd3400280d1014e)) (q (w 0x22fc46c891d051e 0x2400b80bd1cee 0x1f640658b34800b 0xd34002800112ba) (w 0x2448e88d9002e 0x2bc2002ca93017a 0x1ba4337860d0af6 0x1974281835d19ae))) (q (q (w 0x2a0458981cf12be 0x2a439e86570f5a 0x326c01788310192 0x215c1df8e77117e) (w 0x19442480ed1286 0x24b440d8009123a 0x2364147890f000a 0xc42354021802e)) (q (w 0xbc111801900da 0x22fc35481f707aa 0xa3c010840905c6 0x1449680171036) (w 0x47200bca9311b2 0x160988017000a 0x1fb200bcdad16ad 0x66517805b04f6)))) (q (q (q (w 0x1414789cd0149 0x1341c9822a8043 0x13614784090c3a 0x17bc1c5824912d1) (w 0x114c3f981a9150e 0x195c3cb853d088e 0xa3c0268943039e 0x18741a0404d921e)) (q (w 0x126c4a1865b0812 0x1e5c3e78657039e 0x4bc229853d0f32 0x6c033808b0fe6) (w 0x13a40c280a5009a 0xa3c34086c3000a 0x84424850b121e 0xb7a010c009123a))) (q (q (w 0x20c4030804d851e 0x14004891d0042 0x16e26180048043 0x2fc46c803f0042) (w 0x257c08089c48043 0x2448e85030a12 0x23ec0e74065800a 0x14c22983bf0b4a)) (q (w 0xa5461587f31286 0x1941d4895f139a 0x2448e890f000a 0x19e14a811880cb) (w 0x1ddc03381d50fe5 0x73c170878d117e 0x243c00283bf0b4a 0x95a036c009123a))))) (q (q (q (q (w 0x9e4065847f0596 0x250c30e82e1117e 0x142c1d4895f00da 0x247400280651092) (w 0x299c51040658012 0x2612036c3bf0b4a 0x16c032406f87ba 0x8646c8021007e)) (q (w 0xfc14789cd00c1 0x23640028009123a 0x14f42c9848c80c3 0x90c27484530456) (w 0x5fc00d81e10fe6 0xe0c08c82691062 0x1a941ae808b115a 0x2ec4af804d01a6))) (q (q (w 0x142c07380051286 0x2448e80f9117e 0xe4400d4065851e 0x1941ea81f70d52) (w 0x3e445f803f051e 0x243c05f80611092 0x39c46c8009123a 0x6e02d80050042)) (q (w 0xefc2d283fd1441 0x5dc281845300a6 0x30ac3f9830f1286 0xd8c561829517aa) (w 0x21240cd80a5139a 0x243c073800501f2 0x1b202dc009123a 0x1694533406188a6)))) (q (q (q (w 0x250c029806080cb 0x1b9c66a87f30a06 0xd74033866f03c2 0x29452988ad0d4a) (w 0x243c01f805b117e 0x23640028009123a 0x1bc00d802101ce 0x287c506401b800a)) (q (w 0x20c40d1803f009a 0x1405280bf063e 0x94200dc01b11b2 0x865af825500be) (w 0x1f442a98a190471 0x2ecc2bf86251322 0x1a9464b8dad14b6 0x6a01fcbf90d6e))) (q (q (w 0x6e004891d0e42 0x25a201fce6f007d 0x12fc002404d846a 0x1352002c01b125a) (w 0x236200dc50f026a 0x1822029c95d036e 0x16e1158569046a 0xe7202fc6f30401)) (q (w 0x202030c0050012 0x17e03084df00be 0x162a033ca5f11b9 0xb8c09d406d8012) (w 0x534384894480df 0x14262806e8103 0x1be0308be700c2 0x39c0ce84ed1499))))))) (q (q (q (q (q (q (w 0x142c1e981671096 0x6ca045c35d0a06 0x183421f8be901ce 0x2343378cd7195a) (w 0x24ec2a7808b014b 0x5341ae81a50e12 0x167406482f90d32 0x156c5f58451077e)) (q (w 0x6442ad40818102 0x7cc52640818102 0xf4c42380e7033a 0xd74281850b02ce) (w 0x32b43d6816a8117 0x23429e866f0f2e 0x5344a086990116 0x18e462b408b86ba))) (q (q (w 0x19bc1c28cad19ae 0x14e4135808d050e 0x1a640d289370116 0x2fac1ae814d1282) (w 0x644357859305f2 0x2b9c40c84e90192 0x24040894112b2 0x1402f8699029a)) (q (w 0x1314030806d00de 0x18bc1fb406d800a 0x18e429682890622 0x240c0b3838b04ea) (w 0x20bc384883280df 0x18403b806100da 0x5342a780a480db 0x1de1ae83bf0d32)))) (q (q (q (w 0x1dc49182f90349 0x24942ce8699119a 0xb8c45a892b029a 0x17c4491408181fe) (w 0x11ec0d280490efe 0x1094090865d08f2 0x1cf43d28a39040a 0x1d7c0f0803d0c5e)) (q (w 0x19bc3068af11632 0xf4c66b86e901ce 0x140c38588cd06ba 0x249c47386990102) (w 0x24942ce83bf0192 0xb8c45a892b029a 0x2454416806114ea 0x17c00480cf120e))) (q (q (w 0x1ba024c06d000a 0x23343f7884306ba 0x5fc0c7818d0302 0x20b417188b50092) (w 0x17c030806d019e 0x126002814d0012 0x204202fc0010401 0x1304002406d898a)) (q (w 0x12f400240498092 0xb4440640498092 0x20629b81c080df 0x2512045c0b9123d) (w 0x702052c14d073a 0x17c49840a78dfa 0x3ca053c08b014e 0x1a4425850b00ee))))) (q (q (q (q (w 0x29d422689111276 0x53462c81a50032 0xe7446d40698d32 0x12405280a700d2) (w 0x130400480050116 0x29617c8069800a 0x113437e8c590055 0x1402480a5019e)) (q (w 0x1eb404940a58012 0x22ac3b88c230cae 0x541df82ed1712 0x13fc0b487d10a06) (w 0x234446d806708a2 0x9c05288cd1192 0x140458049029a 0x1426080690012))) (q (q (w 0x9c1ce8958804f 0x29d2013c009000a 0x141bc806117d6 0x140048081004e) (w 0x1fb410c8384804f 0x1ba43378b1915e2 0x9a033c35d19ae 0x2448a80698e12)) (q (w 0x24e37880268103 0x2960a687091249 0x19e281806706e5 0x241c033807706e5) (w 0x1abc26089230b26 0x23344988699034a 0x20404980a500d2 0x1c2c00280270092)))) (q (q (q (w 0x644234067804e 0x164c03b40198a16 0x25040d286af126e 0x22f203bc69f029a) (w 0x1bcc4ad807705c6 0x1c3446b8019121a 0x246c00280270092 0x66033892b0012)) (q (w 0x641ee870d0525 0xbe401380671256 0x9e3b88b888033 0x2400c8069019d) (w 0x66002801916b2 0x62024c4c50ff5 0x69200cc005097a 0x1c4449040678d32))) (q (q (w 0xe74460406985ae 0x641178b3305c6 0xac203bc0050012 0x1bcc45a4081822e) (w 0x641178b3305c6 0x20203bc077000a 0x2ccc00280190236 0x1dc0028019045e)) (q (w 0x249203bc005097a 0xbe403b4081897a 0x2060a6808080ef 0x762049c469000d) (w 0xe7422640a5897a 0x1dc002802b0de6 0x1c3440e40a78012 0x6408b80a68173)))))) (q (q (q (q (q (w 0x20dc29e40bb800a 0x1ddc3d6879d10c2 0x13a422983e50ee2 0x6743fc804f0fc2) (w 0xefc2d283dd05ea 0xab403a404f82fe 0x1ebc16987a7040a 0x21841da80b710a6)) (q (w 0x1834311863f0492 0xf2465682390fda 0x19bc15382a919ae 0x13c024850b011a) (w 0x190422681bf0716 0x278c23b838700da 0xb844018237023e 0x24037814d100a))) (q (q (w 0x169434c80190a6e 0x131403b80050952 0x6605d8005014e 0x2e2024c7b3035d) (w 0x64262807700c2 0x141c0d74019800a 0x644c440618a0a 0x12f4067401980ee)) (q (w 0x2403b801900db 0x6dc4654005800a 0x660f782d48013 0x30d2004c009123d) (w 0xb5c490407786c6 0x2de27d8128814f 0x1eb4588883700c9 0x4004891480cb)))) (q (q (q (w 0x1600680048013 0xbac10940b983a6 0x88c115803302ca 0x734201828f062e) (w 0x7c409640bb800a 0xecc0e18102817b 0x2fe00282a1008e 0x734050c0050141)) (q (w 0x7d40b240c9800a 0xa8412983b30266 0x1414881cd0d3e 0xbb406488d88197) (w 0x2e440d895d05d2 0x104446c40c9801a 0x70c068c2ff1532 0x206c35582a1017e))) (q (q (w 0x34e002800d0172 0x3406980c9117d 0x236a05ac00d016a 0x1bf417489590176) (w 0x2e440e80cb1182 0x80205dc0b514ea 0x2ec17688c1023e 0x29d405c881d0dae)) (q (w 0x19c05a40bb816a 0x28fa033c0bb12c2 0x1541df8a670ee2 0x22c1a7850303c2) (w 0x12cc009815705aa 0x230446d81250542 0x19c17682ff0b3e 0x258434c858f12b2))))) (q (q (q (q (w 0x207453a89450176 0x1405a814d0172 0x2e6259839c80cf 0x206a033c0b500ce) (w 0x3446c40b5801a 0x1ec089856a8177 0x73403386c3080e 0x1c3402540c9800a)) (q (w 0x236403384bf092a 0x3454f80050076 0x11e4272801a8097 0x12e02580b48037) (w 0x30c1fc80c70e45 0x32e152813c816b 0x19a048c0050121 0x1406540d38e1a))) (q (q (w 0x8ac6af82228197 0x32c201828f062e 0x16a06cc005039a 0x161420d869314f2) (w 0x101c03d80c90866 0x32c03386c30aa2 0x19a02dc005039a 0x236406c89570de2)) (q (w 0x12c17882ed05d2 0x19c257843480f7 0xba446c80d912ae 0x32602582f105da) (w 0x3040eb832d057d 0x2cc22a8a4d0ee2 0x44442487f309ce 0xefc384892d089e)))) (q (q (q (w 0x442072c005121e 0x1fcc49680ef800a 0x3c4072818d0322 0x1ec4af80c9123a) (w 0x255c1a289431062 0x73406c805b0122 0xbb4085890f11b2 0x19c02582f105d2)) (q (w 0xcc109405b800a 0xce1158223062e 0x88c113830b09b1 0xa3c019407b83ea) (w 0x140e680cb0806 0x136413d82208067 0x94c0e68395036a 0xcfa064c00503ea))) (q (q (w 0x277403d80c90806 0x2fc12980cb0386 0x16c45f82a1039a 0x342064c005001a) (w 0x70c02580bf0d56 0x16c00688bf0542 0x7b4266405b800a 0x12c08d805b0192)) (q (w 0x203a025c00d0216 0x1c3445a405b8282 0x326259804a817f 0x18dc1d78c850ad1) (w 0x1403386c30e32 0x12f4069891481a3 0x1a2069c0c90096 0x12c03386330192)))))))) (q (q (q (q (q (q (w 0x9ec0b1406981a6 0x246a069c321036a 0x19c03480c90bba 0x1c3406740698096) (w 0x19c08b80ae8193 0x692057c04b097a 0x34606884911a52 0x98403386f5015e)) (q (w 0x140258291039a 0x19c25e80c8815f 0xbb40258069092a 0x12f405f40af815e) (w 0x2be02580af00ce 0x171c37989e30055 0x2d62015c04b00ce 0x12c033802b0e12))) (q (q (w 0xcc08b85e68057 0xbb402580af00ce 0x34413040338056 0xcc02581cd0522) (w 0xbb40154033800a 0x1b4025402b8066 0x34c4664033892a 0x98418b84bd0426)) (q (w 0x12c0e682910196 0xbb4019406d800a 0x2bc015806d00d2 0x19c2c782e68057) (w 0x19c5f2802b0096 0x12c0158e270056 0x32c03d82128057 0xa840e181cd04a6)))) (q (q (q (w 0x47c0254033800a 0xa4401940698056 0x1c2c53940338096 0x19c17f80c880db) (w 0xac01984b303da 0x14044ce407b8096 0x32b42b18e2f0d7a 0x41c057c9e302ae)) (q (w 0x81430d826d12b6 0x5b416a86f30426 0xe5420880130d0a 0x19c36188d709f2) (w 0x12cc0f684c50d3e 0x12c0a682a10386 0xac019807b00d2 0x1a60338709000a))) (q (q (w 0x9b437880af1261 0xb5469b82050c36 0x4c495868502da 0x13e405283950822) (w 0x12cc03d8069119a 0x131401981c303da 0x534015869f0542 0x155403386c30096)) (q (w 0x2544254013800a 0xada015c0050fea 0x1415d4033800a 0x19e00282b88097) (w 0xafa034c0050659 0x14070407b800a 0x2be00280d4814b 0xc1a05fc00501c5))))) (q (q (q (q (w 0x1415040c9800a 0x34e00282a281a3 0x80a06ac0050569 0x1430a40d9800a) (w 0x38e002861a81c3 0x189a079c0050369 0x1426940f5800a 0x3fe002862881f3)) (q (w 0x18b2080c0050c55 0x143184103800a 0x42e002837a820f 0x1912086c0050c85) (w 0x143294111800a 0x46600286548227 0x13ba08ec0050cb1 0x1433d411f800a))) (q (q (w 0x4a6002867c824b 0x1a12096c0050d05 0x141f54131800a 0x4d600285de8267) (w 0x1a2a09bc0050d0d 0x1419e413b800a 0x5060028dc4827b 0x3da0a1c005098d)) (q (w 0x1435a40f7800a 0x5260028696828b 0x220a0a5c0050d75 0x1436e414f800a) (w 0x54e002823282a3 0x1c020aac0050b51 0x142f54157800a 0x576002815c82b3)))) (q (q (q (w 0xaca0b0c00507e5 0x142bb4165800a 0x5a6002833082cf 0x21a0b5c00507b1) (w 0x140f24087800a 0x5d6002843c82db 0x36a0bbc00509f1 0x1404a40db800a)) (q (w 0x5e6002832e812b 0xc4a0bdc0050931 0x1438b4181800a 0x61600287368307) (w 0x8f201dc0050075 0x141424187800a 0x63e00281d08317 0x7120c9c0050395))) (q (q (w 0x1404d4195800a 0x65e00283468137 0x33206bc00501ad 0x1401a40cd800a) (w 0x1fe002807e806b 0x58a008c0050021 0x1402c4163800a 0x11e002804680b3)) (q (w 0x27a0b9c00502e5 0x14093409f800a 0x43e002810e824f 0x19a002c0050245) (w 0x29d44ae412382f2 0x686006892c8337 0x69c055804d0719 0x25a403e404d82f2)))))) (q (q (q (q (w 0x28c230809280fb 0x2ae1f482048127 0x68e0d086d70eb1 0x4d60ab81350425) (w 0x69605780bf0425 0x6a605f81930095 0x84c057810902b9 0x1aac06880470352)) (q (w 0x8d40ca8220815f 0x36414783848213 0x64e0c9807a8357 0x7c417b41b38426) (w 0x5cc09a41b580ba 0x11e06886ab008e 0x2fe10980bf0325 0x48a0c9c1570365))) (q (q (w 0x55c05f4123814a 0x17ec4dd8032817f 0x3640d5897d032a 0x34c0da823882af) (w 0x5e40918193032a 0x7aa0c9c0a50122 0x4f609e81b3801a 0x13ec27884610f61)) (q (w 0x4ac04941b5816e 0x4dc36a826f0d72 0xc02b81b506d2 0x36402380bf0536) (w 0x6c40ab81ab051e 0x2a2001c15702d6 0xc50940478182 0x247449686d7027a)))) (q (q (q (w 0x6cc0d1803b001a 0x434247816c8007 0xbb445f8a13021b 0x24b440d81b30006) (w 0x1b5c0d1803b001a 0xb640fa81a48007 0x4de25980028257 0xc09b83230115)) (q (w 0x2fa045c3a90007 0x40e0f781f50206 0x1bcc24380010005 0x4f600088da826f) (w 0x25720abc0ff03b5 0x1bcc0b44087810e 0x123c0c5416b8002 0x135c5f4415182a2))) (q (q (w 0x3264147822f02db 0x4fc1df854f0b32 0x17c1ce893b128a 0x3c4160814d092a) (w 0x5ac28486d70026 0x4dc045815f0006 0x16640b68c9880bf 0x5b600983bf0a9e)) (w 0x230202fc6f300bd 0x8bc334869f02a2 0x151872e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2072663),(1,15033426006),(2,100059853537304),(3,14631420108),(4,1139528361791193152),(5,9408924972110761697320),(6,121),(7,126036604642849102045700197),(8,76171219006806644049051688),(9,229),(10,136902083084312),(11,77078356169961867190960248),(12,9076653868811560542248),(13,15385147557460805148701),(15,9408979024653212901496),(16,631422264937465698759763796116),(17,5030634340744343984657919081251002),(19,124523196703402243643482137),(20,17047003262),(21,1135013217291190288),(22,129659876868988179732037639),(23,8892344059559316684945),(25,12617924772),(26,139100503253032),(27,1117003216560463969),(29,1581209),(31,9408979024653212639352),(33,59848285179029953738506375),(35,5679688767733742026371323492769814),(36,578500961378413922098512694472634754736194),(37,11946721428),(38,1148541612990898216),(39,1563325806924722460564539603538959654590534945075236249624),(41,1117016410968490048),(43,79723788034088),(44,1108018012437798952),(45,1080987068757377048),(46,110510113611816),(47,1008876143036342327),(48,487305287043602413890586590131697629077570),(49,84121834528808),(50,68626567767298095192126967985232748582),(51,12617924756),(52,12953559213),(53,106115355779112),(54,1121528256999981121),(55,117655797940248),(56,631423777164673907814143623208),(57,126035128835749417312296977),(58,107602515179684354985713700),(59,1148548761964257439),(61,12617810068),(62,9408947490108697223340),(63,1085495065156059176),(64,16710942816),(65,57733181580107307199561768),(66,128452205617149788461277209),(67,1135043459902087292),(69,136354475270241),(70,4989943235028163120981304092057673),(71,70126183859674299409661992),(72,12953354397),(73,72845824204910803681378440),(74,12953313425),(75,591802740230241978953385951254),(76,12618104419007622406166),(77,1148557009711145165),(78,1008889887803842584),(79,1148557009375387838),(80,16980123812),(82,1286293),(83,963839597006733376),(84,5679688767733557450794167292837908),(85,623991300118860496180436058153),(86,1022572628441514906268260155414),(87,118210386386984),(88,1008906378531905561),(89,6653244428708837631189820144926745),(90,2150158270771006118225883240243206),(91,16980353230),(92,2072825),(93,16644571200),(94,6494042134049565507593),(95,12617564200),(98,12617964804669790674951),(100,1405189058732671016),(101,1343635),(102,77077913376021765313503408),(103,123159664394264),(104,1499315),(105,1532083),(106,12684927125),(107,103364361756712),(108,16980123837),(109,1253525),(110,9408924972110761877544),(111,77077248964448146896814213),(112,12617965732),(113,12282265748),(114,190836309275638559087940039452707839507960011665121302),(116,12618036865012607426579),(119,140202833617041),(121,12953559214),(122,140200686051478),(123,9408920425622596403230),(124,132504104657056),(125,12617996332615961337863),(126,9408924972110090608680),(127,11946795156),(128,9298023809293376258196),(129,139100503203880),(130,1148550410023567519),(131,140204712632503),(132,869289846979493928),(133,1148555906574942356),(134,139104395731127),(135,9408979023553701462231),(136,139101174423716),(137,140204713058477),(138,963870386419859607),(139,140204444622888),(140,1148557009375387807),(142,12617965716),(143,1148550411030372535),(145,12953469085),(146,140204712886465),(147,125351036977176),(148,11946803357),(149,9076622340863510618152),(150,1148557009711145153),(151,136353804632183),(152,136901949841543),(153,140203907358880),(154,12617924742),(155,123158188253281),(156,484618917385840316845448570179328858570756),(157,12282265757),(158,105561438478400),(159,1135007169977327641),(160,1139547611097202752),(161,5756059760215013638172),(162,1144049557564473492),(164,9408979010356273111198),(165,9408979020803647176863),(166,2040039),(167,684616420914888728),(168,9187564022328747016232),(169,140204713124023),(170,106115154428052),(171,8412517029064869969961),(172,140200686051463),(173,5172638442649035714316601402818702),(174,1107991073731559572),(175,136902150586440),(176,1107991623487553702),(177,8560127016499953066024),(178,16845668500),(179,12282265753),(180,16912449560),(181,69825498636312),(182,343044673555633805836335344457229298630678),(185,1107991623890296872),(186,9408979020254293794964),(187,12953510045),(188,12953559197),(189,140200685863057),(190,864778000343506977),(192,132506252222623),(193,1148553160078016699),(194,16577233044),(195,9408979023552828678292),(196,100615582834820),(199,16845865108),(201,1085478024068177960),(202,11611185192),(203,12617965721),(205,138546787582048),(207,139648245416056),(208,16644833376),(210,1220742),(212,11946467368),(213,1139543209829449768),(215,487305287043602413890328299680920874065986),(221,9408920467961177161871),(235,562187680136190615183453407257336675033113),(246,1843241),(248,96218475716648),(250,100616522227752),(251,127005875298344),(252,1117015867253129241),(254,105563317805080),(255,1144050653250691169),(260,8855486620552901754921),(262,1116992771199410201),(265,9798992004),(271,128104178720808),(273,1044931881714614312),(274,29962188664695962781048854723855458150402406686738),(279,136905372803112),(284,12483674284),(306,99135754586070623149301765),(307,1116992771199606809),(309,1080973871396167761),(315,6494042134049633394728),(317,106114751782952),(323,106114751537192),(327,132504104607784),(329,131948912115776),(333,1144019320927789214),(354,4990024941186560945616857619685449),(355,124825428261900238379860023),(356,108505446021267780706549782),(366,1085473625686270112),(394,9335160511064878801074),(412,2353026940507877404997256078737476),(422,132506789158952),(431,9408956492909435781240),(437,9187347844052699832470),(447,123709420404822),(455,1491011),(459,136905708412968),(461,1117024659184681001),(462,16980582614),(470,38387232159456451411697686),(482,108211478896886720403791879),(483,1148550409084174511),(484,9408965512754818982063),(487,16710811720),(495,16710696984),(499,29961965646353279914391515904291907012083186728964),(502,1148557009375387855),(506,1148550410560438431),(508,15053020595190753755202),(512,1080930438539386967),(514,1148557009375207615),(516,132506789404712),(526,1135037413527888044),(531,108203214755541699263078479),(555,31435650370187261385031688),(557,123153624596567),(566,1148555909729329329),(591,12618009843414641926169),(592,8377266591295115421459993787416598),(596,16710942744),(604,6937198167393267421107041014636569),(613,136905372393512),(619,623994626140779607637679734823),(627,9150485859658302169097),(648,1135017064844238920),(652,1040437629077045423),(669,99136086640974748803342353),(671,12618104424505784590358),(675,9408924967162288283820),(681,15436906723),(684,2150158273491347520844867620093956),(702,963870386418819095),(708,115156272266314690425823330),(714,13134644792563942072388),(733,123158188253309),(737,1121506265894813760),(743,1540298698364862486),(756,1117024661869101143),(760,107599010100150317097787465),(776,99136086640974748669124625),(800,9408947495606993559729),(811,3383639),(815,1148555360644874430),(816,126035018231867610875183154),(851,631425591254555267487008948396),(909,1148539965200187542),(911,1135043453593067585),(912,1116958684795822145),(913,1842008532686258180),(915,1022563257273840241868556894227),(918,14499618272979467206722),(921,255046177048793809618980880415),(928,77078245480461088486539436),(931,3547417),(935,9298167940976811319452),(943,124825649627337670324174870),(955,3481929),(979,3416421),(982,3383655),(985,3481959),(991,9408965512753745240223),(999,3416445),(1041,12618104421206980812825),(1072,13208364209366677250121),(1104,6752310062980900307046),(1204,140200686117036),(1205,2810185),(1207,255044061059611549399232200712),(1210,12654610563498200170504),(1223,9150310206077084893214),(1230,138003474841748),(1232,10268442696),(1233,963857191877664901),(1236,1148518522240098454),(1239,77075773310452154306338839),(1264,140200551833772),(1265,17114800360),(1270,1148550411030347951),(1305,76171219038349435975631020),(1313,99136086640987943144570948),(1318,2109568691251538281200733216997384),(1332,1126035161940942995),(1338,138555176222816),(1344,103367843513964111937658905),(1352,136354542321736),(1359,8053768216),(1369,940872213290279999756806357052),(1371,1013416030843027613),(1395,8855401035659521876039),(1417,12618036865013211799574),(1420,1108016912255041711),(1424,1148538315932745878),(1427,13208332683068834390054),(1428,16710811672),(1433,16712007863),(1442,7121262956098378498064),(1474,120960709066900),(1476,99135754491495030974652441),(1525,138554572800097),(1532,140204713058509),(1543,1067478469435760772),(1546,2150175607069896720337864199553028),(1559,1040435979809603750),(1612,31133566520765789206003734),(1622,1148555360645005502),(1670,1148550411030225055),(1685,107603142224867673034735652),(1731,126456051982423),(1734,9187564016281567674422),(1768,9150666049822886010953),(1815,1008928926440464542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2743073 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x40c01a869f02c1 0xd60a88959117a 0x4c49d810d116d 0x43606089748207) (w 0x212c08e80ed1502 0x2340bf835b06fa 0x4fc068869f01f2 0x1254081839d128a)) (q (w 0x40e02a814d0a12 0x40c1048b331179 0x57c1ee814d006a 0x4dc045801302d6) (w 0x1bf4379805f0006 0x17e09881a4806b 0xa045c4c10411 0x512081c03508b6))) (q (q (w 0x40a08ec0d10256 0xd40d0412b8b76 0x1d7c26b8b26826f 0x4c2cc83bf0f5a) (w 0x194420e8492828b 0x30422383a101fe 0x1dc409083e507c6 0x63402881450e7a)) (q (w 0x20b442180950fde 0x19a40b681230a2a 0xe5c147822f0cce 0x125406780f105da) (w 0xefc49581030d86 0x53449285990006 0x4dc0af80351246 0xb520a2c0130256)))) (q (q (q (w 0x2c9c42181e106b6 0x248c32b87ad1502 0xc24a8035019e 0x210a0a8c01301a2) (w 0x33c07380ed06d6 0x1932073c0d1092a 0xa0458c81bd1a56 0x484060815501c6)) (q (w 0x1e945c4844701ce 0x1540a8873d0ee2 0x1a7c07c839702fe 0x16640a288b501a2) (w 0x57c492854f077e 0x24ac0958137029a 0x19fc0018495019e 0x4c01a89230206))) (q (q (w 0x12f4001c1030de2 0x4c0068939006b 0x1a414d8384819f 0x3e625988d881cf) (w 0x69c0bc82dd156d 0x12bc0014103851e 0x4ac006837e8257 0x7f440d412b8006)) (q (w 0x51625f8002826f 0x14dc00480870279 0x40cd4009892a 0x1bd4043c0030a6e) (w 0x54625d8002827b 0x5563fd803b107d 0x55e00981570095 0x4da0b5c30304cd))))) (q (q (q (q (w 0x12f41bc816b028a 0x12fc09b41458006 0xc0c09e413786f2 0x132c0958003026e) (w 0x4de00181ed028a 0x4f646c803b1035 0xc09e86ef0011 0x17c42ac8660828b)) (q (w 0xb0c0f4801b04ca 0xeb43c487710f4a 0xefc25c81d71932 0x1a3c24a854f0b32) (w 0x252c067867f0d66 0x4ac28a890f01e2 0x1d1c023806682db 0x3cc11c87dd01a6))) (q (q (w 0x6b430686210db6 0x250c20480111466 0x39c28a835102da 0xa3c0a888311092) (w 0x236407881030302 0x1b0c359800d117e 0x7b434786d70012 0x4dc0a2838f0006)) (q (w 0x4f2008c0130256 0x39e09b8047801a 0x1e2400d80730e59 0x153c2cc84b9075a) (w 0x145407687f31286 0x212401786a9121e 0x1640a887691062 0x3240818181051e)))) (q (q (q (w 0x344a588f911b2 0x1254067800901ce 0x4dc00181ed0256 0xc25e80110582) (w 0x2600689568007 0x2ac09a40038006 0x3440a6813105aa 0xd400140118d3e)) (q (w 0xbe00688be8007 0xd600680870255 0xd202cc173017d 0x257a001c0030de2) (w 0xc0378957003e 0x5a4000800d006b 0x1c0a48314810f 0x27c1f6809b0dc2))) (q (q (w 0x52a04dc6a3021e 0x41405b80070a4a 0x682003cbf90226 0x12bc4ab809f8e2a) (w 0x24744ae801f0157 0x2de001800d12be 0x2da04dc1190135 0x6006895d0002)) (q (w 0x205bc70d0341 0x12bc0d040018e1a 0x326006891d0002 0x206c00084bf0341) (w 0x29a2000c16b001a 0x62067c2130216 0x6635280d106da 0x33e35281a5019d)))))) (q (q (q (q (q (w 0x27840ca808301c1 0x7d416c82d50062 0x3440d48129019e 0x257c00cc0190d4a) (w 0x15c42a98001001a 0x6009800306f2 0x1a8430e810f0e3d 0x257c48e80dd0342)) (q (w 0xc000800d1286 0x1c84006891d0156 0x12fc40d40ab801a 0x5ac00680ab125a) (w 0x18c04180d68157 0xc404140638312 0x34406580330426 0x18c05789a30063))) (q (q (w 0x30bc4f0836f032a 0x257c4a181f71142 0x405580d1001a 0x1314000c00306f2) (w 0x20e001881f00c7 0x45c1bc84bd00b5 0x16e03180830002 0xc02d82e91185)) (q (w 0x1c5405c895880b7 0x18e000805b022e 0x403180b914e9 0x45c036870d00c7) (w 0x16e031800100b6 0x4c49e8117126d 0xc402f40638006 0xa408e81a901c6)))) (q (q (q (w 0x402d869f01a2 0x154c1bc80190006 0x4c02d8001029a 0x16e006895e8003) (w 0x64c266405f8006 0x1fc4b4406d8076 0x33405f838500ba 0x2364487828f069a)) (q (w 0x17c0008293001a 0x3401b890e80bb 0x6543a0403780ba 0x5e4048866f00bb) (w 0x1a41c2407f8246 0x20e147836307ea 0x1c6c049807906bd 0x10401e80391642))) (q (q (w 0xf1c02b82390212 0x154c0c1828f017e 0x1a8c00088d901fa 0xe6009847d00be) (w 0x129402b81f10085 0x10745c281a50946 0x6a42348023181e 0xf242a3866f06be)) (q (w 0xe407980690c4a 0x60c03f80830362 0x7c07e86a30aa6 0x4cc09e811b08fa) (w 0x4c00088d900be 0x8e20281aa803f 0x1cc3d68061058d 0x114c1f287730ee2))))) (q (q (q (q (w 0x16641ee87f309ce 0x4c00183bf1272 0x14f422481ae8073 0x6c3d987970be2) (w 0x1e243c686570f4e 0x212401ec50b093e 0x16641df8039033a 0x13a40bf89390a9e)) (q (w 0x2fa01cc0130006 0x8c4034819502c6 0xe44a184090d4e 0x1b4418802312ba) (w 0x4cc147801f123a 0x4f446c88bf12ae 0xe3c02f8001001a 0x7e00983dd0a6e))) (q (q (w 0x25740ba848f0249 0x17c384801311b2 0x7c00680010c66 0x10b40d7401f806e) (w 0x16643d6875f058e 0xb2011c003077e 0x1ed439181e90112 0x30c22581af07f2)) (q (w 0x1dc4054826507ca 0x6c03980230e7a 0x139c07587f31296 0x243c1df89390b32) (w 0x892016c0130006 0x2c9c430842703ce 0x1ebc1f2882301d2 0xefc01687730f12)))) (q (q (q (w 0x139c2578599123a 0x153c34a84bb121e 0x2c4c788311286 0x4cc07780530206) (w 0x236445f8957125a 0x40068939027a 0xc00f838f00be 0x11b4038400b8026)) (q (w 0xd8c03b87bf0716 0x2a44496402d8a42 0x39201bc00d003e 0xefc0598773001e) (w 0x63449c85ed0cfe 0x1fcc3198dd107ba 0x2d4090400f8026 0x1d1c32b80c50132))) (q (q (w 0x155c3bd87710cba 0x3c4028818d0c22 0xa7c23d87268073 0x1d0c1dd877707ce) (w 0x252c0548a4d0e7a 0x1441ee818d1272 0x10600980f10fe6 0x2fc281806900f9)) (q (w 0x1c8c32b802501f6 0x1a841f383f90ee2 0x4e44b580b2804b 0x30c01285130776) (w 0x6c01c83a50082 0xf742f6867f1296 0x14422a86331ba2 0x2364078800f1286))))))) (q (q (q (q (q (q (w 0x1e9c02f8001027a 0x4c3f9893900e6 0x21244c7802c8073 0x17c00088d9125a) (w 0xe8c1dd8024805b 0x14ec41180c3018e 0x1dcc3c481210c22 0x1a8401680390e7e)) (q (w 0x2474078800f1286 0x115402884af025e 0x20c40c680371ba2 0x3bc029804d0fe6) (w 0x4f446c88bf125a 0x18cc006894b1272 0x41c7801f0016 0xc2005c01300be))) (q (q (w 0x30bc16c89e1032a 0x3440d486a503ee 0x7e0ac8058801f 0x1a9400785530032) (w 0x2e009805f0016 0x400580b911b5 0x237408b88d70e12 0xc00088cd0016)) (q (w 0x2a007c00b097a 0x7c40d240198982 0xa3c0c2808f0446 0x2c0a6822f072e) (w 0x2844b04025801e 0x1c240018029001e 0xc014802512b6 0x1a7c0b980e0804b)))) (q (q (q (w 0x3c0058029004a 0x9600189310006 0x1a64092848f030d 0xb6009800f0016) (w 0x1a6409180d300fd 0x172018c00b001e 0x19c03d818f01a6 0xde005800f0d32)) (q (w 0x164c32f80971959 0x8a01cc00b13c6 0x1dc403986570a7e 0x9ac02883e50ee6) (w 0x8e07886950fe2 0x8c04a803d108d 0xc4417819109d2 0x29c573802d12b2))) (q (q (w 0x2504495854f0966 0x57c03188bd1032 0x6401d814d0002 0x944f18593022e) (w 0xc1c7800f0016 0x24ec38489228047 0xf60098025005a 0xb400c8511120d)) (q (w 0x1c240a74019804a 0xc007803b0002 0x25a40f081088003 0x1ac01583850e66) (w 0x29340c1804500a2 0x154c01b80c10912 0xefc4f185930d32 0x247c078814d128a))))) (q (q (q (q (w 0x644005800f0966 0x4c018802d1066 0x195c03a8b128057 0x290c3b987710f4e) (w 0x124c0b283a1037a 0xefc00589e30b26 0x2f452640418cda 0x164c06081a501aa)) (q (w 0x3cc13d800b13c6 0xf1460a4043801e 0x31c32b87ad058e 0x14ec52687710186) (w 0x3c41df845100a2 0x38bc0dd40458322 0x1143fa80950146 0x14043a7840f083e))) (q (q (w 0x10c0b28041043e 0xd8413d80390d7a 0x153c0c8802b01e6 0x253c41983bf01e2) (w 0x534460891f128a 0xe3c4f18593022e 0xb4005800f0966 0x6400084510062)) (q (w 0x63848025007a 0xdc4ce837d0071 0xb24593402b801e 0x42401981e10532) (w 0xe141a58969032a 0x9da019c695001e 0x15c01980f301aa 0x26742504033834a)))) (q (q (q (w 0x29343b883a10182 0x1154028853b0672 0x1e92020c3bf0a9e 0x153c2ca8339015a) (w 0x10e2f6867f077e 0x10c1d080330055 0x1043f7828702f6 0x3c44f185930d32)) (q (w 0xefc2a7803b101e 0x249400784b3122a 0x66c2f6867f029a 0x94016800b0d5a) (w 0x5ec3f7402b89c6 0x203c012817f031a 0x2aca021c00f0076 0x1d7c01b85cf063a))) (q (q (w 0x1dc424787cf0cae 0x1a6429d80410ee6 0xefc00589e30b26 0x1b1a020c5ed0cfe) (w 0xe435881650b12 0x164c01b831d06fa 0x153c005800f13c6 0xa1c0bd80330cfe)) (q (w 0x10c01580410fde 0x20b407883bf0bda 0x249440789150336 0xf400c8001116a) (w 0x534259802d0062 0x3c012803b0d5a 0x3a000c0230016 0x40058699003e)))))) (q (q (q (q (q (w 0x600584bd004a 0x2ea005c3df010d 0x82005c00b016e 0x3e0bc80a50332) (w 0xf7c0058379008d 0x244c260805a8017 0x14dc4d040198006 0x12ec405401f8016)) (q (w 0x22fa005c00b003e 0x417688b30966 0x4176800a803f 0x2faa010c4c1117e) (w 0x340104023873a 0x96260892c8043 0xae260803f12b9 0xac4ab815312b1))) (q (q (w 0x64010800d0e1a 0x55c25889a28057 0x47c09981a502de 0x130446c80f502b2) (w 0xb600080d10526 0x34016802b0049 0x64005811b0042 0x8617f80008033)) (q (w 0x34487800b0b86 0x268a00cc0190017 0xdb44f6801d01be 0x294094815702ba) (w 0x406886990276 0x2c25d8018803b 0x207c006819e8017 0xc46182ed0006)))) (q (q (q (w 0xbfc40f40198002 0x96000800302ce 0x6941ac813103fd 0x384025896101e6) (w 0x34401288dd0222 0xc01489310032 0xae05b8168804b 0xd4016c70d02d1)) (q (w 0xc626281a10e42 0x1ccc037809b0059 0x5342a9881303c6 0x203c40187fb1036) (w 0x41bc80311022 0x131405b40318026 0x5a404e800702d2 0x2c0068031000e))) (q (q (w 0x41c0154031804a 0xb2015c197098a 0xac407881b02a6 0x840128031001a) (w 0xb60a9803e8057 0x1ccc0aa8363009d 0x20140f181331652 0x1314254880f029e)) (q (w 0x14093800d027a 0x401580250016 0x2002c0130006 0x114c0424031841a) (w 0x4cc24f8b450f1a 0x22ac41e8593077e 0x51c17689e31b1a 0x122019c0030002))))) (q (q (q (q (w 0x1e243c683a30036 0x142c22b849f12de 0x20f40a18593077e 0xbb44f18d8d116e) (w 0x125408a857d071e 0x15401880330236 0x6e00980010006 0x6c09f812d0281)) (q (w 0x6e00080310d32 0xc600f849503f1 0xce00082ed1155 0x9a01ac2ed0001) (w 0x1f9c1df806508a6 0x56c0f080351172 0x3cc3128d0d02e2 0x6742c98641070a))) (q (q (w 0x4cc3578363001e 0x53434c8d870066 0x7c00d80070062 0x2c4000800d07ba) (w 0xac012800b000a 0xb1408f40058002 0x54594800786ba 0x49c006813d0952)) (q (w 0x1a94068802b0016 0x3e0098025000a 0x3e407a84a5023d 0x7200dc4cd002b) (w 0x43424f401d82ee 0x440be83bf0202 0x154068883f11a2 0x55a00fc001029a)))) (q (q (q (w 0x3d40ac89a3034a 0x3444d7811b003e 0x5bc099401f8002 0xdbc4d48011023e) (w 0x202008c00101a2 0x7c49188cd000e 0x29c00d801d0022 0x46c006802d002a)) (q (w 0x1406886a5001e 0x2c1ee80250056 0x2a7a002c0030026 0x24ac2008007801a) (w 0x13144ab400f800a 0xbb40028819001e 0x534004400f8002 0x142c4f0808d1282))) (q (q (w 0x1c06d80f701fe 0x1a9406889371032 0x4c001895b117a 0x24ac00782ff000f) (w 0x26000800b000a 0x146410489e30735 0x235c0ac813501e6 0x344003811b0012)) (q (w 0x256c495800f117a 0xc00583dd000a 0x2002c0130002 0x16002800783da) (w 0x840b480b9013e 0x17a2004c0050e16 0x3241bc8633001a 0x12f4004400b800a)))))))) (q (q (q (w 0x2e02380098016 0x2c00082ed005d 0x257406c80168017 0x1c24001895f11b2) (w 0x257c49686a506ba 0x14005800d11b2 0x40f680030012 0x278c1ee82088017)) (q (w 0x18cc2598921079e 0x4c005814d000a 0x2332006c0030002 0x125400286330046) (w 0x1c004800b001a 0x6940fd8160800f 0x384071806901e6 0x2c01480190d3e))) (q (w 0x278a001c003000e 0x53400286330116 0xc00080130016 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h64 h81 h106 h108 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743073 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3923,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z982,(R u101 Z1892 101),Z2797⟩,⟨⟨(R Z296 u69 69),Z4028,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1217,(R u121 (R u106 Z2100 106) 121),(R u57 Z2953 57)⟩,⟨⟨Z544,Z4101,Z544,Z544⟩,(R u28 Z1412 28),Z2379,(R u64 Z3274 64)⟩,⟨Z778,Z1646,Z2629,Z3668⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3940,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1036 u92 92),(R u101 Z1941 101),Z2839⟩,⟨⟨Z372,Z4045,Z372,Z372⟩,(R u121 Z1265 121),Z2196,(R u121 Z3036 121)⟩,⟨⟨(R Z587 u44 44),Z4132,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1527,Z2418,Z3325⟩,⟨Z813,Z1712,Z2655,Z3763⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3971,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1106 85),(R u101 Z1999 101),Z2892⟩,⟨⟨Z459,Z4063,Z459,Z459⟩,Z1341,(R u108 (R u106 Z2263 106) 108),Z3155⟩,⟨⟨(R Z666 u69 69),Z4150,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1547,(R u108 Z2466 108),Z3434⟩,⟨Z901,Z1774,Z2681,Z3830⟩⟩,⟨⟨⟨Z180,Z4003,Z180,Z180⟩,(R u85 Z1156 85),Z2047,(R u57 Z2929 57)⟩,⟨⟨(R u106 Z504 106),Z4080,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u28 Z1396 28),Z2325,Z3257⟩,⟨⟨Z736,Z4167,Z736,Z736⟩,Z1588,Z2580,Z3543⟩,⟨Z936,(R Z1839 u44 44),(R u37 (R u21 Z2716 21) 37),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3927,(R u65 Z25 65),(R u65 Z25 65)⟩,Z989,(R u101 Z1898 101),Z2803⟩,⟨⟨Z305,Z4032,Z305,Z305⟩,Z1222,(R u108 (R u106 Z2147 106) 108),(R u57 Z3002 57)⟩,⟨⟨Z554,Z4106,Z554,Z554⟩,Z1470,Z2388,(R u64 Z3278 64)⟩,⟨Z786,(R Z1656 u128 128),Z2642,Z3718⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3946,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1040 u92 92),(R u37 Z1961 37),Z2849⟩,⟨⟨Z405,Z4049,Z405,Z405⟩,(R u121 Z1277 121),Z2211,(R u121 Z3040 121)⟩,⟨⟨Z602,Z4136,Z602,Z602⟩,Z1533,Z2426,Z3330⟩,⟨Z820,(R u106 Z1752 106),Z2661,Z3778⟩⟩,⟨⟨⟨Z150,Z3978,Z150,Z150⟩,(R u85 Z1110 85),Z2016,(R Z2906 u128 128)⟩,⟨⟨Z471,Z4067,Z471,Z471⟩,Z1367,(R u108 Z2268 108),Z3192⟩,⟨⟨Z694,Z4155,Z694,Z694⟩,Z1552,(R u108 Z2479 108),Z3458⟩,⟨Z922,Z1798,Z2685,Z3866⟩⟩,⟨⟨⟨Z186,Z4013,Z186,Z186⟩,(R u85 Z1166 85),Z2053,(R u121 Z2938 121)⟩,⟨⟨Z516,Z4086,Z516,Z516⟩,(R u28 Z1400 28),Z2345,(R Z3261 u128 128)⟩,⟨Z752,Z1595,(R Z2589 u122 122),Z3582⟩,⟨Z956,(R u108 Z1846 108),(R u101 (R u85 Z2746 85) 101),Z3903⟩⟩⟩,⟨⟨⟨⟨Z35,Z3932,Z35,Z35⟩,(R u28 Z1007 28),(R u37 Z1906 37),Z2812⟩,⟨⟨Z332,Z4036,Z332,Z332⟩,Z1226,(R u108 (R u106 Z2158 106) 108),(R u57 Z3012 57)⟩,⟨⟨Z559,Z4112,Z559,Z559⟩,(R u85 Z1482 85),Z2399,(R u64 Z3282 64)⟩,⟨Z790,(R u37 (R u1 Z1666 1) 37),Z2646,Z3724⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3958,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1062 85),(R u101 Z1985 101),Z2856⟩,⟨⟨Z429,Z4053,Z429,Z429⟩,Z1313,(R u108 (R u106 Z2251 106) 108),Z3105⟩,⟨⟨Z619,Z4140,Z619,Z619⟩,Z1539,Z2431,Z3390⟩,⟨Z825,(R u106 Z1756 106),Z2667,Z3787⟩⟩,⟨⟨⟨Z159,Z3983,Z159,Z159⟩,Z1129,Z2028,(R Z2911 u128 128)⟩,⟨⟨(R u106 Z489 106),Z4072,(R u106 Z489 106),(R u106 Z489 106)⟩,Z1387,(R u37 Z2291 37),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z709,Z4159,Z709,Z709⟩,Z1572,(R u121 Z2516 121),Z3501⟩,⟨Z926,Z1811,Z2690,Z3875⟩⟩,⟨⟨⟨Z258,Z4019,Z258,Z258⟩,(R u85 Z1170 85),Z2057,(R u121 Z2942 121)⟩,⟨⟨Z522,Z4090,Z522,Z522⟩,(R u28 Z1404 28),(R u106 Z2361 106),(R u64 Z3266 64)⟩,⟨Z759,Z1599,Z2594,Z3652⟩,⟨Z968,(R u108 Z1859 108),Z2770,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3936,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1022,(R u101 Z1935 101),Z2829⟩,⟨⟨Z345,Z4041,Z345,Z345⟩,Z1235,(R Z2192 u44 44),(R u121 Z3026 121)⟩,⟨⟨Z564,Z4128,Z564,Z564⟩,(R u85 Z1493 85),Z2412,Z3319⟩,⟨Z806,(R u101 (R u65 Z1692 65) 101),Z2650,Z3759⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3963,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1995 101),Z2886⟩,⟨⟨(R u65 Z443 65),Z4058,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1337 u92 92) u122 122),(R u108 Z2256 108),(R u121 Z3137 121)⟩,⟨⟨Z647,Z4145,Z647,Z647⟩,Z1543,(R u64 Z2443 64),Z3417⟩,⟨(R u21 (R u1 Z847 1) 21),Z1765,Z2677,Z3818⟩⟩,⟨⟨⟨Z174,Z3993,Z174,Z174⟩,(R u21 Z1142 21),Z2043,(R u57 Z2923 57)⟩,⟨⟨(R u106 Z500 106),Z4076,(R u106 Z500 106),(R u106 Z500 106)⟩,(R Z1391 u92 92),(R u101 Z2310 101),(R u64 Z3220 64)⟩,⟨⟨Z718,Z4163,Z718,Z718⟩,Z1584,Z2563,Z3515⟩,⟨(R Z930 u81 81),Z1815,Z2694,Z3883⟩⟩,⟨⟨⟨Z289,Z4024,Z289,Z289⟩,Z1201,(R u57 Z2076 57),(R u57 Z2947 57)⟩,⟨⟨Z531,Z4097,Z531,Z531⟩,(R u28 Z1408 28),Z2369,(R u64 Z3270 64)⟩,⟨Z774,Z1606,Z2619,Z3658⟩,⟨Z972,(R u37 (R Z1888 u5 5) 37),Z2793,Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3924,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z983 u81 81),(R u101 Z1894 101),Z2798⟩,⟨⟨(R Z297 u69 69),Z4029,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1219,(R u121 Z2102 121),(R u57 Z2955 57)⟩,⟨⟨Z546,Z4102,Z546,Z546⟩,(R u28 Z1413 28),Z2382,(R u64 Z3275 64)⟩,⟨Z779,(R Z1653 u92 92),Z2630,Z3670⟩⟩,⟨⟨⟨Z87,Z3943,Z87,Z87⟩,(R Z1037 u92 92),Z1957,Z2840⟩,⟨⟨Z402,Z4046,Z402,Z402⟩,(R u121 Z1268 121),(R u108 Z2201 108),(R u121 Z3037 121)⟩,⟨⟨(R u108 Z595 108),Z4133,(R u108 Z595 108),(R u108 Z595 108)⟩,Z1529,Z2420,Z3327⟩,⟨Z815,Z1724,Z2656,Z3764⟩⟩,⟨⟨⟨Z139,Z3972,Z139,Z139⟩,(R u85 Z1107 85),(R u101 Z2000 101),Z2897⟩,⟨⟨Z460,Z4064,Z460,Z460⟩,(R u28 Z1343 28),(R u108 (R u106 Z2264 106) 108),Z3158⟩,⟨⟨(R Z668 u69 69),Z4151,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1549,(R u108 Z2468 108),Z3436⟩,⟨Z903,Z1782,Z2682,Z3835⟩⟩,⟨⟨⟨Z181,Z4006,Z181,Z181⟩,(R u85 Z1157 85),Z2049,(R u121 Z2935 121)⟩,⟨⟨(R u106 Z505 106),Z4083,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u28 Z1397 28),Z2329,(R Z3258 u128 128)⟩,⟨Z747,Z1589,Z2583,Z3570⟩,⟨Z945,(R Z1842 u44 44),(R u101 (R u85 Z2736 85) 101),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3928,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u28 Z994 28),(R u101 Z1901 101),Z2804⟩,⟨⟨Z308,Z4033,Z308,Z308⟩,Z1223,(R u106 Z2152 106),(R u57 Z3003 57)⟩,⟨⟨Z555,Z4107,Z555,Z555⟩,(R u85 Z1475 85),Z2389,(R u64 Z3279 64)⟩,⟨Z787,(R (R Z1657 u92 92) u128 128),Z2643,Z3719⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3948,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1041 u92 92),(R u37 Z1969 37),Z2850⟩,⟨⟨Z406,Z4050,Z406,Z406⟩,(R Z1282 u81 81),Z2214,(R u121 Z3041 121)⟩,⟨⟨(R u108 Z604 108),Z4137,(R u108 Z604 108),(R u108 Z604 108)⟩,Z1536,Z2427,Z3339⟩,⟨Z822,(R u106 Z1753 106),Z2663,Z3782⟩⟩,⟨⟨⟨Z154,Z3979,Z154,Z154⟩,(R u85 Z1111 85),Z2018,(R Z2907 u128 128)⟩,⟨⟨Z476,Z4069,Z476,Z476⟩,Z1378,(R u108 Z2269 108),Z3193⟩,⟨⟨Z697,Z4156,Z697,Z697⟩,Z1553,(R Z2485 u128 128),Z3463⟩,⟨Z923,Z1801,Z2686,Z3868⟩⟩,⟨⟨⟨Z187,Z4015,Z187,Z187⟩,(R u85 Z1167 85),Z2054,(R u121 Z2939 121)⟩,⟨⟨Z518,Z4087,Z518,Z518⟩,(R u28 Z1401 28),Z2349,(R Z3262 u128 128)⟩,⟨Z753,Z1596,(R Z2591 u122 122),Z3594⟩,⟨Z957,Z1848,Z2753,Z3904⟩⟩⟩,⟨⟨⟨⟨Z61,Z3933,Z61,Z61⟩,Z1012,Z1931,Z2813⟩,⟨⟨Z333,Z4037,Z333,Z333⟩,Z1227,(R (R u106 Z2168 106) u122 122),(R u57 Z3013 57)⟩,⟨⟨Z560,Z4113,Z560,Z560⟩,(R u85 Z1484 85),Z2400,(R u64 Z3283 64)⟩,⟨Z793,(R u37 (R u1 Z1672 1) 37),Z2647,Z3735⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3959,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1064 85),(R u101 Z1986 101),Z2859⟩,⟨⟨(R u65 Z434 65),Z4055,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1319,(R u108 (R u106 Z2252 106) 108),(R u57 Z3106 57)⟩,⟨⟨Z621,Z4141,Z621,Z621⟩,Z1540,Z2433,Z3401⟩,⟨Z826,Z1757,Z2674,Z3789⟩⟩,⟨⟨⟨Z160,Z3985,Z160,Z160⟩,(R u21 Z1132 21),Z2029,(R u57 Z2917 57)⟩,⟨⟨(R u106 Z492 106),Z4073,(R u106 Z492 106),(R u106 Z492 106)⟩,(R Z1388 u92 92),(R u37 Z2294 37),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z710,Z4160,Z710,Z710⟩,Z1580,(R Z2537 u81 81),Z3505⟩,⟨Z927,Z1812,Z2691,Z3876⟩⟩,⟨⟨⟨Z262,Z4020,Z262,Z262⟩,(R u85 Z1171 85),Z2058,(R u121 Z2943 121)⟩,⟨⟨Z525,Z4092,Z525,Z525⟩,(R u28 Z1405 28),(R u106 Z2362 106),(R u64 Z3267 64)⟩,⟨Z763,Z1600,Z2615,Z3653⟩,⟨Z969,(R u108 Z1861 108),Z2790,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3937,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1025,(R u101 Z1937 101),Z2830⟩,⟨⟨Z346,Z4042,Z346,Z346⟩,(R u57 Z1239 57),(R Z2193 u44 44),(R u121 Z3027 121)⟩,⟨⟨Z565,Z4129,Z565,Z565⟩,Z1496,Z2414,Z3321⟩,⟨Z809,(R u101 (R u65 Z1698 65) 101),Z2651,Z3760⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3964,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1076,(R u101 Z1996 101),Z2888⟩,⟨⟨(R u65 Z446 65),Z4060,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1338 u92 92) u122 122),(R u108 (R u106 Z2260 106) 108),(R u121 Z3138 121)⟩,⟨⟨Z657,Z4146,Z657,Z657⟩,Z1544,(R u64 Z2449 64),Z3424⟩,⟨(R u21 (R u1 Z849 1) 21),Z1770,Z2678,Z3820⟩⟩,⟨⟨⟨Z175,Z3997,Z175,Z175⟩,(R u21 Z1144 21),Z2044,(R u57 Z2924 57)⟩,⟨⟨(R u106 Z501 106),Z4077,(R u106 Z501 106),(R u106 Z501 106)⟩,(R Z1392 u92 92),(R u101 Z2311 101),Z3237⟩,⟨⟨Z719,Z4164,Z719,Z719⟩,Z1585,Z2564,Z3519⟩,⟨(R Z932 u81 81),Z1817,Z2696,Z3885⟩⟩,⟨⟨⟨Z293,Z4025,Z293,Z293⟩,Z1213,(R u57 Z2080 57),(R u57 Z2948 57)⟩,⟨⟨Z532,Z4098,Z532,Z532⟩,(R u28 Z1409 28),(R u106 Z2372 106),(R u64 Z3271 64)⟩,⟨Z775,Z1634,Z2620,Z3660⟩,⟨Z979,(R u101 Z1889 101),Z2794,Z3919⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3925,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z985 u81 81),(R u101 Z1895 101),Z2799⟩,⟨⟨(R Z298 u69 69),Z4030,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1220,(R u121 Z2106 121),Z2999⟩,⟨⟨Z548,Z4104,Z548,Z548⟩,(R u28 Z1414 28),Z2383,(R u64 Z3276 64)⟩,⟨Z781,(R (R Z1654 u92 92) u128 128),Z2639,Z3672⟩⟩,⟨⟨⟨Z88,Z3944,Z88,Z88⟩,Z1038,Z1958,Z2841⟩,⟨⟨Z403,Z4047,Z403,Z403⟩,(R u121 Z1271 121),(R u108 Z2203 108),(R u121 Z3038 121)⟩,⟨⟨Z596,Z4134,Z596,Z596⟩,Z1530,Z2424,Z3328⟩,⟨Z817,Z1728,Z2657,Z3775⟩⟩,⟨⟨⟨Z141,Z3973,Z141,Z141⟩,(R u85 Z1108 85),Z2009,Z2898⟩,⟨⟨Z465,Z4065,Z465,Z465⟩,(R u28 Z1346 28),(R u108 (R u106 Z2265 106) 108),(R u64 Z3172 64)⟩,⟨⟨(R Z669 u69 69),Z4152,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1550,Z2470,Z3437⟩,⟨Z920,Z1785,Z2683,Z3854⟩⟩,⟨⟨⟨Z183,Z4009,Z183,Z183⟩,(R u85 Z1158 85),Z2051,(R u121 Z2936 121)⟩,⟨⟨Z506,Z4084,Z506,Z506⟩,(R u28 Z1398 28),Z2339,(R Z3259 u128 128)⟩,⟨Z749,Z1591,Z2586,Z3577⟩,⟨Z946,(R Z1843 u44 44),(R u101 (R u85 Z2742 85) 101),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3930,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u28 Z1000 28),(R u101 (R Z1904 u69 69) 101),Z2806⟩,⟨⟨Z309,Z4034,Z309,Z309⟩,Z1224,(R u108 (R u106 Z2154 106) 108),(R u57 Z3010 57)⟩,⟨⟨Z557,Z4110,Z557,Z557⟩,(R u85 Z1478 85),Z2392,(R u64 Z3280 64)⟩,⟨Z788,(R (R Z1658 u92 92) u128 128),Z2644,Z3721⟩⟩,⟨⟨⟨Z113,Z3952,Z113,Z113⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1972 37),Z2852⟩,⟨⟨(R u1 Z408 1),Z4051,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1288,Z2222,Z3052⟩,⟨⟨(R u108 Z609 108),Z4138,(R u108 Z609 108),(R u108 Z609 108)⟩,Z1537,Z2428,Z3347⟩,⟨Z823,Z1754,Z2664,Z3784⟩⟩,⟨⟨⟨Z156,Z3980,Z156,Z156⟩,(R u85 Z1112 85),Z2022,(R Z2909 u128 128)⟩,⟨⟨(R Z484 u42 42),Z4070,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1381,(R u108 Z2274 108),Z3204⟩,⟨⟨Z700,Z4157,Z700,Z700⟩,Z1559,Z2488,Z3467⟩,⟨Z924,Z1808,Z2688,Z3873⟩⟩,⟨⟨⟨Z189,Z4017,Z189,Z189⟩,(R u85 Z1168 85),Z2055,(R u121 Z2940 121)⟩,⟨⟨Z519,Z4088,Z519,Z519⟩,(R u28 Z1402 28),(R u106 Z2356 106),Z3263⟩,⟨Z755,Z1597,(R Z2592 u122 122),Z3613⟩,⟨Z962,Z1854,Z2764,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3934,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1016,(R u101 Z1933 101),Z2823⟩,⟨⟨Z334,Z4038,Z334,Z334⟩,Z1228,Z2170,(R u57 Z3014 57)⟩,⟨⟨Z561,Z4124,Z561,Z561⟩,(R u85 Z1488 85),Z2401,(R u64 Z3284 64)⟩,⟨Z795,(R u37 (R u1 Z1677 1) 37),Z2648,Z3756⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3960,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1066 85),(R u101 Z1987 101),(R u64 Z2861 64)⟩,⟨⟨(R u65 Z440 65),Z4056,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1331,(R u108 (R u106 Z2253 106) 108),(R u57 Z3111 57)⟩,⟨⟨Z622,Z4143,Z622,Z622⟩,Z1541,Z2434,Z3408⟩,⟨(R u21 (R u1 Z836 1) 21),(R u106 Z1758 106),Z2675,Z3791⟩⟩,⟨⟨⟨Z161,Z3987,Z161,Z161⟩,(R u21 Z1133 21),Z2030,(R u57 Z2919 57)⟩,⟨⟨(R u106 Z495 106),Z4074,(R u106 Z495 106),(R u106 Z495 106)⟩,(R Z1389 u92 92),Z2299,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z712,Z4161,Z712,Z712⟩,Z1582,Z2541,Z3508⟩,⟨Z928,Z1813,Z2692,Z3880⟩⟩,⟨⟨⟨Z264,Z4021,Z264,Z264⟩,Z1180,Z2059,(R u121 Z2944 121)⟩,⟨⟨Z528,Z4095,Z528,Z528⟩,(R u28 Z1406 28),(R u106 Z2366 106),(R u64 Z3268 64)⟩,⟨Z768,Z1603,Z2616,Z3654⟩,⟨Z970,(R u108 Z1862 108),Z2791,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3938,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1028,(R u101 Z1939 101),Z2837⟩,⟨⟨(R Z352 u69 69),Z4043,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u57 Z1245 57),(R Z2194 u44 44),(R u121 Z3028 121)⟩,⟨⟨(R u28 Z573 28),Z4130,(R u28 Z573 28),(R u28 Z573 28)⟩,Z1500,Z2416,Z3322⟩,⟨Z811,(R u101 (R u65 Z1703 65) 101),Z2653,Z3761⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3965,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1103 85),(R u101 Z1997 101),Z2889⟩,⟨⟨(R u65 Z447 65),Z4061,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1339 u122 122),(R u108 (R u106 Z2261 106) 108),(R u121 Z3143 121)⟩,⟨⟨Z660,Z4147,Z660,Z660⟩,Z1545,(R Z2457 u44 44),Z3432⟩,⟨Z883,Z1771,Z2679,Z3821⟩⟩,⟨⟨⟨Z177,Z3999,Z177,Z177⟩,(R u21 Z1145 21),Z2045,(R u57 Z2926 57)⟩,⟨⟨Z502,Z4078,Z502,Z502⟩,Z1393,(R u101 Z2316 101),Z3251⟩,⟨⟨Z720,Z4165,Z720,Z720⟩,Z1586,Z2565,Z3521⟩,⟨(R Z933 u81 81),Z1818,Z2697,Z3886⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4026,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1215,(R u121 (R u106 Z2093 106) 121),(R u57 Z2950 57)⟩,⟨⟨Z533,Z4099,Z533,Z533⟩,(R u28 Z1410 28),(R u106 Z2373 106),(R u64 Z3272 64)⟩,⟨Z776,Z1635,Z2626,Z3663⟩,⟨Z980,(R u101 Z1890 101),Z2795,Z3920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3926,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z988 u81 81),(R u101 Z1896 101),Z2802⟩,⟨⟨Z300,Z4031,Z300,Z300⟩,Z1221,(R u108 (R u106 Z2144 106) 108),(R u57 Z3001 57)⟩,⟨⟨Z550,Z4105,Z550,Z550⟩,(R u28 Z1416 28),Z2387,(R u64 Z3277 64)⟩,⟨Z784,(R (R Z1655 u92 92) u128 128),Z2641,Z3716⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3945,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1039 u92 92),(R u37 Z1959 37),Z2842⟩,⟨⟨Z404,Z4048,Z404,Z404⟩,(R u121 Z1274 121),(R u108 Z2205 108),(R u121 Z3039 121)⟩,⟨⟨(R u108 Z598 108),Z4135,(R u108 Z598 108),(R u108 Z598 108)⟩,Z1532,Z2425,Z3329⟩,⟨Z819,Z1750,Z2659,Z3776⟩⟩,⟨⟨⟨Z148,Z3977,Z148,Z148⟩,(R u85 Z1109 85),Z2011,Z2901⟩,⟨⟨Z470,Z4066,Z470,Z470⟩,(R u28 Z1349 28),(R u108 Z2266 108),Z3183⟩,⟨⟨Z671,Z4153,Z671,Z671⟩,Z1551,(R u108 Z2474 108),Z3439⟩,⟨Z921,Z1797,Z2684,Z3861⟩⟩,⟨⟨⟨Z184,Z4011,Z184,Z184⟩,(R u85 Z1159 85),Z2052,(R u121 Z2937 121)⟩,⟨⟨Z512,Z4085,Z512,Z512⟩,(R u28 Z1399 28),Z2344,(R Z3260 u128 128)⟩,⟨Z751,Z1592,(R Z2588 u122 122),Z3579⟩,⟨Z954,(R Z1844 u44 44),(R u101 (R u85 Z2745 85) 101),Z3902⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3931,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u28 Z1006 28),Z1905,Z2811⟩,⟨⟨(R Z323 u5 5),Z4035,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1225,(R u108 (R u106 Z2156 106) 108),(R u57 Z3011 57)⟩,⟨⟨Z558,Z4111,Z558,Z558⟩,(R u85 Z1481 85),Z2395,(R u64 Z3281 64)⟩,⟨Z789,Z1659,Z2645,Z3722⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3957,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1060 85),(R u37 Z1974 37),Z2855⟩,⟨⟨(R u1 Z411 1),Z4052,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u28 Z1302 28),(R u108 (R u106 Z2250 106) 108),(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨⟨(R Z612 u92 92),Z4139,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1538,Z2430,Z3388⟩,⟨Z824,(R u106 Z1755 106),Z2666,Z3786⟩⟩,⟨⟨⟨Z158,Z3981,Z158,Z158⟩,Z1128,Z2024,(R Z2910 u128 128)⟩,⟨⟨Z488,Z4071,Z488,Z488⟩,Z1384,(R u37 Z2285 37),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z701,Z4158,Z701,Z701⟩,Z1563,(R u57 Z2490 57),Z3500⟩,⟨Z925,Z1810,Z2689,Z3874⟩⟩,⟨⟨⟨Z247,Z4018,Z247,Z247⟩,(R u85 Z1169 85),Z2056,(R u121 Z2941 121)⟩,⟨⟨Z521,Z4089,Z521,Z521⟩,(R u28 Z1403 28),Z2358,(R u64 Z3265 64)⟩,⟨Z757,Z1598,(R Z2593 u122 122),Z3620⟩,⟨Z967,(R u108 Z1855 108),Z2765,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3935,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1019,(R u101 Z1934 101),Z2824⟩,⟨⟨Z336,Z4040,Z336,Z336⟩,Z1231,(R Z2191 u44 44),(R u57 Z3015 57)⟩,⟨⟨Z563,Z4126,Z563,Z563⟩,(R u85 Z1490 85),Z2411,(R u64 Z3288 64)⟩,⟨Z796,(R u37 (R u1 Z1678 1) 37),Z2649,Z3758⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3961,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1068 85),(R u101 Z1988 101),(R u64 Z2867 64)⟩,⟨⟨(R u65 Z441 65),Z4057,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1336 u92 92) u122 122),(R u108 Z2255 108),(R u121 Z3132 121)⟩,⟨⟨Z645,Z4144,Z645,Z645⟩,Z1542,Z2435,Z3410⟩,⟨(R u21 (R u1 Z842 1) 21),Z1761,Z2676,Z3792⟩⟩,⟨⟨⟨Z173,Z3990,Z173,Z173⟩,(R u21 Z1140 21),Z2031,(R u57 Z2921 57)⟩,⟨⟨Z499,Z4075,Z499,Z499⟩,(R Z1390 u92 92),(R u101 Z2304 101),Z3211⟩,⟨⟨Z713,Z4162,Z713,Z713⟩,Z1583,Z2562,Z3514⟩,⟨Z929,Z1814,Z2693,Z3881⟩⟩,⟨⟨⟨Z286,Z4022,Z286,Z286⟩,Z1182,Z2064,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z530,Z4096,Z530,Z530⟩,(R u28 Z1407 28),(R u106 Z2367 106),(R u64 Z3269 64)⟩,⟨Z773,Z1605,Z2618,Z3656⟩,⟨Z971,Z1867,Z2792,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3939,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1031,(R u101 Z1940 101),Z2838⟩,⟨⟨Z353,Z4044,Z353,Z353⟩,(R u57 Z1251 57),(R Z2195 u44 44),(R u121 Z3029 121)⟩,⟨⟨(R u28 Z579 28),Z4131,(R u28 Z579 28),(R u28 Z579 28)⟩,Z1519,Z2417,Z3323⟩,⟨Z812,(R u101 (R u65 Z1704 65) 101),Z2654,Z3762⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3966,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1104 85),(R u101 Z1998 101),Z2891⟩,⟨⟨Z455,Z4062,Z455,Z455⟩,(R (R Z1340 u92 92) u122 122),(R u108 (R u106 Z2262 106) 108),(R u121 Z3144 121)⟩,⟨⟨(R Z665 u69 69),Z4148,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1546,(R u108 Z2462 108),Z3433⟩,⟨Z898,Z1773,Z2680,Z3823⟩⟩,⟨⟨⟨Z179,Z4001,Z179,Z179⟩,Z1154,Z2046,(R u57 Z2928 57)⟩,⟨⟨(R u106 Z503 106),Z4079,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u28 Z1395 28),(R u101 Z2322 101),Z3252⟩,⟨⟨Z724,Z4166,Z724,Z724⟩,Z1587,Z2579,Z3524⟩,⟨(R Z934 u81 81),Z1831,Z2698,Z3887⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4027,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1216,(R u121 (R u106 Z2096 106) 121),(R u57 Z2951 57)⟩,⟨⟨Z541,Z4100,Z541,Z541⟩,(R u28 Z1411 28),(R u106 Z2374 106),(R u64 Z3273 64)⟩,⟨Z777,Z1640,Z2627,Z3665⟩,⟨Z981,(R u101 Z1891 101),Z2796,Z3922⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
