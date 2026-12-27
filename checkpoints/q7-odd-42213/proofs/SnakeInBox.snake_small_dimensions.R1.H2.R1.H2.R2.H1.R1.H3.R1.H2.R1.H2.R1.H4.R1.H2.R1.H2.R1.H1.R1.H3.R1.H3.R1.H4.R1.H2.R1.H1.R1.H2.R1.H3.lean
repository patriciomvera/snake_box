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
private def s1885780 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 140200551833759) (lf 7986798679) (lf 2031736)) (node (lf 47832447000599) (lf 16040714439) (lf 3514795) (lf 47832447000599)) (node (lf 56628540153895) (lf 139103053652125) (lf 3244351) (lf 56628540153895)) (node (lf 135252682408119) (lf 132506789404873) (lf 3252619) (lf 135252682408119))) (node (node (lf 40133852209159) (lf 15369576645) (lf 8255135803) (lf 131953475846196)) (node (lf 50029859676187) (lf 132505178579089) (lf 3211543) (lf 50029859676187)) (node (lf 1044936280432255112) (lf 140202699579551) (lf 3162443) (lf 1044936280432255112)) (node (lf 35737953443865) (lf 138554371768524) (lf 86871082516496) (lf 35737953443865))) (node (node (lf 9961593105863934074886) (lf 12101532526851584983048) (lf 1148555359906676926) (lf 126457259802696)) (node (lf 86440483642843358226989070) (lf 12618104422856248672278) (lf 3211559) (lf 86440483642843358226989070)) (node (lf 7449468967) (lf 107598678076773038304280612) (lf 3211615) (lf 7449468967)) (node (lf 9150449853405433495704) (lf 1085498367650955440) (lf 86871887822876) (lf 9150449853405433495704))) (node (node (lf 29138736029701) (lf 7315628109) (lf 8121098305) (lf 139653412798566)) (node (lf 106113677910173) (lf 8255168603) (lf 3326257) (lf 106113677910173)) (node (lf 93089501971846011145191444) (lf 66527500755045) (lf 3359079) (lf 93089501971846011145191444)) (node (lf 105565801316508) (lf 2056439) (lf 117658348077086) (lf 105565801316508)))) (node (node (node (lf 2483200005) (lf 106115557105825) (lf 16712130791) (lf 105564391079976)) (node (lf 84023517546408279781031942) (lf 1712209) (lf 3178765) (lf 84023517546408279781031942)) (node (lf 10847144912193109417990) (lf 53332690001951) (lf 3178821) (lf 10847144912193109417990)) (node (lf 1515577) (lf 132506789388489) (lf 3449251) (lf 1515577))) (node (node (lf 40133852274697) (lf 47834058006599) (lf 2072701) (lf 109963377180726)) (node (lf 10404369013426501148690) (lf 6107619411) (lf 3408153) (lf 10404369013426501148690)) (node (lf 163831125229612) (lf 6510338141) (lf 3293515) (lf 163831125229612)) (node (lf 136901614297269) (lf 13503521126143398363182) (lf 85772107743256) (lf 136901614297269))) (node (node (lf 82209907356971112272592904) (lf 745549) (lf 8523817073) (lf 139652339056726)) (node (lf 86441664369572614550765582) (lf 1761481) (lf 3457321) (lf 86441664369572614550765582)) (node (lf 26941189333009) (lf 15839592677) (lf 3342687) (lf 26941189333009)) (node (lf 1548349) (lf 958515) (lf 105563585773596) (lf 1548349))) (node (node (lf 12147957909) (lf 13758931085) (lf 14167666970339222224960) (lf 139654889193596)) (node (lf 123705863938193) (lf 1810525) (lf 3506485) (lf 123705863938193)) (node (lf 93091568025198314593222676) (lf 66527500755017) (lf 3195245) (lf 93091568025198314593222676)) (node (lf 34638576148511) (lf 8389599349) (lf 138549069316126) (lf 34638576148511)))) (node (node (node (lf 4764803079) (lf 869299194036617376) (lf 17114783927) (lf 125355600674856)) (node (lf 13745439023113) (lf 62128917192777) (lf 3211535) (lf 13745439023113)) (node (lf 26940786663433) (lf 52232909938719) (lf 3342661) (lf 26940786663433)) (node (lf 35737953558553) (lf 132506789159081) (lf 3187075) (lf 35737953558553))) (node (node (lf 109962438312073) (lf 56630687883271) (lf 139104999932092) (lf 138550679928886)) (node (lf 85837127663781805736280076) (lf 1794259) (lf 3522841) (lf 85837127663781805736280076)) (node (lf 7315267629) (lf 6510321697) (lf 3244369) (lf 7315267629)) (node (lf 136901614297257) (lf 140203907735759) (lf 98966247473176) (lf 136901614297257))) (node (node (lf 1812111379) (lf 1794253) (lf 8523751489) (lf 136354475212896)) (node (lf 53328528793629) (lf 2040033) (lf 3244331) (lf 53328528793629)) (node (lf 132503030800529) (lf 108203214782563847118798886) (lf 3490145) (lf 132503030800529)) (node (lf 68723570810925) (lf 974899) (lf 131951865233436) (lf 68723570810925))) (node (node (lf 17044108140563) (lf 7449747535) (lf 3227907) (lf 17044108140563)) (node (lf 55528357437477) (lf 123709890977949) (lf 3473719) (lf 55528357437477)) (node (lf 12617949332) (lf 66527500738633) (lf 3162479) (lf 12617949332)) (node (lf 69823216672799) (lf 8389566517) (lf 1490998) (lf 69823216672799)))) (node (node (node (lf 4765048839) (lf 55530236715013) (lf 2039929) (lf 139649252048936)) (node (lf 10330428900450345582600) (lf 132505178595529) (lf 3457297) (lf 10330428900450345582600)) (node (lf 89464347826477860678582280) (lf 140202833862863) (lf 3342663) (lf 89464347826477860678582280)) (node (lf 66524279136281) (lf 139104396091621) (lf 3383707) (lf 66524279136281))) (node (node (lf 112710479126669) (lf 117661570236615) (lf 115457101795695841518534718) (lf 131954281152576)) (node (lf 8117414157133615890572) (lf 120960373522580) (lf 3490079) (lf 8117414157133615890572)) (node (lf 4228259887) (lf 6913040483) (lf 3539287) (lf 4228259887)) (node (lf 136901614280873) (lf 132507192107241) (lf 126454038577176) (lf 136901614280873))) (node (node (lf 15944596496403) (lf 7315529805) (lf 8389599297) (lf 139653278580836)) (node (lf 35736342732825) (lf 2039961) (lf 3178801) (lf 35736342732825)) (node (lf 3557187603) (lf 135255904026855) (lf 3391845) (lf 3557187603)) (node (lf 106115557138589) (lf 811091) (lf 92369580261406) (lf 106115557138589))) (node (node (lf 30238650343447) (lf 5302181903) (lf 3293443) (lf 30238650343447)) (node (lf 55528894275589) (lf 16980386013) (lf 3506491) (lf 55528894275589)) (node (lf 93696104730989123407855654) (lf 66528037642281) (lf 3285391) (lf 93696104730989123407855654)) (node (lf 96114251527134608588390430) (lf 8121147479) (lf 1835104) (lf 96114251527134608588390430))))) (node (node (node (node (lf 1409359877) (lf 105565935550622) (lf 7986798647) (lf 2064508)) (node (lf 47832446984211) (lf 16040845519) (lf 3547567) (lf 47832446984211)) (node (lf 56628540137479) (lf 1826911) (lf 3277119) (lf 56628540137479)) (node (lf 1107989974287310998) (lf 132506789404841) (lf 3375481) (lf 1107989974287310998))) (node (node (lf 22541666164741) (lf 15369609413) (lf 17114833147) (lf 136351522422836)) (node (lf 32437673615379) (lf 132506252353737) (lf 3227927) (lf 32437673615379)) (node (lf 385069) (lf 140202699514015) (lf 3195211) (lf 385069)) (node (lf 66524816023577) (lf 1957999) (lf 1179664) (lf 66524816023577))) (node (node (lf 9961593105864873598982) (lf 12101532530700077023240) (lf 1148553160883421374) (lf 131954818023496)) (node (lf 86441664234464075638292494) (lf 12618104419007622332438) (lf 3309863) (lf 86441664234464075638292494)) (node (lf 7449600047) (lf 107598678058756990325784612) (lf 3244383) (lf 7449600047)) (node (lf 4228358203) (lf 1085497268139327664) (lf 1277980) (lf 4228358203))) (node (node (lf 29139004465157) (lf 14027432133) (lf 8120967233) (lf 138554572243056)) (node (lf 123705863954577) (lf 6376087579) (lf 3375413) (lf 123705863954577)) (node (lf 93091568025198314593337380) (lf 57731273498697) (lf 3457383) (lf 93091568025198314593337380)) (node (lf 138551351550108) (lf 2023635) (lf 125354929586206) (lf 138551351550108)))) (node (node (node (lf 4630683653) (lf 7121298999747529801888) (lf 16712130743) (lf 109962437656616)) (node (lf 118209782210711) (lf 53331750412361) (lf 3244301) (lf 118209782210711)) (node (lf 1384489) (lf 53332689936415) (lf 3195205) (lf 1384489)) (node (lf 31339772813353) (lf 132506789388457) (lf 3473785) (lf 31339772813353))) (node (node (lf 40134926016521) (lf 56630151028807) (lf 114852565098911132447113276) (lf 125356540198966)) (node (lf 120407194837147) (lf 5839151123) (lf 3424537) (lf 120407194837147)) (node (lf 3288703013) (lf 6510338129) (lf 3342667) (lf 3288703013)) (node (lf 106115288719529) (lf 13503584177088541343790) (lf 86871619387416) (lf 106115288719529))) (node (node (lf 7674638256168252850312) (lf 745551) (lf 8523817057) (lf 125359358771296)) (node (lf 105014166282383) (lf 2040023) (lf 3522857) (lf 105014166282383)) (node (lf 26941055115281) (lf 15571132612) (lf 3375457) (lf 26941055115281)) (node (lf 33539064504349) (lf 1007735) (lf 109961632350236) (lf 33539064504349))) (node (node (lf 12147990677) (lf 15906480269) (lf 3162371) (lf 12147990677)) (node (lf 123708011454621) (lf 53332555816989) (lf 3522869) (lf 123708011454621)) (node (lf 12617973941) (lf 66527500754985) (lf 3244397) (lf 12617973941)) (node (lf 69823216705591) (lf 8121131109) (lf 139648580960286) (lf 69823216705591)))) (node (node (node (lf 4764852231) (lf 869298094524989600) (lf 16577781975) (lf 126455112319016)) (node (lf 10330428900450345598996) (lf 53331750363153) (lf 3244303) (lf 10330428900450345598996)) (node (lf 26940786647049) (lf 69825364418591) (lf 3162439) (lf 26940786647049)) (node (lf 66524816023607) (lf 1941613) (lf 3219847) (lf 66524816023607))) (node (node (lf 42333143965709) (lf 12027664488512367419398) (lf 139104060407996) (lf 139650191573046)) (node (lf 85837127663781805736230924) (lf 1810643) (lf 3244315) (lf 85837127663781805736230924)) (node (lf 7315365933) (lf 12986944728738600452128) (lf 3359063) (lf 7315365933)) (node (lf 106115288703145) (lf 140203773452495) (lf 100065759117336) (lf 106115288703145))) (node (node (lf 5570207763) (lf 1794255) (lf 8523620417) (lf 139653010145376)) (node (lf 18144022437905) (lf 1843353) (lf 3260715) (lf 18144022437905)) (node (lf 132504104607889) (lf 108203214755541699262988326) (lf 3514795) (lf 132504104607889)) (node (lf 68723570810909) (lf 1007715) (lf 138548935098396) (lf 68723570810909))) (node (node (lf 30238247673875) (lf 5436465167) (lf 3252619) (lf 30238247673875)) (node (lf 29139809902597) (lf 16980353243) (lf 3506487) (lf 29139809902597)) (node (lf 103366442524820) (lf 66527500738601) (lf 3211631) (lf 103366442524820)) (node (lf 96114251527134608856891438) (lf 7852564533) (lf 1572928) (lf 96114251527134608856891438)))) (node (node (node (lf 79187223900077411688054791) (lf 55530505150469) (lf 13872496543863466164280) (lf 105565196386356)) (node (lf 10268893333) (lf 132506252353743) (lf 3522833) (lf 10268893333)) (node (lf 89464347826477860678565896) (lf 123710025097375) (lf 3408201) (lf 89464347826477860678565896)) (node (lf 31339638497305) (lf 139104396091597) (lf 3539327) (lf 31339638497305))) (node (node (lf 13691388045) (lf 126458200129735) (lf 1148555360443678942) (lf 138551351017536)) (node (lf 1302559) (lf 1761367) (lf 3522847) (lf 1302559)) (node (lf 3288719375) (lf 1876069) (lf 3359067) (lf 3288719375)) (node (lf 106115288604825) (lf 132507057856721) (lf 131951596797976) (lf 106115288604825))) (node (node (lf 29138736029715) (lf 5436448781) (lf 8389533793) (lf 131956831289446)) (node (lf 53328528777241) (lf 1117015867253129368) (lf 3211569) (lf 53328528777241)) (node (lf 3959873587) (lf 135255501365446) (lf 3457381) (lf 3959873587)) (node (lf 139101174472885) (lf 811059) (lf 100066161770526) (lf 139101174472885))) (node (node (lf 47830836387863) (lf 7449862223) (lf 3326211) (lf 47830836387863)) (node (lf 10773348923201055662084) (lf 15101304989) (lf 3244349) (lf 10773348923201055662084)) (node (lf 93696104730989123407855638) (lf 66527500509225) (lf 3342703) (lf 93696104730989123407855638)) (node (lf 106115691372703) (lf 8121147447) (lf 1867876) (lf 106115691372703))))) (node (node (node (node (lf 4630585349) (lf 1581121) (lf 7986667575) (lf 2080894)) (node (lf 47832447049751) (lf 16040714383) (lf 3358983) (lf 47832447049751)) (node (lf 10846928735012546469894) (lf 53332690034719) (lf 3350935) (lf 10846928735012546469894)) (node (lf 135252279746710) (lf 136904835915945) (lf 3408249) (lf 135252279746710))) (node (node (lf 40133852209157) (lf 125358017413317) (lf 16980599003) (lf 139650057355316)) (node (lf 50031738740763) (lf 132506252353681) (lf 3277079) (lf 50031738740763)) (node (lf 483373) (lf 8265145767599913156766) (lf 3244363) (lf 483373)) (node (lf 66524279021593) (lf 69826438291535) (lf 109960827043856) (lf 66524279021593))) (node (node (lf 13825720463) (lf 12101532530700077006856) (lf 8523849849) (lf 138551887888456)) (node (lf 86441664369572614550798358) (lf 12618104422856248573974) (lf 3375401) (lf 86441664369572614550798358)) (node (lf 7449468943) (lf 107598678076773038304034852) (lf 3277151) (lf 7449468943)) (node (lf 4228341787) (lf 974965) (lf 92369446043676) (lf 4228341787))) (node (node (lf 10182836931262867980292) (lf 14832738501) (lf 7584096321) (lf 139654083887216)) (node (lf 123708011454623) (lf 104576584825608357357961242) (lf 3391797) (lf 123708011454623)) (node (lf 93091568025198314593337364) (lf 57731273498665) (lf 3539303) (lf 93091568025198314593337364)) (node (lf 1564735) (lf 2056403) (lf 126454441230366) (lf 1564735)))) (node (node (node (lf 4630814725) (lf 869299194305118384) (lf 17114783975) (lf 117659019165736)) (node (lf 117658348617879) (lf 53331750412305) (lf 3326221) (lf 117658348617879)) (node (lf 26940786663461) (lf 69825498701855) (lf 3227973) (lf 26940786663461)) (node (lf 31339772813337) (lf 136904835899561) (lf 3506553) (lf 31339772813337))) (node (node (lf 40134926082057) (lf 56630687899719) (lf 139105000063196) (lf 126456051843126)) (node (lf 33537050976269) (lf 6107586579) (lf 3473689) (lf 33537050976269)) (node (lf 4094042157) (lf 6510338081) (lf 3178833) (lf 4094042157)) (node (lf 106115288719513) (lf 140203907735783) (lf 1245208) (lf 106115288719513))) (node (node (lf 7674638256168252833928) (lf 181425459019852) (lf 8523817025) (lf 126458870415456)) (node (lf 1318945) (lf 1761433) (lf 3162411) (lf 1318945)) (node (lf 91882494649641645491191824) (lf 15839568068) (lf 3408225) (lf 91882494649641645491191824)) (node (lf 68723570860085) (lf 974947) (lf 125354795368476) (lf 68723570860085))) (node (node (lf 98966516727957) (lf 5436465223) (lf 3187075) (lf 98966516727957)) (node (lf 123708011454609) (lf 53332555702301) (lf 3359031) (lf 123708011454609)) (node (lf 103366442524820) (lf 57731273269289) (lf 3309933) (lf 103366442524820)) (node (lf 34638307647519) (lf 8121131061) (lf 1376296) (lf 34638307647519)))) (node (node (node (lf 2617434119) (lf 1613893) (lf 16577781943) (lf 131952670539816)) (node (lf 10330428896601853558792) (lf 101553901283135817486237712) (lf 3260687) (lf 10330428896601853558792)) (node (lf 89464347826477860678582308) (lf 105785658223678075989245982) (lf 3211591) (lf 89464347826477860678582308)) (node (lf 31339772715033) (lf 68726792429645) (lf 3391869) (lf 31339772715033))) (node (node (lf 9887797121270329483268) (lf 12027736550504854511622) (lf 2089087) (lf 109964048269376)) (node (lf 103914386186389) (lf 1810629) (lf 3522845) (lf 103914386186389)) (node (lf 7315234829) (lf 15101304993) (lf 3473751) (lf 7315234829)) (node (lf 106115288703129) (lf 139654017630414) (lf 105563317338136) (lf 106115288703129))) (node (node (lf 82814444134824463330082835) (lf 14631420108) (lf 8389599345) (lf 126459138850916)) (node (lf 53328528793625) (lf 2040009) (lf 3309867) (lf 53328528793625)) (node (lf 3691421747) (lf 108203214782563847118569510) (lf 3539297) (lf 3691421747)) (node (lf 95509714830349899919687724) (lf 1007699) (lf 139648446742556) (lf 95509714830349899919687724))) (node (node (lf 47830433718291) (lf 6375989319) (lf 3260675) (lf 47830433718291)) (node (lf 55528894308389) (lf 14832853149) (lf 3522871) (lf 55528894308389)) (node (lf 1499191) (lf 57731139051561) (lf 3244399) (lf 1499191)) (node (lf 96114251527134608856891422) (lf 2023543) (lf 1638472) (lf 96114251527134608856891422)))) (node (node (node (lf 1122313) (lf 1459208065542299652) (lf 16712016057) (lf 123157382692916)) (node (lf 17044376608787) (lf 132505178595473) (lf 3391763) (lf 17044376608787)) (node (lf 127555698294953) (lf 140202833862815) (lf 3457353) (lf 127555698294953)) (node (lf 66524279119913) (lf 139104127590605) (lf 3211649) (lf 66524279119913))) (node (node (lf 17043571204103) (lf 1646665) (lf 1148555360443678910) (lf 139650862661696)) (node (lf 34636696870935) (lf 12618104422856248672326) (lf 3178789) (lf 34636696870935)) (node (lf 7449485359) (lf 59930162274341) (lf 3539291) (lf 7449485359)) (node (lf 136902151184553) (lf 1085498367919587536) (lf 136349643374616) (lf 136902151184553))) (node (node (lf 15944596496389) (lf 6241755205) (lf 8389402689) (lf 136354877866086)) (node (lf 53328528744465) (lf 6241869851) (lf 3244337) (lf 53328528744465)) (node (lf 3691405331) (lf 135255904018630) (lf 3506533) (lf 3691405331)) (node (lf 139101174472861) (lf 679987) (lf 105563719991326) (lf 139101174472861))) (node (node (lf 30238247673863) (lf 6375989263) (lf 3350935) (lf 30238247673863)) (node (lf 30239724216359) (lf 16980353229) (lf 3326269) (lf 30239724216359)) (node (lf 93696104703966975552176150) (lf 132506789404901) (lf 3482023) (lf 93696104703966975552176150)) (node (lf 140200686117047) (lf 8523800663) (lf 1884262) (lf 140200686117047))))) (node (node (node (node (lf 1409392645) (lf 106115557171377) (lf 17114800375) (lf 100066832859176)) (node (lf 47832446984199) (lf 8781650092566125265038) (lf 3383707) (lf 47832446984199)) (node (lf 10847144907794660253702) (lf 69825498701911) (lf 3547567) (lf 10847144907794660253702)) (node (lf 135252682399894) (lf 136905372803301) (lf 3424633) (lf 135252682399894))) (node (node (lf 22541666230281) (lf 1630279) (lf 17114816731) (lf 105565330604086)) (node (lf 10404369013426366930962) (lf 1728595) (lf 3375385) (lf 10404369013426366930962)) (node (lf 483375) (lf 1843297) (lf 3260747) (lf 483375)) (node (lf 106115288719541) (lf 69826438291503) (lf 139647641436176) (lf 106115288719541))) (node (node (lf 44533509398543) (lf 647245) (lf 8523849825) (lf 139651399532616)) (node (lf 86441664369572614550798350) (lf 1843415) (lf 3408169) (lf 86441664369572614550798350)) (node (lf 1450033) (lf 129757943210180) (lf 3318163) (lf 1450033)) (node (lf 94905178124558541550665754) (lf 958547) (lf 100066027552796) (lf 94905178124558541550665754))) (node (node (lf 10537345173) (lf 15906480325) (lf 14167666970339759226944) (lf 139654620758136)) (node (lf 106113677893777) (lf 9224371956933029675162) (lf 3473717) (lf 106113677893777)) (node (lf 93091568007182266614972436) (lf 66528037642343) (lf 3178861) (lf 93091568007182266614972436)) (node (lf 35738356211759) (lf 16779231442) (lf 131951999451166) (lf 35738356211759)))) (node (node (node (lf 2617319431) (lf 869299194305052832) (lf 17114783959) (lf 123156577386536)) (node (lf 1253401) (lf 53331750395977) (lf 3162383) (lf 1253401)) (node (lf 22542605918217) (lf 69825364451415) (lf 3293509) (lf 22542605918217)) (node (lf 66524279136309) (lf 136905372803241) (lf 3539321) (lf 66524279136309))) (node (node (lf 109961364504713) (lf 47833655336967) (lf 139105000063164) (lf 131953610063926)) (node (lf 85837127537679366701088780) (lf 1761491) (lf 3490073) (lf 85837127537679366701088780)) (node (lf 3288702989) (lf 6510321745) (lf 3211601) (lf 3288702989)) (node (lf 136902151184567) (lf 132507192058063) (lf 92369177608216) (lf 136902151184567))) (node (node (lf 1543675923) (lf 1695949) (lf 8523751521) (lf 131956428636256)) (node (lf 18144022470681) (lf 1843401) (lf 3195179) (lf 18144022470681)) (node (lf 132504104607913) (lf 108203214782563847118798918) (lf 3440993) (lf 132504104607913)) (node (lf 33538661785629) (lf 974931) (lf 126454307012636) (lf 33538661785629))) (node (node (lf 1237015) (lf 6376005711) (lf 3195139) (lf 1237015)) (node (lf 29140078370853) (lf 15101305051) (lf 3408183) (lf 29140078370853)) (node (lf 12349513876) (lf 66528037642341) (lf 3342701) (lf 12349513876)) (node (lf 69823216672815) (lf 8389566565) (lf 1474612) (lf 69823216672815)))) (node (node (node (lf 4764917767) (lf 55530505183301) (lf 16577650871) (lf 138549740404776)) (node (lf 10330428900450345598984) (lf 101553901350691461298487312) (lf 3326223) (lf 10330428900450345598984)) (node (lf 89464347826474012186542088) (lf 140202833862875) (lf 3260743) (lf 89464347826474012186542088)) (node (lf 66524279136297) (lf 13429788193594314162220) (lf 3416479) (lf 66524279136297))) (node (node (lf 9887797121271134789636) (lf 127008023060679) (lf 69826438225983) (lf 126456722931776)) (node (lf 8117288054694580748428) (lf 1810581) (lf 3359007) (lf 8117288054694580748428)) (node (lf 3288719399) (lf 1013431976714698912) (lf 3490135) (lf 3288719399)) (node (lf 136902151184565) (lf 1974385) (lf 125354526933016) (lf 136902151184565))) (node (node (lf 1220629) (lf 5436448837) (lf 8389599329) (lf 131956697071716)) (node (lf 18143888220177) (lf 1646745) (lf 3326251) (lf 18143888220177)) (node (lf 3959857203) (lf 1108016365787996358) (lf 3375461) (lf 3959857203)) (node (lf 95509714830349899516968988) (lf 1007667) (lf 1294366) (lf 95509714830349899516968988))) (node (node (lf 17044108140551) (lf 7449731143) (lf 3285391) (lf 17044108140551)) (node (lf 55528088969221) (lf 15101305037) (lf 3440955) (lf 55528088969221)) (node (lf 93694038668630720082395158) (lf 66528037642313) (lf 3260783) (lf 93694038668630720082395158)) (node (lf 96114251527134608856825886) (lf 8121147495) (lf 1753174) (lf 96114251527134608856825886)))) (node (node (node (lf 22541666164743) (lf 13758963909) (lf 136905708339384) (lf 125356405981236)) (node (lf 32437673631771) (lf 132506252353741) (lf 3277077) (lf 32437673631771)) (node (lf 127555161366664) (lf 140202699612319) (lf 3490121) (lf 127555161366664)) (node (lf 66524279119897) (lf 131957302001868) (lf 3342721) (lf 66524279119897))) (node (node (lf 43432789811215) (lf 40136939708425) (lf 1148555360443547838) (lf 125357748158536)) (node (lf 52228882882575) (lf 12617996332616565440534) (lf 3162407) (lf 52228882882575)) (node (lf 4228243495) (lf 107598678076773038304280644) (lf 3162463) (lf 4228243495)) (node (lf 9150418326558640242840) (lf 1085498367919390896) (lf 139648178307096) (lf 9150418326558640242840))) (node (node (lf 29139004497941) (lf 7315497029) (lf 8121098337) (lf 138553901154406)) (node (lf 53330676293657) (lf 6376087635) (lf 3260721) (lf 53330676293657)) (node (lf 1482805) (lf 1908841) (lf 3539301) (lf 1482805)) (node (lf 139100905971869) (lf 111830139851395718072385586) (lf 109961766567966) (lf 139100905971869))) (node (node (lf 47830433718279) (lf 14966972615) (lf 3482023) (lf 47830433718279)) (node (lf 30239321546759) (lf 16980353181) (lf 3162431) (lf 30239321546759)) (node (lf 93696104730989123407757334) (lf 136905372803303) (lf 3539315) (lf 93696104730989123407757334)) (node (lf 140200686117023) (lf 8523800631) (lf 1966192) (lf 140200686117023))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1562335c22d0579 0xf3c15f45598b2e 0x121c29982bf858a 0x19b604b84a7058b) (w 0x1664299466f8612 0xd4c1ed817c8ce3 0x11fc240856309e6 0x40415f85350a6e)) (q (w 0x11fe202822d06da 0x129c240c59909d9 0x16562cb85948ce7 0x4a40f780fd02f1) (w 0x11cc25e84d101f6 0x4235847108da 0x104410140fb87fe 0x129a07ec43b0882))) (q (q (w 0xb0225ec2c10ce2 0x5ea33ac3d107ba 0x10b233bc08502aa 0x17c0b246798846) (w 0x19f61f0842c8cf7 0x10c233fc339069d 0xe6433c46818846 0x1a162c985228d07)) (q (w 0x14d2343c1db0d01 0x10f2344c5630afa 0x105421181fd075a 0x17942f485eb0bce) (w 0x8040c144158bb6 0x154c2a8468b8822 0x18f434586268aa3 0x1a36211842e8d17)))) (q (q (q (w 0xcca23bc4770929 0x5e224ac2e305ba 0xf240b0468f89da 0xe64219416182d2) (w 0x13542a3852882d3 0x10c21e4c129049a 0x11f426b452983b6 0x165c2c244d78252)) (q (w 0x10440c1469189ca 0x1a561ed83428d27 0x199a34bc1df0861 0x1604251466787fa) (w 0x1a662cb84e48947 0xc06180839b0865 0x1a5a274c55309d1 0x107a34bc2ff0846))) (q (q (w 0xe4c219469b880e 0x161e2c485868d3b 0x6122b0c5990ac1 0x1354094469f8822) (w 0x17c420b818489ab 0x886110834a8d43 0x11c2351c4230875 0x426886a58b02)) (q (w 0x435285248d4f 0x5540b146a5849a 0xff418382bc8d53 0x1aae0aa8178857b) (w 0x14da23dc47d08f5 0x14de279847d8aa6 0x101433b46ad857e 0x1abe29b817c8cef))))) (q (q (q (q (w 0x147a337c07b0cdd 0x120c258451f8aa6 0x11cc23880008963 0x11ce243868e88e3) (w 0x13d2265c4830995 0x120c27544f58906 0x13ae35381288907 0x4a2347c1a902dd)) (q (w 0xb412044d189a2 0x1496292824c8d4f 0x139627285970951 0x15f428e46b18132) (w 0x5fa359c4ad0a3b 0x17221ffc3ff00f2 0x235ac0df01b6 0xffa235c46d08d6))) (q (q (w 0x15f426443ff83e2 0xb0a264c4ad08db 0x1f404b46af8d5e 0x189c0d086068d6f) (w 0x6440ca86088343 0x35433741a18342 0x12ae2c484aa8cdf 0x5da2c4c4230879)) (q (w 0xb0a0bbc17f07a2 0xdd408b417f87ba 0x13b40be46b981ea 0x13a40b24487890e) (w 0x25a1e2c3c5095e 0xc1c30c44e98d66 0x101435744ed8c1a 0x93434285408c1b)))) (q (q (q (w 0x16642ab4685862a 0x59c1ed83408d5f 0xb0c1ec834e8d67 0x10241bf841e8d77) (w 0x1a2e34585dc8d7b 0x1a2a285c5930a15 0x5ba345c06f00f6 0x154c2ae406980d2)) (q (w 0x158e2be85628abb 0x10ca2adc57d0ab5 0x7f40c046bf85f2 0xdac32046c18822) (w 0xe6421746c386f6 0x14ce35785328d8b 0x2357c41306b9 0x10341ac447b88f6))) (q (q (w 0x1b26209835a8d8f 0x195a365c02b0489 0xd42366c37906e6 0x112431c43518672) (w 0x1b4619c83528d9f 0x1a4a369c401045a 0x1574257469383fa 0x1a60c480688abb)) (q (w 0x69436ac2d10c01 0x12ea034c0690b5a 0x69431144bb8a0e 0x66c2de45b18b62) (w 0xb4c16885b1033a 0xfe4333406980d2 0x113423086648b63 0xdec1bc86428b7b)))))) (q (q (q (q (q (w 0x11041f084428c47 0x110e0d386928883 0x19aa333c3630da5 0x204345466b8802) (w 0x11e623c80008d17 0x2237c46f0001 0x121400d400188ea 0x15624e80548037)) (q (w 0x4a223ac4cd0251 0x134c0944485899e 0x127627b81c68253 0x9320e3c4f9038d) (w 0x148c12644cd8a42 0x134e293824c899f 0xb92126c52b0499 0x14f417244f78a76))) (q (q (w 0xf7e2bf83de85cb 0x6a25bc599096d 0x166427b401b8b32 0x1562cb805489ef) (w 0x12ba24cc57d0931 0x154c25c44af8aa6 0x12d628384b48973 0x13fa24dc5070935)) (q (w 0x164424744f98b22 0x12fe2c884be891f 0x14fa27fc5910a25 0x16442b845078b22) (w 0x11d62c884748a27 0x15a2266c5910999 0x164c23745218b26 0x12162c9848488df)))) (q (q (q (w 0x1432267c593099d 0x15e42bb450d8b02 0x137e2bc84de8a47 0x228bc5790a2d) (w 0x15e409440018af2 0x134e2bc84d28253 0x11e2287c5470a1d 0x141424b44798a8e)) (q (w 0x13f628284fc892f 0x1382246c5050919 0x3d435944e18a0a 0x149e07a83448a0b) (w 0x156407a869502c5 0x592295c3f30d32 0x8bc238453b8d22 0x14f616082bf0556))) (q (q (w 0x14fe1f583ed0c3d 0x151e273855b0681 0x10fa2a9c2150571 0x1cc23845698846) (w 0x15de08083508ae3 0x15e604480010949 0x5ea2bec1a702d5 0x60a2bfc07302ba)) (q (w 0x105c0d3808b03f6 0x160620785688307 0x7d60fa812703f1 0x7e631981ff0bb5) (w 0x7e40fd81fd0bd5 0x16461ee817a83f3 0x127a2c9c06b02e1 0x3dc10e45978002))))) (q (q (q (q (w 0x16661f5833f0682 0x187e03980590125 0x5f2348c45f0c01 0x7fc107469381fe) (w 0x1ad40c185c68d2b 0x1dc04b46b381b6 0x1f42b846d3803e 0x1b5e16486468ae3)) (q (w 0x36c06a86b30b81 0x7dc09485028d67 0xce408441f78386 0xae413482248db3) (w 0x18d236dc06b0172 0x1dc35246dd8592 0x25c00a81168dbf 0x1b8626584b1003e))) (q (q (w 0x136a371c2010b01 0x1b960a683970a42 0xe5a373c13104b2 0x964374c4cd0ace) (w 0x8c08b46eb8262 0x53410e81370ddb 0x15bc2b684e10a1e 0x4c419e825f072e)) (q (w 0x1bc60ed85928ddf 0x1362379c1310dd1 0xd1237ac14d08ea 0x133429646f78016) (w 0xf6c08681788df3 0x163c27a833f068a 0xe5a37dc5850ab2 0x11ec28846fd8262)))) (q (q (q (w 0x1c0600586ff843a 0x1a8a381c1a702d9 0x18b43198413075a 0x8042b444138c5e) (w 0x25c088817c8e0b 0x262383c4b109ea 0x8c1a287098016 0x1cc03e846f01ee)) (q (w 0x108c20783e68e17 0x1c3e31e870d855e 0xe8c1d685770c6d 0x18e431e840f0d46) (w 0x1b7e36f86848e23 0x69c31986950bb5 0x82e0fc81d90416 0x1a5609c813702ed))) (q (q (w 0x1c403b80f708e1 0xa540168097022e 0x14b626685250a5a 0xd0a2cbc59700c9) (w 0x18f236cc1170db2 0x18c2389c5dd0642 0x60c20a44138826 0x5e00b83528c63)) (q (w 0x18ec2ee86e30c79 0xd42371c4130c62 0x197a09ec13d026e 0x16042208663075a) (w 0x1c46388863a8e2b 0x106c1a0855b0b15 0x156e1f583f70672 0x156a350c1a70d41))))))) (q (q (q (q (q (q (w 0x9241a886fd021a 0x158409e83150756 0xfdc1f5841b0b06 0x1c5e13d834e86a3) (w 0x144c38cc35104ea 0x136c26c85210a0e 0x160c2b0813d029a 0xfac1fb83390836)) (q (w 0x3dc10d83428a0f 0xc542a1868508e2 0x1c6e37e86fa8d0b 0x5e403e83db0d09) (w 0x4e409b857f02ee 0xc542a284df029a 0x16142ac858f09ea 0x1c1c37e870a89bf))) (q (q (w 0x1bd426d815b0a42 0x1a1612484b1029a 0x8d437e82430b31 0x11ec28885190ade) (w 0x1bba385c11301ee 0xd041a18117005a 0x1f41ed870b0e3b 0x4dc2bf817702f2)) (q (w 0x163c26584f50272 0x163428f85850ab2 0x1a141f583fb0836 0x163c28384df0492) (w 0xfec20d85850ab2 0x90c38044df87d6 0x3dc01183450132 0x1bf403e807308de)))) (q (q (q (w 0x136c0ad85210e0e 0x1a16258814d0dea 0x11ec380856f0e35 0x44c07b80990486) (w 0x15fc2c6851f0962 0xf6c38e858f09ea 0x4dc0bb817900fa 0x91c13a86850272)) (q (w 0x132c2ac851f09be 0x163c2c2858d09ea 0x141c37183fb0836 0x87226fc30307d6) (w 0x144404c8507805a 0x1c22342c47b0b2e 0x2c434247098046 0x1c6e384824905c6))) (q (q (w 0xc5405882470d09 0x1524259871b0152 0x1cc384847b08e2 0xd041a283db0e0e) (w 0x12c425a86e10ab2 0xfec20d858f0b0a 0x4ac096855b0dc6 0x137c0928131025e)) (q (w 0x137e18183eb02be 0x26404b804f08f5 0x141a2a4c11301ee 0x15241a281170e12) (w 0x1434270814d026e 0x13863748525049a 0x104a342c70f0c75 0x13740a6813d0d42))))) (q (q (q (q (w 0x25c027806f08e2 0x1ba608980f70132 0x1c3e0ed81d90ba5 0x79420981a7041a) (w 0x8cc1d580c106aa 0x144c02880590082 0x1364237848f09fe 0x3060a3814d09b6)) (q (w 0x180c1aac1db0e05 0x444060813d0826 0x25c02b802d0046 0x1b62060c6d30126) (w 0x11bc25f80230436 0x86e0a684db09b2 0x104c01684430dad 0x86c09b813d022e))) (q (q (w 0x1ba4060806f00e2 0x15642b086d309c2 0x160c25884cb0976 0xfac20d858f0b0a) (w 0x86e0ed816a8183 0x104c270c1a70c06 0x104a27fc3f70827 0x304098812b0ab6)) (q (w 0xd02060c68509fe 0xb408983430dde 0x1c1c2ac809707b6 0x163c2c284b10996) (w 0x3041fd80790836 0xfac26f83050616 0x112c181832b065a 0x306348846308ae)))) (q (q (q (w 0x1c62209c015002d 0x128c29085230a86 0x104c04484a1094a 0x158404b8099009e) (w 0x106c2c785830962 0xfac37183f70672 0x10c02444a18606 0x15142378477000e)) (q (w 0x1c5436b44a38a82 0x2b4121849d03ca 0xd440ad8049046a 0x15d426885190086) (w 0x11ec2cb84930ad6 0x161c0a5830308e2 0xb84171858d0a3e 0x163c24d84a3062a))) (q (q (w 0x5241f583fb0836 0x10c24b856e815b 0x1c1a28049072e 0x92405680f70016) (w 0x5240a584a3062a 0x16142ac858f0936 0x10e1f583fb0836 0x1bf437d81e50e29)) (q (w 0x1b5c00384710ad6 0x90c2bb80490e02 0x91c13a827b04fa 0x26403e80730086) (w 0x126c2b0851f012e 0x163c2c1858d0962 0x57c25083fb0836 0x10e013830307d6)))))) (q (q (q (q (q (w 0x1c2cb80330dbd 0x26405f80710092 0x12c424d86d3012e 0x1a1427f841b0b1e) (w 0x9c18183eb02be 0x12c42c740078086 0x2b620d80970067 0x1c05fc3fb00f2)) (q (w 0x9c02183050616 0x1a44196832b0182 0x112c22b846307d6 0x103c190843e800f) (w 0x18f431384230402 0x1aca021c63b0bba 0x25a060c0cd0416 0x44c08686e9002e))) (q (q (w 0xccc37383410256 0x15642b08551027a 0x16142c1858d0962 0xfdc19c841b0b1e) (w 0x10c06083eb0dc6 0xc843194017828e 0x15e20adc631082a 0x25c04c8413009e)) (q (w 0xcfc1a087090226 0x154409e83330dce 0x163425885590ac2 0x106c2c785850b06) (w 0x5c0ad83f70672 0x51c02180c107d6 0x3dc0058342802f 0x264209804f0af2)))) (q (q (q (w 0x12c42ac8561012e 0x106c2c785850b06 0xfac37183f70672 0xeac119834e8417) (w 0x22425285230a2e 0x104c0278293051a 0x154404b80990666 0x160c2c684b10ac2)) (q (w 0xfdc19c841b0b1e 0x9c0a4820b02b6 0x51c02180c1002e 0x1bc42e0401787d6) (w 0x164c2ea40898bd2 0x83c04481ff0183 0x1a5c31e40898e1e 0x334044863b0d6a))) (q (q (w 0x1b9c1a0408981b6 0x1c1c34a811307b6 0x56e25884f5012e 0x17a2105c3ad0b11) (w 0x95c10e42758642 0xb8612c86fc84fb 0x15ac288827d068a 0x44c182c47108f6)) (q (w 0x5c2185c02d0046 0x115c301432d83b6 0x16040ff85d686a3 0x1c441a88605082b) (w 0x115c22585830ac2 0xfac1fd841b08c6 0x9d613a8668892f 0x181424dc3210bad))))) (q (q (q (q (w 0x1b2224bc44b092e 0x191c3308381046e 0xeb41e0449d8cca 0x5a251c3810943) (w 0x112c22b8463092e 0x264038830a802f 0x45a185c6d30126 0x156c1828109005a)) (q (w 0x1374260814d0256 0x1b9c1f5847108de 0x125e07b86f6860b 0xf4c12b84f70a59) (w 0x4441398341068a 0x1c404b80c30226 0x1b4c182805300a2 0xfac373830b092e))) (q (q (w 0x11ac2a486ec80a7 0x18a2088c5670ade 0x18cc317862d0946 0xf4e35085f2860b) (w 0xc14147828b0a49 0x165c23880a107a6 0x444170830b092e 0x324063806f00e2)) (q (w 0x4e409b813b027a 0x1b4c199828900a6 0x12ec2ac85610aa2 0x160c2c684b10996) (w 0x57c20d858f0b0a 0x14e06a83eb028e 0x25c050c07108dd 0xd0c08980f70223)))) (q (q (q (w 0x136c29086fd04be 0x15342ac8131029a 0xa3e2aa84b10da6 0x53404b80a109b5) (w 0xd04095811301ee 0x1b4c2a68559051e 0xf4a050c5550962 0xc16064828f80de)) (q (w 0x12ec05081390276 0x1b4c08840a18aaa 0x7cc02080c88223 0x15413e80a30516) (w 0x30c14580408617 0x1c4185805104fa 0xc2e28580d508de 0xb9224bc1a70435))) (q (q (w 0x136437a84cd014a 0x9cc00d44a3829a 0xc2c03b84a304da 0x12a425384b1096e) (w 0x136427c848f0222 0x3dc12b814d09b6 0xcfc0958113021a 0x6e06a86e70682)) (q (w 0x11c2088c6d30a91 0x12dc064807100ee 0x15bc07b8111094e 0x141c04b41118ad6) (w 0x1b4c384846b00e2 0x1dc011847084af 0x11b4064811700e2 0x95c25384ad096e)))))))) (q (q (q (q (q (q (q (w 0x15ac28781110686 0x96417085670ada 0x95e14780968223 0x95c25384b70609) (w 0x4ec08883410226 0xccc00d8139026e 0x95a00dc0d50142 0x9cc02042578226)) (q (w 0x4940f980c9051f 0x140424984dd029a 0x53409281f2860b 0x123c23b84d90a06) (w 0x31406182730082 0x8c182847100a2 0x14636980970126 0x9ce12582490529))) (q (q (w 0x9cc053828f018d 0x7cc01680910166 0x494097812d022e 0x14c4261814d0212) (w 0x140424984b309ba 0x4be038847108f2 0x18ec31e86970b91 0x26402e8185034e)) (q (w 0x144037812f0046 0xd2028c6d30be2 0x9cc05380b304b6 0x12cc27d853103aa) (w 0x24403884710916 0x324063802d0046 0x4e409b813b022e 0x95c02881270246)))) (q (q (q (w 0x12d436985f102be 0x157c25884cb0976 0x35405083330036 0xf341e783f70be2) (w 0x14c1fa83d10796 0xf4c2f8401b87d6 0x25c029c06f00a3 0x29e2aa84b10143)) (q (w 0x1bac08880bd05c9 0x4a428181f28167 0x2f606480c3038a 0x11ac19f850904f9) (w 0x2f403880770166 0x11d2038c10d01ee 0x1bac2b382e5014a 0xf3c038834105c2))) (q (q (w 0x163420d83cb079a 0x12bc2588559096e 0xa3405084a9094e 0x29c1998293008e) (w 0x52c01380d507d6 0x56a00dc01b0292 0x154404b8333004e 0x16142c684b10ab2)) (q (w 0xfec03c841b0b1e 0x1c00b80d50036 0x1a4423184570896 0x9841a2400787d6) (w 0x4c4372401784ba 0x22c0d385dc8037 0x11e20b81870302 0x1c637e84d70add))))) (q (q (q (q (w 0x191203bc2eb00c9 0x354044408b8592 0x5ca044c44b028e 0x1b74050c1a70e1e) (w 0xf4385805500ae 0xdc0e3804903ea 0x13e427e848d03ae 0x159c2b782eb05ba)) (q (w 0x1c4379801b048a 0x4ac0af833d0dfa 0x15642f880f70226 0x17c43188042806f) (w 0x10400982428093 0x1364285848f043a 0xf22038c14d09b6 0x18da051c4950146))) (q (q (w 0x18ec31c863d0416 0x79402b80590142 0x1c2c05180c500aa 0x12405e8071007a) (w 0xf3c1fb8037067e 0x106c1e883cb079a 0x126428e854f0b1a 0x12ac2578559096e)) (q (w 0x25c25484a7095a 0x3dc089812b07d6 0x32201bc5f1082e 0xcfa02ac1390276) (w 0x15401b825d04c2 0x106c1e683f70092 0x12bc2ac84b70b1a 0x1bc04b84a9094e)))) (q (q (q (w 0xde08983eb00a2 0x1dc12682ed0b2d 0x1f423d8001093e 0x12c404b809900e6) (w 0x61fd841b0b1e 0x57c000832f006d 0x607b811307d6 0x90c26d850b0b31)) (q (w 0xfc13c801b029a 0xfdc0248055017a 0x163420d832f079a 0x12bc2ac84b70a3a) (w 0x25c25484a7095a 0x91c1f5805100de 0xfe1d68440806f 0x198c334865f04ea))) (q (q (w 0x1c6389871080a3 0x14422083a30aed 0x19a42f4827503fe 0x15c038832d00e7) (w 0x158404b809900f2 0x106c2c785830962 0x44c000803707f6 0x45a000c3eb0256)) (q (w 0x12fc013803d0212 0x1542b380bd0036 0xd0402481310dfa 0x5c20d83cd07ee) (w 0x156425b846d0b1a 0x12a425384ad095e 0xd5436e401b87d6 0x24c01680570116)))))) (q (q (q (q (q (w 0x14c2f8801b012e 0xd0a00dc3290002 0xf6c0ae802d0e02 0x12c438380970126) (w 0x181200bc0170dc2 0xba430181db0d02 0x156400b807900e2 0x160c2b0858f0b0a)) (q (w 0x6c1fd83eb0836 0x112c19480890002 0xd5a000c691000e 0x1e1d68381046e) (w 0x1b4200bc2af0571 0x118c000401b87ee 0xde02785968003 0x201ec02d0131))) (q (q (w 0x7c35b400188ae 0x2600481168093 0x5a000c0010bf5 0x8c08d4053842a) (w 0xb24321405581ee 0x26400a803680e3 0x17ca00ac119012e 0x77c2c9403789c2)) (q (w 0x1f631d85c900ef 0x22604c84c90235 0xda050c1db0c05 0xde23185f108ae) (w 0xb242d280e70db5 0x172a051c1d9055e 0x28e36e80a30592 0x57c00a802d004e)))) (q (q (q (w 0x15c029401580aa 0xb41458099048a 0x11c429282c90c6a 0x112c32340538092) (w 0x22c0ed82c90d02 0x147c029802d014b 0x106c2c6858f0962 0x8d2053c3fb07d6)) (q (w 0x85412282410516 0x15c0808017014a 0x145405380990232 0xbb430f805308de) (w 0x15422b801505d6 0x12c4265851f0092 0xfec20d858f0b1a 0xba41f58001006e))) (q (q (w 0x1f200ac33108c6 0x118c2f9401788ae 0x12622b80a4806f 0x14e04c805702e1) (w 0x106c1fd857d0be1 0xfac02984af0b1a 0x12401684570142 0x7fc0284049806e)) (q (w 0x5a029c5e90cd2 0x1b6a00bc0db01be 0x30202ac5d3055e 0x112c38780550d02) (w 0x28c11e801708ae 0x37406f80db019a 0x160402840178092 0x22c2b485ea8093))))) (q (q (q (q (w 0x17c40fc84170306 0x180c20a80c080a3 0x79402486d680ab 0xe5c2cc83db02f2) (w 0x14241fd811501e2 0x2a405840498ace 0xe5c0928133026a 0x12cc024810f068a)) (q (w 0x187c23584710ace 0x12c427a801f0046 0x15642c784b50996 0xfac1fd841b0b0a) (w 0x156387805480fb 0x9ec10e857700f9 0x158418182470496 0x187c23585090b06))) (q (q (w 0xfec20d858f0962 0x286011801f07d6 0x2c2024c01b0091 0xd141cb8133026a) (w 0xb8c10e8049021e 0x28411983150492 0x14542a085090ace 0x15430f846f08d6)) (q (w 0x132c25a85590ac2 0x16142c184f50962 0x1441fd841b0b1e 0x7c01183eb0606) (w 0x76c0a9820c8093 0x60c04580710b42 0x1462f881f9034e 0x30419082ff0b81)))) (q (q (q (w 0x156387860300aa 0x24405781c50151 0x1c61ed817d02f2 0x3c401a83970b32) (w 0xfec0138023022a 0x127201ac24b048e 0x43c1a283930d1a 0x1f413a81db006a)) (q (w 0x91c12582710aee 0x16142ac84b509ea 0x159c24485830ac2 0x142413e84710966) (w 0x7c258861f08d6 0xfec20d858f0996 0x1c201ac02307d6 0x96c1a2833f021e))) (q (q (w 0xd414a827304b2 0x14bc28484b304fa 0x187c237846b08e2 0x15642a8833300aa) (w 0x163427a84b1096a 0xfec20d858f0b0a 0x7c013804900a2 0x175a01ac3eb0046)) (q (w 0x22a024c5f10306 0x9d2028c6d7082a 0x26402b8051065a 0xfec20d858f0962) (w 0xfac01b80350092 0x1b7201ac4570896 0x76c045404988c6 0x22a028c5f10afa))))))) (q (q (q (q (q (q (w 0x12c40498057065a 0xfec03c841b0b1e 0xfac01a804900a2 0xec4351403588ae) (w 0x17c40fc80468093 0x4041968052808f 0x132c04c811900ae 0xfec20d858f0962)) (q (w 0x14601683eb008e 0x19a2029c1a70d81 0x17c2029c053092e 0xdc0288053017e) (w 0x115c2258035005a 0xfac000869108c6 0x162a000c017002a 0xfec388841b0ac6))) (q (q (w 0x561f580430e26 0x5200bc49b0829 0x37c34884570896 0x30200ac00101aa) (w 0x160c2b08073002e 0x11c38783fb0836 0x36c1f5869108ae 0x5400080d501be)) (q (w 0x17ea000c5fb0896 0x62fb800106e6 0x180200ac4910081 0x100c2bb40018002) (w 0xd610c8240802f 0xd942bb827706a5 0x10608084030672 0x1e404b867307fd)))) (q (q (q (w 0x616580008087 0x1312023c4f50ac9 0x54c109405188e6 0x170c0ec816a80a7) (w 0x189c232862e80ab 0xe6c17e867880e3 0x600085f680e7 0xcfa03ec22b0e2d)) (q (w 0x22e1f78217072a 0x5f2048c2670449 0x134423c85710206 0x9b41a740a189aa) (w 0x15cc1d540a384e2 0x1e2078006814b 0xd62050c4030141 0xe6421640a7880e))) (q (q (w 0x18441b786148153 0x182c1b48612815f 0x2ce1bb86148163 0x107a05ec409083d) (w 0xbfc34040bf870e 0x1fc23d40c183ba 0x93429e807f80ea 0x19f405f40c38a4a)) (q (w 0x1a241a940c78732 0x3de203856881e3 0x40e33885610d75 0xb0a084c2a30785) (w 0x12042c1410d8102 0x44602f8092821f 0xcda089c5830835 0xeb421d4119854a))))) (q (q (q (q (w 0xc642204123881a 0x77421941258762 0x4a60ee8430824f 0x53c0d983910239) (w 0xec419184408257 0x4ce241855e825f 0x5ea09ac1b702d9 0x12e4279413b831a)) (q (w 0x52e1cc83488293 0x5ea0a6c029012d 0x592062c0c50292 0xc7419b414982aa) (w 0x65c1b9841a82b7 0x109c173416d87f6 0xe40264179862e 0x60e14c83c08073))) (q (q (w 0x19e20e2c1410755 0xc6402441c785f2 0x75633a817c8093 0xd3c1a981410209) (w 0xda41bb865a820b 0x67c1f6841a83af 0x7ce33a817a83bf 0x19c42408081080a)) (q (w 0x446067811083eb 0xce04980330835 0x82e016822d0cdd 0x5f2109c3030881) (w 0xf1c160410f821e 0x84e1d182128457 0x44a119c38f083d 0xa0411c42358902)))) (q (q (q (w 0xec40c1423786b2 0x91e205841e8307 0x106a053c3ad014d 0x72434e4249831e) (w 0x95e135839e8497 0x29a12cc3e50571 0x77418040a786fe 0x6e1b0801a84b7)) (q (w 0x5b212ec40906b1 0xfcc293416d87d6 0x9ae1b0855a84c3 0x40a086c4050219) (w 0xfcc28241038802 0x75620281d484db 0x52a00bc365002d 0xfcc1a14271870e))) (q (q (w 0x2c2139c33901ea 0x95c05c40b18d86 0x67c29d40b98866 0x13aa12bc3ed03be) (w 0x4e40e1804f0826 0x5f408a816702c6 0x13d426584830d56 0x4e6080840302aa)) (q (w 0x4e408a812d02c5 0x4040aa84cb0906 0x50c02881148273 0x4042018365027a) (w 0x13c23c4051802e 0xd0c0be800b0826 0x1a642ac848102ce 0x5541f984c7098a)))))) (q (q (q (q (q (w 0xd9407a84030672 0xc0b3400b8202 0x13e0aa84830272 0x1411f825f0439) (w 0x13c2af83430682 0x1354287800b022e 0x4041b2835307e6 0x55402883390806)) (q (w 0xab41ef400b81ea 0x143410e40518842 0x1bfa09cc25f0a4a 0x4c4005813900a2) (w 0xd0c1a0823f04be 0x1041f9804f0abe 0xd4c08b8011022a 0xce4201810106ca))) (q (q (w 0x10607c81668017 0x13e20581b1083d 0x146240867103a9 0x8b415580750585) (w 0xe3c02740f98802 0x59c0998342822b 0x1044382413187e6 0xfe4200865c8267)) (q (w 0x4f6116834e8273 0x20404a41438672 0x108c20883e68363 0x100411682c28387) (w 0x20c0ae817c83ab 0x5b402885828107 0xae20aec1970102 0xc24324416d844a)))) (q (q (q (w 0xc1c2f54197861a 0x9b20cbc1970bc2 0x2140bb421d8ab2 0xc44160423f83e2) (w 0x1024316425f80f6 0x11e4261810684eb 0x107c2038632820f 0x101c351404f809e)) (q (w 0x101c204866084ef 0x194c232866484f7 0x1144229864e84fb 0x3d40b3427d84fa) (w 0x9261fd82488503 0x10140c6808102f5 0xdf41ac428b82aa 0x40403c8176851b))) (q (q (w 0xa560698096851f 0x10f214cc3db0279 0x4040ae42ad880e 0xabe257811082bb) (w 0x43216ec081057d 0x17b2170c17d07ba 0x1644086406980d2 0x19c42c784f50102)) (q (w 0xb408d42e38b06 0x41423c84c285cb 0x3d41f98162820b 0xbb62c6841a85cf) (w 0xa5a16ec30705b9 0xb412242978df2 0x4400782e08603 0xc74099400f8102))))) (q (q (q (q (w 0x11ec11882c28023 0xc7408c413380fe 0xe00180088463 0x26077812d02c1) (w 0x3d40aa80ef01f5 0x196400885e281f7 0x61a096c62b0c96 0x77431341878822)) (q (w 0x7f42f942c38b8e 0x17fa0c3c18705c3 0xd32054c4230152 0x7f42b443058732) (w 0x73c0b0430b8822 0xeb4146430d81de 0x7f421f428d881a 0x6b436043118822))) (q (q (w 0x340028116835b 0x17f2002c08308f6 0x17ec30285ff051a 0x6b60d685f0801b) (w 0x19da05cc1dd0171 0xd02146c58f09ea 0xb8421f43158672 0xe4408443218822)) (q (w 0x61604681848213 0xca194c07b0221 0xfe40cf807b019e 0x181c00885d8865f) (w 0x110c34540118c2e 0x1bc22185b500de 0xcc634f85f080df 0xcda19ec3930681)))) (q (q (q (w 0x1a3c30043438536 0x8dc1ad43458bde 0x15602a85f2846f 0x43205ec3850179) (w 0xc6c1a140f181e2 0xe641c583488637 0x14a41f0841e869f 0xecc20686a286ab)) (q (w 0xd66203823286af 0x13d42b1829902f5 0x10140ea85390a6a 0x3dc35181e50746) (w 0x8bc3524299880e 0xd6e2728092845f 0x18b20fbc13f03ed 0x2da1bbc401080a))) (q (q (w 0xe3420f40ab8156 0xd3e1a785fe816f 0x3ea1c2c5610015 0xa4c36540f381e6) (w 0x155c265838481f7 0xce407a83410abe 0x7742e1434182aa 0x10f41418568870b)) (q (w 0x66c2f6438d8846 0x584125826c872b 0x4f6200813c8497 0x252079c0f302cd) (w 0xebc1e0426d89ca 0xe7e0ce85ec872f 0x17b41b9814b0bf5 0x1b3405743ab86be))))))))) (q (q (q (q (q (q (q (q (w 0xece311860a815f 0xf262d681bb0239 0xde408583ab0bfd 0xeae0fd818086f3) (w 0xf2e2f881ab0d81 0x9520a4c18f0291 0xe6c212825d075e 0xc561b2831484bb)) (q (w 0xb021cdc37d0691 0x3bc0b143cf8a6e 0x58e1b2827281df 0x922041c4050105) (w 0x38c118424987da 0x8c60d9821a81c7 0x522139c1b706a9 0xaa412f414987da))) (q (q (w 0x1061f9804084bf 0xa3a0a1c4010285 0xdfc12e428f832a 0xb8e20282e284bb) (w 0x3a037c43500dd 0x17c197400f880a 0xd061b28340865f 0x4ca005c0f50015)) (q (w 0xd8c0a141338802 0xd061f983408287 0x6c2005c18b0015 0x26c0c241b1805a) (w 0x8040ba83450662 0x102c0d4815f0302 0x13e1c7804e8137 0x129a023c04706a5)))) (q (q (q (w 0xf6c3064201890e 0x3c6040840501e2 0x101c35183b104a9 0x2141e7823e8663) (w 0x86a1a2c4050626 0x2cc1d941b5836a 0xde42f640b38c46 0x17ec1b085fc86a7)) (q (w 0xdc41b0864086ab 0x18fc1b4865486f3 0xeb4363437986f2 0xdbc2fd43b38c0a) (w 0xd9c320436f8bfe 0x156412543d38c86 0x24a125c0f50d32 0xd6c0b343df897a))) (q (q (w 0xf7a0acc15900ea 0x87203ac2ab00ea 0xe641cd41678d32 0xe6e0fe838c843b) (w 0x170a1efc2ff024d 0xdcc0b343ff85fe 0x97612e843082cf 0x892201c1bd0179)) (q (w 0xeac0c2440f84c6 0x7bc15581068827 0x19c40fa80510582 0xa020f7c081080a) (w 0xaac079428187e6 0xc1c0f582c1078e 0x554202817d01fe 0x3a6074811881e7))))) (q (q (q (q (w 0x95208cc0f505c9 0x85c11741eb8446 0x165a10bc2450486 0x6416e422f81fe) (w 0x204338805103de 0x9740934019860e 0x91616885f883df 0x7be17f81dd03dd)) (q (w 0xc9212ec4a7012d 0x1a4a16ec24f04a2 0x15c2a94087810e 0xe6a172c24b0a56) (w 0x119431043258822 0x105e0808050882b 0x55408082010125 0x73c0fb42018102))) (q (q (w 0x12040a4828b02fa 0x24c25484a70d32 0x67c1fc808102aa 0x18c00541f780be) (w 0x1a6423685630502 0x62c0aa84ef09e2 0x139c23680048017 0x11bc03180410262)) (q (w 0xce400580870106 0x4040aa80f506ca 0x73c0b240058316 0x7b40f483c709ae) (w 0x1a6433881f50582 0x63419484a9094e 0xc2403d805f02aa 0x21e06d81f68107)))) (q (q (q (w 0xdac080810f03bd 0xb12087c18f02aa 0x106c2fa8583045a 0xd3c08e83550722) (w 0xfe41db81bb029e 0x2340c341318bfa 0x3d413541e98be2 0xe0413f823883db)) (q (w 0x8320fbc3b306ba 0x5920ddc14f0376 0x129c34c86710456 0x36c02f80930952) (w 0x8360aa8081031a 0xb0433a83c702c9 0x12a425386990ce2 0xbac10b422b8126))) (q (q (w 0x90c19982190452 0xdd4015829301f6 0x1214031830c8057 0x5141d4857308de) (w 0x9e400983d50872 0x166c06482bf0582 0x27c34c84b908fa 0x13bc27984f5013a)) (q (w 0x2140c58677018a 0x8aa009c15503e2 0x18e0cf807b00be 0x2760c7828d0491) (w 0x13ca04fc085082d 0x214145818d055e 0x17c06d8200818b 0xc24068806281f7)))))) (q (q (q (q (q (w 0x7241fc85d70b5a 0x2140c7813080c7 0x17fc2eb81ad0612 0x952031c3ed00c6) (w 0xb6c0a783910306 0xbcc19382bb0bfe 0x4c6031868105fa 0xde42eb809d0359)) (q (w 0x17fc0dd86c503ca 0x108c031813105ae 0x27606085c280c7 0x18e06080630b85) (w 0x175c2d68353065d 0x27603183ed013a 0xafc04f822d0c15 0x6b41848671010a))) (q (q (w 0x106c2c185fd0bae 0xe7c04e82d70162 0x18e1f683f900c6 0x10d41d681f70245) (w 0x17fc04ec40d0846 0xb92031c2bb00c6 0x1a0c34085fb0392 0x106c17982b10b0a)) (q (w 0xe7c2f6835304aa 0x4bc03983ed07f2 0x21c1e4409f83fe 0x70c22085f10772) (w 0xbcc158831f0cf2 0x27c0a785c304aa 0x10d41028073025e 0x17fc0ff80bb0182)))) (q (q (q (w 0x18e300845f00c6 0x1812043c081021d 0x18e031809f8896 0x7c404286ad0ced) (w 0xc1c06880128177 0xdc03186008027 0x76c2f740378c02 0x3460b885ee80c7)) (q (w 0xdc0318681056e 0x18e1f58032806f 0xde22580370c09 0x160c27a867103e5) (w 0x43e1fc841b0b1e 0xde23180370be5 0x3241d383a50029 0x12e42cd843908de))) (q (q (w 0xaac011801f004e 0x10c27984f507aa 0x654080828f068a 0x180200ac07b03e2) (w 0xac41f3401f806e 0x101c211802384aa 0x20c2d6403780e6 0xaec2eb85c303d2)) (q (w 0xdc1cd83770bde 0x304233859f05b2 0xaec2148205013a 0x7c20384350832) (w 0x138c1734043876e 0x32604882b88107 0x100418a85330581 0x1ec1f980f5054e))))) (q (q (q (q (w 0x7dc2fd83e70bfa 0x4542eb85ad0bda 0x1a0c33c83930406 0x10d415d81e105fe) (w 0x101c1c682d90846 0xdc1d882770606 0x101c15983e6806f 0x7c21180370862)) (q (w 0x16ba01bc5ef0086 0x16aa021c5c5041a 0x16e2091c5c1041a 0x8a098c5cf041a) (w 0xaec07b838d05ba 0x5162038423064e 0x170c0f480c50b59 0x17b20b8c2bb0bae))) (q (q (w 0x7d412e41838316 0x5140f281708317 0x17bc16c80c1040a 0x108c20383e682e3) (w 0x16d423285ba835b 0x177423285e68377 0x5160a2801e8387 0x17fa0f4c2d9003d)) (q (w 0xa2a0f9c2e108ca 0x1c41538405079e 0x1ec0f28309035a 0x5140e181e90376) (w 0x7cc01b801f02e2 0xf12038c145006e 0x516115809307a2 0x6b62ff84650be5)))) (q (q (q (w 0x5c403884150c35 0xcc201bc01f006e 0x108c01182530646 0x17d2038c40700e6) (w 0x1c400f417185aa 0x1440414071806e 0x83408080810b9a 0x832041c1550086)) (q (w 0x17c41c285ad080a 0x6020ddc6810392 0xb640dd8181835e 0x6ee07b8303080e) (w 0x6ea0e1c39d04a9 0xe5401e41bb83fe 0x50c2fd403d8bda 0x6f420180b70bfa))) (q (q (w 0x152c2588561007a 0x17d414883330aaa 0x16b402f80db05aa 0x6ec17485c30bfe) (w 0xc0c20382d90182 0x7fc15683a301ee 0xdc0d685ef0846 0x2ea01bc071003e)) (q (w 0x1764305803d845a 0x184a038c1830c32 0x9ec2f285cf0026 0xf431f40b787ea) (w 0x8fa01ec6590bc6 0x16a42db800b8016 0x48c04181010b7e 0x7240ee81310086))))))) (q (q (q (q (q (q (w 0x20e0c182bb032e 0xa0205dc1f10189 0x157c26584830006 0xd9407a8341062a) (w 0xe080815507e6 0x2dc16a8071007a 0x10c421782ff0726 0x65c1db81830106)) (q (w 0x10241fa83e10576 0xb0c02f8144807b 0x157408840718392 0xbfc1c985c7062a) (w 0x3d40388431085e 0x1ec06a839507e6 0x16cc315862d0c0e 0x102c204803d0bb6))) (q (q (w 0xaec0cb820507c2 0x1c600985cc807b 0x17642e280bb0b5d 0x2c2d440838c32) (w 0x2e08085bf0b56 0x170400ac0d50029 0xaec0cb80fb0baa 0x2c2db40b7880a)) (q (w 0x4c2d4400b816e 0x4e20285bf0b56 0x44405bc4e50501 0xb40c540bb80be) (w 0x2ec2ea85cb03e2 0x316040815501aa 0x17c06d80b7012d 0x3142ef85c1005a)))) (q (q (q (w 0x2040aa82bb032e 0x196403885e2816f 0x2c16a8013016e 0x2e0c184050106) (w 0x19642f180150b6d 0x101415d81970006 0x49c1c985ed0bfa 0x60c00582ff03de)) (q (w 0xf7415e400b876e 0x2ec33886748027 0x56194807b094e 0x172a038c5d50bd6) (w 0x20e105801505aa 0x1a6433880130501 0xb404c84a9094e 0xb542ef8013845a))) (q (q (w 0x20c2e0805f01b6 0x1c615d819700e2 0x178c10582d50c7d 0x16b2038c5ad00e2) (w 0x17b40388083872a 0x2de0d786bc80e3 0x171a05dc5b30b72 0x173a062c5db002a)) (q (w 0x6bc35e85e5002a 0x2dc32a4015818a 0xe5400a80c58c56 0x65c2f680710176) (w 0x18a200ac00b0576 0x612038c5db0416 0x1c431640d5835e 0x16b41ca82d501aa))))) (q (q (q (q (w 0x2c00a81ef0bda 0xd1a005c2bb007a 0x9c40054015856a 0x28400c400b85b2) (w 0x1440fa8041027e 0x12a425386990902 0x72c04080750126 0x10c02f80db039e)) (q (w 0x13b42e286110b5e 0x55420282bb0c32 0xd6c14040198306 0xf62e1805f01b6) (w 0x120433880f303e9 0x24c25484a70d32 0x1734183805f01b6 0x16b4040803d0cb2))) (q (q (w 0x660c181550032 0x17b42fd80030bf9 0xbfc0f781270726 0x17c2001c1830032) (w 0x6bc20940198816 0x18cc0098628807b 0xeaa009c0db00be 0x170c16a8013035e)) (q (w 0x16b42fd85ed0032 0x102c13a40138006 0x55c09b86f48033 0xa0400481170056) (w 0x1a64236851d0aaa 0x22425484ad0962 0xc1c1ba802d0132 0x17c0ac86330c52)))) (q (q (q (w 0xf407a83f301b6 0x2ec10283b70576 0x2dc2e740098032 0x2406240198b8e) (w 0x17b400982d50032 0xf2004c0830006 0x77421885f107c2 0xaec001800905fe)) (q (w 0x17bc13882d90016 0x17ca001c037003e 0xdc302800988a6 0x4a2001c0030017) (w 0x54063401385fe 0x53c08e40158732 0xae1c781bd0033 0x181201ec4e90485))) (q (q (w 0xac0054037806e 0x11a001c01f0006 0x2e306817d07b2 0xc01b844f0bfd) (w 0xde16c85ac8007 0x2c18183dd0531 0x1014080847f06da 0x6dc10d4041845a)) (q (w 0x20402085ec8087 0x5d401b80430342 0x17f201bc2d50bea 0x17c201bc037014e) (w 0xdc20c82bb0136 0x106195803c806f 0x2e07883dd0015 0x1812020c0410cd9)))))) (q (q (q (q (q (w 0xde00f8003006e 0x76c34382b702e5 0xc00f81ad036e 0x9f4021863c808f) (w 0xc1938037008e 0x10c2f94037803e 0xc00f803708a6 0x9cc15b8134806f)) (q (w 0x544090404383b6 0x10400e80290b4e 0x36c1b1863d0322 0x16fc32c8081045a) (w 0x13c33086470baa 0x540218009071e 0x1dc1c782d906b2 0xc0dc82d5017a))) (q (q (w 0x5aa004c01f006e 0x6b200ac1db0372 0x7c01b80150012 0x7b432640038006) (w 0x1874328860f0c96 0x10441cd80228013 0xe4c00482d3037e 0x1cc21181890cf2)) (q (w 0x2417c85f88013 0x2630282bb013a 0x167c2ce80050be1 0x17b42fd85fd0d82) (w 0x30409c85ef0b86 0x2430282bb013a 0xe640e385f8800b 0xb4c2df40098c0a)))) (q (q (q (w 0x11a40048004802b 0x8141db80030852 0xae410a8260800b 0x17e2004c3e50726) (w 0xcf4216401f8006 0xb9417383e507b6 0xde07a855905f2 0x72435f80090861)) (q (w 0xbe41258057006e 0x161424185fb0ab2 0x1a41a9841b0b1e 0x18041fe853f0013) (w 0x1400f85ef0bda 0xd0c14183be800b 0xcbc2eb40378536 0x10e2e185ad0083))) (q (q (w 0xde1f6803701ca 0xdc104831b0085 0x7ac30085ef07da 0x10941a4835f069a) (w 0xbe416986bf085a 0x141cc83df0bf2 0x242f640058006 0x17bc00f853f07f2)) (q (w 0xb400a40098c02 0x147c18282150482 0xfb4116841b0b1a 0x189430c86610c8e) (w 0x874058868300d2 0x16d200ac2f9059e 0x854120802d05a6 0x106c2c6851f060a))))) (q (q (q (q (w 0x18dc31a83ed045a 0x54226861b0c12 0xb3c10e80690162 0x2434185b10c02) (w 0x16002801f05f2 0xc4c04281f1021d 0x560da85ac8013 0xde16781b10be9)) (q (w 0x17c420d858f0962 0xdcc00a832d00ae 0x1a1c2d8806907d6 0x17ec17c84970bda) (w 0x56300801f000a 0x10e00f82d30b59 0x17ec2e180d900c5 0x5bc02b85f306a6))) (q (q (w 0x23c0e0806900ee 0x11e1fc81750102 0x108c20880490045 0x11c2f8804f80e6) (w 0xb3c31a40478c0a 0x18e22685f280a3 0x1400f8043008e 0x181200ac601002a)) (q (w 0x76c03182f90d06 0xbe4002801502d2 0x22002c601003e 0x7fc0974009831e) (w 0x10e06b814c802b 0x17c12b81550be1 0x170c0e483550822 0x1a0404e80230bde)))) (q (q (q (w 0x108c03982310182 0x11e16985ad05f2 0x95c038c05f0b85 0x83c0e481dd00eb) (w 0xa2c2eb81e501ca 0x163c27a800902aa 0x322004c3f903be 0xe44009842d00da)) (q (w 0x104c08e83e107c6 0xb4c0a782f90356 0xdc416785f48107 0x17bc04185f10012) (w 0x18142fd83eb029e 0xfe416985ad008e 0xd5402040478576 0x30404e80150b86))) (q (q (w 0x562fd83eb0576 0x241af839706a9 0x17c414d80150c0a 0x8c42f78083008e) (w 0xaec2fd85ad07d6 0x7c1698005029e 0xb3c0b640098c02 0x7841f18179016a)) (q (w 0x1cc340802304aa 0x5617c86050846 0xf6c19c810702f9 0x3c15c8215067e) (w 0x25c02b805d00b2 0x12c427a80810066 0x19c42c285590b1e 0xfac1fc841b0b06)))))))) (q (q (q (q (q (q (q (w 0x8b40f382e2801f 0x17d420d80d9001e 0x17f41aa82cf0b5a 0xf8c206819305a6) (w 0x13c01183930be2 0xfac2118073038e 0x17cc2fd86050b86 0xbe4085801500ee)) (q (w 0xa1a007c06307f2 0x3f41a180cb0476 0xec418c8441081a 0xaec30284230092) (w 0x18c167829b05f2 0x1400f8601001e 0xedc002834f0012 0x17c0aa8256800b))) (q (q (w 0x2e040800a8013 0x3e2e2832f0021 0x58400780f50259 0x170c197805f0292) (w 0x72421a84290b5a 0x163c24180c10d02 0xfe403480af0836 0x17bc17c86870a7e)) (q (w 0x3e17c82d30d0e 0x17ca008c0050bfd 0x3c008801588c2 0x3e0018005003e) (w 0x17c4008c0710291 0x106c2c784830b5a 0x72403483f907da 0xc2c06082f90d02)))) (q (q (q (w 0xb3c05983170bde 0x1a1c0e382d30386 0x542ff403385f2 0x404116800a802b) (w 0x3c01980148083 0x2e2019c01f000a 0x15c02f85d101d6 0x18ba023c6570496)) (q (w 0xcb40d38057006e 0x12c402386210436 0xfac20d858f0b0a 0xbe430a86570b76) (w 0xde057806907f2 0xdc023c4490c09 0x1b3c31e403785a6 0x11c2ff40498b7a))) (q (q (w 0xce0028033008f 0x1400780370091 0x21c2f8400f803e 0x16b42f685ef0bfa) (w 0xfe434382d3064a 0xde18c835705f2 0x142024c2f90151 0xd9c080800b045a)) (q (w 0x18dc30485b50c4e 0xb4c02484610642 0x108c18c8357006e 0xcc00f806907f2) (w 0x2e0028047001e 0x163c24180110bdd 0x3041fc81990836 0x1a1c29f86810392))))) (q (q (q (q (w 0xdbc2d683cb05f2 0xfe40aa8074801f 0xf2c34380c10bde 0xce0eb83d28023) (w 0x44019840d0045 0x3c1ce82cf0b5a 0x71c34081c905a6 0x1402382f90846)) (q (w 0x22007c00b003e 0x17bc1e585c306ce 0xd5c2d685fd0bfe 0xc6406086870392) (w 0xbe416983f90d02 0x7c002800f008e 0x180400280150016 0x102001c003048a))) (q (q (w 0x84a002c36d080a 0x5ac2f7400983ca 0x133c0a080a48017 0x1a9a007c1430cce) (w 0x9401a4011845a 0x8b407c8104802b 0xce181866a803f 0x7e3388561003d)) (q (w 0x17da01ac3170621 0x10616380378006 0xb435c81370235 0x151c140404981ea) (w 0x16140ef83d1079a 0x9c14a404f82ce 0x166076804a80a3 0x3a02ec1d101dd)))) (q (q (q (w 0x158404581d505be 0x129c13785590ce2 0x19b404b803d0952 0xf611683630672) (w 0x18e154830f0cd5 0x180a038c2d90c01 0x113430240738006 0x8e213802280eb)) (q (w 0x180a041c4590be5 0x882042c6050e1a 0xb342d640878712 0x115c2fc40898bee) (w 0x180c2d682d30137 0x2242d680710006 0x22622a860280e3 0x2762f781db0015))) (q (q (w 0x78a050c44b0c01 0x2e005816f00d6 0x212035c45b00e5 0x1ac2fb844f08b6) (w 0x94c128802280d7 0x1ce38680368047 0x13aa035c06b0489 0x3fc0e6806100b6)) (q (w 0x1ae4354828100ba 0x3d426584830092 0x1260aa802d07e6 0x11a005c00b0bdd) (w 0xc2fb83b70e1a 0x1804044806b0c02 0xbbc12a404780d6 0x55409d405b85ee)))))) (q (q (q (q (q (w 0x1ae02185a280bb 0x17fa042c37d0695 0x100400f4089808e 0x2fa00fc0250042) (w 0x62010c40b035e 0x39c02940258366 0x2961da83bc80a7 0x2aa053c2850089)) (q (w 0x15fc11740a985ea 0x111430040ab82ee 0x17bc09585ec815f 0x11c2ff805d051e) (w 0x17f41aa823500f2 0x17fc00380870163 0x180c1f483fb008e 0x24a003c1990e1a))) (q (q (w 0x5bc02a8057019e 0xa3c2f785ed0366 0x163c27a84b100ba 0xfec10283690836) (w 0x2aa02ac0790332 0x25c04a8015019e 0xb427a84b10a3e 0x17b42c7858d0092)) (q (w 0xdc41c182270836 0x341d983ad0d5e 0x17d41f480550bfa 0x10d438680070c06) (w 0x6641fd80470bfe 0x89c171400780f2 0xeb41b8835d0836 0x1542fe800d081a)))) (q (q (q (w 0xfec02385ff086a 0xc30183e90332 0x17fc1c083b280ab 0x17d404380b1008e) (w 0xc30183e900aa 0x10d40cc80070bee 0x1c41fd80470bfe 0x17c40ff85d703ca)) (q (w 0xda4006400783fa 0x19fa02ac04706e2 0x6e1fb801b038a 0x222006c0470019) (w 0xc14044405d8766 0x21e043808880f3 0x1200cc0190111 0x109c01a4005832a))) (q (q (w 0x25e0ce8166806b 0x6c2008c36d0021 0x66c02440ab832a 0x7e016801e8093) (w 0x17d2027c3eb009d 0xfc40b2405580aa 0x19ea058c155031a 0x5ea059c3f103a6)) (q (w 0x1014240867102fe 0xce0198336816b 0x128205bc07b057d 0x2b205cc14f0706) (w 0x4a05dc02901a6 0x69c2f740bd84b2 0x3062228604817f 0xa0202cc15300b1))))) (q (q (q (q (w 0xb2c11b40c58d62 0xb54044837f0812 0x1de03b85ee818f 0x2ca062c02d0189) (w 0x17ba064c05f04da 0x7642f740cb8372 0x39c0a98038819f 0x38401d80a88073)) (q (w 0xc4025403b84a2 0x2a60b785ee8097 0x1b206ac1a90bdd 0x42f7406d82be) (w 0x1be03785ee8003 0x3a2012c0250bdd 0x42206bc31705e2 0xc1a840d9829e))) (q (q (w 0xcec222800c81c3 0x170c026806a801b 0x3440e080cf040e 0x89402482690152) (w 0x15c144800d0bf6 0x12c428f80ab0602 0x2b42c7858d019a 0x18041f4837b0836)) (q (w 0x1401685fd018e 0x8542f685f50062 0x204047817500d2 0x362fb82cf080a) (w 0xc30184450da9 0x1b52024c2c70bee 0xc30185f308b2 0x1a616385f7009b)))) (q (q (q (w 0x180408181990225 0xd8c116838f0746 0x53c2fe83c3077e 0xfbc00680810172) (w 0xb1c2fb84050112 0x2a6072815a80d7 0x1ac2f88187011a 0x1a410282d30b5a)) (q (w 0xc30180490c0a 0x99c11185f50bf6 0x17dc132821f04c6 0x35c2e14049858e) (w 0x7401781eb0192 0x47c0c481550762 0xe2c00c80250782 0x1ec024823d044a))) (q (q (w 0x340a785f70bae 0x2a404681870be2 0x10430182c7040a 0x9604482d30b5a) (w 0x17d404383a101b1 0x61c2f8800d004a 0x2a4169808d0b5a 0x81402482c70112)) (q (w 0x9615a80410c06 0xbc0a7838b023d 0x1c42f8808f001a 0xa9412a8225006a) (w 0xb1c012829b0546 0x10430180890092 0x11140108600804b 0x2ba006c00d0be2))))))) (q (q (q (q (w 0x222017c089070e 0xb1c0208603001a 0x640de80ae801b 0x104301802f001a) (w 0x36012860500e2 0x89411e8171015d 0x180c0128605001a 0x17dc02680490082)) (q (w 0x1c3404f400d858e 0x180c00685f90bee 0x9600685f908ae 0x94017c2cb0c01) (w 0x38430040258bee 0x17e42d682d9006b 0xd2024c025001a 0x9400685f902e2))) (q (q (w 0xb543004035847a 0x354209800a809b 0x17c42ac840b02c6 0x17f400880050a36) (w 0xaec2fd8215018e 0x2e024808f004a 0x180c00584570c01 0x17e401a85f50006)) (q (w 0x17e2005c025001a 0x46012800d01c2 0x5442d1802902e1 0xe3c024801d023e) (w 0x180400585ed0112 0xf430140298022 0x2442f886790102 0xb5408a82b50bea)))) (q (q (q (w 0x942fd80470c0a 0x2c2f680890092 0x4430080c70bfa 0x93c05240258052) (w 0xe3c112840f0122 0x31c00585ed0112 0xa621a80110c02 0x1804014823d02e1)) (q (w 0x37c01240298022 0xd640de85f30312 0x4430080290c0a 0x17e4044800b0bda) (w 0x62005c049001a 0x142f64019837a 0x17cc01080190be2 0x17d416585f708ba))) (q (q (w 0x1c400685f9010e 0x52c30180c70bfa 0x2e044800b070e 0x2e00580110c01) (w 0x180c2f9807300e9 0x363018037005e 0x17e4044802b0141 0x46301800d0082)) (w 0x12bc1e882ed0c01 0x17c04c80c50596 0x17b401683f3072a 0x33)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,68912350773724520380702745),(1,2072663),(2,3800421132487614603289),(3,140200686116985),(4,140195182403647),(5,197),(6,1572988),(7,59485508672314747789346716269643661385),(8,11342438524),(9,139104999710877),(10,99135754586070623149301765),(11,13208364209366676987945),(12,4361134044074106909996185007923225),(13,60819442221795472521859221434713882694),(15,8376892688969767052955845499494409),(17,17114775771),(23,1761400),(25,6937141223965144351085503395283017),(27,2072790),(28,72845455400660107969831048),(29,8080543186434577825936),(31,1148550411634589886),(32,2072801),(33,84627500849876327553220625),(35,113),(37,515043509127709532471063355534),(38,1646712),(39,20106764194006102572654284233683181588),(40,84626873593024926529536017),(41,8892199941622528712849),(42,109959619485801),(44,72846082603469412171366536),(45,15101305038),(46,15571148926),(49,12618144960200965808201),(54,85772108734517),(55,631405037375439139094697246743),(56,24),(57,2089213),(59,16979828788),(60,16980418756),(62,886400735277397600364078424137),(63,1842020078028251140),(65,12885926009),(66,132506655170756),(67,1876169),(68,240),(69,107599010100150317097787465),(75,126034981293335217824931860),(77,15033409657),(78,139101174431796),(81,108203214755541699263078479),(83,16040312975),(84,9408852908468268966047),(88,93091900066591091609247764),(89,93091900048575593386844185),(90,124824800923965350285336598),(91,12617996332615759814681),(93,20106967047813607353775165082366558225),(94,9335043400980147445908),(95,106115288719412),(96,17046675577),(97,56826890376898315890425389822840610820),(99,2040039),(101,136901614182452),(106,136901614297140),(113,9408924968811890991249),(116,8892344075504718160017),(124,12618036865012607426579),(134,12617964804669589348377),(140,6003850764737136226720433066811417),(146,1148550411231813822),(153,1012738319093439253095324467204),(158,108202919607636519910301769),(174,299612623073582792313586130969),(176,11363464596172608667668),(184,2039880),(187,11437260579666835849238),(192,1121531560099037367),(239,13872496543862660440089),(252,869299739899117598),(261,255044967753976253774043537433),(281,1121531563320213673),(290,2039904),(291,136904768422071),(293,8458391268877382425671391185805332),(294,224306412503116),(301,1139543210634780829),(303,12618104421206980812825),(309,4464598511229094789156),(325,11437373172956055117849),(331,33853465129440271045066768),(351,1540282755446259734),(404,84628017358723585962909721),(458,92362802372633),(495,139104060186781),(511,16980353052),(521,9076761960700578291864),(577,3547445),(600,3547417),(613,3547433),(617,220458121805900),(634,3547447),(655,3514697),(684,3416421),(688,3383655),(714,3416445),(824,3383639),(845,140204444549304)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1885780,get4 s1885780 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1885780 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x6400081890139 0x1e42fd80030bee 0x17e406d85ed0016 0xb242fa40018082) (w 0x17ec1b980370002 0xe2f6800b00f2 0x18040b883750001 0x17ec03880018006)) (q (w 0xe2f6800b00f2 0x17f4025826b0099 0x22414e83af050a 0x107402786008033) (w 0xa7400c83c106be 0x19c0c482550b5a 0x109407a839300ae 0xf7c07380bd00a6))) (q (q (w 0x77412d801300ee 0x54c00185c307fe 0x22400580790bf6 0x5c430040038bda) (w 0xe4c125809706ea 0xadc04c83df0952 0x2f2009c05700da 0x42fd401985fe)) (q (w 0x62f6800b00f2 0x1dc00c83950025 0x37401380010b86 0x2c03c85fb0b5a) (w 0x62f680410bf2 0x4009c08f00e1 0x180c00880030b46 0x1cc3024001801a)))) (q (q (q (w 0x8ca000c6030002 0x162001c5ed037a 0xa8401c400d854a 0x661b0801a8023) (w 0x17b200dc38f0bd9 0xe2c2f64021829e 0x9e1c185ec804b 0x17b2014c1ab0bd9)) (q (w 0x42c018402b8196 0xd622c80008063 0x201bc4470c09 0xb1c2fc403988ae) (w 0x21c2fa403d8072 0xbe01e802e8083 0x201ec45d0001 0xe42fc4049888a))) (q (q (w 0xdec02085fa8073 0x941a5404186e6 0x224013805c8097 0x840148210804f) (w 0x5842f880f503f6 0x16b404480010162 0xa2c2f840298026 0x4c2d681e503f6)) (q (w 0x82026c02f0bee 0x72410781470232 0x67c04483710052 0x120c26580130b5a) (w 0x1812014c4f5009a 0xeec026c4450152 0xa42fd834b069a 0x39404480010016))))) (q (q (q (q (w 0xb4430080350be6 0x17f2027c2cf0bea 0xda418e81ff007e 0x163c22281df0c0a) (w 0x16b40448001009e 0xbc2fb83f90026 0xb4430080350be6 0x77a01fc2cf0bea)) (q (w 0x16b4000844500aa 0xbc2fb83f90026 0xefc01283a0809f 0xa9400680a70782) (w 0xb42d180110042 0x2542e180d3003a 0x163c25883290126 0xfc2eb807b009e))) (q (q (w 0x10a404480350be6 0x17d401785f70002 0xb44300819f059e 0x30a008c0130b5a) (w 0x2dc1ec82290116 0x168c07483030582 0x22403d825f0176 0x16b40cf800107e2)) (q (w 0xbc2fb83f90026 0x38c060401d86e2 0x2010c0890002 0xa7c12a4025809a) (w 0x8401d80250536 0x17d42fd801d0bae 0x170c044805700c2 0x4c2d6801100be)))) (q (q (q (w 0x160c33885850ab2 0xb3c1688601009e 0xeec01985fc803b 0xa9c1a5834d010a) (w 0x160c338801d0572 0x2c044804f01d6 0xb3c2fa802f0bee 0x170c02b82d10c02)) (q (w 0x4c2d6801100be 0xb4430080010106 0x17ec1c9834c8023 0x175c1eb80290856) (w 0x120c2ca83290166 0x13c2c785850962 0x17c0e984590be6 0xba419a82fb0b86))) (q (q (w 0x17d4300819f0022 0x16b400582cf05a2 0x17dc00083f10026 0x7601c8011805e) (w 0x602010c4470001 0x82c00285f103f2 0x8430284070006 0x180406381710bfa)) (q (w 0x16b404485f3003a 0x17e401785f70026 0x17e4000845d0022 0x6c12340038022) (w 0x6340cd86010be2 0x2240018189033e 0xda001c0130b5a 0x22400d802b0d36)))))) (q (q (q (q (q (w 0x5c2008c0030002 0x4c2d68011000a 0x4612280c70bfa 0x6e168803d0bf1) (w 0xaec00d84130be5 0x17c4205800301aa 0x4630080130022 0x180400882cb0bed)) (q (w 0x6e01380490023 0x4402083610bfa 0xaa403e800e803b 0x2d408682bf086e) (w 0x4f411686710102 0x15ea010c3390ac2 0x3c00c82a90266 0x19c407c822d0ac2))) (q (q (w 0x2540218064801f 0x134c126849f00fe 0x3c2258063052e 0x8400f82430146) (w 0x8b407c808b002a 0x163c2588003008e 0x158433885850ab2 0x17f419c858d0a3e)) (q (w 0x7420d85830036 0x41f480130b5a 0x4401785f707f2 0x17d4167809a801f) (w 0x3e0088001001e 0x2fc00ac4110825 0x116422285f30c0a 0xc00980010be2)))) (q (q (q (w 0xc200cc02f0022 0x1442d1800d059e 0xa7c05485d7008a 0x1c092805b04aa) (w 0x4c2d680890046 0x115c2fc84590be6 0x4400084450c0a 0x106c2c784b1000f)) (q (w 0x3c1fc83e9003a 0x17dc00c80810bf6 0x400985ad005e 0x240bb400d8022) (w 0x17f4080801702ba 0x1114302800d081a 0x160c2b0858f09ea 0x41f4801d0836))) (q (q (w 0x17ec007801107f2 0xbc2fb80190102 0x1812004c0130b5a 0x17c42f98445002a) (w 0x240c481990346 0x4400985ad0002 0x1bc0034009805e 0x17cc30280bf0822)) (q (w 0x163c2588459088a 0x41f480410836 0xc004804b034a 0x4c2d680890016) (w 0x4401785f707f2 0x1404285fc8003 0x12c2fa80010be2 0xbc2fb8009010e))))) (q (w 0x22400580130b5a 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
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
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h64 h81 h106 h108 h122
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
  have u93 := (R u85 (R u81 Z1069 81) 85)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have good : Claims4 f s1885780 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1598,(R u57 Z3013 57),(R u81 Z4012 81)⟩,⟨Z522,(R u101 Z1996 101),Z3337,Z522⟩,⟨Z945,Z2375,Z3609,Z945⟩,⟨(R (R Z1389 u83 83) u89 89),Z2679,Z3854,(R (R Z1389 u83 83) u89 89)⟩⟩,⟨⟨Z150,(R u106 Z1752 106),(R u57 Z3124 57),Z4046⟩,⟨Z622,Z2053,Z3424,Z622⟩,⟨(R Z1040 u83 83),Z2427,Z3661,(R Z1040 u83 83)⟩,⟨Z1411,(R (R Z2804 u86 86) u117 117),Z3897,Z1411⟩⟩,⟨⟨(R Z323 u5 5),(R Z1842 u44 44),(R Z3261 u128 128),Z4107⟩,⟨Z745,(R Z2193 u44 44),Z3500,Z745⟩,⟨(R u21 Z1142 21),Z2563,Z3752,(R u21 Z1142 21)⟩,⟨Z1445,(R Z2910 u128 128),Z3940,Z1445⟩⟩,⟨⟨Z473,(R u37 Z1913 37),(R u64 Z3282 64),Z4153⟩,⟨Z806,(R u37 Z2290 37),Z3551,Z806⟩,⟨Z1309,Z2649,Z3784,Z1309⟩,⟨(R (R Z1547 u86 86) u93 93),(R u121 Z2935 121),Z3971,(R (R Z1547 u86 86) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1646,(R u121 Z3027 121),Z4019⟩,⟨Z538,Z2011,Z3372,Z538⟩,⟨(R Z962 u17 17),Z2389,Z3632,(R Z962 u17 17)⟩,⟨Z1394,Z2685,Z3861,Z1394⟩⟩,⟨⟨Z159,Z1770,Z3158,Z4053⟩,⟨(R Z644 u5 5),(R u57 Z2076 57),Z3433,(R Z644 u5 5)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u64 Z2438 64),Z3668,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1424,(R Z2829 u53 53),Z3918,Z1424⟩⟩,⟨⟨Z375,(R u37 Z1875 37),(R u64 Z3269 64),Z4132⟩,⟨Z749,(R u108 (R u106 Z2251 106) 108),Z3512,Z749⟩,⟨Z1188,(R (R (R Z2589 u82 82) u113 113) u122 122),Z3757,Z1188⟩,⟨Z1500,(R u57 Z2918 57),Z3946,Z1500⟩⟩,⟨⟨(R u106 Z501 106),(R u101 Z1938 101),(R u64 Z3288 64),Z4167⟩,⟨Z818,Z2329,Z3569,Z818⟩,⟨Z1314,Z2655,Z3811,Z1314⟩,⟨Z1565,(R u57 Z2947 57),Z3979,Z1565⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z1657 u128 128),(R u121 Z3038 121),Z4026⟩,⟨Z567,Z2028,Z3384,Z567⟩,⟨Z995,Z2395,Z3641,Z995⟩,⟨Z1400,Z2692,Z3866,Z1400⟩⟩,⟨⟨(R (R Z191 u66 66) u67 67),Z1785,(R (R Z3207 u122 122) u128 128),Z4063⟩,⟨Z695,(R u121 (R u106 Z2096 106) 121),Z3439,Z695⟩,⟨(R u21 Z1080 21),(R u64 Z2451 64),Z3691,(R u21 Z1080 21)⟩,⟨Z1429,Z2840,Z3923,Z1429⟩⟩,⟨⟨(R u1 Z411 1),(R u101 Z1891 101),(R u64 Z3273 64),Z4138⟩,⟨Z781,(R u108 (R u106 Z2261 106) 108),Z3521,Z781⟩,⟨Z1227,Z2616,Z3762,Z1227⟩,⟨Z1518,(R u57 Z2922 57),Z3957,Z1518⟩⟩,⟨⟨Z513,(R u37 Z1961 37),Z3321,Z513⟩,⟨Z896,Z2359,Z3577,Z896⟩,⟨(R (R (R Z1339 u82 82) u89 89) u122 122),Z2661,Z3818,(R (R (R Z1339 u82 82) u89 89) u122 122)⟩,⟨Z1572,(R u57 Z2953 57),(R u81 Z3986 81),Z1572⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1728,Z3052,Z4033⟩,⟨(R Z591 u44 44),Z2043,Z3395,(R Z591 u44 44)⟩,⟨Z1014,Z2416,Z3651,Z1014⟩,⟨Z1404,Z2790,Z3881,Z1404⟩⟩,⟨⟨Z288,(R (R Z1813 u67 67) u97 97),Z3237,Z4075⟩,⟨Z723,(R (R u106 Z2168 106) u122 122),Z3465,Z723⟩,⟨(R u21 Z1131 21),(R u57 Z2490 57),Z3724,(R u21 Z1131 21)⟩,⟨Z1435,Z2886,Z3933,Z1435⟩⟩,⟨⟨Z460,(R u37 Z1908 37),(R u64 Z3277 64),Z4147⟩,⟨Z789,(R u108 (R u106 Z2265 106) 108),Z3545,Z789⟩,⟨(R u57 Z1245 57),(R (R Z2642 u83 83) u113 113),Z3776,(R u57 Z1245 57)⟩,⟨Z1538,(R u57 Z2926 57),Z3963,Z1538⟩⟩,⟨⟨Z518,(R u37 Z1971 37),Z3325,Z518⟩,⟨Z903,(R u106 Z2367 106),Z3595,Z903⟩,⟨Z1363,Z2665,Z3823,Z1363⟩,⟨Z1578,(R u57 Z3002 57),(R u81 Z4000 81),Z1578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z1600 u87 87) u93 93),(R u57 Z3014 57),(R u81 Z4014 81)⟩,⟨Z528,(R u101 Z1998 101),Z3339,Z528⟩,⟨Z956,Z2382,Z3610,Z956⟩,⟨(R Z1390 u89 89),Z2680,Z3858,(R Z1390 u89 89)⟩⟩,⟨⟨Z155,(R u106 Z1755 106),(R u121 Z3132 121),Z4047⟩,⟨Z630,Z2054,Z3425,Z630⟩,⟨(R u21 Z1044 21),Z2428,Z3663,(R u21 Z1044 21)⟩,⟨Z1413,Z2806,(R u81 Z3899 81),Z1413⟩⟩,⟨⟨(R Z326 u5 5),(R Z1843 u44 44),(R Z3262 u128 128),Z4110⟩,⟨Z746,(R Z2194 u44 44),Z3505,Z746⟩,⟨(R u21 Z1144 21),Z2565,Z3753,(R u21 Z1144 21)⟩,⟨(R u21 Z1449 21),(R Z2911 u128 128),(R u81 Z3942 81),(R u21 Z1449 21)⟩⟩,⟨⟨Z476,(R u101 Z1932 101),(R u64 Z3283 64),Z4163⟩,⟨Z812,(R u37 Z2291 37),Z3563,Z812⟩,⟨Z1310,Z2650,Z3789,Z1310⟩,⟨(R (R Z1550 u86 86) u93 93),(R u121 Z2937 121),Z3973,(R (R Z1550 u86 86) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1653,(R u121 Z3029 121),Z4022⟩,⟨Z557,Z2016,Z3375,Z557⟩,⟨Z989,Z2391,Z3633,Z989⟩,⟨Z1396,Z2686,Z3862,Z1396⟩⟩,⟨⟨Z160,Z1771,Z3183,Z4057⟩,⟨Z648,(R u57 Z2080 57),Z3434,Z648⟩,⟨(R u21 Z1077 21),(R u64 Z2443 64),Z3670,(R u21 Z1077 21)⟩,⟨Z1425,(R Z2830 u53 53),Z3919,Z1425⟩⟩,⟨⟨Z404,(R u37 Z1879 37),(R u64 Z3270 64),Z4133⟩,⟨Z758,(R u108 (R u106 Z2252 106) 108),Z3515,Z758⟩,⟨Z1194,(R (R (R Z2591 u82 82) u113 113) u122 122),Z3758,Z1194⟩,⟨Z1506,(R u57 Z2919 57),Z3949,Z1506⟩⟩,⟨⟨(R u106 Z504 106),(R u101 Z1941 101),Z3317,(R u106 Z504 106)⟩,⟨Z819,Z2333,Z3570,Z819⟩,⟨(R (R (R Z1336 u82 82) u89 89) u122 122),Z2656,Z3813,(R (R (R Z1336 u82 82) u89 89) u122 122)⟩,⟨Z1566,(R u57 Z2948 57),Z3980,Z1566⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1658 u128 128),(R u121 Z3039 121),Z4027⟩,⟨(R Z588 u44 44),Z2029,Z3385,(R Z588 u44 44)⟩,⟨Z1001,Z2401,Z3642,Z1001⟩,⟨Z1401,Z2753,Z3868,Z1401⟩⟩,⟨⟨Z262,(R Z1787 u33 33),(R (R Z3210 u122 122) u128 128),Z4064⟩,⟨Z697,(R u108 (R u106 Z2144 106) 108),Z3445,Z697⟩,⟨(R u21 Z1085 21),(R Z2457 u44 44),Z3716,(R u21 Z1085 21)⟩,⟨Z1431,Z2849,Z3924,Z1431⟩⟩,⟨⟨(R u1 Z415 1),(R u101 Z1895 101),(R u64 Z3274 64),Z4140⟩,⟨Z782,(R u108 (R u106 Z2262 106) 108),Z3522,Z782⟩,⟨Z1228,Z2618,Z3763,Z1228⟩,⟨Z1519,(R u57 Z2923 57),Z3959,Z1519⟩⟩,⟨⟨Z515,(R u37 Z1962 37),Z3322,Z515⟩,⟨Z897,(R u106 Z2361 106),Z3578,Z897⟩,⟨(R (R Z1340 u82 82) u122 122),Z2662,Z3820,(R (R Z1340 u82 82) u122 122)⟩,⟨Z1575,(R u57 Z2955 57),(R u81 Z3988 81),Z1575⟩⟩⟩,⟨⟨⟨Z113,Z1731,(R Z3076 u44 44),Z4035⟩,⟨(R u108 Z595 108),Z2045,Z3399,(R u108 Z595 108)⟩,⟨Z1015,Z2417,Z3653,Z1015⟩,⟨Z1408,Z2793,Z3886,Z1408⟩⟩,⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),(R (R Z1815 u67 67) u97 97),(R Z3258 u128 128),Z4077⟩,⟨Z724,Z2170,Z3467,Z724⟩,⟨(R u21 Z1132 21),Z2541,Z3733,(R u21 Z1132 21)⟩,⟨Z1437,Z2897,Z3936,Z1437⟩⟩,⟨⟨Z462,(R u37 Z1909 37),(R u64 Z3278 64),Z4150⟩,⟨Z790,(R u108 Z2274 108),Z3546,Z790⟩,⟨(R u57 Z1248 57),(R (R Z2644 u83 83) u113 113),Z3780,(R u57 Z1248 57)⟩,⟨Z1539,(R u57 Z2927 57),Z3965,Z1539⟩⟩,⟨⟨Z519,(R u37 Z1972 37),Z3327,Z519⟩,⟨(R Z906 u17 17),(R u106 Z2368 106),Z3601,(R Z906 u17 17)⟩,⟨Z1364,Z2667,Z3825,Z1364⟩,⟨Z1585,(R u57 Z3003 57),(R u81 Z4002 81),Z1585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z1606,(R u57 Z3015 57),(R u81 Z4016 81)⟩,⟨Z531,(R u101 Z2000 101),Z3340,Z531⟩,⟨(R Z957 u17 17),Z2386,Z3613,(R Z957 u17 17)⟩,⟨(R (R Z1391 u83 83) u89 89),Z2682,Z3859,(R (R Z1391 u83 83) u89 89)⟩⟩,⟨⟨Z156,(R (R Z1761 u66 66) u97 97),(R u121 Z3137 121),Z4049⟩,⟨Z634,Z2057,Z3427,Z634⟩,⟨(R u21 Z1046 21),Z2430,Z3665,(R u21 Z1046 21)⟩,⟨Z1414,Z2823,Z3906,Z1414⟩⟩,⟨⟨(R (R (R Z352 u67 67) u69 69) u87 87),(R Z1844 u44 44),(R u64 Z3265 64),Z4112⟩,⟨Z747,(R Z2195 u44 44),Z3508,Z747⟩,⟨(R u21 Z1145 21),Z2567,Z3754,(R u21 Z1145 21)⟩,⟨(R u21 Z1461 21),(R u57 Z2914 57),Z3943,(R u21 Z1461 21)⟩⟩,⟨⟨(R Z484 u42 42),(R u101 Z1936 101),(R u64 Z3284 64),Z4164⟩,⟨Z813,Z2299,Z3564,Z813⟩,⟨Z1311,Z2651,Z3792,Z1311⟩,⟨Z1553,(R u121 Z2940 121),Z3974,Z1553⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1654 u128 128),(R u121 Z3036 121),Z4024⟩,⟨(R (R Z560 u67 67) u73 73),Z2020,Z3380,(R (R Z560 u67 67) u73 73)⟩,⟨Z990,Z2392,Z3635,Z990⟩,⟨Z1397,Z2688,Z3863,Z1397⟩⟩,⟨⟨Z161,Z1773,(R (R Z3205 u122 122) u128 128),Z4058⟩,⟨Z688,(R u57 Z2083 57),Z3436,Z688⟩,⟨(R u21 Z1078 21),(R u64 Z2445 64),Z3689,(R u21 Z1078 21)⟩,⟨Z1426,Z2837,(R u81 Z3921 81),Z1426⟩⟩,⟨⟨Z405,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u64 Z3271 64),Z4134⟩,⟨Z777,(R u108 (R u106 Z2253 106) 108),Z3517,Z777⟩,⟨Z1206,(R (R (R Z2592 u82 82) u113 113) u122 122),Z3759,Z1206⟩,⟨Z1507,(R u57 Z2920 57),Z3953,Z1507⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),(R u37 Z1959 37),Z3318,(R (R Z506 u66 66) u73 73)⟩,⟨Z823,Z2344,Z3572,Z823⟩,⟨(R (R Z1337 u89 89) u122 122),Z2657,Z3816,(R (R Z1337 u89 89) u122 122)⟩,⟨Z1570,(R u57 Z2950 57),(R u81 Z3982 81),Z1570⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1712,(R u121 Z3040 121),Z4030⟩,⟨(R Z589 u44 44),Z2034,Z3386,(R Z589 u44 44)⟩,⟨Z1011,Z2408,Z3644,Z1011⟩,⟨Z1402,Z2770,Z3874,Z1402⟩⟩,⟨⟨(R Z270 u5 5),(R Z1791 u33 33),Z3211,Z4067⟩,⟨Z703,(R u108 (R u106 Z2154 106) 108),Z3458,Z703⟩,⟨(R u21 Z1086 21),(R u108 Z2474 108),Z3721,(R u21 Z1086 21)⟩,⟨Z1432,(R (R Z2858 u87 87) u117 117),Z3925,Z1432⟩⟩,⟨⟨Z429,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u64 Z3275 64),Z4141⟩,⟨Z784,(R u108 (R u106 Z2263 106) 108),Z3524,Z784⟩,⟨(R u57 Z1239 57),Z2619,Z3764,(R u57 Z1239 57)⟩,⟨Z1522,(R u57 Z2924 57),Z3960,Z1522⟩⟩,⟨⟨Z516,(R u37 Z1969 37),Z3323,Z516⟩,⟨Z898,(R u106 Z2362 106),Z3579,Z898⟩,⟨Z1341,Z2663,Z3821,Z1341⟩,⟨Z1576,Z2999,(R u81 Z3994 81),Z1576⟩⟩⟩,⟨⟨⟨Z141,(R (R Z1734 u33 33) u42 42),(R u108 Z3098 108),Z4041⟩,⟨Z619,Z2047,Z3403,Z619⟩,⟨(R (R Z1037 u82 82) u83 83),Z2418,Z3656,(R (R Z1037 u82 82) u83 83)⟩,⟨Z1409,Z2796,Z3888,Z1409⟩⟩,⟨⟨Z305,Z1818,(R Z3259 u128 128),Z4078⟩,⟨Z736,(R Z2191 u44 44),Z3488,Z736⟩,⟨(R u21 Z1133 21),Z2560,Z3741,(R u21 Z1133 21)⟩,⟨Z1438,(R Z2906 u128 128),Z3937,Z1438⟩⟩,⟨⟨Z470,(R u37 Z1910 37),(R u64 Z3280 64),Z4151⟩,⟨Z795,(R u37 Z2285 37),Z3547,Z795⟩,⟨(R u57 Z1251 57),(R (R Z2646 u83 83) u113 113),Z3782,(R u57 Z1251 57)⟩,⟨Z1542,(R u57 Z2928 57),Z3966,Z1542⟩⟩,⟨⟨Z520,(R u37 Z1973 37),Z3328,Z520⟩,⟨Z941,(R u106 Z2372 106),Z3604,Z941⟩,⟨Z1365,Z2674,Z3830,Z1365⟩,⟨Z1586,(R u57 Z3011 57),(R u81 Z4004 81),Z1586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z1643,(R u121 Z3026 121),Z4018⟩,⟨Z532,Z2009,Z3341,Z532⟩,⟨(R Z959 u17 17),Z2388,Z3620,(R Z959 u17 17)⟩,⟨(R (R Z1393 u83 83) u89 89),Z2684,Z3860,(R (R Z1393 u83 83) u89 89)⟩⟩,⟨⟨Z158,Z1765,(R u121 Z3143 121),Z4050⟩,⟨(R Z643 u5 5),Z2064,Z3432,(R Z643 u5 5)⟩,⟨(R u21 Z1050 21),Z2435,Z3666,(R u21 Z1050 21)⟩,⟨Z1421,Z2824,Z3917,Z1421⟩⟩,⟨⟨Z363,(R u37 Z1873 37),(R u64 Z3267 64),Z4113⟩,⟨Z748,(R u108 (R u106 Z2250 106) 108),Z3509,Z748⟩,⟨Z1182,(R (R Z2588 u113 113) u122 122),Z3756,Z1182⟩,⟨Z1470,(R u57 Z2917 57),Z3945,Z1470⟩⟩,⟨⟨(R u106 Z498 106),(R u101 Z1937 101),(R u64 Z3286 64),Z4166⟩,⟨Z817,Z2325,Z3568,Z817⟩,⟨Z1312,Z2652,Z3810,Z1312⟩,⟨Z1558,(R (R u121 (R (R Z2945 u89 89) u113 113) 121) u122 122),Z3977,Z1558⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z1656 u128 128),(R u121 Z3037 121),Z4025⟩,⟨Z565,Z2022,Z3382,Z565⟩,⟨Z992,Z2394,Z3639,Z992⟩,⟨Z1398,Z2691,Z3864,Z1398⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),Z1774,(R (R Z3206 u122 122) u128 128),Z4061⟩,⟨Z693,(R u121 (R u106 Z2093 106) 121),Z3437,Z693⟩,⟨(R u21 Z1079 21),(R u64 Z2449 64),Z3690,(R u21 Z1079 21)⟩,⟨Z1427,Z2838,Z3922,Z1427⟩⟩,⟨⟨(R u1 Z408 1),(R u101 Z1889 101),(R u64 Z3272 64),Z4137⟩,⟨Z778,(R u108 (R u106 Z2260 106) 108),Z3519,Z778⟩,⟨Z1226,Z2615,Z3760,Z1226⟩,⟨Z1517,(R u57 Z2921 57),Z3954,Z1517⟩⟩,⟨⟨Z512,(R u37 Z1960 37),Z3319,Z512⟩,⟨Z894,(R u106 Z2356 106),Z3574,Z894⟩,⟨(R (R (R Z1338 u82 82) u89 89) u122 122),Z2658,Z3817,(R (R (R Z1338 u82 82) u89 89) u122 122)⟩,⟨Z1571,(R u57 Z2951 57),(R u81 Z3984 81),Z1571⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1724,(R u121 Z3041 121),Z4032⟩,⟨(R Z590 u44 44),Z2035,Z3390,(R Z590 u44 44)⟩,⟨Z1013,Z2411,Z3647,Z1013⟩,⟨Z1403,(R Z2777 u53 53),Z3875,Z1403⟩⟩,⟨⟨(R Z272 u5 5),Z1799,Z3231,Z4072⟩,⟨Z719,(R u108 (R u106 Z2156 106) 108),Z3460,Z719⟩,⟨(R u21 Z1130 21),(R Z2485 u128 128),Z3722,(R u21 Z1130 21)⟩,⟨Z1433,Z2859,Z3932,Z1433⟩⟩,⟨⟨Z459,(R u37 Z1906 37),(R u64 Z3276 64),Z4144⟩,⟨Z788,(R u108 (R u106 Z2264 106) 108),Z3525,Z788⟩,⟨(R u57 Z1242 57),(R Z2641 u113 113),Z3775,(R u57 Z1242 57)⟩,⟨Z1526,(R u57 Z2925 57),(R u81 Z3962 81),Z1526⟩⟩,⟨⟨Z517,(R u37 Z1970 37),Z3324,Z517⟩,⟨Z899,(R u106 Z2366 106),Z3593,Z899⟩,⟨Z1362,Z2664,Z3822,Z1362⟩,⟨Z1577,(R u57 Z3001 57),(R u81 Z3998 81),Z1577⟩⟩⟩,⟨⟨⟨Z149,(R u106 Z1749 106),(R (R Z3100 u122 122) u128 128),Z4042⟩,⟨Z621,Z2051,Z3417,Z621⟩,⟨(R (R Z1038 u82 82) u83 83),Z2424,Z3658,(R (R Z1038 u82 82) u83 83)⟩,⟨Z1410,(R (R Z2802 u86 86) u117 117),Z3892,Z1410⟩⟩,⟨⟨Z309,Z1822,(R Z3260 u128 128),Z4106⟩,⟨Z742,(R Z2192 u44 44),Z3498,Z742⟩,⟨(R u21 Z1140 21),Z2562,Z3750,(R u21 Z1140 21)⟩,⟨Z1444,(R Z2909 u128 128),Z3939,Z1444⟩⟩,⟨⟨Z471,(R u37 Z1911 37),(R u64 Z3281 64),Z4152⟩,⟨Z796,(R u37 Z2287 37),Z3548,Z796⟩,⟨Z1288,Z2647,Z3783,Z1288⟩,⟨Z1545,(R u57 Z2929 57),Z3969,Z1545⟩⟩,⟨⟨Z521,(R u101 Z1995 101),Z3335,Z521⟩,⟨Z944,(R u106 Z2374 106),Z3606,Z944⟩,⟨Z1366,Z2678,Z3841,Z1366⟩,⟨Z1589,(R u57 Z3012 57),(R u81 Z4010 81),Z1589⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
