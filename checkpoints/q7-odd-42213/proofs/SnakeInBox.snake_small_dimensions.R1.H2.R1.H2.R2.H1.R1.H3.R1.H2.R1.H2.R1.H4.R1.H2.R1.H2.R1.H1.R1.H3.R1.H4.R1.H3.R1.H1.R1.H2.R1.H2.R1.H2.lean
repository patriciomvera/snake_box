import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2751072 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211615) (lf 57349) (lf 57349)) (node (lf 127005875298439) (lf 136354743648356) (lf 127005875298439) (lf 127005875298439)) (lf 7449731143) (lf 16712016101)) (node (node (lf 24740957921293) (lf 10939924496) (lf 24740957921293) (lf 24740957921293)) (lf 7583703085) (lf 103367511432038939215052822) (lf 132507192074417)) (node (node (lf 99516071190661) (lf 131951999451166) (lf 99516071190661) (lf 99516071190661)) (lf 4094124085) (lf 121510733455517) (lf 14093884496544902398014)) (node (node (lf 18144022470681) (lf 13087719478) (lf 18144022470681) (lf 18144022470681)) (lf 14295801989) (lf 123709890961617) (lf 3408159))) (node (node (node (lf 872488965) (lf 3408231) (lf 872488965) (lf 872488965)) (node (lf 876603) (lf 17047576702) (lf 876603) (lf 876603)) (lf 53331750395921) (lf 68727060930661)) (node (node (lf 9961593105863934074886) (lf 10939990040) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 3959857203) (lf 53332287332377) (lf 811059)) (node (node (lf 1253401) (lf 14362632278) (lf 1253401) (lf 1253401)) (lf 103915996946589) (lf 69825498701915) (lf 141304358969585)) (node (node (lf 6509830169) (lf 15033172035) (lf 6509830169) (lf 6509830169)) (lf 13356277897) (lf 13134568226422340206660) (lf 3522863))) (node (node (node (lf 1105927) (lf 3359091) (lf 1105927) (lf 1105927)) (lf 7315365933) (lf 16175079633) (lf 9298240007368015970476)) (node (node (lf 7674638256168252850316) (lf 139648178307096) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 93696104730988573316399126) (lf 136903762026649) (lf 8121147479)) (node (node (lf 50029859676187) (lf 17046683683) (lf 50029859676187) (lf 50029859676187)) (lf 105015911309471) (lf 140202833862875) (lf 3260675)) (node (node (lf 417827) (lf 17047249022) (lf 417827) (lf 417827)) (lf 1695949) (lf 131407277777095) (lf 3547567))) (node (node (node (lf 92918464454791) (lf 3391869) (lf 92918464454791) (lf 92918464454791)) (lf 11879702695) (lf 51132995510293) (lf 9372026984762365821102)) (node (node (lf 46730922074117) (lf 136349911810076) (lf 46730922074117) (lf 46730922074117)) (lf 434201) (lf 51133398294557) (lf 8523833435)) (node (node (lf 8117414157133615890572) (lf 139649252048936) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1597507) (lf 8265145767599913156766) (lf 3227925)) (node (node (lf 99517413499013) (lf 131955757547606) (lf 99517413499013) (lf 99517413499013)) (lf 7315497029) (lf 66528037642341) (lf 3211601)))) (node (node (node (node (lf 548883) (lf 3440993) (lf 548883) (lf 548883)) (node (lf 1384489) (lf 15772467302) (lf 1384489) (lf 1384489)) (lf 14027448519) (lf 136905372803241)) (node (node (lf 95118293082253) (lf 13087408144) (lf 95118293082253) (lf 95118293082253)) (lf 91882494582086001678942224) (lf 14899937495) (lf 8892402629997261095088)) (node (node (lf 7822230220957683957892) (lf 11274616867) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 68723570860061) (lf 139103322218701) (lf 141304358887647)) (node (node (lf 2214846489) (lf 125356540198966) (lf 2214846489) (lf 2214846489)) (lf 56630687948871) (lf 141302345375905) (lf 3227941))) (node (node (node (lf 4630683653) (lf 3178861) (lf 4630683653) (lf 4630683653)) (node (lf 1925293) (lf 138555109113976) (lf 1925293) (lf 1925293)) (lf 15101206735) (lf 68727060930605)) (node (node (lf 927837190414786694) (lf 10201096216) (lf 927837190414786694) (lf 927837190414786694)) (lf 3557187621) (lf 136903762043093) (lf 2040037)) (node (node (lf 119307817394325) (lf 15302156388) (lf 119307817394325) (lf 119307817394325)) (lf 1564735) (lf 53332690001951) (lf 141304224751841)) (node (node (lf 123705863954589) (lf 15435874371) (lf 123705863954589) (lf 123705863954589)) (lf 15638143173) (lf 15369543845) (lf 3309875))) (node (node (node (lf 2617434119) (lf 3252619) (lf 2617434119) (lf 2617434119)) (lf 15906250925) (lf 8855446076609906966672) (lf 62129856897103)) (node (node (lf 1543675923) (lf 98966515908636) (lf 1543675923) (lf 1543675923)) (lf 1499302) (lf 16711884953) (lf 8523800631)) (node (node (lf 120407194837147) (lf 11274838056) (lf 120407194837147) (lf 120407194837147)) (lf 140200551833775) (lf 123710025162911) (lf 3416479)) (node (node (lf 1351717) (lf 126458065109076) (lf 1351717) (lf 1351717)) (lf 1695939) (lf 130857454854342) (lf 3162439))) (node (node (node (lf 11342520455) (lf 3506557) (lf 11342520455) (lf 11342520455)) (lf 11745419407) (lf 12544200348022960848916) (lf 62129856946257)) (node (node (lf 46732801187861) (lf 92369580261406) (lf 46732801187861) (lf 46732801187861)) (lf 8120606745) (lf 68725987057741) (lf 68726792364093)) (node (node (lf 86441664369572614550798350) (lf 116560312827956) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 811075) (lf 9371950412022486253726) (lf 3227927)) (node (node (lf 1368103) (lf 125359358771296) (lf 1368103) (lf 1368103)) (lf 14832771277) (lf 13282196226605860028456) (lf 3424597)))) (node (node (node (node (lf 1597573) (lf 3539297) (lf 1597573) (lf 1597573)) (node (lf 97318121824393) (lf 139653412798566) (lf 97318121824393) (lf 97318121824393)) (lf 16040714439) (lf 1925227)) (node (node (lf 112710479093893) (lf 126453501706256) (lf 112710479093893) (lf 112710479093893)) (lf 97318390276241) (lf 1777753) (lf 1007735)) (node (node (lf 47832447000599) (lf 12214255651) (lf 47832447000599) (lf 47832447000599)) (lf 4094009373) (lf 121510330736797) (lf 140754603065566)) (node (node (lf 6509830175) (lf 131953610063926) (lf 6509830175) (lf 6509830175)) (lf 12027736546106338197510) (lf 9445746397716005126304) (lf 3227943))) (node (node (node (lf 11074084997) (lf 3285391) (lf 11074084997) (lf 11074084997)) (lf 1053944579064430754) (lf 123709085573265) (lf 110016824868412175078228012)) (node (node (lf 44533509398543) (lf 123155503644696) (lf 44533509398543) (lf 44533509398543)) (lf 4094074901) (lf 123709622509721) (lf 2072789)) (node (node (lf 972865490711117960) (lf 1335403) (lf 972865490711117960) (lf 972865490711117960)) (lf 4228309039) (lf 69825364451415) (lf 1157564759124345056)) (node (node (lf 88521223381137) (lf 1925315) (lf 88521223381137) (lf 88521223381137)) (lf 1044953874766020804) (lf 61029942616103) (lf 3522869))) (node (node (node (lf 11208302727) (lf 3449251) (lf 11208302727) (lf 11208302727)) (lf 12684992653) (lf 6107619411) (lf 69826438291535)) (node (node (lf 10403094675) (lf 116558702215196) (lf 10403094675) (lf 10403094675)) (lf 3691421721) (lf 14967087323) (lf 2039929)) (node (node (lf 15944730714125) (lf 123156577386536) (lf 15944730714125) (lf 15944730714125)) (lf 516157) (lf 140202699612375) (lf 3383707)) (node (node (lf 55528894275589) (lf 136353669906516) (lf 55528894275589) (lf 55528894275589)) (lf 1925339) (lf 130857387475110) (lf 3342663))) (node (node (node (lf 92919001325701) (lf 3408255) (lf 92919001325701) (lf 92919001325701)) (lf 16040452239) (lf 1761367) (lf 62129454063665)) (node (node (lf 86321931657363) (lf 13087522846) (lf 86321931657363) (lf 86321931657363)) (lf 8120508441) (lf 51132995575837) (lf 14020088513050138345532)) (node (node (lf 122608365592731) (lf 126455917625396) (lf 122608365592731) (lf 122608365592731)) (lf 55531042086981) (lf 106389051217826615441096736) (lf 3162395)) (node (node (lf 56628540137479) (lf 131956428636256) (lf 56628540137479) (lf 56628540137479)) (lf 13758931085) (lf 136905372803303) (lf 3359063)))) (node (node (node (node (lf 1335443) (lf 3457381) (lf 1335443) (lf 1335443)) (node (lf 1044931881915957412) (lf 16644923512) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 1712209) (lf 1007723)) (node (node (lf 25840603766799) (lf 138548129792016) (lf 25840603766799) (lf 25840603766799)) (lf 797232803100295312) (lf 66526963769431) (lf 1007715)) (node (node (lf 47832447049751) (lf 1597603) (lf 47832447049751) (lf 47832447049751)) (lf 68723570810909) (lf 9298154428528259072156) (lf 140203706269886)) (node (node (lf 53328528777233) (lf 14227767363) (lf 53328528777233) (lf 53328528777233)) (lf 14430036103) (lf 1876069) (lf 3244331))) (node (node (node (lf 11074183301) (lf 3441009) (lf 11074183301) (lf 11074183301)) (lf 7315267629) (lf 14027432081) (lf 139104396091597)) (node (node (lf 114909770817679) (lf 15771828248) (lf 114909770817679) (lf 114909770817679)) (lf 12148056213) (lf 15101272277) (lf 1745077)) (node (node (lf 972865490711117960) (lf 16643981347) (lf 972865490711117960) (lf 972865490711117960)) (lf 8523341871) (lf 52232641437727) (lf 3187075)) (node (node (lf 1008894837821505680) (lf 16644595832) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1044953874766020744) (lf 108203214782563847118798886) (lf 3408193))) (node (node (node (lf 891803995215036551) (lf 3187075) (lf 891803995215036551) (lf 891803995215036551)) (lf 7449468967) (lf 48933972369477) (lf 140203907735759)) (node (node (lf 29139004465171) (lf 126454307012636) (lf 29139004465171) (lf 29139004465171)) (lf 991287) (lf 1810525) (lf 140754200363224)) (node (node (lf 88521223348365) (lf 15771959336) (lf 88521223348365) (lf 88521223348365)) (lf 516129) (lf 122609976598687) (lf 3244303)) (node (node (lf 95119098552453) (lf 125358687682646) (lf 95119098552453) (lf 95119098552453)) (lf 6241787981) (lf 57731273498665) (lf 3260747))) (node (node (node (lf 10268844169) (lf 3539327) (lf 10268844169) (lf 10268844169)) (lf 7583703087) (lf 103367511432038939215151174) (lf 13577312605488242360368)) (node (node (lf 117108525670547) (lf 125354929586206) (lf 117108525670547) (lf 117108525670547)) (lf 12819341499) (lf 123709890978005) (lf 69827243663423)) (node (node (lf 8191210140627843104910) (lf 136351522422836) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 14295867589) (lf 12986944727638820388896) (lf 3326235)) (node (node (lf 100616656707719) (lf 126459138850916) (lf 100616656707719) (lf 100616656707719)) (lf 6376005711) (lf 136904835915945) (lf 3490135))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 155653) (lf 155653)) (node (lf 6715398561535624495238) (lf 138553766936676) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 5302181903) (lf 136904835899561)) (node (node (lf 42333143965709) (lf 92368640737296) (lf 42333143965709) (lf 42333143965709)) (lf 3288670225) (lf 103367511432038389123694614) (lf 141303419117745)) (node (node (lf 117108257235077) (lf 136350046027806) (lf 117108257235077) (lf 117108257235077)) (lf 4094124061) (lf 139103053766813) (lf 14093884496544365527102)) (node (node (lf 18144022470673) (lf 116560447045686) (lf 18144022470673) (lf 18144022470673)) (lf 15369543813) (lf 141302345474257) (lf 3440927))) (node (node (node (lf 1409392645) (lf 3424615) (lf 1409392645) (lf 1409392645)) (node (lf 10994736881380318609442) (lf 136355548954736) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 62128917192721) (lf 62129722662989)) (node (node (lf 87420906365063) (lf 92369177608216) (lf 87420906365063) (lf 87420906365063)) (lf 3959873587) (lf 66526426865689) (lf 679987)) (node (node (lf 18143619768341) (lf 15033172003) (lf 18143619768341) (lf 18143619768341)) (lf 139100905906333) (lf 53332690034719) (lf 141304358969569)) (node (node (lf 6509830161) (lf 15033983072) (lf 6509830161) (lf 6509830161)) (lf 14564335815) (lf 13134568226422340206628) (lf 3309873))) (node (node (node (lf 1543626759) (lf 3391859) (lf 1543626759) (lf 1543626759)) (lf 90673421238059478307602444) (lf 15101206673) (lf 9298226494919463764140)) (node (node (lf 7674638256168252850312) (lf 86871887822876) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12752183462) (lf 16711950553) (lf 8121147447)) (node (node (lf 10404369013426366930962) (lf 17046986878) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 140200551866551) (lf 123710025195679) (lf 3293443)) (node (node (lf 811043) (lf 117661971955796) (lf 811043) (lf 811043)) (lf 1679555) (lf 131407277777063) (lf 3178821))) (node (node (node (lf 9731907719) (lf 3416479) (lf 9731907719) (lf 9731907719)) (lf 12819243183) (lf 12544200349672429731908) (lf 9372022478413690945710)) (node (node (lf 46732801155093) (lf 138548935098396) (lf 46732801155093) (lf 46732801155093)) (lf 991285) (lf 53332555767885) (lf 8523833403)) (node (node (lf 1302559) (lf 100067638165556) (lf 1302559) (lf 1302559)) (lf 565315) (lf 9371954918371161194654) (lf 3293461)) (node (node (lf 6641602578041397330052) (lf 136353804124246) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 7315628109) (lf 62129454227497) (lf 3293521)))) (node (node (node (node (lf 9518817198302440767492) (lf 3473761) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 2751782949) (lf 131956831289446) (lf 2751782949) (lf 2751782949)) (lf 14966989007) (lf 16175145129)) (node (node (lf 112710479126669) (lf 116557896908816) (lf 112710479126669) (lf 112710479126669)) (lf 97318524493969) (lf 14497276102) (lf 9445818464107209818288)) (node (node (lf 47830433718291) (lf 11275624488) (lf 47830433718291) (lf 47830433718291)) (lf 4094074925) (lf 123709890863261) (lf 141304358887615)) (node (node (lf 53328528793625) (lf 126456051843126) (lf 53328528793625) (lf 53328528793625)) (lf 47834057990151) (lf 9445746397716005191888) (lf 3309861))) (node (node (node (lf 4630814725) (lf 3309933) (lf 4630814725) (lf 4630814725)) (node (lf 1532079) (lf 139654620758136) (lf 1532079) (lf 1532079)) (lf 16174948559) (lf 68726792429645)) (node (node (lf 927837191354318991) (lf 13087473688) (lf 927837191354318991) (lf 927837191354318991)) (lf 3557187605) (lf 119311441764505) (lf 2040021)) (node (node (lf 119307280490633) (lf 15435874339) (lf 119307280490633) (lf 119307280490633)) (lf 4228341815) (lf 69825498701903) (lf 141304224686305)) (node (node (lf 88521357598865) (lf 15436636262) (lf 88521357598865) (lf 88521357598865)) (lf 15638143185) (lf 1062977070777794724) (lf 3391797))) (node (node (node (lf 4764917767) (lf 3375481) (lf 4764917767) (lf 4764917767)) (lf 12684992677) (lf 5839167571) (lf 62129856897071)) (node (node (lf 1812111379) (lf 100066027552796) (lf 1812111379) (lf 1812111379)) (lf 12752183462) (lf 1794139) (lf 7986798679)) (node (node (lf 102814874558611) (lf 13087604776) (lf 102814874558611) (lf 102814874558611)) (lf 140200551833759) (lf 140202833862863) (lf 3449251)) (node (node (lf 55528357437477) (lf 14227955796) (lf 55528357437477) (lf 55528357437477)) (lf 1794255) (lf 130857454854310) (lf 3211591))) (node (node (node (lf 84122371432581) (lf 3539325) (lf 84122371432581) (lf 84122371432581)) (lf 16040452263) (lf 12544200349672429617172) (lf 62129856716849)) (node (node (lf 46732801122309) (lf 98966650126366) (lf 46732801122309) (lf 46732801122309)) (lf 335897) (lf 53332555702301) (lf 1711436586065690716)) (node (node (lf 86441664369572614550765582) (lf 117659824472116) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1614019) (lf 1843297) (lf 3277079)) (node (node (lf 56628540153895) (lf 126458870415456) (lf 56628540153895) (lf 56628540153895)) (lf 15906513101) (lf 132506789404901) (lf 3473749)))) (node (node (node (node (lf 1204359) (lf 3375461) (lf 1204359) (lf 1204359)) (node (lf 128104984289447) (lf 16107044971) (lf 128104984289447) (lf 128104984289447)) (lf 13893165199) (lf 893035)) (node (node (lf 918828891648401540) (lf 15771762704) (lf 918828891648401540) (lf 918828891648401540)) (lf 132503030833321) (lf 53332287348821) (lf 974947)) (node (node (lf 47830836371475) (lf 12215148598) (lf 47830836371475) (lf 47830836371475)) (lf 8389107757) (lf 139103053652125) (lf 140754603065534)) (node (node (lf 2214830105) (lf 136351656640566) (lf 2214830105) (lf 2214830105)) (lf 14430101703) (lf 9445746397715736690848) (lf 3309863))) (node (node (node (lf 13221568645) (lf 3342703) (lf 13221568645) (lf 13221568645)) (lf 1417261) (lf 132505178595473) (lf 139104396091621)) (node (node (lf 44533509398541) (lf 125354526933016) (lf 44533509398541) (lf 44533509398541)) (lf 3557072917) (lf 16711885015) (lf 2072757)) (node (node (lf 118757994471572) (lf 1925283) (lf 118757994471572) (lf 118757994471572)) (lf 4228309023) (lf 52232909938719) (lf 1157564758855909600)) (node (node (lf 123705863938201) (lf 16107044931) (lf 123705863938201) (lf 123705863938201)) (lf 972891882010476680) (lf 57731273252903) (lf 3359031))) (node (node (node (lf 13355786375) (lf 3473785) (lf 13355786375) (lf 13355786375)) (lf 15906349229) (lf 5839151123) (lf 69826438291503)) (node (node (lf 10335977619) (lf 117658213859356) (lf 10335977619) (lf 10335977619)) (lf 8120623157) (lf 14832853147) (lf 1693419988264484952)) (node (node (lf 51129237069845) (lf 125355600674856) (lf 51129237069845) (lf 51129237069845)) (lf 4228358193) (lf 122610245099679) (lf 3522823)) (node (node (lf 88253503491431971867082756) (lf 138552693194836) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1053962173398220994) (lf 1908841) (lf 3162443))) (node (node (node (lf 10268778629) (lf 3441023) (lf 10268778629) (lf 10268778629)) (lf 1450033) (lf 52232775721031) (lf 13577312605488510992464)) (node (node (lf 99516071190675) (lf 116558836432926) (lf 99516071190675) (lf 99516071190675)) (lf 1531963) (lf 68725718556701) (lf 1711436585126035516)) (node (node (lf 122608365592719) (lf 12080472116) (lf 122608365592719) (lf 122608365592719)) (lf 55531042021381) (lf 12986944728738600517664) (lf 3244315)) (node (node (lf 88858040197222780681601030) (lf 136354475212896) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 14832738445) (lf 16175145191) (lf 3408215)))) (node (node (node (node (lf 1597587) (lf 3506533) (lf 1597587) (lf 1597587)) (node (lf 1044928033423917192) (lf 16912449643) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 62128917192783) (lf 1941739)) (node (node (lf 43432789811215) (lf 85772107743256) (lf 43432789811215) (lf 43432789811215)) (lf 1080961229026328744) (lf 53332287348761) (lf 1007699)) (node (node (lf 47832446984199) (lf 14227767331) (lf 47832446984199) (lf 47832446984199)) (lf 68723570745373) (lf 9298167940976408625308) (lf 141304359002361)) (node (node (lf 6509830173) (lf 14228676692) (lf 6509830173) (lf 6509830173)) (lf 15503777927) (lf 59930162520133) (lf 3309867))) (node (node (node (lf 13221666949) (lf 3457393) (lf 13221666949) (lf 13221666949)) (lf 4094009381) (lf 132506252353741) (lf 139104396091565)) (node (node (lf 6493974569610265067656) (lf 131951596797976) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 103366241058964) (lf 123709622493337) (lf 1135043460841767092)) (node (node (lf 1269787) (lf 16644333688) (lf 1269787) (lf 1269787)) (lf 8523341855) (lf 69825364418591) (lf 3195139)) (node (node (lf 1335331) (lf 16912449603) (lf 1335331) (lf 1335331)) (lf 1044953874766004360) (lf 108203214755541699262988326) (lf 3440961))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (lf 7449600047) (lf 51133264076869) (lf 140203907735727)) (node (node (lf 46731190509587) (lf 10469859356) (lf 46731190509587) (lf 46731190509587)) (lf 8120623145) (lf 53332555817045) (lf 8523849851)) (node (node (lf 6936696433977169445004) (lf 131952670539816) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 499761) (lf 140202699579551) (lf 3326223)) (node (node (lf 125905692598437) (lf 126458199326806) (lf 125905692598437) (lf 125905692598437)) (lf 7315529805) (lf 66528037642343) (lf 3293515))) (node (node (node (lf 11342585993) (lf 83572547584016) (lf 11342585993) (lf 11342585993)) (lf 62125695688721) (lf 103366625961301253300994070) (lf 13577312604388730732592)) (node (node (lf 86321931657349) (lf 126454441230366) (lf 86321931657349) (lf 86321931657349)) (lf 12819325083) (lf 139103322218715) (lf 69826438225983)) (node (node (lf 999903581619609742) (lf 138550545711156) (lf 999903581619609742) (lf 999903581619609742)) (lf 15369609413) (lf 141302345490641) (lf 3440925)) (node (node (lf 127005875314855) (lf 15301697636) (lf 127005875314855) (lf 127005875314855)) (lf 7449747535) (lf 15638257833) (lf 3539287))))) (node (node (node (node (node (lf 548869) (lf 3375457) (lf 548869) (lf 548869)) (node (lf 8486285992611741450374) (lf 139653278580836) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 7449862223) (lf 15638241449)) (node (node (lf 9887797121270329483268) (lf 98965710602256) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7583703081) (lf 122060287959238) (lf 9445818464107210014928)) (node (node (lf 117110136316053) (lf 138549069316126) (lf 117110136316053) (lf 117110136316053)) (lf 8389107771) (lf 123709890928845) (lf 14093884494345342271550)) (node (node (lf 2214846493) (lf 117659958689846) (lf 2214846493) (lf 2214846493)) (lf 8412670172895966150788) (lf 123709890896033) (lf 3522847))) (node (node (node (lf 2483134469) (lf 3457383) (lf 2483134469) (lf 2483134469)) (node (lf 1433773) (lf 138554572243056) (lf 1433773) (lf 1433773)) (lf 12396644407632502292496) (lf 62129722662957)) (node (node (lf 96217938927759) (lf 98966247473176) (lf 96217938927759) (lf 96217938927759)) (lf 92484965266054652776169490) (lf 66526963769369) (lf 13651140118577370775602)) (node (node (lf 84628054144109948558278664) (lf 15033720928) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 851282596235411612) (lf 53332690001999) (lf 141304358904033)) (node (node (lf 88521357631641) (lf 15301640259) (lf 88521357631641) (lf 88521357631641)) (lf 15638143175) (lf 13134550210374361710628) (lf 3227955))) (node (node (node (lf 2617368583) (lf 3506547) (lf 2617368583) (lf 2617368583)) (lf 11879686309) (lf 16174948497) (lf 1957999)) (node (node (lf 7674638256168252833928) (lf 10940022812) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12752183462) (lf 15101272217) (lf 8523800679)) (node (node (lf 87421711769747) (lf 98967321215016) (lf 87421711769747) (lf 87421711769747)) (lf 140200551866527) (lf 123710025162959) (lf 3326211)) (node (node (lf 1351843) (lf 123159530176596) (lf 1351843) (lf 1351843)) (lf 1794253) (lf 128108608413863) (lf 3227973))) (node (node (node (lf 92919001325703) (lf 3441021) (lf 92919001325703) (lf 92919001325703)) (lf 16040468655) (lf 12544200349672429731860) (lf 1974385)) (node (node (lf 29139004465157) (lf 139648446742556) (lf 29139004465157) (lf 29139004465157)) (lf 3557105689) (lf 68725987057749) (lf 114248139091603012690067514)) (node (node (lf 86441664234464075638292494) (lf 12080144436) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 581699) (lf 9371954918371161129118) (lf 3326229)) (node (node (lf 8412490009117514285188) (lf 138552827412566) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 7315496973) (lf 66527500738601) (lf 3375445)))) (node (node (node (node (lf 1106053) (lf 3490145) (lf 1106053) (lf 1106053)) (node (lf 97318121824421) (lf 136354877866086) (lf 97318121824421) (lf 97318121824421)) (lf 16040730831) (lf 16712016041)) (node (node (lf 112711552868493) (lf 117657408552976) (lf 112711552868493) (lf 112711552868493)) (lf 132503030849705) (lf 122060287959238) (lf 9445818464106941382832)) (node (node (lf 47830836387863) (lf 12080021539) (lf 47830836387863) (lf 47830836387863)) (lf 4094074909) (lf 139103322218653) (lf 141304358756543)) (node (node (lf 2214846481) (lf 12214689846) (lf 2214846481) (lf 2214846481)) (lf 56630687883271) (lf 8302034753247350751392) (lf 3326245))) (node (node (node (lf 9463472261) (lf 3211631) (lf 9463472261) (lf 9463472261)) (node (lf 1925295) (lf 139654889193596) (lf 1925295) (lf 1925295)) (lf 14027448465) (lf 68726792429613)) (node (node (lf 927837191354310790) (lf 116558433779736) (lf 927837191354310790) (lf 927837191354310790)) (lf 33538661834773) (lf 15101272279) (lf 2039989)) (node (node (lf 119307817394313) (lf 15436374118) (lf 119307817394313) (lf 119307817394313)) (lf 4228341791) (lf 53332689936415) (lf 141303956250849)) (node (node (lf 123705863954585) (lf 1925187) (lf 123705863954585) (lf 123705863954585)) (lf 14564335753) (lf 1892455) (lf 3424565))) (node (node (node (lf 4765048839) (lf 3408249) (lf 4765048839) (lf 4765048839)) (lf 11611185293) (lf 6107603027) (lf 69826572574799)) (node (node (lf 3422724115) (lf 10469531676) (lf 3422724115) (lf 3422724115)) (lf 450613) (lf 6376104027) (lf 7986798647)) (node (node (lf 981886983952629915) (lf 116559507521576) (lf 981886983952629915) (lf 981886983952629915)) (lf 140200551768223) (lf 123710025097375) (lf 3514795)) (node (node (lf 55528894308389) (lf 15772319828) (lf 55528894308389) (lf 55528894308389)) (lf 1925327) (lf 127558852591782) (lf 3227975))) (node (node (node (lf 92918464454789) (lf 3359103) (lf 92918464454789) (lf 92918464454789)) (lf 12819226767) (lf 121510330671253) (lf 62129722695761)) (node (node (lf 83417800140907063963435012) (lf 100066161770526) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 991273) (lf 68725987057693) (lf 1711436586065690684)) (node (node (lf 105014166282395) (lf 123157382692916) (lf 105014166282395) (lf 105014166282395)) (lf 1630403) (lf 53332690051153) (lf 3326231)) (node (node (lf 56628540203047) (lf 15033262176) (lf 56628540203047) (lf 56628540203047)) (lf 14832738501) (lf 15638257893) (lf 3490133)))) (node (node (node (node (lf 1335431) (lf 3391845) (lf 1335431) (lf 1335431)) (node (lf 128104447402121) (lf 16108052592) (lf 128104447402121) (lf 128104447402121)) (lf 16040845519) (lf 909419)) (node (node (lf 918828892453707908) (lf 131951059927056) (lf 918828892453707908) (lf 918828892453707908)) (lf 132503030833297) (lf 66526426882133) (lf 974931)) (node (node (lf 47832446984211) (lf 1597475) (lf 47832446984211) (lf 47832446984211)) (lf 8389107741) (lf 9298167940976811344076) (lf 140754602934462)) (node (node (lf 53328528777241) (lf 138550679928886) (lf 53328528777241) (lf 53328528777241)) (lf 15503843527) (lf 9445746396616225063072) (lf 3326247))) (node (node (node (lf 11074117765) (lf 3375473) (lf 11074117765) (lf 11074117765)) (lf 3288703013) (lf 15101206733) (lf 132507057823949)) (node (node (lf 82209907429036952849072136) (lf 126454038577176) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11363464594523139899412) (lf 14564384921) (lf 1876181)) (node (node (lf 118757524668552) (lf 16107044899) (lf 118757524668552) (lf 118757524668552)) (lf 8523341879) (lf 69825364451359) (lf 1157563659344281824)) (node (node (lf 123705863938193) (lf 16107724912) (lf 123705863938193) (lf 123705863938193)) (lf 1044949476048404616) (lf 61029808365639) (lf 3350935))) (node (node (node (lf 11208351879) (lf 3506553) (lf 11208351879) (lf 11208351879)) (lf 3288719399) (lf 1744981) (lf 110620845065368920025317422)) (node (node (lf 1220629) (lf 123155772080156) (lf 1220629) (lf 1220629)) (lf 450601) (lf 14967070875) (lf 17249018089)) (node (node (lf 85837127663781805736280084) (lf 126455112319016) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 4228358177) (lf 140202699612319) (lf 3211529)) (node (node (lf 88255274378863047984037892) (lf 139652204838996) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1679437) (lf 62129454243941) (lf 3195211))) (node (node (node (lf 11342520453) (lf 3473791) (lf 11342520453) (lf 11342520453)) (lf 3288719401) (lf 48934106488855) (lf 13577312605488510992432)) (node (node (lf 117108257235091) (lf 117658348077086) (lf 117108257235091) (lf 117108257235091)) (lf 4228358203) (lf 105181121531399715726917660) (lf 1153060608667254972)) (node (node (lf 999887088878043278) (lf 15772057652) (lf 999887088878043278) (lf 999887088878043278)) (lf 11953868503918561476612) (lf 12986944728738600452128) (lf 3277083)) (node (node (lf 100617059377319) (lf 138553498501216) (lf 100617059377319) (lf 100617059377319)) (lf 8707854109071898083468) (lf 132506789404841) (lf 3424599)))) (node (node (node (node (lf 873787397950718084) (lf 3539301) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1044931881915957384) (lf 16913358972) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 53331750412305) (lf 1958123)) (node (node (lf 43432789794823) (lf 86871619387416) (lf 43432789794823) (lf 43432789794823)) (lf 1080961229026328720) (lf 66526426882073) (lf 1007667)) (node (node (lf 84022336846697872777953286) (lf 14228414548) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 103916399665309) (lf 1826911) (lf 141304359002353)) (node (node (lf 2214797329) (lf 14362001475) (lf 2214797329) (lf 2214797329)) (lf 8486466157489704943750) (lf 55531981545509) (lf 3326251))) (node (node (node (lf 13221798021) (lf 3482023) (lf 13221798021) (lf 13221798021)) (lf 3020201997) (lf 123709085556881) (lf 132507057627309)) (node (node (lf 7674566190327676371080) (lf 136349643374616) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1499191) (lf 16711885013) (lf 8523817079)) (node (node (lf 17044376608787) (lf 16912449571) (lf 17044376608787) (lf 17044376608787)) (lf 69823216705567) (lf 105785658223678075989245982) (lf 3227907)) (node (node (lf 303139) (lf 16913031292) (lf 303139) (lf 303139)) (lf 647245) (lf 108203214782563847118569510) (lf 3506497))) (node (node (node (lf 9740061028098481635332) (lf 3309947) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 7449468943) (lf 51133264076821) (lf 140203773452463)) (node (node (lf 46732801122323) (lf 15771861020) (lf 46732801122323) (lf 46732801122323)) (lf 8120623129) (lf 68725987057755) (lf 8389615707)) (node (node (lf 8117414157133615939732) (lf 136350717116456) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 499745) (lf 140202699514015) (lf 3522833)) (node (node (lf 99517145063557) (lf 14362173526) (lf 99517145063557) (lf 99517145063557)) (lf 5436448781) (lf 62129454243881) (lf 3342667))) (node (node (node (lf 11342651529) (lf 85771570872336) (lf 11342651529) (lf 11342651529)) (lf 3288703017) (lf 103367511432038939215151126) (lf 132507192107217)) (node (node (lf 99516339658901) (lf 10604077086) (lf 99516339658901) (lf 99516339658901)) (lf 104466222637210) (lf 123709890977949) (lf 14093884496544902529118)) (node (node (lf 999903581552459918) (lf 139650057355316) (lf 999903581552459918) (lf 999903581552459918)) (lf 13758931077) (lf 123710025113761) (lf 3522845)) (node (node (lf 127004935774343) (lf 15772450916) (lf 127004935774343) (lf 127004935774343)) (lf 5436465167) (lf 16175145189) (lf 3178845))))) (node (node (node (node (node (lf 155655) (lf 3408225) (lf 155655) (lf 155655)) (node (lf 8486322024707295297670) (lf 15435915366) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 7449731087) (lf 16712081641)) (node (node (lf 86321394720901) (lf 100065222246416) (lf 86321394720901) (lf 86321394720901)) (lf 7583703057) (lf 122060287959238) (lf 9445818464107210014896)) (node (node (lf 99516339626117) (lf 139648580960286) (lf 99516339626117) (lf 99516339626117)) (lf 68723570860085) (lf 123709890928797) (lf 115457101795695841518534718)) (node (node (lf 53328528793629) (lf 123157516910646) (lf 53328528793629) (lf 53328528793629)) (lf 1630279) (lf 141302345474209) (lf 3178789))) (node (node (node (lf 2483200005) (lf 3260777) (lf 2483200005) (lf 2483200005)) (node (lf 1532077) (lf 139654083887216) (lf 1532077) (lf 1532077)) (lf 12396716465226540220432) (lf 68727060930637)) (node (node (lf 113810124972175) (lf 100065759117336) (lf 113810124972175) (lf 113810124972175)) (lf 1482805) (lf 14564384981) (lf 2072825)) (node (node (lf 88520954912905) (lf 15301640227) (lf 88520954912905) (lf 88520954912905)) (lf 1135011022429847708) (lf 69825498701911) (lf 141304224751857)) (node (node (lf 88521357631633) (lf 15302418532) (lf 88521357631633) (lf 88521357631633)) (lf 15638077637) (lf 13134568224772871192612) (lf 3277107))) (node (node (node (lf 4764852231) (lf 3539315) (lf 4764852231) (lf 4764852231)) (lf 12685025453) (lf 132506252353681) (lf 69826572574823)) (node (node (lf 1204243) (lf 92369446043676) (lf 1204243) (lf 1204243)) (lf 1556663) (lf 136904298930329) (lf 8523800663)) (node (node (lf 102815008792731) (lf 100066832859176) (lf 102815008792731) (lf 102815008792731)) (lf 105015642808479) (lf 140202833862871) (lf 3350935)) (node (node (lf 1368227) (lf 125358553464916) (lf 1368227) (lf 1368227)) (lf 1925325) (lf 131407143297191) (lf 3342661))) (node (node (node (lf 10268778631) (lf 3473789) (lf 10268778631) (lf 10268778631)) (lf 12819226791) (lf 12544182333624451366932) (lf 62129856946281)) (node (node (lf 46731190509573) (lf 10940039198) (lf 46731190509573) (lf 46731190509573)) (lf 8120606761) (lf 53332555767837) (lf 2072701)) (node (node (lf 86441664369572614550798358) (lf 13087703092) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 680003) (lf 9371954918370892693662) (lf 3211543)) (node (node (lf 8412526040113556504708) (lf 139652339056726) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14027432133) (lf 66528037642281) (lf 3391829)))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (node (lf 92919941079177) (lf 138553901154406) (lf 92919941079177) (lf 92919941079177)) (lf 14966972615) (lf 9150666052579048063144)) (node (node (lf 95118293049477) (lf 123154966773776) (lf 95118293049477) (lf 95118293049477)) (lf 132503030849681) (lf 14899929286) (lf 9445818463007429755056)) (node (node (lf 47830433718279) (lf 12080930868) (lf 47830433718279) (lf 47830433718279)) (lf 8389107765) (lf 139103053717709) (lf 140203773386943)) (node (node (lf 53328528793617) (lf 15772074038) (lf 53328528793617) (lf 53328528793617)) (lf 12027664488512300269574) (lf 9445746397716005191840) (lf 3211559))) (node (node (node (lf 10000343173) (lf 3260783) (lf 10000343173) (lf 10000343173)) (lf 1925307) (lf 132506252353743) (lf 110016824881924623630434348)) (node (node (lf 1187857) (lf 117657945423896) (lf 1187857) (lf 1187857)) (lf 29140480991253) (lf 136904298930391) (lf 2072805)) (node (node (lf 87971199090824) (lf 1925155) (lf 87971199090824) (lf 87971199090824)) (lf 8523341883) (lf 69825498701855) (lf 1157564759124410592)) (node (node (lf 123705863954577) (lf 1597547) (lf 123705863954577) (lf 123705863954577)) (lf 15638077577) (lf 61029942616135) (lf 3506485))) (node (node (node (lf 79187223900077411688054791) (lf 3424633) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 15906218149) (lf 5704933395) (lf 69826572574767)) (node (node (lf 3422740499) (lf 13087506460) (lf 3422740499) (lf 3422740499)) (lf 3691421737) (lf 8255168603) (lf 7986667575)) (node (node (lf 1286173) (lf 117659019165736) (lf 1286173) (lf 1286173)) (lf 1144019321196232862) (lf 140202833862815) (lf 3547567)) (node (node (lf 55528894341157) (lf 131955623329876) (lf 55528894341157) (lf 55528894341157)) (lf 1794243) (lf 1071984270166769830) (lf 3293511))) (node (node (node (lf 9731907717) (lf 3383707) (lf 9731907717) (lf 9731907717)) (lf 16040583343) (lf 990910679573102740) (lf 62129722499121)) (node (node (lf 83418980732527781374738436) (lf 10603749406) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 991257) (lf 68725718556749) (lf 1711436586065559612)) (node (node (lf 122608365609119) (lf 125356405981236) (lf 122608365609119) (lf 122608365609119)) (lf 1613893) (lf 12986944728738600517712) (lf 3408153)) (node (node (lf 56628003266567) (lf 15772418144) (lf 56628003266567) (lf 56628003266567)) (lf 15906480325) (lf 128108608659625) (lf 3539285)))) (node (node (node (node (lf 1597575) (lf 3424613) (lf 1597575) (lf 1597575)) (node (lf 792726454291169416) (lf 16643981419) (lf 792726454291169416) (lf 792726454291169416)) (lf 16040714383) (lf 876643)) (node (node (lf 17043571204103) (lf 136349106503696) (lf 17043571204103) (lf 17043571204103)) (lf 132503030800529) (lf 48934106603545) (lf 974899)) (node (node (lf 47830836371463) (lf 1335363) (lf 47830836371463) (lf 47830836371463)) (lf 68723570810925) (lf 9298167940976811344028) (lf 1153061708313116862)) (node (node (lf 2214830097) (lf 139650191573046) (lf 2214830097) (lf 2214830097)) (lf 15503909063) (lf 6913040483) (lf 3162411))) (node (node (node (lf 13221601413) (lf 3408241) (lf 13221601413) (lf 13221601413)) (lf 3288702989) (lf 16174948557) (lf 132507057823917)) (node (node (lf 114908697059469) (lf 10201423896) (lf 114908697059469) (lf 114908697059469)) (lf 12685058197) (lf 136903762043033) (lf 1876149)) (node (node (lf 118757994471560) (lf 16107462768) (lf 118757994471560) (lf 118757994471560)) (lf 4228243487) (lf 69825364418639) (lf 3162371)) (node (node (lf 123705863905425) (lf 16643981379) (lf 123705863905425) (lf 123705863905425)) (lf 1044953874094915720) (lf 108203214782563847118798918) (lf 3375425))) (node (node (node (lf 13356032135) (lf 3539321) (lf 13356032135) (lf 13356032135)) (lf 7449485359) (lf 51133264076883) (lf 140203907735783)) (node (node (lf 46730922074131) (lf 125354795368476) (lf 46730922074131) (lf 46730922074131)) (lf 450585) (lf 122060556427418) (lf 17249018073)) (node (node (lf 85837127663781805736230924) (lf 11275165736) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 516145) (lf 140202699579599) (lf 3326221)) (node (node (lf 99517413531813) (lf 123159664394326) (lf 99517413531813) (lf 99517413531813)) (lf 5436448837) (lf 66527500755045) (lf 3244363))) (node (node (node (lf 92919001391241) (lf 3506559) (lf 92919001391241) (lf 92919001391241)) (lf 3288719377) (lf 52232641372183) (lf 13577312605488510795824)) (node (node (lf 99516339626131) (lf 123155906297886) (lf 99516339626131) (lf 99516339626131)) (lf 4228341811) (lf 105181121517887267174711324) (lf 2089087)) (node (node (lf 999903581619609754) (lf 131953475846196) (lf 999903581619609754) (lf 999903581619609754)) (lf 11953940561512599404548) (lf 12986944728738332016672) (lf 3293467)) (node (node (lf 127005338443943) (lf 139653010145376) (lf 127005338443943) (lf 127005338443943)) (lf 5436465223) (lf 16712016103) (lf 3473751)))) (node (node (node (node (lf 1089541) (lf 3359079) (lf 1089541) (lf 1089541)) (node (lf 1044931881915941000) (lf 17046683755) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 62128917192781) (lf 1941613)) (node (node (lf 9961593097067841052678) (lf 10200834072) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 3691421747) (lf 66526963769429) (lf 811091)) (node (node (lf 84023517546404981246148614) (lf 14362001443) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 139100906021021) (lf 53332690034775) (lf 141304359002337)) (node (node (lf 53328528744465) (lf 14362894422) (lf 53328528744465) (lf 53328528744465)) (lf 15637995717) (lf 59930430971973) (lf 3391789))) (node (node (node (lf 7231862348606289805445) (lf 3506545) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7315234853) (lf 132505178579089) (lf 139104127393965)) (node (node (lf 7674638247921714299016) (lf 138548666662936) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3691307031) (lf 14564368537) (lf 8121147495)) (node (node (lf 32437673631771) (lf 16912769148) (lf 32437673631771) (lf 32437673631771)) (lf 69823216672799) (lf 123710025195735) (lf 3252619)) (node (node (lf 319523) (lf 17046683715) (lf 319523) (lf 319523)) (lf 12175328519692063703106) (lf 108203214782563297027211302) (lf 3522881))) (node (node (node (lf 84122371432583) (lf 3375485) (lf 84122371432583) (lf 84122371432583)) (lf 91277957943850287122137102) (lf 48933972254741) (lf 8855513644349823500462)) (node (node (lf 46731190542357) (lf 131951865233436) (lf 46731190542357) (lf 46731190542357)) (lf 434217) (lf 68725718605909) (lf 8389615675)) (node (node (lf 8117414155484147122316) (lf 138549740404776) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1441185969645944864) (lf 9371954918371161194702) (lf 3178773)) (node (node (lf 125906229469349) (lf 15772336214) (lf 125906229469349) (lf 125906229469349)) (lf 6241755205) (lf 66527500754985) (lf 3178833))) (node (node (node (lf 15944059559941) (lf 86871082516496) (lf 15944059559941) (lf 15944059559941)) (lf 3288702993) (lf 103367511405016791359471638) (lf 132507192074449)) (node (node (lf 117108525703317) (lf 15771877406) (lf 117108525703317) (lf 117108525703317)) (lf 1548349) (lf 139103053766869) (lf 14093884496544902529086)) (node (node (lf 1318945) (lf 12214362166) (lf 1318945) (lf 1318945)) (lf 15369674949) (lf 141302345490593) (lf 3359007)) (node (node (lf 127005875364007) (lf 131956697071716) (lf 127005875364007) (lf 127005875364007)) (lf 6375989319) (lf 132506789388457) (lf 3277149))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x251a372c6190dc9 0x11e2517c2ed05b2 0x2712518c3890a4a 0x275a519c9c30932) (w 0x28ce519849f092a 0x28d602f806b0039 0x41c0f083210575 0x41c0ee82ba83c3)) (q (w 0x28e636d8700946f 0x11f219fc6c9067e 0x9340ad4a3b8896 0x1a6c2314a3d8496) (w 0x1a6c3804a3f8dd6 0x17ec1da4a418d2a 0x19c039801c9487 0x291e4318814948b))) (q (q (w 0x1a5423d4a49906e 0x1ae41c2447b8902 0x126c23d44818d6e 0x155c2424a4b8a52) (w 0x293e43787f0949b 0x21823d9c86f0f65 0x294e4038a5190c6 0x13a452ac5730dd6)) (q (w 0xfb40af4a578c56 0x9ac1654a5987e2 0x296e1a487130597 0x1bd418f83230462) (w 0x297e32386fe94bb 0x298607981010039 0x217c531c86f10d9 0x1bbc533c70114cb)))) (q (q (q (w 0x1b6c363853b14d3 0x15141c9848694d7 0x29be528883694db 0x292a538c6730dd6) (w 0x1a9c4bd4a4b821a 0x28a253ac97914e7 0x4da53bc6ad0d66 0x165c2db4a79835a)) (q (w 0x25e425e896894f7 0x132425f89d094fb 0x22f425e88ac94ff 0x13144f94a8194fe) (w 0x130c4584a838992 0x25a2542ca83117a 0x21bc4254a87897e 0x21bc3f24a8990da))) (q (q (w 0x218c3dc4a8b8fe2 0x2a3e42d87d4951b 0x21b4548c86f1009 0x11e454584669527) (w 0x1d4442086a4952b 0x2a5e38d86d89083 0x1b6254cc4990aed 0x156c2444a9b8e46)) (q (w 0x275a54fc97d153b 0x1fda550c4c5096a 0xb0a551c825107a 0x183436c4aa58696) (w 0x2aa61a582c6954f 0x201c555c8630fcd 0x2abe55488c0955b 0x11e4548ca910fe1))))) (q (q (q (q (w 0x2ace0fd85cc9563 0x22bc4518ab5872e 0x203255bc8a7116a 0x15dc3de8ab9901e) (w 0x2abc4534abb86be 0x228c2fd8ab6957b 0xe5c2454ab7916a 0x2b0642887e8957f)) (q (w 0x2b0e0ab84690ef6 0x27da562c5490911 0x131447b4ac7898a 0x12361cc848c9593) (w 0x75c0ef89fd0461 0xcd43804acb838a 0x2b3e43787b6959b 0x217a568c5d713d1))) (q (q (w 0x1d9c08e4ad390de 0x2b5e30386d895ab 0x2b66464810511a1 0x2b6e0d280fd11d5) (w 0x11ba56ec4c912f1 0x6940ba4adf86f2 0x2b8e220859495c3 0x20d2572c4c511a9)) (q (w 0x2ba640f8ae790de 0x2742575c6ad14e5 0x2742576c979020a 0x2bc63538aef8d62) (w 0x1acc579c6b112d1 0x2bde524867a95eb 0xefc3cd88030fb5 0x1a9c4bc4af98446)))) (q (q (q (w 0x7e41644afb8d66 0x2bfe1cc801c95fb 0x1e72580c1d70575 0x122a3cec2230e8e) (w 0x15c10d4b038732 0x2c1e0fc82c2960b 0xcfa584c6c71455 0x4c2585c5751526)) (q (w 0x21243b44b0d834a 0x3f407f89688ed3 0xf9c1dc4ad995b2 0x1d1c3b64b0f876e) (w 0x2c4612282308edb 0x723d5c8630f55 0x16fa589c93b1372 0x18e437a4b158d8a))) (q (q (w 0x278a58cc513162f 0x1faa58dc4b50992 0x119c58ec819107a 0x2ab42bc4b1f8b4a) (w 0x22ec2f088b29643 0x173e0fd85ce9647 0x8c2592c1f50585 0x2b3c4364b278686)) (q (w 0x2ca6590846a959f 0x2bfa595c80f0fd9 0x69447b4aff86da 0x71c10d4b2d8366) (w 0x21444274b2f838a 0x2cce555884c9663 0x207a59ac53f0919 0x1b843804b3790de)))))) (q (q (q (q (q (w 0x2cbc30589369673 0x2cee284858a965f 0x164a3cdc79b0445 0x21b259ec1ad0a9e) (w 0x2b9e37f886d95ce 0x2cfe2fd81fd0439 0x1a125a0c4110cc5 0x91414e4b4387de)) (q (w 0x2d1e0fd82c8968b 0x103c26883ed07a5 0x2d125a4c5930b2a 0xb0c10e821b0692) (w 0x17ec5a5c1fb168b 0x2d3e59986d2969b 0x1a3a5a8c293043d 0x725a9c63b0526))) (q (q (w 0x55a473c8e711e2 0xb2448948f189da 0x93c3434b55838e 0x21925abc60b043e) (w 0x18843794b5990a2 0x2d7627686ee96b7 0x18844f0872113cd 0x2d7e37786f30db6)) (q (w 0xb7c4c281fb129d 0xe5c356896b059a 0x2d8e34886ee96c3 0x1b6c3648a651599) (w 0x3ec078801c96cb 0x2a36546886096cf 0x260a5b4c0d50269 0x1ab44b48b6b859a)))) (q (q (q (w 0x3ec09c4b6d8926 0x4cc0788a4496df 0xb7c4a64b71826e 0x2db45bac1fb16e7) (w 0x2d8424986ad12d2 0x64444e4b618d56 0x2dde42887f496db 0x2dee23c8b7990e6)) (q (w 0x1e645bec8490e79 0x93c10f4b7f8016 0x1f5a320c6410492 0x2df61df800b16fa) (w 0x2e063a488610ddd 0x15e45c1ca530ddd 0x2e1e42487d6970b 0x1b1c5c4c52708f1))) (q (q (w 0x52428184d69717 0x2e3e16688a6971b 0xc7e18f83230461 0x1c020e6c1cd0b49) (w 0x14bc2bb8b919526 0x1d1c3a24b938676 0x118c34f85a08e8b 0x1d1e3a487e7102a)) (q (w 0x205643b8ab90add 0x1fe25caca4f10bd 0xd5451c4b97901e 0x217c43985730dde) (w 0x1fd43a8874b100a 0x112c36384790fe2 0x1baa1aac4e50db6 0x3a423247518db6))))) (q (q (q (q (w 0x294c2bc4b9989ce 0x229c0fd88a294a7 0x1ab445282cd05be 0x2e7655885729737) (w 0x15ca5cfc2d712c5 0x2e0c2b94ba1955a 0x1a3412486849707 0x2e9654885729747)) (q (w 0x2e8e3428ba30c85 0x1ab45cfc2e1173d 0x2ea606f88c8974f 0x11925d5cac110c9) (w 0x1fb45d6c6ef0d36 0x1ebc3a5874d10ca 0x1cf400547ad8f5a 0x1fa4232473d8e7e))) (q (q (w 0x1aa44ec473f8e96 0x11945458b888e97 0x5da5c4c44b0d8e 0x149c1aa4baf828e) (w 0x20ce3ce883286ab 0x1a225d8c3e10dd5 0xbac4a24bb38832 0x25140fd8962976b)) (q (w 0x1ab417082eb05ae 0x18844ad4b9b9736 0x1d3e3a787b0976f 0x25123d8cb7f0445) (w 0x1e641114b7f85c2 0x2ee65d584648f33 0x1a642d04bbb8dd6 0x1f5e3eb83be977b)))) (q (q (q (w 0x2efe190831d0461 0x1bba546ca8d0de5 0x21842318bc18d36 0x20ea3a4c7490fce) (w 0x2f0e405883b907a 0xaea5e2c5790cf6 0x1a7c2d28bc78392 0x1c6c3908a249793)) (q (w 0x28b43938a268e37 0x52426b471b8e36 0x139c5944bcb8aaa 0x2ea60718ba89653) (w 0x1dba5e6c69d0e01 0x1cdc005476f9556 0x139c2b947378e72 0x2f3e19482c68e73))) (q (q (w 0x1c623b7c76f08c9 0x2d7c3a54bd18aaa 0x2dfa5afc8610e97 0x2e945c54b7f8d5a) (w 0x112c5c54ba58a4e 0x2f5627388ca97a7 0x96c32a832f1065 0x21a25ebc6fd0e02)) (q (w 0xc3c376474d8e9a 0x2f6e1a5871897b3 0x3025eec51d0911 0x1a743774bdf8112) (w 0x1dc642c877097c3 0x725f1c2950181 0x149c4b0402d805a 0x5140694be5929e))))))) (q (q (q (q (q (q (w 0x1c6207cc0f917cf 0xb7c4af4be9868a 0x2fb616f896097d7 0x2faa5f7c2df129d) (w 0x52c1a74beb8d4e 0x7ec5f54bf1828a 0x2fac5754bf395d6 0x2fd6166894697d7)) (q (w 0x265a5fbc0770185 0xb344ca4bf9859a 0x139c5908b9897f7 0xb345754b218896) (w 0x132436c4bfd932a 0x1a9c5f98bfc97ff 0x2ff63538bfa97e7 0x2e0a600c1a50265))) (q (q (w 0x2612601c30f0322 0x260c4cb8355072e 0x2fcc5b08387059a 0x3542324c058d56) (w 0x14740b78a410266 0x12245f74c078652 0x214443887e9180e 0x1bbc430886510c6)) (q (w 0x2fb418784e506aa 0x1b5c355838716e6 0x301c36d8bec980f 0x1eb415a4c07858e) (w 0x302e19d87009813 0xbe4069802d02bd 0x2d9c09a834f05f6 0x136427284ed11a2)))) (q (q (q (w 0x1aac1b682c71806 0x2fb429786db0dae 0x57e31086ea805b 0x301c01682df11d1) (w 0x71c60281fb03fe 0x2fcc5cd8b6100ae 0x19540e18832805b 0xab41fd825b0d4a)) (q (w 0x184c1208669060e 0x1bbc2b786fd1472 0x201443988450dd6 0x21bc428880f10be) (w 0x2e243f887f50ff2 0x1b6c363844b17a6 0x2fb2156c52709ca 0x2ddc23c47f183f6))) (q (q (w 0x15cc3488ab08feb 0x1fe629481911806 0x1fe23f8c7f117f1 0x13945b083870896) (w 0x6c45b847f997e6 0x1fa423580e911a6 0xdbc3a5886510a2 0x2c6c44680790776)) (q (w 0x201c2bc84190846 0xc3c0c88b5f10c6 0x1b440e387f913c2 0x2e6c5b085c506da) (w 0x2fcc272802d0e42 0xefc54788008ff3 0x1fa4231844d0a7a 0x21941dd885106de))))) (q (q (q (q (w 0x2c6c446874b00f2 0x10641fc841f0846 0x139436885730af2 0x4e229ec9dd133a) (w 0x5fc3688b1b00f2 0x234c5b381a3111a 0x218c403853d0336 0x71c4f0830f16be)) (q (w 0x14f6272805706da 0x4bc0a280710039 0xd2c16688868e97 0x9a405448018e32) (w 0x2a3e03e81389067 0x13245b84ab18992 0x2ac416f888296bf 0xdb40e3887d16ce))) (q (q (w 0x66c0bf8b9b00ae 0x71c5af4b718346 0x132409c4b8986da 0x188435488d697db) (w 0x1fa442888650de6 0x2e245f680d508ca 0x13945cd8b6100f2 0x14f42258b7117e6)) (q (w 0xb437b87210ff2 0xc3c2e28b611736 0x2dc60cd817f17e6 0x66c5b88b8911bd) (w 0xb43908b9b02fe 0x1e4264813696e3 0x23e2601cb9b17db 0x219437986210d52)))) (q (q (q (w 0x230c5cc87e910a2 0x300c0d581b11202 0x2fcc2728b9b16c2 0x1c843fc853d0896) (w 0x2d845cd802d0dee 0x300e5f9830f0b8a 0x2e22602c2cd1321 0x1f9c5cc88df034a)) (q (w 0x301e225880710c6 0x147438c834b1809 0x13944808c070ae6 0x108c400887e980f) (w 0x20342b985790a3a 0xa1c443480189ca 0xca41a5835f059a 0xd7c143887e981b))) (q (q (w 0x147438c8329181a 0x21a43778691173a 0x301c400880f0f7a 0xe1c1878b711806) (w 0x14f422584e50b8e 0xb437b87210ff2 0x17145b08b9b17e6 0x14f63f9847e805b)) (q (w 0x2fb23a5cb670e95 0x9a420980a90356 0x2dd44c147f980ae 0xb601682cd0d56) (w 0xb2400c4b70911 0x1aac4b4402d872e 0x2dc616a896296cf 0xb40fb81ff128a)))))) (q (q (q (q (q (w 0x66c5c488c896eb 0x21a40af4b8982fe 0x1aa4407896f17db 0x2e742b98691101a) (w 0x25f2601c44b09ca 0x300c28e83550e32 0xe1c35589691712 0x6943a54c0792d6)) (q (w 0xd7c18a88c915c2 0x15e4406880f0f7a 0x2ea3a5c2870846 0xa4403b821f049a) (w 0x1fe43a588850356 0xca41a582310406 0x14a44758c0717d2 0x2dd45c48c030a3a))) (q (q (w 0xd544be872112ee 0x15c1b68387038e 0x13944ba8b610b8e 0x2e6c355896917e6) (w 0xb41cb896b0b8a 0x80e14b8bf6805b 0x2ffa016c6ad0059 0xb42e3cb9b0b8a)) (q (w 0x1bf44368674805b 0x149c36d8acc8e97 0x131c36c47f98d8e 0x25a424b896a901b) (w 0x15242c6480f914a 0x1ab43f8897c96c3 0x2dd6356896c8fe3 0xb40fd8987059a)))) (q (q (q (w 0x2e262e387f10e46 0x25445cdc2df16e9 0x1fc4391802d1712 0x69455845c78b8e) (w 0x2e2629d8c0a8fe3 0x19d25f9c2690159 0x1a643834ae795ce 0x191c37e47078b6e)) (q (w 0x300e279846497ef 0x301e09f814115f1 0x183a605c86d0cf1 0x30361d983b70882) (w 0xd3a607c85110e5 0x582608c225044e 0xb144b14c138112 0xb244b14c158d5a))) (q (q (w 0x2d6440b4c178d5a 0x306e29f84849833 0x307634585c30d1d 0x307e51d8a8b08c9) (w 0x207a092c76f0249 0x18842dc86ed15a6 0x2ee4377476f8b2e 0x11fa569c4f3103f)) (q (w 0x218c4104bb99546 0x308e02b82c89843 0x168a612c4110cc1 0x208440b85bb0416) (w 0x2184432886310a2 0x2be2613c5d90b2e 0x20e2614c6510ca6 0x20e6411867510a2))))) (q (q (q (q (w 0x16e2615c2670409 0x14409b48399072 0xb1c6118c2a985b 0x422615c48b0592) (w 0x14409b81350366 0x99c1028013001a 0x1dba617c2c9058e 0xcfa3b7c6db0c8e)) (q (w 0x292433a4c318a76 0x30d634c85b69867 0x30de28484350b29 0x30e62348bab0de1) (w 0x205a61dc3710c56 0x2c742d0481790a2 0x303e6078822987b 0x1f9a412c83d1049))) (q (q (w 0x30fe2dd8c219842 0x273a615cb551855 0x1cc5b74c418c0e 0x310e04c8c0696df) (w 0x28e2622c6210dd9 0x2412623c51d0652 0x31264f28a2d0a76 0x171624585c50591)) (q (w 0x2062625c1e90591 0xbc0994819907a 0x17c436c483d826e 0x3cc51a4c4d8e5a) (w 0x28d60db81370266 0x213a0ffc1ff0589 0x213e36986ef16b2 0x293c4254b598db6)))) (q (q (q (w 0x314654486d2989f 0x112c3698c4f08f9 0x51c17e4c4f892a 0x31561b783b298a7) (w 0x28e262bcb791475 0xaea62cc6bd18a2 0x1192017c02f0062 0x4da599c6d31666)) (q (w 0x191c4e44c5b8962 0x98c5884c5d939e 0x14ec62b8c309623 0x2382618c6cf0232) (w 0x315e06a80fd1806 0xe12627c6c1189d 0x2a62fcc0d161e 0x20460347458e8a))) (q (q (w 0x31860c1815502ae 0x3182631c547090d 0x26c04c8c070636 0x1dec3c1816b02ce) (w 0x8041644c658306 0x31a6052817a98cf 0x2e22635c0a30185 0xbe41a74c6d8d8e)) (q (w 0xb24163826718df 0x812639c6f718e3 0x1c4c162865b0cae 0x162c1f6838498eb) (w 0x1a2c347870f0bfa 0x94c387c4410766 0x298417c8c23064e 0x4d41638101020a)))))))) (q (q (q (q (q (q (q (w 0x31cc51586e71372 0xb544c981ad0366 0x1a2c2be871098ef 0x814193865704a6) (w 0xb2417c834900a2 0x31cc5158c77058e 0x1b9c16a89930412 0x29aa345c1b3035a)) (q (w 0xd245934c738676 0x1adc01881e4964f 0x1bba63bc2bb026a 0x31dc5768c7989e6) (w 0x218c43082c71822 0x1b6c19d835f0f72 0xc5448182a70dee 0x8142208c1c98f7))) (q (q (w 0xaec09a824f00a2 0x303431e8480983b 0x8044dc86b70e1e 0x4140938a611846) (w 0xd0c1188c1d0202 0x28ac16382c90692 0x2864104868b18f6 0x5fc16a89931372)) (q (w 0x1a2e0d988e1035a 0x94c387c4410d1d 0xa641158326983b 0x5045be4c7d848e) (w 0x16ec0aa81130802 0x20843bd8c650b72 0x1fc28e886310a2 0xf5438887e70fd2)))) (q (q (q (w 0x120434084691586 0x285c6068c5f06de 0x1ae449c89b71372 0x28342cb86cb09e6) (w 0x176422586b71402 0x8046318a0d13c6 0x2bb450080411846 0x354080812714c2)) (q (w 0x2c440f482bb0d6e 0xb1c16483290686 0x1a2c63e8c7b1456 0x26e450c82a70412) (w 0x5fc37382d51326 0x6dc44b81ad1206 0x49e0d988e1062a 0x1884240c4f30de5))) (q (q (w 0x1ae44308a0113a2 0xd7c3dc88630d6e 0x1a2e18a86818652 0x49c5118681058d) (w 0x5fc0d988e1062a 0x2912093c2d51326 0x49c099813701e6 0x99c16441279372)) (q (w 0x2b3c3824681858e 0x29da3bdc64706be 0x28d444b4127824e 0x49e4dc81270506) (w 0x300a3f4c5970b71 0x29162258495169e 0x1b4a567c5470911 0xbb40934b4f909a))))) (q (q (q (q (w 0x14ec19d877a824f 0x49e3568126981b 0x7a462fc3290585 0x31da63ec70518cb) (w 0x19d2638cc711822 0x6b46384c778c8e 0x4da638c2c70266 0x298424480510afe)) (q (w 0x2f1e17f8bc698ff 0x31c2522c6c11489 0x1a2c1634c818dee 0x1c7c3928a291446) (w 0x6cc4708c811456 0x29e2345c13302fe 0xadc1648c7b00a2 0x23840cb8a6114ee))) (q (q (w 0x824141868b01fa 0xade4dc8a35112e 0x218c3f38c5508d1 0xd7c09b87b90b12) (w 0xc54279832900a2 0x28a416382c91846 0x65c15b8a2b0e3e 0x298457688e10896)) (q (w 0xa0c34580d501fa 0xa9c1048a35112e 0x31fc16442b79372 0x1a2c5678c708d17) (w 0xbb44dc82b713c6 0x2252093c1270412 0x31ca15bc2850506 0x49a345c31509e6)))) (q (q (q (w 0xb544c941278d5a 0x49c35687e785da 0x1efe3e087be824f 0x28d643c89b986be) (w 0x5ea530c33b06bd 0x9a61a382c304d2 0x16ea638cb27058d 0x2de423e4c7b8b2e)) (q (w 0x1b1c36d853b1712 0x31fe36d86ee96f3 0x48409382ed1509 0x214441141278ad6) (w 0xbac35688bc9047 0x300a093c12705da 0x2d52428c4950896 0x1ab449d4c81857a))) (q (q (w 0x49e09382ed1907 0x4dc41e80510039 0x321e0748c02990b 0x1fd260fc44b183d) (w 0x25e23fac8730a76 0x3226176812705be 0x152c13585c30cbd 0xb1438a871318ea)) (q (w 0x1884546835e8b87 0x2a343038976951b 0x31cc4be85c30652 0x25a418a828309e6) (w 0x23244428aeb12de 0x49c104897511d6 0xb7c35586a90db2 0x1aac1648c2f0402)))))) (q (q (q (q (q (w 0x322426381270412 0x6dc0d981ad02fe 0x1b6c51a8b888b87 0xc5451ac6c70676) (w 0x23244bd897d056e 0x1ca439682df11d6 0x6cc0db85c30e46 0x3224093817f035a)) (q (w 0x1fb43a686f2856f 0x8242fb8c2e8b87 0x131c35586d9024e 0x1f043c2474d9912) (w 0x22140cb835e8f0b 0xb1c03c87b90652 0x23ac4308a7910c6 0xc542798c7318fe))) (q (q (w 0x259c2638b5f1192 0x25ec4be8977050a 0x1ca439182b7024e 0xb7c644874d0e5a) (w 0x32240938b66856f 0x30aa15bc2df056e 0x131c15e86d90b8a 0x1fb626384888e9b)) (q (w 0x61418a84f31519 0x1aa4464896912de 0xb2464280f101ea 0x15fc47581330676) (w 0x25dc3f682850a92 0x1ca4396897d12f6 0x259c4b5874d0e46 0x322426381270412)))) (q (q (q (w 0x258a15bc2df056e 0x264a16dc97905b6 0xb3e16d82e7059e 0xade09382b716e1) (w 0xada16dc6db0dfd 0xbc44bc42b785be 0xb9445e474d914a 0x2b5a172c74d05ce)) (q (w 0xbac452474d8986 0xb7c09382b70fdb 0xadc16f890e856f 0x1b045844127824e) (w 0x218636d8b88856f 0x2b5e4ca83151195 0x2c26507831511b1 0xddc1df8b870f89))) (q (q (w 0x2d7e31086270f8b 0x2dc648281191329 0xd601a824d03c9 0x20ca5c3c05517e5) (w 0x71401a405580aa 0x198e30e8662806b 0x197a1cec36d0739 0xdac1c2465f8c3a)) (q (w 0x20ce2568a6c870b 0x812103c1c7040d 0x18743304205838e 0x190e30d86428cc3) (w 0x78a0f2c1c503c9 0x7140f341e3838a 0x29b630e8b4083cf 0x3092588c1c51621))))) (q (q (q (q (w 0x1cb43a64b418c3a 0x18c630986308e9b 0x7ca317c6130c5d 0x70415241f3837e) (w 0xdde1b18376854b 0xe421c7c365071d 0x6f40e9439186ca 0xdd61b1837483a7)) (q (w 0x75232ac6150ca9 0x1a459f41d5837a 0x2e262498bd2967f 0x28c25e9c6c514bd) (w 0x1af43804a318d96 0x2b363648acc97e7 0x2182612c4b31605 0x1af45ac48618d8e))) (q (q (w 0x2d5e1498b5696b3 0x19025a4c36b1691 0x124c59046418c36 0x1dbe2ea876e9643) (w 0xab261dc4ef1875 0x124c1aa42ad8926 0x1c1e362870686ab 0x1dea606c6cb1819)) (q (w 0x184c5af477b8d8a 0x30a630a8c2896bf 0x2a615c2bd1855 0x1cec00547438e86) (w 0x2e3a0800a8e77 0x88a027c753009d 0x1e7c12142238f2e 0x97e3d0825e8487)))) (q (q (q (w 0xa923a0c7a50549 0x1ea415247538f4e 0x1e5e3e983be854b 0xefa3cfc7d5077d) (w 0x1f6c1df47a18fb2 0xefe3ee83be8f4b 0x1a923d3c8430d49 0x211435247a9908e)) (q (w 0x1b9642e86e48d4b 0x90a3bfc86f0efd 0x218c3d3424390c6 0x1df63e0877c8f4f) (w 0x13a3aec7c10eb9 0x1f0412f404f8f82 0x1f0642c87c884bf 0x1e5a111c8590445))) (q (q (w 0x216c39d479790b2 0x1e7e42d879e8e77 0x1e223b0c8490ec1 0x21243c847899092) (w 0x1f2642487cc8f23 0x20ba3a0c8490e81 0x20c441347cd9062 0x2e418800a8fa7)) (q (w 0x1d8a3d0c8310f41 0x200c3bb47639006 0x1f3e40187ce8eef 0x1d0a3eac8030fc5) (w 0x200c3d247439006 0x1d6e3da875a8f4b 0x1de23c6c7b50f19 0x1ed43ca47798f6a))))))) (q (q (q (q (q (q (w 0x1d963da87648f2b 0x723abc7b50ead 0xf2400e47b59362 0xdae1b5801c8793) (w 0x723ecc9150039 0xd8400e47db935e 0xdb61b6801c86c3 0x721e1c3c30039)) (q (w 0x252c00e43cf879e 0x1f8e4d3801c8fbb 0x72401c99b0039 0x270400e4827937a) (w 0x20c64da801c905f 0x72421c99f0039 0x26ac00e48459302 0x2126455801c908f))) (q (q (w 0x7242cc9a30039 0x222400e485b92ce 0x76467801c90bb 0xf4a00dc01b07a5) (w 0x441e948639232 0x5e00b83d28023 0x1ed21e9c93310c5 0x6ec3ec47b59266)) (q (w 0x1f6e49887da8fb3 0x1f721b0c91706c1 0x24a43f147dd9216 0x200e48e88028fc7) (w 0x20ba413c93f104d 0x24dc418482f9286 0x210e49088429063 0x211a422c9131089)))) (q (q (q (w 0x22844244847925a 0x216649288589093 0x217242dc90f10b5 0x231400e485d9102) (w 0x1dbe362876e803b 0x2d7a431c1911725 0xdfc1dd486f86c6 0x2c4a440c4410bfa)) (q (w 0x286400880170036 0x11041c183ba9113 0x31f43f443838bfa 0x98c14e48ab8c8e) (w 0x86c12281e6918b 0x7f42fd8b3f119f 0x3d408187dc83fb 0x110430583b89227))) (q (q (w 0xb641718962922b 0x14e429987a49233 0x25dc32389709263 0xcec19989969267) (w 0x25dc2f0896e926f 0x26242f089909297 0x1b0424a8a3a92cf 0x175c2f08a0a9303)) (q (w 0xc3c18a88c89337 0x268e217858a933f 0x1fc56149a78a96 0xd0c58849ab86e6) (w 0x17d410e821b058a 0x310c0b549af83f6 0x26c60b5809b02ce 0x195c4dac1fb0b95))))) (q (q (q (q (w 0xaec01a8160937b 0x168c34c86ea806b 0x2df24e0ca4714a2 0x2f22227c44f089a) (w 0x291c235846301aa 0x148459c4b5f9556 0x106c20f83be9673 0x2e4e29185728837)) (q (w 0x2f9a5c6c5531719 0x20ac3184bc981ee 0x2a4c2b94c438f4a 0x136c2908b3918eb) (w 0x179c2f18a0098fb 0x136c2908572990b 0x2e4e26d8b929913 0x2aac5318a4108c9))) (q (q (w 0x322e2b98807100a 0x1fa2646c3f10129 0x7ac2dd4c8f8c8e 0x15642a988889923) (w 0x191c36285b69927 0xe1c1cb8a0d0b2e 0x4400b882e992b 0x1bc0624c979442)) (q (w 0x18c6354c99810e 0x165c32385b69937 0x28c04480ba993b 0x328620f8578993f) (w 0x249a19ec33d0e01 0x328e0de81c30b46 0x1682652c0d502a9 0xda44d289bb0c42)))) (q (q (q (w 0x13942bc4ca786c6 0x32ae36d8c449953 0x2702656c9d3138e 0x121a657c62109ca) (w 0x1b7c3774cb18ab2 0x2c4a184c3091967 0x118a64dcc991936 0x18ba65ac36706c6)) (q (w 0x18be30987971052 0x32de21387970fbd 0x1212509ca131366 0x1c743884cb9872e) (w 0x32f61a587149977 0x32fe17b87410f31 0x1e9a3a0c7410f4d 0xdc43a34cc18b2e))) (q (q (w 0xc146594cc38c56 0x331602585ba9967 0x95612b82550fd1 0x16da663c81910a5) (w 0x33261ff8405880a 0xdd2024c0491989 0x165c2d0437587ae 0x186430a86fc998b)) (q (w 0xcbc3718bf29997 0x333e1f185a0999b 0x1722668c6b913a5 0x195c2f98cd3872e) (w 0x335e2cb804899ab 0x11141da4cd98d7e 0x31ee35f8c7a99b7 0x210266ec03d06d5)))))) (q (q (q (q (q (w 0x5c3f14cdf8b2e 0x1cd2670c0110036 0x338e38a87190cae 0x3342672c6bf0fd1) (w 0x71466e4cd18d66 0xf5c1ed8746838b 0x337641288528e8f 0x28fa673c01b06d9)) (q (w 0x1ec2674c3d707b6 0x9f43cd47b18626 0x5c421427584ea 0x9f64ef801b0022) (w 0x1c0438186c50ca9 0x326e0d38c9a99d7 0x1c52676ca5118fd 0x1b8c6754cef964e))) (q (q (w 0x1e7c57c882d065e 0x33ae2268462905b 0x1c0e38286910e05 0x140c444470594c6) (w 0x303c3814cf18a26 0x33d660c85a099e7 0x121a67bc4a71971 0x10dc4444cf9870e)) (q (w 0x31d451c4cfb8856 0x33f632b871098eb 0x1b6c5c14cff8e42 0x340e00b81c49a03) (w 0x341629585210f49 0x148629585210fad 0x341e27380df1915 0x325e510801b192d)))) (q (q (q (w 0x15ca382c7051009 0x13946454d0989ca 0x343627685729a17 0x343e30e87111441) (w 0x1d22688c4e51329 0x339a5afcb5f05fe 0x3242673c3930732 0x2f0c2ba4c918d9a)) (q (w 0xdf41dd4bc38cf6 0x1baa68ac4391a27 0xe4c6584d178dba 0x2c3c1c283b69963) (w 0x1be0378d149a33 0x34561dc80330761 0x119268dc3850761 0x347e2b98d1d955a))) (q (q (w 0x1c54388826f0cbd 0x15cc54986fc9a43 0x34961c283b29a47 0x2e8a693c6db0df9) (w 0x2940604d298cb2 0xd3438940a5851e 0x7fe1a381fe851f 0x300a695c65712a9)) (q (w 0x74c2d24d2d81be 0x34c665a89989a5f 0x2fa4149828d0461 0x33242bb4d338d12) (w 0x34ce32b8d329993 0x118a69ac04d071d 0x28fa69bc81b1656 0x2944555862b06e2))))) (q (q (q (q (w 0x34e62cf8a54947f 0x34ee1fd83f70b6d 0x17d46994cc99992 0x34f62a884849a67) (w 0x172269fc23f03a5 0x26f26a0c6570be6 0x19142dc49bd8bea 0x2cdc37786990e32)) (q (w 0x1b4c426884b14a2 0x1a6c4274d438d7e 0x2cc436946958d2a 0x15cc5c188090d22) (w 0x17242e385ca909f 0xf1428b4d458dee 0x2ae442a45178a36 0x351e17788a28a37))) (q (q (w 0x66c39cc49f0e71 0x1b641d785949a93 0x257c27988c6875f 0x244c39480f1129a) (w 0x4dc03383af0fba 0x1364263883d0266 0x353621485929a97 0x9b40544d4f8a9a)) (q (w 0x150c054c17702ea 0x10a421a801b1aa3 0x35461e58d509aa7 0x353c2c687290a31) (w 0x257a6aac01b0a9a 0x298c51c8d578d4e 0x65c186835f0f6e 0xca43a6895b050e)))) (q (q (q (w 0x356e1638bf49ab3 0x253c4b086c71ab2 0x2a428e85490a9e 0x25146a88d550782) (w 0x3c40798d53118e 0x1f74489888301a2 0x4cc09b806700f2 0x244e2628959107a)) (q (w 0x1b1432386db0e95 0x354632f87128e97 0x1884622835b0ce9 0x355635689449aa7) (w 0x1e409b4d599ab6 0x35760c688831ab7 0x4da6adc4c51ab5 0x2a344a94d5f898a))) (q (q (w 0x3cc078899f0d52 0x19c3ee81331a96 0x1d344ad8d5f00e6 0x257c4748d5d0652) (w 0x13144898d590d4e 0x256c6ad8883050e 0x1b6c57349138e9a 0x112c5994ae78c42)) (q (w 0x19c3ee4b33892a 0x352e099813701e6 0x356603981010271 0x131417189451a96) (w 0x2512489c91312ba 0x35544ae4d4b85c6 0x356e4a38a2f059a 0x1b6432285d30ce9))))))))) (q (q (q (q (q (q (q (q (w 0x20ec4b087230e26 0x2a3443383290676 0x253431084f30de6 0xc5435486ab12a6) (w 0x256c353828712be 0x2f3c5464d5d8e9a 0xdbc3a44d5f850e 0x1b4c2cf87489ac3)) (q (w 0x2584567894f092a 0x1bbc63f86f30d22 0x1ee43dd8a511662 0x231c2798315098a) (w 0xe2c0274d638366 0x215c02d809d022e 0x1b4c09a87430f4a 0x35406d879b0dba))) (q (q (w 0x1bbc379859f06e6 0x28fc3a488511966 0x13cc18a8aab14a2 0x1a32027c4950d82) (w 0x1b4c2e985d71a56 0x2584392804f109a 0x2424360849514d6 0x13cc18a89571292)) (q (w 0x253c55f8c2a809f 0x131416481e9009e 0x9cc13f82770882 0x256c5e78d6306be) (w 0x253418a84f31abe 0x1adc35c895f12a6 0x220c6ae895d0d66 0x23a40d988c7036e)))) (q (q (q (w 0x2514262817f035a 0x356c6ae895d05c6 0x6dc47488c71106 0x244c0bf81ad0366) (w 0xb8c4ae404f898a 0xe2e2e28c2a813b 0x2cac369886916c5 0x30e2428caab109a)) (q (w 0x11a234fc6990d3e 0x168434d881b1656 0x2b1234fc69f0de2 0x1d3c15a46f18962) (w 0x14416449138392 0x4d25b1c13714d7 0x1bca61cc2c900a2 0x33d6187862119ea))) (q (q (w 0x34ae2b98a9108f9 0x253a6adc48b129d 0x357628e85290912 0x21c26afc0d50569) (w 0x28e45c0c6db1702 0x1b4a6b1c4ed0632 0x1aac04e4d658a36 0x359e34d8b82813b)) (q (w 0x201c5558c870632 0x23a26b4c4e50ae6 0x253c5f285291552 0x1bcc3908bb69ad7) (w 0x201c36d8a5112c2 0xb225dbc5731706 0x35b62458c2b005a 0x254c5db8493129e))))) (q (q (q (q (w 0x2ede27286d90d52 0x2140a087570835 0x6c446388f102aa 0x108c4418079026e) (w 0x168c2ba82b3039e 0x21a43be88171572 0xdc41b9886b10ca 0x165c3108cf50de6)) (q (w 0x181c4aa895312b6 0x2edc2e985f70c02 0x255c4a484e5061e 0xb8c4ae809d129a) (w 0x355c02789510322 0x25446ae82e312ba 0x322c4b04601809e 0x2aa4273819b0652))) (q (q (w 0x1f7407888c7058e 0x4dc099805101aa 0x253c2498d6b107a 0x355e39086d8976f) (w 0x256c2b9860717ca 0x2c845558423100e 0x231c44184e71732 0x2edc0bf81a50356)) (q (w 0x253c22584930592 0x257430088e91ada 0x2534027895105c6 0x108c33d409d813a) (w 0x2163ab80848c03 0x34aa04ec09d17e9 0xdcc67547578a52 0x26c3cd8af90e86)))) (q (q (q (w 0x59c65980430132 0x2aac5288a3f02d2 0x2044403813b0f0a 0x15cc06380d30466) (w 0xaec6ae87dd03ca 0x2efc4748883005e 0x6940d8832900a2 0xb24340813502fe)) (q (w 0x28bc24f8133058e 0x1ab44af895d09ca 0x252448489590d66 0x13c4a8890b12ae) (w 0x254c04e894501fa 0xa1c2118bc48137 0x1adc04d894c83cb 0x4da04dc09d128a))) (q (q (w 0x1c0a485c05f0356 0xcec2978bb78c8e 0x2fd604e8d54978b 0x4040dc806b0269) (w 0x12245f24ceb907a 0x257a6aacaa90a3a 0x201453186b31472 0xb1c1948d550e72)) (q (w 0x355655489610d7a 0x354232844b1ab5 0x6e26adcc391846 0x3cc099813500f2) (w 0x201c5558d5b0fba 0x127c0cd8d5d0e72 0x231c2738ceb11d2 0x25745178d5512a2)))))) (q (q (q (q (q (w 0x253404e894517ea 0x231c02789510336 0x359439c409b8136 0x1bac34886d297eb) (w 0x201c4048a511662 0x260608c898099d7 0x35565c1869b1a55 0x14a44748aa9145d)) (q (w 0x251435c809a9ab7 0x195c2e4409d813a 0x25844ad89551abb 0x174c2f085d7070e) (w 0x2e0c4278b9d0db6 0x356c5f249558d82 0x356e039812e97cb 0x6e42f0844512b5))) (q (q (w 0x47435b816312a6 0x1d7c076814f05b2 0x1cec39b83b50ece 0x1b4c1b780c90ba6) (w 0x2aac598846308ca 0x201c40483870096 0x24246958573173a 0x112c24881211292)) (q (w 0x253c36084bf129a 0x13244ae82a7096a 0x7c0278951013a 0x2f946ad817f00e6) (w 0x13244ae804f12a2 0x2f9604e84b5129e 0x13946adc6b312bd 0x13c4a88be51adb)))) (q (q (q (w 0x2f9604e84bf129a 0x27425f8d6d1299 0xed26b6c04f12a2 0x19c0974d6f8832) (w 0x1cdc3e183769ae3 0x294e52986f29ae7 0x176c1bb83bd0721 0x6e4222895b0bc2)) (q (w 0x4740768163029e 0x1d9c3e5875f0f86 0x174c39d8737076a 0x1b4c1b780290192) (w 0x2aac598846308ca 0x201c40483870096 0x24246958573173a 0x1b0422589511292))) (q (q (w 0x1244090812d02fe 0x13244ae84bf129a 0x2552096c4b5129e 0x1adc4af8953062a) (w 0x1cdc3af80ed0d66 0x2aac23184650052 0x15cc5ce88070096 0x31c44181a31a56)) (q (w 0x35c409787dd00f2 0x28bc16c8d6b025a 0x25244848be51ada 0x253422584910242) (w 0x12d44a786c1097e 0x274264895d054e 0x15ca096c04f12a2 0x201c517819b1ad6))))) (q (q (q (q (w 0x231c27384651556 0x2574027895101fa 0x12d44a7844b0992 0x4b406a84bf129a) (w 0x25746a5809d0922 0x15ba027c09d0992 0x1b0429486d30a36 0x4b63598944813b)) (q (w 0x16921dec19b1641 0x172a4a6c4670566 0x25324a7c5c9005a 0x15da4a6caab148e) (w 0xb1a4aac1910a52 0x212c369495b868e 0x2f96527847c945f 0x34226a5c1911739))) (q (q (w 0x9bc1654d098942 0x35ae3658a3a8597 0x218c402869b17c9 0x25725f2c6c70aee) (w 0x13c45182ef16fe 0x18842f08cea809f 0x1914139867496ff 0x2e465c8857299d7)) (q (w 0x2a8e23d8aa30b6d 0x19ca5fbc6c517ed 0x21b63238bf710da 0x1b6c279831914d1) (w 0x165c2ea85a294d3 0x147c2288d2a9adb 0x11042c94d7189ba 0x35de088847e9aeb)))) (q (q (q (w 0x329c663ccc70da5 0x26ea6bcc9a50bc2 0x1ab44b24d7b8d4e 0x32d26bec97f059a) (w 0x66c2b94d7f89ca 0x3606249852709ce 0x26da6c1c4f31969 0x25fe4bf8d7d05b2)) (q (w 0x25926bec1df0575 0x441b04d8585c6 0xc5463f4d878036 0x362e03e81349b13) (w 0x346a6c6cabf1351 0x1e240ea4d1b9a2a 0xda41b181cc9b1f 0x36462188592839b))) (q (q (w 0x364e244840f0915 0x4ba562c4af1589 0x26da6cac1ab00ee 0x6442b94d978d56) (w 0xe5c2fb8b0e9b33 0x367635489a49b37 0x21dc6cfc6db1599 0x303c2db4da1972e)) (q (w 0x369609389489b47 0x26944b2830f1889 0x2fda6d3c6a90d5a 0xda41b286471b46) (w 0x6bc2c94da38db6 0x16845248672835f 0x35fc27285c29493 0x25944cc830f0926))))))) (q (q (q (q (q (q (w 0x367431086ad0d56 0x26622e1c6a71376 0x16326cec4930d56 0x119c4cc458d886a) (w 0x36ae07980d29b53 0x2cd64198b35002d 0x361a6d6c5d70da5 0xe0a6c3c9ad002e)) (q (w 0x10d41d9438380e6 0xd840338399166a 0x2cd64d6810101e6 0x361a6d7c1b70271) (w 0xee26c3c53f0a8a 0x153c0d74db180fa 0x36ce07a8360835f 0x1b626dac6091365))) (q (q (w 0x1bca6dbc72d0c12 0x36ee4348db9861e 0x36f64d285e3194d 0x1a326d9c1031b65) (w 0x14a45ce468d8856 0x370603e8c2a9b7f 0x361c2444dc3957e 0x36a60828da89b0f)) (q (w 0x25fc1768b470135 0x259204dc6bf1352 0x37164db82e30d6e 0x11041dd4dc78d52) (w 0x26fc55488ee9b93 0x372e4bf85270a52 0xd8c1b380d51b51 0x37360fd821a9b53)))) (q (q (q (w 0x28ba6e7c067026d 0x1acc6c24dd1949e 0x23ba6e9cd7f1376 0x14a432287190696) (w 0x11e42db89bf0a3a 0x37565278b371716 0x375e4df83551375 0x26ec6538b1d1afd)) (q (w 0x11e258ec4930d4e 0x1b4c4258a4f1b96 0x26dc36084990bc2 0x26941b383650b86) (w 0x2d1c4a44dd99b8e 0x293c42586d30bca 0xd944d48dcb08f2 0x1264360897f06ce))) (q (q (w 0x7a455288ee9b97 0x11e463d89bf0a52 0xd945278b371716 0x1264360897f06ce) (w 0x372c2eb8a2f0bae 0x35ea517c6c10932 0x1f9435589991afe 0xda41b383651baa)) (q (w 0x375a6bdc6cb12fe 0x2a9c3538d7f8e42 0x1aac4a489990992 0x36741b28d7b0bb2) (w 0x1a9c6bf86d89af7 0x17c4355899906ca 0x35ec2648d7f9352 0x37644d98a2f136e))))) (q (q (q (q (w 0x4d2517cdc7134a 0x2c0c55f8db31b82 0x124424f89991b67 0x3706517899d12fe) (w 0x26742558db312fd 0x175c6c64db3945e 0x213404d86d29b1b 0x26646c68dd31556)) (q (w 0x31ec66e86d28137 0x36cc25a809a99bb 0x3636517899d1b82 0x11a26e0cdc7134a) (w 0x5fc06a8575155a 0xeec09b81350832 0x1474306807d09ca 0x122455f8c2b1376))) (q (q (w 0x12dc6d989990d4e 0x28bc4ce8dc1136e 0x28be4bf836306ce 0x15fc6d9cdc3026d) (w 0x268426384890db2 0xe2a6e0c97f145e 0x131c6e0838b8c1a 0x37064bf8a2f1342)) (q (w 0x23340d983af026d 0xd9c23484d909e6 0x1a9c4dd84c706c6 0x329c6da8948875f) (w 0x7362e989a5039a 0x36d609981b31199 0x131c1d780d501d2 0x1b540e6881b1656)))) (q (q (q (w 0x371c51789a10d4e 0x1aac4cc86ad12ca 0xebe03e8a78839b 0x21846de88ef1292) (w 0x217c4328a63102e 0x26fc18786db188a 0x1b6439687231366 0x26743568965039a)) (q (w 0x131c35389bb1b82 0x28bc4d08dc7134a 0x1b5603e83ba839b 0x17944d989490882) (w 0x26846e389a50bc2 0x23be0e689b7145e 0x26da6dec07d1b49 0x370e0e68dc185c6))) (q (q (w 0x3b2477c5d311dd 0x34c44dd846709e6 0x1ae435987631332 0x169411f81d30f16) (w 0xd9c5558a470b42 0xda41b18009000a 0x25946e389a50242 0x2d1c4d440059b86)) (q (w 0x25fc0e689b70d7e 0x26dc0028b4e8013 0x164a48009039a 0x12544ce8b351b15) (w 0x7344db8a2f1342 0x262488dc312ca 0x259400486b91331 0x131447740099b86)))))) (q (q (q (q (q (w 0x120e6ca2f1342 0x73451789a1024e 0x140048da4800b 0x4d2002ca2f1342) (w 0x4d2004c0330076 0xd8424580f30742 0x12544ce8b030012 0x124400286b91332)) (q (w 0x14e029848a8067 0x1592019c0331b09 0xe1438681cd878a 0x1aa435586d902de) (w 0xe841cf8393026e 0x2424582c70912 0x26dc248800506d3 0x26721cfc97f0066))) (q (q (w 0xcc4db839f1b3a 0x1b146d1439f9342 0x1d344d489b30baa 0x26944df851d072e) (w 0x1aa456784890916 0xe7c35389bb0922 0x2c3a1d0c033136e 0x183403e81f9073a)) (q (w 0xe841cf8917185e 0xe141e082c90d5a 0xcc4db80090d52 0xe7e002849112fe) (w 0xe7c0fd82df1291 0x26dc35682c912ca 0x26dc355897f0066 0xb8c6cb40338066)))) (q (q (q (w 0xe7c35c8964873f 0x26a44d78948873f 0x13241b4897e8743 0x3546da4369800a) (w 0x206c59584671b06 0x26cc6c3837b194e 0xda4353874d1376 0xcc002836306ce)) (q (w 0x1d8e264839f1332 0x14744df87230b15 0x293c59b8479193a 0x329c1f683e71026) (w 0xd9c1b289a5070a 0x1b2c1cf8033000a 0x1d344d986a90012 0x267426480050d4e))) (q (q (w 0x35ec4d9478b8ec6 0xe7c4cc89a5163a 0x1e2c4d08763133a 0x35fc39689a08f17) (w 0x1b643b1899d1037 0x1aa43c589a90bee 0x1b6c6d348ef8992 0x20643918867137e)) (q (w 0x26cc2e18ca71342 0x1b6435389bb11de 0x1aa43c589a90bee 0x1d8e2648763133a) (w 0x172c16282631681 0x1e2e0fd821d1566 0x26844a4872300fa 0x1b6433285c30bc6))))) (q (q (q (q (w 0x1d8c2e986a9134a 0x206c4d945c392fe 0x1d8c2e986d90b86 0x2afc4ce45c39352) (w 0x26722e1c9a90b86 0x1cb44d083691af6 0x26942e185d51366 0x1d8c2e986d90d52)) (q (w 0x1f409b43698992 0x37023b1c4c50b87 0x371240dc96506d2 0x318c4d048ef86d2) (w 0x26a425a83970136 0x1af435f899d137e 0x26dc1cf80330d82 0x26e47789a506d2))) (q (q (w 0x26941b48d8d136d 0xe844df491791de 0x31fc2eb85e51366 0x13cc18a86d31af2) (w 0x2334033884d10d2 0x3f41b08aab1656 0x25fc4d680f31b52 0x26641b489b70066)) (q (w 0x26c47789a5073e 0x245c4d084c50012 0x1635989bb000a 0x13140028dbd0269) (w 0x1640d89171342 0x22a2019c5470e21 0x34a204dc00505de 0xd8639283c1085e)))) (q (q (q (w 0x5c008801b1005 0xd146294369939a 0x3cc0808802873f 0x3c407d88028743) (w 0x23be1c48b889037 0x11b601d846d0709 0x139c5cc81871741 0x139436d8a54830f)) (q (w 0x16ec12c81f2922f 0x331c2d049498b6e 0x1b6c69149998c42 0x64443f49a589ca) (w 0xb845c749a98346 0x28be0d08b6c9367 0x2c7606e80eb0e89 0x212259ac4e50e91))) (q (q (w 0x22e400880170036 0x2d3e59387129683 0x15ca5b6c2f90461 0xc645ae4c2f8932) (w 0x1e40974b5d8db6 0x318e258848698a7 0x197a653c5ef1565 0xe42138c271082e)) (q (w 0xc545c1441787ee 0x7ec1624cc789da 0x34a63b7892a9a47 0x2fa5dccbb90b75) (w 0x2d620acc0c302b2 0x1ae448d4d31862a 0x2fdc60785ba9af7 0x182c28e8387126a)))))))) (q (q (q (q (q (q (q (w 0x6fc61584890916 0x171449585d30386 0x171635689390d7a 0x171448f84951af5) (w 0x171635689390db6 0x24d449586470b71 0x6fc2fe85ed1aff 0x247a2f6c5d30386)) (q (w 0x17cc48d8c2b0896 0x188449a86b90c16 0x291c2f689271946 0x21343d3884b166e) (w 0x1b6c2e985c50da6 0x1ab449c86bd0386 0x12d448f45c58382 0x1e9c35c891b0896))) (q (q (w 0x171424886d3109a 0x1af42e981c30382 0x171636d86ad1272 0x24242f785ff1afd) (w 0x174c0e181bf05e2 0x17b64258b370d7a 0x24d430582f11211 0x17b44938ca30c42)) (q (w 0x128c369884d148e 0x35ec49c86bd0ba6 0x171635685c5113e 0x24222f6c2ef113d) (w 0xbb449c4d7f85da 0x151c6314d838d5a 0x227c491891f1b0b 0xe1c177849f092a)))) (q (q (q (w 0x2cdc42685bb0da6 0x1afc6518813148e 0x249c49589350c42 0x242430285fb0c16) (w 0x174c0e181bf1b06 0x24e46bd85c51282 0x1acc49e45c58d5a 0x91c5b645c58b8a)) (q (w 0x77403882bb043e 0x87a409c92f0376 0xc9c1238b6d80fa 0xaec3598bbf05f2) (w 0x1a042e2892f0376 0xbec0694ca3858e 0x1f6465181d70462 0x171449781bb1026))) (q (q (w 0xb240fc82c70d02 0x3cc08087d88377 0x17b416481f90376 0x24e46bf86ad1272) (w 0xb6448841bb8d5a 0x16e20ddc9390376 0x149c37e45c599e6 0x1ab40dd45ed8db6)) (q (w 0x1f66032812e8377 0x204e0dd82e11219 0xb8c486492f913e 0x19643464ca38376) (w 0x6ec16f890c8d1b 0x35ee0ec821e99e7 0x24226bfcca31271 0x1aac49c4d8385be))))) (q (q (q (q (w 0x35126c3c91b1946 0x7046044d8d8cae 0x30260dd890d037a 0x243436c860d1b05) (w 0x24e46c1c4c90376 0x217c6224d979946 0x250449a86db1082 0x70c0e087230e5a)) (q (w 0xb7c6c589088387 0x13942498c0901aa 0x112c26481c31246 0x24e40dd890d061e) (w 0x70e6cb8d871946 0x24e40e186a9124d 0x2b8a0e1c92f1946 0x13146e4492f898a))) (q (q (w 0x2a3e2628a8e95c7 0x3282604c07d025d 0x1a9c6bf4ca189c6 0x16520e1c1c3127a) (w 0xf6427b4ca38816 0x36362f88d8c9b0f 0x204c3858d83113d 0x18340fd8d45058a)) (q (w 0x6ec48682df1212 0x1b0449c86cf1222 0x1b2c49586c71282 0x12dc44f41c38386) (w 0x6ec48682e10db2 0x2422495c1c3123e 0x24aa49cc60919e6 0x24aa6a2c9390e42)))) (q (q (q (w 0x3546c549399272 0x204c15a8909113e 0x1bbc435874f19e6 0x1b5c396892309ca) (w 0x35144a086db1272 0x1a9c48d893d061e 0x24340de81c10d56 0x34a44a041bd8376)) (q (w 0x24f438681fb061e 0x1a9c16384890592 0x227c25b86a9124e 0xb34170892b1222) (w 0x6fc67989090c1a 0x70c48f81bb121a 0x6ee6bf81bd126a 0x6f631c843b0d1d))) (q (q (w 0x2fda0dfc4b5157d 0x1445441c1981e 0x70e1f6846c800b 0x22021d0c1050741) (w 0x1c944d343ed8972 0x204e2eb8c7a88db 0x3362440c5d719c9 0x12cc6cd489f8bae)) (q (w 0xe0e26283829153 0x32722f7c5ef1569 0x13bc51f49098baa 0x24463678d76921b) (w 0x7f21b0c3cd06c1 0x184c62141fd801a 0x247e3608b329237 0x26aa491c5e11331)))))) (q (q (q (q (q (w 0x654683492781ce 0x24ae2938be4832b 0x158e2b183cb0acd 0x24222b3c2ed009d) (w 0x1b1c2f649098d8a 0x7f603481fc8bdb 0x1d1a49ac4ef1985 0x13bc674474787b2)) (q (w 0x65625081949273 0x24f61db803b1a31 0x25064ae807b112d 0xefa2e2c6c50b89) (w 0x340a4ccc4db09c6 0x6ec6b949a78036 0x28fe38f87109357 0x300a599c4410b21))) (q (q (w 0x1a7435186ef1756 0x1b043658a0c97cb 0x31ee4fe8ce09887 0x327622084b90b15) (w 0x28b4661caa91209 0x7e410d4cd9932a 0x146c2bc4ce180ca 0x34084451b8da6)) (q (w 0xe245be41098026 0x6ec6b584790216 0xefc26f846296fb 0x33960dd87451356) (w 0x2aac2778bb108c5 0xa43d84bb194a2 0x2aac23284630dde 0x3b23d8c1bb14a2)))) (q (q (q (w 0x33a60dd87370ebe 0x279a679c0f30265 0x241a681c52f0a52 0x340e68188f50a4e) (w 0x1b0e36086c31309 0x1b0c4c986cf13c5 0x2a46548847a8d87 0x33a2651cca30b1d)) (q (w 0x341e08881150236 0x19cc33c82391235 0x34a618986ee8473 0x2be2605cc0b0e05) (w 0x16942d183e10c4a 0xe5c60d4d458376 0x340318d249ae7 0x1b8429886fc80c7))) (q (q (w 0x35de3e883909a4b 0x49c6bfc5c3009d 0x14dc57c4d83898a 0x32f26cbc1bb0a62) (w 0xf642b94d9b8e3e 0x6ec5eb4d9d8aee 0x301e0dd8c0697af 0x30a2630c1bb18c1)) (q (w 0x6ec39b4c298376 0x2e0dd800a8e6f 0x113a39dc1bb0e75 0x6ec3a2444f8376) (w 0x1cf60dd873c8e8b 0x1e6a3a1c1bb0e85 0x6ec4d8479b8376 0x1e760dd879c9363))))) (q (q (q (q (w 0x88a3ccc1bb0f31 0x6ec41642238376 0x2be60dd8af8905b 0x9d265fc1bb197d) (w 0x6ec58e42758376 0x1a5e34b8bcc8377 0x2c7645e84ab13c5 0x2c7425484c1115d)) (q (w 0x1f8413f84268953 0xfec58ec79f15f2 0x18542bb8d9d0cd6 0x79a5e6c257000a) (w 0xeec319863b007a 0x18ce3058689043e 0x19343ce89990ae9 0x95c30a82810cd6))) (q (q (w 0x6e40788b129b47 0x87c22281f90072 0x288c3058633043a 0x1f409a81371b46) (w 0x124413986450ad6 0x1940fc821c8c67 0x264c3198aee9b4b 0x6440b188bd1452)) (q (w 0x1438086e31472 0x369e297833b0e06 0x36a62fc860313f1 0x36d6353894f141d) (w 0xe46decc1103cd 0x1f410f8135058e 0x1a9c35488bf132a 0x370e3068dc18922)))) (q (q (q (w 0xd7c1398bcd1b4e 0x1ebc3d58ab90f72 0x1c0c0c881630dee 0x1c043718b391472) (w 0x370a3d7c33b0a5e 0x14bc51c81630dee 0x22425e6c2730676 0x221a6e2c8b500ee)) (q (w 0x37140fd89b300ee 0xb841668287178a 0x22b26e2c2df009e 0x36d26e3c9c3096e) (w 0x14bc51c87030c8a 0x374e4cc8c8a9b97 0x1aac4e98727139d 0x374c5408dd58db2))) (q (q (w 0x8646e28dcb0ca2 0xb8c51c8191043e 0xb7c02782e1000a 0x185412b879d04e6) (w 0x14bc38086e30e06 0x8d45e6860d0676 0x13c3d782b50392 0xb8c16682e105be)) (q (w 0xcec2978697054e 0x37163bd8db4979b 0x1aac6e5c6a713a5 0xcec2978a391ba7) (w 0x1a9c26488be9baf 0x1a9c5124dd985c2 0x26641b884689bb7 0x280c0e7879d15f2))))))) (q (q (q (q (q (q (w 0x194c6ed87270d52 0x376436c8db50ca2 0x1c0c30a86451482 0x143718b391472) (w 0x1ee4555870105c2 0x1c0c3228dc506be 0x2f346eb860d1472 0xb7c02787af056a)) (q (w 0x64417182cd05c2 0xcec2978697054e 0x1dec2fd8a0c8e4f 0x37163058a22979b) (w 0x7ec10b4bcd979a 0x2f1444b8a0d00ee 0x2f341398dc5050e 0x13c3d782b50392))) (q (q (w 0xb8445e82a705be 0xb3417187271326 0xcec0c8852f0d2e 0x22f41398b6c979b) (w 0x3c407d8b129b8b 0x4d409b81b91baf 0x37626edcb1b1bb3 0xac39e4ddd8ad6)) (q (w 0x119c3eb804b0226 0x2a046ce8b8b08fa 0x1f46ed8ddd0922 0x14bc2b581630ca2) (w 0x22f467080050c2a 0x87a015c0af0392 0x288c44b8077052e 0x2d1c50686470056)))) (q (q (q (w 0x1ef45278aab1572 0x37141af87b70f72 0x1c9c45e8993179a 0x13c3d782b50392) (w 0xb8c16682e105be 0x1a5c5208191054e 0xcec2978b390e06 0x26242eb898a8057)) (q (w 0x1ebe159802a8e4f 0x59c0b480430e89 0x366072815301b2 0x10e0b3804302d1) (w 0x37160dd8bcd8286 0x1ff406c8d8701ba 0xfec1df87970ef2 0x18542b985771b3a))) (q (q (w 0x1ef455c87b70efe 0x377424881349bbb 0x362a6efc0d500fa 0x2c6c09a4de18922) (w 0x1e6413f88969bc7 0x45c097873d0362 0x1f44708de308fa 0x35407480dd01d6)) (q (w 0x379e03e88bc9bcb 0x37946f38a810269 0x377c1af82571bc2 0x6445bb82e3117a) (w 0x28e438186151482 0xac06a86e31672 0x14bc38082e1000a 0x45c0b34ddf8676))))) (q (q (q (q (w 0x3740dd81431bc6 0x1ff43ba80d91b0e 0xfec3cb87a1077e 0x1f42b985771b3a) (w 0xb8c16688bd1b4e 0x1eec3c1880906be 0xa9c17080051bbe 0x28e438186150322)) (q (w 0x14bc38086e31672 0x1eee01580d50676 0x1eec6c3c2df009d 0x369e3a1879a8f77) (w 0x7ca6efc60313fd 0x1246f0c7430f26 0x1146f04de38192 0x378c0b3816b0196))) (q (q (w 0x32c0b340458b62 0x1dc43af40cb8192 0x5a2077c0ef0286 0x3641df8407880e) (w 0x36630a84eb02a6 0x54e1df87791b89 0x169c35386a91405 0x15d41fd87a107b6)) (q (w 0x50c22e845f0eea 0x3be002861501de 0x37542d386091bbd 0x13ae20f83db07ae) (w 0x182430185a513fd 0x1e6a2d8cdd50ba6 0x193c33586690486 0xdd42d842438c2a)))) (q (q (q (w 0x1e5c3d287c30486 0x5442ba83fb09d6 0x10c07780e901b2 0x1424886150002) (w 0x2ae43dc852f0196 0x13ac3eb41518f7a 0x36439e857507f6 0x32c30a80e501d2)) (q (w 0xa412185b081b3 0xefc3d287450046 0x8e30a83fb09d6 0x1dc43cb8143080d) (w 0x39630a84f70ffa 0x169c5e28da91b69 0x3941ef83e30b62 0x1c0c32280230aea))) (q (q (w 0xcec29781910196 0x39608f81668047 0x3ac39d80ef0ece 0x54406c80230926) (w 0x1c0c3dc87bd1572 0x1b8c34c8b391472 0xb8400284910f76 0x1c043d78d87059a)) (q (w 0x14bc0c8802b0196 0x50c07240238676 0x1cf439d87730ece 0xa9c6e140cb800a) (w 0x8c1af827302c6 0xb843dd8a390dee 0x6443bf8d87059a 0x370a011c33b0a5e)))))) (q (q (q (q (w 0x1efc06cc35f04e6 0x6440b186f7103a 0x39619d852f1472 0x39401187b701b1) (w 0xa9c17082cd1b0e 0x28e40c881630dee 0x8e3dd833b0a5e 0x15dc6ce83fb02a5)) (q (w 0x1fec5278785100a 0x36606e80e90c2a 0x15cc2bb83fb1331 0x6ec065877f100a) (w 0x37407480050c2a 0x367458e40cb81d6 0x11c0b540e58aee 0xdc42f480490b76))) (q (q (w 0x266432a8463008a 0x1de43e687d30f42 0x2cdc02181430eea 0x201c40287851556) (w 0x18540c880e51022 0x1a9c45f404384ae 0x10c3288db4808b 0x3a436886990196)) (q (w 0x1b8c00280eb01ba 0x19140c88b390e02 0x14bc51c8a410e06 0x2840b440438676) (w 0x1e643c2814304fe 0x1cf440887590ee6 0x11f4200804b01ca 0x290430680431716)))) (q (q (q (w 0x37407482570c2a 0x1b8c00280d901d6 0x6443818b390e02 0x1d0a021c33b0a5e) (w 0x1e6c3c28777179a 0x10c6d182811022 0x64407480dd01d6 0x1c043718b390c2a)) (q (w 0xcec3818257000a 0x45c23e40438a5e 0x1b442548dc6808f 0xd7c0218dd28143) (w 0xb3416f8d871bba 0x1c0c0c882e1000a 0x1c043718b391472 0x1eec015833b0a5e))) (q (q (w 0x2d1c4c940238046 0x2722021ca0d0057 0x10c3558983168e 0x1b2435e86c51b0e) (w 0xb8445740438046 0x3662fc894e8197 0x3ec0788aff0915 0x320403e813501df)) (q (w 0x276c46c88b5096e 0x1b1c381864501b2 0xb8452081870d8a 0xcec29780230086) (w 0x10c06c898a8087 0x1b2436287030c8a 0x361c19d852f0046 0x87)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,548888),(4,118760477499525),(5,1805979735667294212),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(17,115457101777669894781181983),(21,1117019712523272246),(22,1121523314164293729),(23,103366240837765),(25,1153061708313141463),(26,564567155771003225575670390932),(33,945861450332211432957676003359),(34,136899399221272),(35,846786653651262990050518097927),(36,108203214755541699262603271),(39,1376296),(41,118761685328007),(42,113260906021007),(49,564565947730748943468252504199),(55,1044953874564259973),(66,15089778950056423038980),(77,991299),(78,299612925157454736733852270623),(80,1121515609998917656),(82,72845455265533977341075596),(84,67102983767833649421090950),(101,117657945423925),(108,1121527164602490977),(114,32154285007306824286073151482985696119679000887328),(119,7969961802833390149781),(124,117108659953811),(132,954862087519248519),(146,1866199586675566982899421140910088),(147,1843241),(150,139099495628840),(172,62870636581021727692275848),(175,14020088513050473963612),(195,240188780625134525140777033757),(202,38386973864499874327928857),(215,77380661308242536426627217),(221,15089819494550180372486),(222,77380587593332632860598448),(223,15503909017),(224,13245334269153927553118),(225,125359158239381),(226,108312969494662),(230,9371954918370355814558),(233,10773132750418941878276),(234,10773348923201055662084),(240,99517413433477),(241,810742502202318980),(242,279807093712985204193801535505),(243,1026919682631049348),(249,10846928735012546469894),(254,1040456870329131143),(255,127005875363999),(257,72845455238512379174199438),(258,1035923583082487942),(259,1035927981531652230),(273,1751958533056086060),(284,500916249433740747871160036878566971506754),(298,108203214755541699464142895),(303,130870278536229392593764366),(308,999899734335553695),(312,131957436235919),(314,1819512527466668073),(318,981902380337037398),(327,1153061708312731807),(338,14905230450026009223186),(342,314474552673922235021151223861),(347,139654620700759),(357,16040517807),(359,136351657132073),(365,14093884498194169970750),(370,136351522684969),(388,1711436584052023325),(399,9335106447525364908189),(414,115457101795695840444506143),(415,14093884498192558907423),(426,4686035998007800537158),(432,77078319244940828349309135),(436,981901280825409620),(437,887298196832829572),(438,896305396087570564),(443,1459221259950268420),(449,1085493419378417797),(450,1026937276964839556),(453,1121524414817165495),(455,1468220762757849094),(456,1468229558850871302),(462,1035945575865442438),(463,1148521271623147677),(464,815235655193903188),(471,1013428674756862105),(478,3579060210201847570461),(479,15053020595190753755202),(481,923326993851793540),(484,932334193106534532),(487,986377388634980484),(489,119860593524899),(502,1085493419378909320),(514,886400735277397600364078424134),(523,1468229559052197894),(525,123314603042287727034376258),(551,262468981064678267941168398340),(566,9408924968811891458255),(573,12617996333166656798742),(576,14020088505352013185053),(582,122060287959175),(651,1135030266232471708),(653,299617156656100325165124681760),(656,119688342092277903713206338),(670,125732639067887431091535894),(689,1144037465621446814),(691,1376377),(710,8302034753247350726816),(737,118758598508697),(738,314470019275912684102266372134),(739,1121523314164293758),(743,8781695141206178586793),(758,14093884498193632993367),(759,1040457422433869993),(768,111225344855152483302244369),(791,307042983687519092713074475052),(792,13429788191944442740780),(793,9718511566624935786070287983834318666595687822382120381998315023525879840),(800,76171182140357687318487176),(801,1135037413527748780),(815,1080995317645164718),(816,1144046262788145326),(817,1144045712428351662),(832,1499311),(837,4686035992510107738141),(838,9445881516150992003248),(842,37783396443447944108728380),(843,1720444882952634419),(847,63140865368410444705342629295335899156),(850,15790962431127678763058),(865,136353804632183),(874,8560262142083107987609),(882,14905536733288342437946),(888,123709487833241),(897,1720444884026638398),(898,1589840494832894014),(899,7748766872050519959116362566647870),(903,9445818463007429894320),(909,1157562001888608368),(915,8486529194685113376822),(923,1751936540138848260),(924,106389936675054051691593757),(925,1769950938648330244),(926,1787965337157812228),(927,15532572889613377093652),(928,69294061698994426101511834217891659794),(929,1823994134176776196),(930,1842008532686258180),(931,126034354072504369630814285),(932,126035128795223068785541180),(933,314474553079800153585719427120),(934,16712081633),(935,3547445),(936,1711437685778645084),(937,14757656497436332810258),(939,2393564521407059343750799686885398),(941,3350799),(942,3547409),(944,3252501),(945,123706400833689),(946,3350805),(948,3252503),(950,3350807),(951,38388006967746293205008422),(956,3350811),(957,314470925933343354736590848032),(958,3547421),(959,3383583),(962,3547423),(964,3252517),(965,76775645027646452603887752),(966,3350821),(968,3252519),(970,3350823),(971,14352044320389790793794),(972,1783483730447679532),(973,1819512527466643500),(974,1842030525603495980),(975,14499618272979467206722),(976,14794766178158820032578),(978,14942340130748496445506),(979,15385134061506068627506),(980,15938536383717355175986),(981,3416373),(982,93394131665628081068408852),(984,38091780385586974664191588916070086632580491395078),(985,3383607),(986,129202415255684),(991,3547457),(992,3187015),(994,262473514794756239832709087236),(996,3252551),(999,3318087),(1002,3318097),(1003,14610298737421724516418),(1004,761196308224704647),(1005,80273342496875),(1006,756685010740740136),(1009,1026900988382969956),(1011,16644489257),(1012,108203214782563847118823462),(1014,98966247473193),(1016,9187239744466094071956),(1018,948300457841202021045948170271),(1020,14093884498192760496183),(1024,136904097587353),(1025,954843394345042004),(1030,1153058409375604889),(1031,7896161325634938413108),(1033,13208413748962578186278),(1034,14130642861308592717904),(1035,3449189),(1036,3481957),(1037,7822126636516986896468),(1039,309521885453440587979123294228),(1041,3449191),(1042,3481959),(1043,1134987379439861884),(1046,519972560421519405021911862392804667146284),(1047,1143994578694602878),(1048,1080944183911415920),(1049,15101255887),(1052,2393604140929220610521119093817382),(1053,3481969),(1054,118757994471557),(1056,15237560108916392214578),(1057,963850593599782998),(1058,819735405523927094),(1059,1035908187637710950),(1060,684627416702812184),(1063,2535600813381616266739538607964192),(1064,103065538353158300222816316),(1068,1008886589873487968),(1069,810728206269186100),(1070,657604719426961424),(1072,1720444885033213983),(1073,38387896309796549677416479),(1078,314473646385435442613838397520),(1079,37783101318059662709923844),(1088,13208413752811003355174),(1092,1117012568181407864),(1103,13208413748962577801223),(1108,1121523315238346888),(1109,63477898354492282356331070668587966558),(1122,1080968925809049744),(1127,574473093641759578005508784260),(1139,711649014467035166),(1143,103367843513969610435764303),(1144,703187724824897537175839735820),(1156,13208440776058035019846),(1157,972864940955279495),(1158,15385147562958430838861),(1160,103366404595866019574505497),(1161,15975623494759893843988),(1162,8892344072204706979976),(1163,314474552895283167754157989920),(1164,12215287929),(1165,307042076661112988414421516332),(1167,4464580490782332067860),(1169,309521584181328974942577557572),(1171,2048751176628746425861783922286597),(1173,314466089676631058704939343894),(1175,9445818456959310102681),(1176,122407650373614628820762655),(1177,8855473082259450224692),(1178,126035128849273411341033549),(1179,139650191056927),(1180,114860497212358231730036813),(1182,70126110225840184721842312),(1184,1116968032187777040),(1188,59488916131983744046680402108340305926),(1189,8855464075059792781364),(1190,8458022326779910829354518493823029),(1191,1121527164670107745),(1194,12986944725439730024479),(1197,12282355871),(1203,8855464076159304409142),(1215,1491011),(1216,103367622112502831582208031),(1228,123314344747336099095494722),(1229,1080990362527146085),(1231,98966516506685),(1233,77380144799411771899838671),(1234,2576175540340953888138649257287712),(1235,8634058124478226407589),(1236,86871083065377),(1237,30225949706249592599789572),(1239,77077913385045456571408520),(1240,3189150858733424164177580376726053472253952017),(1241,12215058485),(1242,1071984270166646953),(1244,1950092727538810912),(1246,1148550411634270377),(1248,126035128867289459990429732),(1289,72539681652918763341316112),(1303,86871619936289),(1304,103366958043227526810714191),(1305,1008923978503233625),(1306,38388006850629059836379167),(1307,846776247090651269),(1308,14093884498194169839678),(1309,103367511432038939215175702),(1310,6383316631413488566420),(1311,1148557009174143198),(1312,1720444882952806462),(1313,8523332619641111781512),(1314,37783396443445195127889940),(1315,3416421),(1316,279807698323500494243930701892),(1317,12618009843414641926169),(1318,1148536666665377990),(1319,3383639),(1320,3416445),(1321,309517654397557393561750044704),(1322,309521886043776935682948923424),(1323,309521885785522518650746675232),(1324,7564052382712138514580),(1325,140754602614959),(1326,5192928284428129180262052457103517),(1327,115457101795695841719935038),(1328,11806488197315359408159),(1329,3383679),(1330,3137917),(1331,14056991008397483294782),(1332,314474553264204533479919493149),(1333,12282044551),(1334,1144045712428294318),(1335,3121521),(1336,309521886228302930912586989648),(1337,136901278269492),(1338,98964368982068),(1339,12147720312),(1340,1013428674085724296),(1341,108203214782563847118823494),(1342,977380083239649332),(1343,119307280253012),(1344,119305065365528),(1345,119307280253024),(1346,119305065463832),(1347,977380085454241844),(1348,3137913),(1349,2810197),(1350,309519165702405850142901403680),(1351,1013402835629580436),(1352,13023824702788266934294),(1353,3137889),(1354,2393557092557860909359176994029588),(1355,1148557009912398040),(1356,106389936675054051826204704),(1357,1148554809748234456),(1358,140202229817503),(1359,7969961812729128796212),(1360,119307280056406),(1361,19608344260406572436277187413438677014),(1362,140200014823583),(1363,140754200232105),(1364,17114259615),(1365,3416405),(1366,2892117),(1367,824246153184788504),(1368,1121489226686472340),(1369,1044962120432017577),(1370,1044962121572868265),(1371,5608269612852319682584),(1372,3514721),(1373,240188780625111996147993804832),(1374,716155912091779096),(1375,15503917271),(1376,3449173),(1377,1866192158128120523177374324523020),(1378,136904298913951),(1379,1144033612632408160),(1380,977367990826434590),(1381,6863004042621361627236),(1382,1720444884831944759),(1383,140202833805527),(1384,8412724170455587283040),(1385,309521885305853122939820679188),(1386,118476722705714804257079302),(1387,1135007172124975158),(1388,689132662241525788),(1389,5940558740998611959838),(1390,977380085454536756),(1391,990910679573176468),(1392,8191070527389791625358),(1393,8892375602349766549640),(1394,977366891314806812),(1395,2576175540341064627155385100779568),(1396,3023207),(1397,16711122996),(1398,9150274193224595308596),(1399,139104864895060),(1400,16979525716),(1401,139100301197364),(1402,16979230772),(1403,13171484234767120597040),(1404,262470492037476332793191841836),(1405,16979525684),(1406,12282306695),(1407,968383332164452484),(1408,846776247359185044),(1409,14497276039),(1410,8560185559446818193543),(1411,104465886945415),(1412,1135033560404377661),(1413,2576175533993503016825790451154975),(1414,7969709598505209856136),(1415,1044953874564694152),(1416,1053947328648847525),(1417,1116972980930379896),(1418,108203546823956623799140390),(1419,9445872508950931939516),(1420,9445872508949925167261),(1421,119307280253014),(1422,18611342099260499994968268333337944110),(1423,2109620692289638961272484285153300),(1424,29319661241973535297241117),(1425,8855464059666629992472),(1426,104465886994601),(1427,9408893424920318804130),(1428,240186967125702113058630115348),(1429,3514709),(1430,725165861937872926),(1431,92919672406128),(1432,3449209),(1433,9445818456959444811936),(1434,126035128817741066922393660),(1435,3383655),(1436,14093884494344469831742),(1437,77380587521269540660576461),(1438,77380661308242536426627225),(1439,127005405552775),(1440,981897982155882520),(1441,77380144857964063808397509),(1442,631421964144834319801950273672),(1443,15503646889),(1444,633896030576569881606447734944),(1445,631421964145050500280846778504),(1446,77077876478020121051398280),(1447,77380661366799225509478562),(1448,8892375573760652378248),(1449,77380587593332631719485609),(1450,1335350),(1451,9445818464102981640328),(1452,38388007003775639376035900),(1453,14020088508101866258492),(1454,14020097521897922011165),(1455,8458212976799737115084156371116100),(1456,68010194893611054251901087),(1457,972878135564640391),(1458,1715941285405900855),(1459,136901277941812),(1460,118757524570133),(1461,116560447045685),(1462,1044931881915941017),(1463,972865490979594373),(1464,9297978755151536250903),(1465,116559507521589),(1466,136904230830132),(1467,3449175),(1468,38388006855147505152417814),(1469,115759001083088888255889478),(1470,2096542207671053905721006649448592403062715895584928088068),(1471,106692315812007136153272408),(1472,1724948484660625468),(1473,309521885637935054162676383776),(1474,309521885637926044763861516320),(1475,113260906135695),(1476,12618144956902162473030),(1477,103367843486943064869191750),(1478,1139531116677685405),(1479,100065759109144),(1480,2576168112700238546999185020272672),(1481,106389051204313617334009887),(1482,3121495),(1483,3514711),(1484,102762273731957281459183645),(1485,136904230830121),(1486,2393564522011669832017055712854048),(1487,12215287833),(1488,12581116359116990382112),(1489,5192920853161189796119410466488524),(1490,314466089824209518745889587232),(1491,16711598105),(1492,810733700538114069),(1493,3121493),(1494,940937193163656650380506791956),(1495,8191210155471317229725),(1496,126035128930331057606770765),(1497,8892402629997260832849),(1498,98967321215001),(1499,14093884491596093440062),(1500,19608222563471558921442954922405707798),(1501,309521886043754414385807376404),(1502,13134635782615975370820),(1503,8633927506343123763357),(1504,1711436584052219964),(1505,2292179711696774801765023678332960),(1506,14093884491596093464607),(1507,99515734925349),(1508,99516473909395),(1509,1148538865956675741),(1511,1499199),(1512,1148548761561579679),(1513,14093884496544566927422),(1514,6715317457704702353462),(1515,63473212966842433723160157218182643756),(1516,1711436586065690677),(1517,1148548761762848927),(1518,14497275999),(1519,62870636653085369849487502),(1520,1711436584052031539),(1521,72845455256526777146785932),(1522,309512818362206001125778497556),(1523,87421711712403),(1524,1148548761762881695),(1525,16711483516),(1526,15790975944126590918748),(1527,117659019165749),(1528,9371806272641328963731),(1529,14093884496545103724606),(1530,2454463747326773872759900983263261),(1531,14093884496544566927454),(1532,139650191573045),(1533,138550679928885),(1534,136901412487221),(1535,140754200363161),(1536,972864941223780500),(1537,102763306749625409193877524),(1538,131953610063925),(1539,2150128559605231334346751075393563),(1540,92919471218836),(1541,314470926191642825358326612016),(1542,314470925933311828438882189343),(1543,3137895),(1544,139650795937950),(1545,66497856833787026402869393),(1546,1121500771960406068),(1547,136900338171956),(1548,3121509),(1549,1013430327178879174),(1550,77380144830938616478171309),(1551,292182262422707962826025254932),(1552,2941269),(1553,13356163207),(1554,16711868551),(1555,115154538236340215728357417),(1556,314470321470415540720478142508),(1557,1035946675980918952),(1558,972869339471618183),(1559,106389936675054052161806368),(1560,38388006855147505353941023),(1561,13171484235866900856880),(1562,108203399286036679835312198),(1563,9445872500154570481824),(1564,972878135094837383),(1565,309521885785468468857410125844),(1566,12581165904211053658180),(1567,103065280022179525270487078),(1568,1121524414547886164),(1569,136354877857879),(1570,14020088513050473963580),(1571,14094316880042885357686),(1572,9372081014208897974367),(1573,1499175),(1574,1121528813870391512),(1575,4464580491881843695638),(1576,1724945185656078424),(1577,87971199090833),(1578,972891882009985093),(1579,56497220306621171344277607955120693330),(1580,38388007003775639510253630),(1581,1013428124397019272),(1582,8855473099851636269140),(1583,12282282047),(1584,3166850113202627131669033295454382120826470417),(1585,1013431976379072665),(1586,12281438247),(1587,15503646855),(1588,8191210148874247463057),(1589,62870636594538024132477063),(1590,1720444884831887391),(1591,1144019321397559454),(1592,1148546560122257570),(1593,4686035995259021262879),(1594,2576175540340474259280834415018016),(1595,111225861386506744800010288),(1596,14020088513048594579485),(1597,1026940575633997924),(1598,314472436869243447634991497248),(1599,1711437685778513980),(1600,1499299),(1601,12148039800),(1602,1117018059497611305),(1603,102763306749625409194074141),(1604,106390158035981287140532256),(1605,2576106208444534865831480120311828),(1606,887303695062114436),(1607,886403455877045606638934597670),(1608,108202698242201285109932073),(1609,9150589481488032718968),(1610,7261716721353888740840251425882213),(1611,1144034165945630846),(1612,7674638256169058181253),(1613,614081130122138649675026276472),(1614,9445818456959444811989),(1615,435807185773826451725500874887),(1616,106389641527145573804253216),(1617,9445746396616225054880),(1618,85839230736736790065160218),(1619,1040457421293019305),(1620,106390084249003342833516576),(1621,14020097521898996146236),(1622,940910600596194861120471334972),(1623,1032479775865302696979031826468),(1624,118761685901471),(1625,208915598639163),(1626,1531274456747122755),(1627,277330608654923736974124138512),(1628,127008492945623),(1629,1148557009375576286),(1630,1153061707239055519),(1631,262462330902642123870004674578),(1632,126035018231860464250929202),(1633,1148556455726514206),(1634,13134568226422474448964),(1635,37783433305411993647448093),(1636,59490092511740755843565005894603890720),(1637,1720444884563615838),(1638,1720444884764835899),(1639,107598235323386772811522116),(1640,12147720276),(1641,130857454854359),(1642,140203907670231),(1643,108203214755541699463929863),(1644,1134976383651856414),(1645,8892375587506359509128),(1646,299617156656127351710691147814),(1647,124826092412245835076223026),(1648,8560113501852780404871),(1649,77078319276465475716628670),(1650,31058303734152935885262388348378034268950423977988),(1651,70730204196258027511496836),(1652,163423802254450952530827460612),(1653,13577880095875534782568),(1654,1878070871991222332),(1655,77380661348778229930229922),(1656,9335169515514481582200),(1657,972877036053012627),(1658,309519165813126866775161995317),(1659,127008492937429),(1660,122060287959111),(1661,1117025213370474616),(1662,1153061708514517214),(1663,1148554810352263390),(1664,314474552489441286234153910304),(1665,1144031963700273247),(1666,122408425186410819356295234),(1667,215421516141055859897210675204),(1668,106390084249006641368006681),(1669,2576175533993502998814141190504468),(1670,106390084249006641569333277),(1671,140753260757118),(1672,9297978721614351212598),(1673,8560262142083711697029),(1674,1044953874766020741),(1675,1711436585126035547),(1676,70126110225840184721735812),(1677,70126110225840185393381574),(1678,13023815695588878073876),(1679,240188780772721990180549165076),(1680,9445881515601102094542),(1681,127006345191593),(1682,14093884494345342246999),(1683,14093884498194169970782),(1684,1711436586065559597),(1685,2393564522011669832017055712542742),(1686,102763306749625409193877529),(1687,59156568533555079796155685157518770180),(1688,38388007003775639376035869),(1689,42374031010737102727923642424743968927),(1690,1468220762757849127),(1691,13171389648178554486852),(1692,20771662148108893223880573245081559072),(1693,108203214755541699263078479),(1694,1148538315999994054),(1695,10773389459995748507652),(1696,140203907670214),(1697,347124904190207610425597335876238062354470),(1698,3969686470582679748221268326546125840978395172),(1699,92369178271784),(1700,12987052816779059044381),(1701,2393564522011669832017055712854047),(1702,9445746397715736682656),(1703,9445746394416597434527),(1704,77380661375804227284615342),(1705,940945655644529074519124279397),(1706,20771580998661322183954002371116531734),(1707,1148554810352271576),(1708,972877036053012613),(1709,99517077618728),(1710,1148550411701772486),(1711,11363865418738468012068),(1712,126037785274990669888921660),(1713,314474553264218049226603929629),(1714,1589837196834963544),(1715,309514329740872988889463619616),(1716,309514329740854972839673200669),(1717,103366958029716727928627222),(1718,13134590746619634556964),(1719,1044943978355556433),(1720,309520676712101926535528972310),(1721,1040455223679320279),(1722,9445818456959444779168),(1723,1837524728295251974),(1724,76170738896019683243917379),(1725,8560081978854747472005),(1726,1031427680908943508),(1727,118757994471464),(1728,12987079838376353505309),(1729,15100805273),(1730,1148541614467629209),(1731,1376309),(1732,1711437685778513949),(1733,118758598451348),(1734,140204444623079),(1735,14647165178680061501444),(1736,77379554490087314904318097),(1737,14497276111),(1738,761195758468890769),(1739,2576128491667288936085707345477676),(1740,12986944728738600517663),(1741,9408979012007553851551),(1742,12986944728738331992096),(1743,1720444885033271351),(1744,1544804499565822007),(1746,8560113505701406646407),(1747,262463237744553761983627837444),(1749,99516138332307),(1750,13872496543862593724504),(1751,8302007694811383079048),(1752,8560262142083242205337),(1753,972895729294246041),(1754,9187550532970342039649),(1755,1121528813467664553),(1756,1711436585126035509),(1757,1927609367239819317),(1758,76775202121113060097900676),(1759,2393564521407059343750802237030431),(1760,345768261719007024045634781577668045750296),(1764,8892375602351109079176),(1765,136903425753172),(1766,8560329682331811217544),(1767,118757994471559),(1768,1544801200561258584),(1771,9150292209824074612856),(1772,5030592244131038234949257731817592),(1773,5030592226601429342559602775883862)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751072,get4 s2751072 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751072 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28344c98b471b0d 0x1af43628043023f 0x2722021c0230d92 0x2eca0a8c4a10d56) (w 0x2ae41af857504e6 0x21ac43486430f7e 0x30442b286ef078a 0xe4c27284890e62)) (q (w 0x24f46da86a7058e 0x4d430686a9154e 0x1aac45a89c900fa 0x3644c589db02a2) (w 0x47c24886910ad6 0x1b1435e86c90086 0x1c0c32280230d8e 0x58c19d81910a5e))) (q (q (w 0x2db2011cd870dee 0x36613980438c1a 0x139408fc6a71329 0x79a0a8c6ab1306) (w 0x15c10382250d52 0x15ca0a9c03d005a 0xee20a8c52f02a2 0x1f424883bb02a6)) (q (w 0x59e2728dc082a7 0x59c121c6ab1305 0x8740a984190aea 0x183437b82a700fa) (w 0x58c4d980d902a2 0x9cc43b8ab90a5e 0x361c17082cd06be 0xcec01188790f7e)))) (q (q (q (w 0x18346c340d98322 0x54e35588ac82a3 0x3702022c04509ca 0x59e37b857318fe) (w 0xb846c38151008a 0x1efc1af8273059a 0x21dc55c833b10f2 0x644011887114a2)) (q (w 0x11615381630a5e 0xe1453683ef0d11 0x1cc40fd81f5007a 0x8741dd83b90d4e) (w 0x1aa403e80430db2 0x15dc20c86ab0992 0x9cc6c3856b0dee 0x14bc43b8ab906be))) (q (q (w 0x21e43df8151008a 0x3640c8833b0046 0x7e440d813486eb 0x13b4468807d043a) (w 0xdd42488dc109ca 0x5440b380450d56 0x58c37b82a701b2 0x2ae44388a510a5e)) (q (w 0xb341af827310ee 0x21e43df8d8705c2 0x1160c8833b0046 0x13944e880ff1b15) (w 0x22f45ae8c7f11c2 0x3d46c540d98922 0xeec24981c513a2 0x12441c9840913c6))))) (q (q (q (q (w 0x10b46ec416780fa 0x12442b581670772 0x34426b416780fa 0x122c26c81350ac6) (w 0x10640e289a70aea 0x15ac1dc83b7161e 0x18cc35085be81a3 0x27441a782f3056a)) (q (w 0xe458980f5058e 0x3441c3813501aa 0x7d450686c502ce 0x8740e481e903f6) (w 0x364514807d043e 0x1437b82a70922 0x264c45e8da51432 0x93404a40d184e6))) (q (q (w 0x2fc01c815907e2 0x12d46ed81350776 0x6ec1df409588e2 0x23bc1c6846702b3) (w 0xdbc63e8b890896 0xe741dc83b51502 0x15ac056809513c6 0x1b1445e8a17000a)) (q (w 0x16a41c24095941a 0xee41da84bf007a 0x4d20b3c8bd00fa 0x2e2c53f86a31abe) (w 0xe1c1c989e31712 0x7d404a83c102ce 0x87c10e81c903f6 0x25645e8da500fa)))) (q (q (q (w 0x2520b3c6630d11 0x3442bb8d9d0832 0x2aac3a7852f02c6 0x208c5bb887114a2) (w 0x9cc43b8ab910e6 0xb344c98d8706be 0x1efc17082e3008a 0x64419d802310f2)) (q (w 0x288c3378d6c812b 0x291c2fd860b141a 0x3463028a0110e2 0x288c36281e9191d) (w 0x1f43058a0d042e 0x7241bac5d30bf6 0x208c3028a0101a2 0x2bba068c27310e6))) (q (q (w 0x165c0e485a508b6 0x17ec5008a0d06ea 0x15d406c8a290c0a 0x2542e980d10aee) (w 0xb846c38045117a 0x2ae41af827305c6 0x1efc5238a511046 0x21e4438887310ee)) (q (w 0x644297833b0046 0x93c12286888047 0x191c2ea85c4808b 0x1e440f940958b2e) (w 0x124c64540d18f32 0x136c68f40d98a4e 0x10dc34243758a3e 0x1d141df43f18c72)))))) (q (q (q (q (q (w 0x144c2818b4087f7 0x12a60cd8d0c880f 0x19ca172c2e5009d 0x298c32686fd07f2) (w 0x13ae429883b1096 0x33a227bc73b15a9 0x147c3eb45638192 0x2c9c38c45a98a4a)) (q (w 0x17a62728d988b63 0xe0408184bf08dd 0x17460fd85d08703 0x186c30e84410d09) (w 0x18ce07e88b88c07 0x190e3eb87c90721 0x297a32ac4230a35 0x191c573466f8db6))) (q (q (w 0x28e429a8c288eb3 0x33e42de45358dfe 0x1d9e1c389088ebf 0x28723b8c7451aed) (w 0x188433a47738d62 0x1ebe07d812e8eef 0x1ed23ddc11508f9 0x13a3dec0f30202)) (q (w 0x3d409a47cd824e 0x1ff616c898e8fa7 0x206e1dc84430539 0x1ab443cc2cd12e9) (w 0x1a124d9c98f134f 0x253c4f7872d088e 0x23fa342c61b0c3a 0x147429487190696)))) (q (q (q (w 0x3c41b64a5f8c3a 0x2b560d8813101f6 0x1a14577c5671431 0x8b4114829b0532) (w 0x1a142f88aee8d0b 0x1a1611682290536 0x26d25d9c2e312e9 0x18cc46e4bcd8c3a)) (q (w 0xb644d38a188c67 0x323e17788b8934f 0x1a144d38b47131d 0x174630e85d08d0b) (w 0x29e24d3c9a7131d 0x343603e8cf9898a 0x263a40dc9151035 0x263a6afc2d90592))) (q (q (w 0x1adc4fe4d77858a 0x8ec12085a29b47 0x175c35a89fc8477 0xce30e80329b53) (w 0x2be20b8c17102b9 0xb8445c4db584b6 0x370e35689749b83 0x1d626e2c8b905c2)) (q (w 0xb344c747598baa 0x1c40ee821a9b8f 0x286416489b29ba7 0x1ab450c49b39abe) (w 0xca419a8d769abf 0x375603c83b89aef 0x37526ecc31315f1 0xb7c4ba4dd5896a))))) (q (q (q (q (w 0x66c3194ddb8d5a 0x37760788d948c67 0x377e36e84df0dd5 0x378617186b712e9) (w 0x14bc4ba80951b45 0x23fc4f7833b05c6 0x7a409b81ab036e 0x26cc10886851412)) (q (w 0x285414e829b191e 0x378e248822d0452 0xe726f2c6b91765 0x12644f7891500ae) (w 0x124434283cd13be 0x26cc2b382111bc6 0x180c2bf84889bcf 0x37944e6849f13de))) (q (q (w 0x84c1088de7026e 0x378c17788b90ace 0x4da301c4911366 0x1c9414e8079036e) (w 0x277c45c89ef0066 0x8a424a84a3093e 0x180c5108491045a 0x14410882048067)) (q (w 0x180e02b848a8423 0xce0198de51399 0x28246f1c6bf0da5 0x212c6f2c0330d0a) (w 0x204c1c3881a9bcf 0x12e46f2884b166e 0x8b410881e90452 0x28244d982131b52)))) (q (q (q (w 0x159c35a89fd0d0a 0x37a6194835e9037 0x147431787170dd2 0x15dc11f84cd07c6) (w 0x1a0c2d285a10a36 0xedc1dc836f0832 0x84413989ad0c3a 0x215c3df85970066)) (q (w 0x215455c884d148e 0xe1c35f87e90802 0x37944258b371026 0x1ad44fe82131b52) (w 0x7a43428a090ace 0x27bc44981a31366 0x8b414e86651036 0x12fc64746e98452))) (q (q (w 0x1ba651086e91037 0xedc1b789230ee5 0xe1c11682111036 0x37944258b371026) (w 0x26cc0f482131b52 0x1ba414b8a150d7e 0x1ad44fe85970066 0x1ba63428a090ace)) (q (w 0x30a4317830506bd 0x8fc26683e30df6 0x16942d0851b0aee 0xedc1dc836f0832) (w 0x9cc4d6881b0346 0x165c019822d0422 0x213452388570f7e 0xe1c32888551572))))))) (q (q (q (q (q (q (w 0x285414b88931026 0x212c59b87e90c8e 0x84c6d486bf1bca 0x1ad44fe89b303d2) (w 0x159c3428a090dd2 0x27bc25c8914847f 0x191c1c38a15047e 0x212c59b87e91026)) (q (w 0x36a44fe86e91bca 0x8440f485670d6a 0x282435f822d1366 0x18c102423f8d0a) (w 0x204c1c389150532 0x28241e382290b32 0x1a144d9821103d2 0x18e220823f045a))) (q (q (w 0xa66109820d0b55 0x28242eb8de113f9 0x110c10983b8878f 0x8a4031829d0536) (w 0x204c1c3822d0422 0x26cc0f486851412 0x18c59b8de680c7 0xb8c4ba8da30bae)) (q (w 0x323c26286851412 0x192c57c406393de 0xa7607e8c088537 0x6840cd88b911ba) (w 0xd7a317c06302fe 0x18bc36e862d1b6a 0x243465986ef0de6 0xbfc3598a1d09ca)))) (q (q (q (w 0x22e40fc87bd0576 0xbbc106898f12ea 0x10042b382d905c6 0x294459b87e91026) (w 0x215c426884b0f7e 0x37844fe85d71bca 0xcc11f89cd00c6 0x9cc4d686110d7e)) (q (w 0x26cc0f486851412 0x18e0d086328067 0x15ca106c0331abd 0x21e211fc4e50926) (w 0x5bc1a74611841a 0x4dc16384890e1a 0x1a14108822f096e 0x18444c789b3045a))) (q (q (w 0x4d2317c0331432 0x8b41088633927a 0x7e4317839d0d56 0x84c35483cd0d0a) (w 0x2864308898f1366 0xcc50c86d70066 0x84c0198a1917fe 0x8344ba8dc11366)) (q (w 0xcc50c8dc31b0e 0x83636d86ec8067 0x25d417084c91171 0x1222108c6d90d5a) (w 0x10a109c2c70e1a 0x219440b8d6d0392 0xc3c01986210de6 0x27f2116c6a7143a))))) (q (q (q (q (w 0x361c11686118d52 0x273427286ad12ea 0x84439086ab142a 0x253c50486a7143a) (w 0x12244ef422d8c3a 0xca4380851d0a4e 0x217c53186d7058e 0x1aac4e684e518fe)) (q (w 0x25d418782cd131e 0x288436d86c50d5a 0x1a9c50e8211045a 0x8b630e894f1412) (w 0x35da317cbcd1b8d 0x1b143b7866f03d2 0x217c531862f1412 0x1c8c51086db188a))) (q (q (w 0x28543568975061e 0x287411689ef0e5a 0x25d46c382110d4e 0x87a108c6110d5a) (w 0x8446e2422d8392 0x184626e8c288423 0x2f4a317c5270add 0x21d4622867506a6)) (q (w 0x2cdc4128a51106a 0x1b6c32386211042 0x2564306821086a7 0x8246c342119bb6) (w 0x1b145bd8bf68d0b 0x14ac32886fc8daf 0x1ba601385a48a57 0x188e31187470cf5)))) (q (q (q (w 0x247a37dc4ad16c1 0x106a3a3cc4f0246 0x1dce2b9857709ba 0x206e085810f0e89) (w 0x21e636f83070dd9 0x174650483870ba1 0x158245cc6db17ed 0x18743898d0f0696)) (q (w 0xf3651083d1079a 0x1e6a1e8c1a11a11 0x297c510490d84f2 0x188433949238a4e) (w 0xce4197879a92b3 0x8446478a1892eb 0x26ce61a8bd2935b 0x26b24fec44b1761))) (q (q (w 0x1943de4a5f898a 0x2d864d68133026e 0x16f616181e90b79 0x4d4193820f0575) (w 0x6cc0fc87bd0d66 0x8bc1148b610592 0xb644c78a5f135a 0x27bc1088a190f9a)) (q (w 0x8a61088a191766 0x224a117c4b10911 0x10642228a990346 0x1a2411482111432) (w 0x2fdc34c85b8864f 0x7a450489ef8c8e 0x286436082c31a46 0x2cdc11485270422)))))) (q (q (q (q (q (w 0x17445c54a5f94c6 0x297c1948a41176e 0x149c1088a190932 0x17465318a4f0452) (w 0x186c30e860b064d 0x174450a80338066 0x2ae442582290a4e 0x1acc50e432790aa)) (q (w 0x159c19386d28ba3 0x84450c84990d82 0x28643fe82291442 0x182c34343278422) (w 0x18761088aee8c37 0x1b4c42a8ab90065 0x126436086b30e6a 0xf3449182111432))) (q (q (w 0x15ac19386f708e2 0x28645d9861d0452 0x1c43d740338422 0xce01989a6864f) (w 0x1440358bc90f69 0x4bc47f88dd1126 0x6440cd81a300c6 0x18e11489ad02fe)) (q (w 0x2ae42b984e50ba1 0x282435f86d310aa 0x127c0318567168e 0x8a435c89cd0592) (w 0x4d2031c2111432 0x18c5d943cd8206 0x338a031c2111432 0x18c3fe45d18ab6)))) (q (q (q (w 0x362a031c2111432 0x1afc50447b5896a 0xb644c786d3168e 0x1ed2449c2111432) (w 0x224c24f89cd020a 0x277c11482111432 0x170a449c9ad0066 0x3f43da48ff896a)) (q (w 0x187401989df135a 0x248e1088a191766 0xdbc25a83990765 0x3543de846b00ca) (w 0x127c01989df135a 0x1ed411482111432 0x2aac55c85790832 0x26b4449884d10aa))) (q (q (w 0x127c30e803313be 0x139c0cd82111432 0x2ecc114892311ba 0x1222114c2111432) (w 0x8a44e687bd8956 0x147401989df135a 0x2f341e3403380c6 0x84450c80330ba6)) (q (w 0x84450c87fd0c3a 0x18e02585628067 0x11fa108c54f1b35 0x8a640d8745071a) (w 0xf1e1b88ccf08c5 0x186411087531081 0x18763598a028443 0x10165be83890809))))) (q (q (q (q (w 0x14dc23c84011a4d 0x88420287d68ea7 0x293c225800b0e7a 0x1ffc27a4221966e) (w 0x28c1ce44058f42 0x30e1da80c30826 0x30bc1fb84db0fad 0x1b0454c84791b3a)) (q (w 0x1bb227ac4950896 0xbdc15246ed8c5a 0x1b96372884085ef 0x25f2178c2f1009d) (w 0x2f623fec8eb1552 0x25f23ffc6130c32 0x23ac4bd896d0422 0x27f41df489392c6))) (q (q (w 0x237629885370db6 0xe42376c3130dd9 0x1d143e480cf19be 0x1b6c20083bf0fae) (w 0x248e0258a631a4e 0x31c24c7caa911ed 0x269e01982c9038e 0x261a01ac3210069)) (q (w 0x1abc4b749ad931e 0x277e35988be939b 0x472504caa91201 0x26643e2876d0006) (w 0x285626d83df000a 0x28664f78c65176d 0x21fa50ec2c91329 0x19ca510c1ad036e)))) (q (q (q (w 0xcf252fc3f70802 0x1b841df433d8dc6 0x2bbe38187010802 0x1c0c37084010809) (w 0x10043d24b6197e6 0x1a7434b86fd05ee 0xbd438042f79996 0x17ac6ae42f58dc6)) (q (w 0x24be0d9892e8bd7 0x1f5a5bdc4c50265 0x1e625d8c4ef09be 0x18a196c32d066e) (w 0x293c23184790052 0x313c426884b1556 0x125422586c10da6 0x64427b4063800a))) (q (q (w 0x1c7c38e89f09767 0x24be286892e979b 0x2cca5e9c1ad1185 0x2fc40694b338352) (w 0x14e408e847e97e3 0x2c1df876b07fe 0x3ac002844b0376 0x1cac4bb400b81ba)) (q (w 0x6b45bd476b92da 0x8c6019823097e7 0x2d2252ec03314b9 0xcc18f4b498066) (w 0x2efe0198bbe863f 0x2c425d1c0331745 0xcc5934b118066 0x30d60198c70964f)))))))) (q (q (q (q (q (q (q (w 0x424d7c033135d 0xcc00b40118066 0x6e019801a802f 0x339a638c0331a65) (w 0xcc6774c8f8066 0x2d3e0198b4e999f 0x2102019c0330b61 0xf5c2bc42a38546)) (q (w 0x33a43a2819b077e 0x159a2d8c029000a 0x32427b4cdf8412 0x1b7c1514ce7800a) (w 0xa400287c48547 0x26b64d689f699d3 0x2392677c01110b5 0x342646588c31552))) (q (q (w 0x343e00281170ac5 0x1e6a699c6b713d1 0x2f1c3794d5f8662 0xca4e0c9c1178f) (w 0xaec1908bbf0596 0x27dc4c388d501fa 0xb2e458892512da 0x35de008801b1089)) (q (w 0x22fc4fa8bf31891 0x277e4ef88a497e7 0x325a6cdc01b104d 0x351a6d1c4350852) (w 0xe3439e4d4799be 0x1f5c23f80e701b6 0x2aac49a8a4f08ca 0x1b04225884d1096)))) (q (q (q (w 0x29444e04da9892a 0x5660ac84649383 0x188436989c11099 0x1f43058dc89383) (w 0x37062628d8a9b6b 0x11046e481c30b15 0x32843e24dc38c16 0x1b4c42a8ab906c6)) (q (w 0x6c00b8cee9b8b 0x14a435b88f899df 0x24a635b89289b8f 0x17fc0ed86370b55) (w 0xd361a682308c6f 0x19f46edcb470cbd 0x16462c886f5081a 0x227233ec2ef114d))) (q (q (w 0xb1c1a58de185de 0x19f629482d90cfa 0x262c379861f18e1 0x339c076889f062a) (w 0xed41c3847f0192 0x262403e860b165e 0x1b0422588ed132a 0x1994014836f092a)) (q (w 0x13c35b82d90242 0x25223b0c761054e 0x165c23f80498092 0x26bc1da88fb070e) (w 0x23a46e3807d0c16 0x1e443b082bd1552 0x337c20c83d70b52 0x294448f85290a3a))))) (q (q (q (q (w 0x32d44258b37149e 0x2134555846306de 0x125422586c10da6 0x19f42b586d10e6a) (w 0x3024629888291d3 0x23a42bc817f0346 0x215455c80d519be 0x247c24a86c10da6)) (q (w 0x2aa4475467d8cfa 0x24646e3c2e311d3 0x229a33ec67d0a52 0x22726f2c2ef05b2) (w 0x14746f282ef197a 0x37126f3c67d0a52 0x10643b089911382 0x294406a8cdf0a36))) (q (q (w 0xa44258b37149e 0x1b4c4268aab08c6 0x247c24a844b0d82 0x5fc6044761932a) (w 0x247c06a87611b8b 0x37ae06d87448ec3 0x14742d482d90ec1 0x32d428f85250a52)) (q (w 0x1b04369884d1556 0x1d866f38567092a 0xdc416c86b71311 0x213455584630ec2) (w 0x125422586c10da6 0x333c0eb8b508ec3 0x240403e8b2f0c16 0x1adc66c88f91382)))) (q (q (q (w 0x379c3b082bd1552 0x354294851d0ace 0x19f43608495123e 0x19f46e389190cfb) (w 0xb644cb467d8a52 0x227c2d847618cfa 0x284447280db1b52 0x28146048b47034a)) (q (w 0x25844608d030d6e 0x11c41538cd90cfa 0x247c06a852919be 0x215455c884b166e) (w 0x2aac65a844b08c6 0x125436086d3109a 0xaf4292851f05de 0xb8c4be47618ec2))) (q (q (w 0x19f63b0867d165f 0x261a3b0c2ef117d 0x35466f89471b82 0x336633e82d9123e) (w 0x37926f3c2d91329 0x5c6cd4cd999b2 0xc2c3cd4d9b8022 0x307415d4ded8602)) (q (w 0x1c9466781d70526 0x22cc4e088bb0c16 0x1adc45888c11142 0x147460ecd4705de) (w 0x1b0448f80d50cfa 0x30d26f7ccd9092a 0x36a41658df183ae 0x27c403e89af13d6)))))) (q (q (q (q (q (w 0xa9c65a82bd124a 0x213455584950242 0x14741ff84771b82 0x1b4c6f785670cfa) (w 0x125448f80d51382 0x27aa1ffccd90d82 0xb240f488131b82 0x2cdc33e83ff168e)) (q (w 0x1b4c6f785671096 0x125448f80d519b2 0x37044fb43ff8d82 0x35433e83ff1b53) (w 0xffe6f78567123e 0x2aa447c853919d1 0x118c35b83ff140a 0x1b04369884d1556))) (q (q (w 0x336448f84950896 0x2a3a1ffcdef0242 0x254c46b8ce98366 0x1bcc18a8d330d6e) (w 0x37bc1ff837107c2 0x247c06a867d19be 0x2134555846314a2 0x125422586c10da6)) (q (w 0x1b0424a8c1c87ff 0x26b24a9c91f01aa 0x254c2b38d0919d2 0x14cc26786ef062a) (w 0xaf433e851d07fe 0x294448f80d519b2 0x125436086d3109a 0xbbc17188a487ff)))) (q (q (q (w 0x22924a9c3ff099f 0x37044b64c1d85de 0x3541ff804f05c6 0x254c66f867d123e) (w 0x370406a891e87ff 0x336666f895f12a7 0x37be262807d1229 0x27d41778cd9117d)) (q (w 0x36d21ffc67d07fe 0x165c2d2467d898a 0x36d62628dc299b3 0xffa6f9c27102f5) (w 0x3a44524df58d66 0x22ca5d4cba91136 0x23526fbc96f01c6 0x24625e9cb2d17a6))) (q (q (w 0x14a46e34df99bea 0x6940d5887c9b8f 0x230c0d8887e9bf7 0xc7c37a487f9bf6) (w 0xa4c305870e9bf7 0x25dc5938dfd8c76 0x337c4a2896d121e 0x2f3438a82e3179a)) (q (w 0xffc6fa8df91b8e 0xa943724bcd8a3a 0x246c2cd83031262 0x19e433a835f07ae) (w 0x232444280db050e 0x140bf81b3036e 0x212c48f84cf0242 0x214c41d88570f7e))))) (q (q (q (q (w 0x1b4c4268aab08c6 0x125422586c1179a 0xaf444985330a72 0xca451f86450dce) (w 0x1c7c38a8b270466 0x14741ff8dc712da 0x2a3c6fc8df5121e 0x133c66f894512da)) (q (w 0x3546fa8df91b8e 0x9cc10f4303923e 0x2cbc171830287af 0x1acc6f343039bea) (w 0x226a1ffc30309ca 0x1acc661453985de 0xffc18184e50a52 0x1b96359899487ff))) (q (q (w 0x224e4af8a8f13e9 0x246e14b860b0439 0x86a5e6c2d9130d 0x2f32661c1df0c0a) (w 0x3f46744dc787fe 0x337c4a388cb1beb 0x37946e384f305b2 0x1b9616c86e50606)) (q (w 0xffc6e3c2ef1161 0x37fe4928df09bf3 0x13cc700c6b313e9 0x37e40908dff0596) (w 0xc0c28e8cdf12a2 0xb2e37282bd07fe 0x2dea01ac6b70069 0x351c46380fd0366)))) (q (q (q (w 0xbbc4244df999be 0x380e6f882ba9bff 0xc845df8b271649 0x2bf442443219c06) (w 0x380e07b810705de 0xd245938bbf1601 0x380c64083209603 0xb2c2798df90a72)) (q (w 0xc8229cc3030dca 0x38166408e0381fa 0x72703cae51b15 0x3cc0808e0995fa) (w 0x37e429c8e051c0e 0x1b941ff830309e6 0x337c6ad43ff8596 0x356e35988e28a73))) (q (q (w 0x209a4efc2ef13bd 0x3cc0808df995fa 0x277c35985391b82 0xb2e37282cb07fe) (w 0xb0c0bd81fb04e1 0x19e41438885034e 0x1c6441d89770c8a 0x32f41a588530e3a)) (q (w 0x23ac4bd86d31192 0x14a427284e70ada 0xc0c28e84950d82 0xb644b18cdf128a) (w 0xb2c60e42718596 0x337c547894487ff 0x13cc46483ff0366 0xb2c181827112da))))))) (q (q (q (q (q (q (w 0x1c6657e885a8dcb 0x1b94702c0f101f6 0xc0c27988c907fe 0xb644b18cdf128a) (w 0x37044a243ff8596 0x37f44bb46e599be 0x25ec38f8cdf128a 0x19e420c858a9bfb)) (q (w 0x214c372883b0252 0x22146fe82870da6 0x147424a86c1036e 0x1b964bd871f09b2) (w 0xd2451f831f0b21 0x163a2c8c71f0e2a 0x2c9c60e86e5098a 0x1c7c51f87150c8a))) (q (q (w 0x9c44b683ff12f6 0xb2c48782d912c6 0x9c618184d90a3a 0x2162165c2e91161) (w 0x9c2174c0f101f6 0xa4c118427185c6 0xd0411843ff851a 0x165c4a446e5868e)) (q (w 0xbbc6fa88c09bfb 0x27dc66f896112fa 0xc0c27988e509ca 0x2b1c2e1430384e2) (w 0xc0e17183029c0f 0x2cba705c2ef1181 0x9c41818a2d0d66 0x10a413680aa84e3)))) (q (q (q (w 0x2812055c3b300b2 0xe1c4a485971986 0x1040fc8b070156 0x1f46e080f3105e) (w 0x2cdc233836f158e 0x112c426884b1556 0x28444fb84950d82 0x265c66f8961168e)) (q (w 0x1f46da8dc08607 0xc0e18186d29293 0xeba661c6b31459 0x2eca563c9f7158e) (w 0x30bc014804b0e8e 0x2ae42318cb508f2 0x21540648aab149e 0x313c48f884d1096))) (q (q (w 0x1254360844b0da6 0x1d1c27289de8e8f 0x3ac673474784e2 0x1d1e171874693bf) (w 0x1194617819b00c5 0x1d1a5d9c4950896 0x1e3c6fe474785b2 0x1c423c7c73b1356)) (q (w 0x36d61ce840f0822 0x35455c8dc50ae5 0x1b04369891f10aa 0x10542b04dc5892a) (w 0x29722b0c7150e26 0x191453d4e0d8c76 0x2aac1718bb29c1f 0x1b4c42a8ab9109a))))) (q (q (q (q (w 0x25ea5d9c6c1092a 0x24fc4ca88e31c06 0x182c5a9493f92be 0x106421189770e3a) (w 0x5fc0d88a99110a 0x383638e8e0c9c07 0x30d47018e051811 0x380e3598963121e)) (q (w 0x4b470186b31191 0x69414e412d927e 0x68c2228884927f 0x5c00e4e03876a) (w 0x4b2708c0110036 0x215455c8cdf05b2 0x139436084950da6 0x1d1c0908bb309ce))) (q (q (w 0x92c37a412d84e2 0x182c149863b043e 0xb8c096424b8e3a 0x1d1e699896c825b) (w 0x230a699c1c90b45 0x18c08688ed0642 0x384e48f80d5189e 0xd7a3b0c6b30ec1)) (q (w 0x22cc45a818504aa 0x1e6406f831519ce 0x2d1c1198e130652 0x30d435b8aa9058e) (w 0x1efc6a38cb31bca 0x1cf459b8a5110ae 0x212c52784790096 0x112c23180290192)))) (q (q (q (w 0x21345558cb5123e 0x2d5424a86c10da6 0x9563b08271189e 0x32d6482810d117d) (w 0xefc20b840112b1 0xdcc40d8b7d0fa2 0x313c02588531076 0x212c527847906ca)) (q (w 0x112c36084950da6 0x226c08688c2882f 0x379455482c71602 0x1f466278b551a8e) (w 0x16ac32083eb0769 0x21140ef860500d2 0x105c07b81071312 0x351c45389911196))) (q (q (w 0x212c5278479070e 0x354233836f0dce 0x1b4c4268aab0896 0x2122034c4950d82) (w 0xfae44d80f7020e 0x41c35b84170fc5 0x434461890101ee 0x2aa416481f907d6)) (q (w 0x1f4406a846700d2 0x21345558d470896 0x313c36084950da6 0x23b42a78b3280d3) (w 0x1c9445388cb021a 0x226c1f58b00882f 0x2c0407b88e68a9f 0x153c08688c303c2)))))) (q (q (q (q (q (w 0x2aa416382c903f2 0x137c0348417186a 0x13646a384f309de 0x32d2034cc4f16aa) (w 0x1a46f28aa90d66 0x9c412a8dc7189e 0x1a616c8c1d025a 0x27ac03e89af1799)) (q (w 0x159a12ac95113e2 0x188412a84179b82 0x1bcc23183e11356 0x324090800501ce) (w 0x112c23280d5062a 0x1b4c4268a511556 0xe243608cdf092a 0x1bbc1f086dd077e))) (q (q (w 0x39c18a87450de6 0x119423180c900c6 0x29445558121000a 0x293c23c804b109a) (w 0x1b0424a86d31096 0x261a031cc4f0896 0xa7459689810642 0x254449288d501fa)) (q (w 0x3f40d9803484ab 0x2d544a388c7186a 0x153e66f8dc1053b 0x3cc0808e091195) (w 0x337c14e854f01fa 0x95416c84f309b2 0x1b4c4258a4f19be 0x18c27986c1092a)))) (q (q (q (w 0x258c7028dc084ab 0x25b446482d9128a 0x337c03184f304aa 0x38044a9853880c7) (w 0x9c4096806900c6 0x337c4a9894484ab 0x4b4034825512da 0xa760fc882684ab)) (q (w 0x4b403184171c01 0x287220bc06904e2 0x4043598995053a 0x18c2b3841701e6) (w 0xb64138812d00d2 0x105e03e824a853b 0x15f4214865f0e21 0x14e61db83b30bf6))) (q (q (w 0x35409b846706de 0xe1c03e8dc1098a 0x212c5558a4f08f2 0x1b0422586d3109a) (w 0x258c61a8225092a 0x105c66f8945121e 0x337c4a28963186a 0x25b44bd871f121e)) (q (w 0x18c12a84d9053a 0xb64138812d00d2 0x1674420406385c6 0x195c149868680d3) (w 0x9dc05a412d8bea 0x95600b8d76816b 0x382a14ec4e51b89 0xa746d4441780c6))))) (q (q (q (q (w 0x18c4b0841704e2 0x18c66180d519be 0x330a2cec91f0a9f 0x190666f8961053a) (w 0xe243d287930605 0x1254360844b08f2 0x2d1c508854f137e 0x4040db8ac7132e)) (q (w 0x239427884e11b82 0x337c4b08e070366 0x105c16c864113ee 0x37442ce806304e2) (w 0x2552138c4950d82 0xc0e50a86051ade 0x18e0318271165d 0x367440d83f7077d))) (q (q (w 0x48c07085771912 0x2aca091c3650a4e 0x105e42382718bf6 0x153e24a881b11b9) (w 0x373a2cec1f50461 0x1b945924641898a 0x1a1e51b81e1177e 0x1e4e03185271b8d)) (q (w 0x1f4606b80e10e89 0x166c42080cd0549 0x11843e28cb30ea2 0xa963d286db0052) (w 0x228442486871135 0x9c613888d8918f 0x105c138800f0d0d 0x231c06b80e10452)))) (q (q (q (w 0x112c152846309e6 0x14c452784950d82 0x8a61c383650a6e 0x16942d080271a7d) (w 0x1a1e45988b50b2e 0x6a40ae8269177d 0x8a446c892d028a 0x1a1c3e88041071a)) (q (w 0xa9423184d909e6 0x2aac4258cdf0896 0x14c428e8a51148e 0x1b6c4fe87930a6e) (w 0x21341b288dd0f1a 0x125436080630da6 0x8a62b38b470d6e 0x1d140638afd118d))) (q (q (w 0x22cc45a8373071a 0xbbc5a386b706ca 0x2aac1148467148a 0x11fc1b288dd0ace) (w 0x2134225884b149e 0x125436080630da6 0x18c29d8de11bca 0x1e3434342298ec2)) (q (w 0x112c00288dd054a 0x2944523884b19be 0x21344fe85370a62 0x1b6c36084950da6) (w 0x26c2a7468780c6 0x1b4c426868701c2 0x1adc03186c1092a 0x159c6f28229168e))))))))) (q (q (q (q (q (q (q (q (w 0x22d444f8dfc8137 0x51c56546879166 0x9a45df815d0576 0x24a446b88f90352) (w 0x1a1c2a783730d6e 0x13641b188dd0f2a 0x26c48f8467148a 0x21345558cdf0896)) (q (w 0x1254369884b166e 0x18c29d851d0d82 0x2d1c35b84770f26 0x1d842b38de50452) (w 0x2bf41f5409b85b2 0x35452282ef114e 0x159c04d82d90ec2 0x1b0422582a48137))) (q (q (w 0x1b6c24a89fd14a2 0x8a65478986828f 0xe42152ca8f0e8d 0x33600380cd1982) (w 0x40138cd90721 0x291c15280cd01da 0x1b6c527847f0242 0x1429b879f0f96)) (q (w 0x14ec5e985310242 0x407640cd8a4e 0x13cc06680c9023a 0x212c225814708c6) (w 0x14c429d85671556 0x1d9436d89fd0a6e 0x48400288dd0eda 0x18c369884d0136)))) (q (q (q (w 0x27aa066c4950d82 0x3b65e98b47151e 0x3345228bd31811 0x159c031853b0a4e) (w 0x1acc5f940cd8136 0x18c29386f708e2 0x336066809b0242 0x2f4c46a86410039)) (q (w 0x34344fa4147948a 0x18c21c8c6b3054b 0xd7c63b89090622 0x2ac14388fb070e) (w 0x28844808329168e 0x2c1c0fc817f036e 0x239c03e8dcf0cfa 0x11de1c888f71592))) (q (q (w 0x261c2a7cd0d11d9 0x51c20284770c63 0xdbc1ef87a51056 0x3cc080891f08ce) (w 0x112c06680d501fa 0x213455588570f7e 0x214c41d884b166e 0x149c36084950da6)) (q (w 0x18c29b85310a76 0x26c09080050ace 0x3366e089e88137 0x51e5e98ae50b85) (w 0x1ec204dc2d90135 0x47419c87691762 0x213443086db18b2 0x12c1b28a63199a))))) (q (q (q (q (w 0x212c527844b08f2 0x313c36084950da6 0x224c1c4840580c6 0x2f4c11486b301da) (w 0xd9466f84f701ce 0x293c22584790096 0x1b0424a86d31096 0x3b662780c90242)) (q (w 0x1ba2066c6b70199 0xf1c1df87450052 0x1b843818401019a 0x3b4636833b0d32) (w 0x298c4268a471556 0x11e402583650ace 0x1b4c4258a4f0896 0x313c06486c1092a))) (q (q (w 0x1872076c0630136 0x8a61af82ff1afa 0x1a640b485a50162 0x31b419d8143084e) (w 0x4743bc87e1178a 0x1da44cc879f0c86 0x9c54c84f507ee 0x30242b1846102fe)) (q (w 0x2ecc14e84e309b6 0x1efc06480ed1b02 0x213452388570f0a 0x298c66688551572) (w 0x112c23c804b06ca 0x1254369884b149e 0x18c04d8c4f0d82 0x248a058c5670242)))) (q (q (q (w 0x2412076c36509be 0xa963598169854a 0x44c30ec74515dd 0xdcc07682a50676) (w 0x12c1b28a63019a 0x112c360849508f2 0xd7a066c3df149e 0x30a407280ed8476)) (q (w 0xa962cb87030ca6 0xce437c81f30fd1 0x1a1c5db82a48d0f 0x285406785970f4e) (w 0x136c1ef8a47023a 0x194c07282288d0f 0x2f1419d8703054a 0x1da43c886430d0e))) (q (q (w 0x5fc54c84f507ee 0x33414e84db1812 0x2c448f846707be 0x2aac42b87bf19be) (w 0x2ae459b884d148e 0xd945318ccd10aa 0x293c22584790096 0x1b0424a86d31096)) (q (w 0x484031809b189e 0xe243cb40b18ace 0x11dc1c8882911f6 0x13843188365168e) (w 0x215c3df814709e6 0x214c41d884b166e 0x1b0424a80630da6 0x21643028da4819b)))))) (q (q (q (q (q (w 0x37bc44a40e593d2 0x51e1c38763036e 0x9fc0a380e5130d 0x30a4188835f04e6) (w 0x1d143218373176e 0x2d845778401030a 0xcec08986e10e06 0x1efc066886118da)) (q (w 0xd945318ccd10ae 0x293c22584790096 0x1b0424a86d31096 0xf7c1b78063189e) (w 0x360414e8d5a819b 0x40448f8467019a 0x2c406a80fd01e6 0x215455c884d1556))) (q (q (w 0x1b4c225809b0ace 0x2c6360849500c6 0x137c1df80e11035 0xd9436d89fd080a) (w 0x118c4258a4f08f2 0x2aac22584670192 0x125436086d3109a 0x22d2066c063189e)) (q (w 0x100406640e5968e 0x112c23c8a631a4e 0x18c369884b149e 0xf1a066c6c1092a) (w 0x51e5238aab0b2e 0x334058c0b10ec1 0x11843d842298136 0x33c17b427f8192)))) (q (q (q (w 0x137c32185b50f4e 0xce4200827f123e 0x1b6c62c8d2713fa 0xd945318ccd109a) (w 0x293c22584790096 0x1b0424a86d31096 0x2c4067c063189e 0x26e16c809b0452)) (q (w 0x25b466f8d0d1289 0x14ec47585270163 0x26c60e809b00c6 0x2f1415289cc8453) (w 0x26643b6811d0676 0x5fc47784e309b6 0x3704097897112da 0x1efc090807d168e))) (q (q (w 0x215455c8a4710ae 0x258c66f894512ca 0x11e40258a63199a 0x32406a884b149e) (w 0x2aac2318c4f08ce 0x1b0403186d3109a 0x3344bd84950896 0x26c60e809b0452)) (q (w 0x37046e2896c819b 0x337c4a280d508c2 0x349420c823884ff 0x25dc49983b31156) (w 0x25943608def098a 0x8e65a3897100fa 0x44c3058e030d0d 0xdcc455874512ee))))) (q (q (q (q (w 0x2ae442b87bf109a 0x4840258ccd10aa 0x26643b6879500fa 0x33c1ef823912da) (w 0x298c429883b06de 0x2d1c4b88389166e 0x247c4b28c4f070e 0x293c225847904fe)) (q (w 0x1b0424a86d31096 0x33466f894512c6 0xa76031809b0452 0x25b414e830312dd) (w 0x9fc48f83df0472 0x1f45a389710712 0x2ae45318b370242 0xe1c429883b10aa))) (q (q (w 0x33c1b78c4f0096 0x212c527844b08f2 0x1b0424a80630da6 0x26c66f894512c6) (w 0x26c60e8229019a 0x4ba031c2e305b2 0x26e06a80e917a6 0x3363728baf0461)) (q (w 0x582067c64f0ce9 0x220445a4229863e 0x2c4211cc1e903f6 0x2c1c6708da50682) (w 0xa761198c2884ff 0x7a40fd85b9140d 0x2cdc16486170c2a 0x125436086d31096)))) (q (q (q (w 0x18c4c68cdf12ae 0x6cc2c8406385b2 0x2f9c58942a58a1a 0x1ab447542f780e2) (w 0x6b409943039206 0xe4654183030623 0x27ca1e3cc83121d 0xe461c883df96ea)) (q (w 0x75c202c6e5058d 0x9a61348bbf0576 0x24cc230c3530fd1 0x11844b7447792ee) (w 0x1d3435489771266 0x2d1c164897103d2 0x6a413489790d8e 0x18c06a83c70a3a))) (q (q (w 0x238406f88bc88c3 0x11845d486ad09eb 0x149c29d83910606 0x18c1ef806301aa) (w 0x29dc53a43918a4e 0xe46031839108c3 0x1ab4190c3211455 0x2a9a327c0630c63)) (q (w 0x131c09946878986 0x1c8c34346e98366 0x193c4bc897d0df3 0xed23a3c063078e) (w 0x14a43fe476186de 0xf1c3a3863112da 0x91c593463180c6 0x13d23b2c2c5042e))))))) (q (q (q (q (q (q (w 0x1ab406a80631b82 0x2aa429489028edb 0x1ab451589f30ef3 0x305a3c6c0630eda) (w 0x131c09a86d9042a 0x25e406a82bd0e46 0x23a210acba900c6 0x25f410a896d0a52)) (q (w 0x3541c886310f1a 0x9a60d48268842b 0x9c5238cd91419 0x343c4388b4706e6) (w 0x112c5bc8c6d021a 0x1b6c0a786b71402 0x9e03186b31452 0x1a041638bbf02e1))) (q (q (w 0x15342a188890a16 0xf1c18181a904d2 0x32418287b082e3 0x34ac5c18653100e) (w 0x1b1c22589a5047e 0xd541c684e50db6 0x68460488bc84d3 0x2d1c506826902fe)) (q (w 0x28a4013817113e6 0x26dc10a80d50d66 0xcec577402780c6 0x51c5318ce70e8a) (w 0x201c4028b9d0096 0x5fc6c084e71a56 0x28346e08c0913e6 0x37c07380db168e)))) (q (q (q (w 0x280401388e109ea 0xaf4031844b136e 0x35435b86c7042a 0x1d344bb40278d5a) (w 0x7a44b88329012a 0x305c5a382c712de 0x25e410a82bd0d52 0x229206fc063004e)) (q (w 0x9a40bf81a11562 0x9a64b280d512e2 0xe1c13485f91565 0x48c23c426986aa) (w 0x112c5cb8ab91476 0x9a457541238d8e 0x25e410a80df12da 0xefa013c063004e))) (q (q (w 0x26bc3a28a0d1462 0x1a4436e8a23008e 0xc5437986ef0c42 0x293c4038a51136e) (w 0x29dc0cd8573100a 0x2aac231837100fa 0x66c4818573100e 0x39c06d8aa909ce)) (q (w 0x280447084f513e6 0x1ab435b844b1456 0x354031864f0eda 0x37e06a8746808f) (w 0x9a60318add1b15 0xe1c559439181aa 0x11ee6b5847b12e2 0x183423d810d0ff9))))) (q (q (q (q (w 0x2bac11f8805149e 0x25b41c888a50342 0x9c023897901be 0x37e03183c7042a) (w 0x11c06f82691751 0x3541e38215004e 0xcec481402780c6 0x13940bf81a501b2)) (q (w 0x28a467489f31812 0x2de2023c0630d66 0xcbc6ec40df821a 0x3645c18a570672) (w 0x1394506838906ea 0x2d1c29383550342 0x22f406f817113e6 0x280451486db008e))) (q (q (w 0x9c22586b70d66 0x2c4a023c063136e 0x3dc083817195fa 0x11e0318047042b) (w 0x112c6c084e71a39 0x1b6c18a8ad284d3 0xdc40418ac28723 0xe4453b43c789e2)) (q (w 0x11c031844b11c2 0x8541904047804e 0x85603180471276 0x95c1f28389180d) (w 0x55c3f485bb0de6 0x2cdc434835f02aa 0x1f9459587bf0efa 0x165c2798c030fde)))) (q (q (q (w 0x28340f4832914ee 0xb2416382331886 0x112c17f8c35168e 0x240c0c2893b136e) (w 0x18c35b8a011552 0xc8649d8df084af 0xc8447082570575 0x3cc0b8425780c6)) (q (w 0x18c12b83218202 0x841c6822084af 0x11fc379813d07ca 0x293c434815502ae) (w 0x1f9459585330efa 0x300c0928c1f0fde 0x165c18a844b09e6 0x43435b8a0114ee))) (q (q (w 0x2aa46218a0d1206 0x95c45e8193168e 0x11c515821511c2 0x9c15e8063136e) (w 0x68427280d88043 0x863568020808f 0x25c206cc7f510c1 0x13242e1421588ee)) (q (w 0x229412bc17f0443 0x25b429380471a16 0x25bc19482150e9a 0x25e43548aeb058e) (w 0x9c4b886cb00c6 0x8416481fb03d2 0x139468e85e8808f 0x1ff437c896d0a52)))))) (q (q (q (q (q (w 0x11c4be844b15d6 0x18c0108979004e 0x18c1908dc08043 0x1ab403188bd13e6) (w 0x4da013c4970926 0x1a2c46480478366 0x343437c88eb12fa 0x203c4b6807d14ea)) (q (w 0x1244249802712f2 0x18c23884550042 0x9e5378c448043 0x246a10ac2d71179) (w 0x37d410a432180f6 0x149c6d08a3a87cb 0xa1c4a0821c88ef 0x4ba23dc20904e6))) (q (q (w 0x85407e87d905ee 0x18c61889030352 0x22f20d4c0631326 0x27cc23b8111127e) (w 0x240c23886c30352 0x18c01089931862 0x2ae46c089f28353 0x35427a88691b82)) (q (w 0xc5427983910dde 0x18c22581a911c2 0xe7c11841a98db6 0x841f2899285ef) (w 0xa3410f439f80c6 0x14a40c88d2a87cb 0x264c49f821488ef 0x46423b44f180c6)))) (q (q (q (w 0x112c27889030a67 0x139423886c31326 0x841cf806313e6 0xe1c5af853c873f) (w 0x112c33e891506de 0x315c54744f180fa 0x219444b8ac1036e 0x188454686f3050e)) (q (w 0x61454184f11446 0x343448181190666 0x13cc2258315042a 0x264c2b5806311c2) (w 0xe7c01084710d86 0xe3450644f180c6 0x36c1b785b11486 0x11fc6018463070e))) (q (q (w 0x10645278ac11572 0x294c42f886510d2 0x14946b883150de6 0x66c279844b1a56) (w 0x249c34c8d2e8a7b 0x20644348cb70dde 0x201c3f58b2b0af2 0x66c2798b5f08c6)) (q (w 0x9dc1af4631862a 0x1efc1518af90662 0x15e444b8811100a 0x2be2198c419088a) (w 0x209418485bb03da 0x11fc3f987f714a2 0x31c41da8a0d070e 0x18c41b7859b0662))))) (q (q (q (q (w 0x288c2d4860b0f12 0x187c310862d0c56 0x35c428e85250a7a 0x24ec104844b1a56) (w 0x48418a819b09e6 0x238427889f300fa 0x11c436181a91456 0x264c1cf821512fe)) (q (w 0x18c20d4c0630042 0x16a43c4873d06e6 0x147c225862d0c56 0x16c4231453d8a4a) (w 0x21a45608ab91806 0x149429e86f310ca 0xc54279844b0a3e 0x100c02e80b48a7b))) (q (q (w 0x106419887550f36 0xed439d8743112e 0xdbc1b98d950c5a 0x24d45af8c570de6) (w 0xe1c3ae8aab14a2 0x201c34c86dd0dbe 0x8fc5c18b9d1022 0x112c332860b0a7a)) (q (w 0xc540cd84f30412 0x13c44f9807d0242 0x25fc23886c311c2 0x46c08a839f042a) (w 0x8403189930352 0x2d60d58c5280bb 0x108c560889718ae 0x18843798a5310ca)))) (q (q (q (w 0x13cc225805d1446 0xc5427889f30336 0x264c1cf821511c2 0x1d5a02ec0630042) (w 0x66c02e89030232 0x11c436189930896 0xe7c47084f30042 0x17603184f113e6)) (q (w 0x283208ac54d1111 0x51c40341a99ada 0xcc60318a76842b 0xcc21cfc2871371) (w 0x1adc500405d80ba 0x327a02ec05d00c6 0xa1c546433180c2 0x37bc3058b048807))) (q (q (w 0x6dc61644f180fa 0x100c1398897042e 0x2c4c2788a23151a 0x6146e080f30202) (w 0x12444c983150666 0x13cc686890300fa 0x124c4f98df511c2 0x120a29ec497117a)) (q (w 0xe1c28e84691516 0x19f46f78dc306de 0x35403e844b0e4a 0x2cfc40b81a88a9b) (w 0x2a34379827310ca 0x2c4c2a68a230c42 0x1a2c5158dc101e6 0x46418a8333030a)))))))) (q (q (q (q (q (w 0x16646fa88e109e6 0x264c29e81c903ba 0x240c24884710d86 0x22f424989f31a1a) (w 0x2f8416041a9892e 0x1edc3dc87b314a2 0xc54199818506be 0x86c10f81e904e6)) (q (w 0x6a450081df0c0a 0x1f423886c309e6 0x240c08c8df511c2 0x22f424989f31a1a) (w 0x15a20d4c993092e 0x162c1c2840f078a 0x1cac33e8def0882 0xb0428483848583))) (q (q (w 0x117c63042c18cfa 0x1740d48a768a7b 0x1b6202ec0630042 0x2ef40af41a98e5a) (w 0xf9630483e48a9b 0x166e5ce852911f1 0x16a607e8bbf0575 0xf0420483850775)) (q (w 0x34dc2d245b19a32 0x193e1438c0c8c63 0x18c239dc2d7117d 0xa44198463186e2) (w 0x62e0c58d2a8663 0x7b632581ed0b71 0x1723a3c7290d0d 0x3434475405d8d5a)))) (q (q (q (w 0x1d5637c897d1862 0x5fc56d899f1705 0x1b6c6188137026a 0x118a3abc4e50a4e) (w 0x233c10e475d987a 0x10241ce800d00ae 0x1d741b783bb076e 0x112c23889710b2e)) (q (w 0x25bc03189790c1a 0x2cac34c8bec8edb 0x1e3631084630eba 0x86c41b81c9195d) (w 0xedc20c85c70ce6 0x19143c6836f0776 0x25bc310876d129e 0x1c844bb84e50896))) (q (q (w 0x25e430686d912fa 0x25b43ab86a900c6 0x25e456e807d0eaa 0x25ec010896300c6) (w 0x2e7c45245c780ba 0x8402e85c70eab 0x62e294818a8043 0x1744bc86a70041)) (q (w 0x68c442402180c6 0x1a2c53c88ea8b8f 0x25f403e80471192 0x29d403189790df2) (w 0x1244249880f12da 0x11c422a805d0042 0x21a4375402180c6 0x118c3ae8b2b0d32))))) (q (q (q (q (w 0x1c1a02ec62b06e2 0x1fdc5cb882510ee 0xe2429b865108f2 0x1d5e2638db68e0f) (w 0x18d631a837b0b55 0x33ba3aec4c9154d 0x16923b6c4fb0a12 0x291c3d38467055e)) (q (w 0xb8445e42af9556 0x1e5e16689928f27 0x1ec64818d0d0f25 0x112c157887110c2) (w 0x28ac36d82b70042 0x1e4a157c59700c6 0x84157836f0cfa 0x2de43d842af80c6))) (q (q (w 0x1a2c47047b18896 0x34343b189030366 0x22f4088802a8f67 0xabc50687b10f66) (w 0x18c5158a010042 0x125c3d988bc8057 0x1c94515802b055f 0x1f4023402b80c6)) (q (w 0x1e4c3d8c56b1506 0x13cc5958dba8fa3 0x1f4447047d9990e 0x112c01086210fb2) (w 0x1f460318a2300c6 0xeec23d84190cf5 0x210223dc1fb0bf6 0x28342cb8d6d0552)))) (q (q (q (w 0x1f86166899308f6 0x1e3c2dd81ef0f35 0xfea0f7c4731262 0x7bc2418a5f071a) (w 0x1b7436f82b5039e 0x8243f0869d0d32 0x2cdc527830f136e 0xb344c9847b141a)) (q (w 0x7be310849106de 0x7bc23a81170f1d 0x6140aa8c43027a 0x343423d8903141a) (w 0xdcc1b882cd1326 0x205c41d846906de 0x1d3c3be8b371582 0x21ac42f886510ce))) (q (w 0x238407484f31b72 0x125c45e87b100fa 0x82422587d10922 0x1884010830f136e) (w 0x9ec0631446 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,548888),(4,118760477499525),(5,255925562459834557775312784293786685898727817321029638),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(16,6235476935654773530676),(17,572010483016966175),(19,13614260143428863828028),(21,349851484151219355978688735863407395922005),(22,1121523314164293729),(23,103366240837765),(25,9408911456361258516642),(26,66497598579374392717058196),(33,1121493075581239449),(34,8892402627796626940069),(35,1013428673951506568),(36,59488916131983744046680402108340305943),(39,1376296),(41,118761685328007),(42,113260906021007),(46,309516445619311731522587476045),(49,66527433515093),(52,1022575349041108863298931408933),(55,1044953874564259973),(66,15089778950056423038980),(74,38387564200851427920691238),(77,46246430547039911959314453),(78,299612925157454736733852270623),(80,1121515609998917656),(82,72845455265533977341075596),(84,67102983767833649421090950),(85,37388918872208647655806772432551870599),(88,6641544022996950974516),(90,87421443276945),(97,38552277361872608387087029389998825608),(101,117657945423925),(102,549700692219197857197966221469),(103,111225861386506744799559727),(104,262460819745340580137078677510),(108,314474553264177512983009214495),(111,38388006855147505152417817),(114,824251650742730776),(118,7221330131960935307971256333475872),(119,7969961802833390149781),(124,117108659953811),(132,954862087519248519),(138,74961702855362755492569208),(143,136901412487222),(145,71282427402458385694621018403612336149),(146,1866199586675566982899421140910088),(147,1843241),(150,77380661380311127124451497),(158,41210936204761367867383065165509091413),(163,1032473428635801320755160563789),(168,16712015925),(169,136899398893592),(172,3791270978761727998263581379426798868959240198),(175,14020088513050473963612),(179,5152328797761643523430703074508974),(180,9297920205607601438750),(184,9150409312210277924984),(195,240188780625134525140777033757),(197,2393564521407059343750799619727382),(202,38386973864499874327928857),(212,1121528813937500376),(215,77380661308242536426627217),(221,15089819494550180372486),(222,77380587593332632860598448),(223,15503909017),(224,13245334269153927553118),(225,125359158239381),(226,108312969494662),(230,9371954918370355814558),(233,10773132750418941878276),(234,10773348923201055662084),(240,99517413433477),(241,810742502202318980),(242,279807093712985204193801535505),(243,1026919682631049348),(246,886400735609443500039457923119),(249,10846928735012546469894),(254,1040456870329131143),(255,127005875363999),(257,72845455238512379174199438),(258,1035923583082487942),(259,1035927981531652230),(262,1711437685778645052),(264,1148557008301383839),(265,1157565306464034999),(266,874017103607272645568072663117),(272,136900540367001),(273,1751958533056086060),(276,626464157218677832465591206028),(278,1044931881915711525),(279,123709958054041),(280,102266259734690),(284,7261555775244954236806101858033688),(285,13134550210374361653293),(287,106390084249006641502658592),(289,136901412159542),(293,77078356138422375007199368),(298,981897982156128310),(299,136900540309537),(303,130870278536229392593764366),(308,38386973837479377618837524),(312,7305734904839993606172),(314,1819512527466668073),(318,981902380337037398),(319,8560113501852444860551),(327,1153061708312731807),(332,8707894634869595381927),(333,18777597050402363529304283675741339692),(334,428365641083155444199657586746),(337,124826203092707527279206455),(338,5172640914601322892468917567201433),(342,314474552673922235021151223861),(343,5030594705805094600991357874659413),(347,139654620700759),(352,2832539046016331448248591976654543792995770500),(357,1008889887535661109),(359,136351657132073),(365,14093884498194169970750),(370,136351522816152),(372,8264848494286016135264),(376,11275280409),(378,14093884494344268259387),(379,77075957759925228714320029),(385,86869472083998),(388,1711436584052023325),(392,1013428674085724308),(399,1139514621251829917),(400,132502493905041),(403,761196308493181061),(406,1783483730783207455),(408,52292277418492987725455495),(414,14093884494344268242975),(415,14093884498192558907423),(422,9408699767386824523935),(425,108505778346419773464436837),(426,4686035998007800537158),(432,77078319244940828349309135),(436,981901280825409620),(437,887298196832829572),(438,896305396087570564),(442,240187873930778823019364352020),(443,1459221259950268420),(448,120960574496901),(449,1085493419378417797),(450,1026937276964839556),(453,1121524414817165495),(455,1468220762757849094),(456,38388006855146405640773652),(462,1035945575865442438),(463,15975389308679251820561),(464,815235655193903188),(471,1013428674756862105),(478,3579060210201847570461),(479,15053020595190753755202),(481,923326993851793540),(483,2048733844561317598386226358026257),(484,932334193106534532),(486,972894627769155717),(487,986377388634980484),(488,12987070831177568526361),(489,119860593524899),(491,1044928033289470001),(495,123153356161076),(498,9187564012436163166344),(501,6678405983748827086872),(502,1085493419378909320),(504,9445872508952140120269),(509,262470492037476332790507159556),(511,1085469776657326242),(513,309519165702405850142901272593),(514,100616857993375),(515,9335047910074916995096),(523,59848580340443732211957862),(525,123314603042287727034376258),(551,262468981064678267941168398340),(560,8322482228),(566,9408924968811891458255),(571,292183169117072673797705031702),(576,14020088505352013185053),(582,122060287959175),(596,12987070831177568550941),(615,12080840825),(629,933445177517486532621052477519),(632,8892344046363901894791),(634,9150287705672744869909),(635,163424406791147737239764647940),(651,1135030266232471708),(653,299617156656100325165124681760),(656,119688342092277903713206338),(661,115457101795695841048797263),(665,292183169117072673797705228319),(666,4259615217133407037068699517697311712884391967),(668,348491517737742073963323782375582234583176),(670,212523713555314682541656693522820385501836435681157137),(678,7708197100478707265419444872773700),(679,8301854581220480303134),(688,77380661303740036713791646),(689,163423802254450953630540414980),(691,1376377),(710,8302034753247350726816),(712,42374274372414038500227488408430444701),(717,310363773278384581325687401176890134282272),(718,6863013048721104756898),(724,6678505071188846551193),(728,70126110225840185325715588),(734,886422498856803787927416791110),(737,118758598508697),(738,314470019275912684102266372134),(739,810727104273874977),(743,8781695141206178586793),(744,631425591512805177070152302751),(756,106390084249006641569767455),(757,1148550411634647238),(758,14093884498193632993367),(759,1040457422433869993),(768,111225344855152483302244369),(769,118761685573767),(776,21104030009139818081447655068085469228),(781,9445818464107209556137),(782,4259615215970007962773957382731604697251102724),(785,8458675962747652388460881894809648),(791,106390158035981836896362576),(792,2109620692289786548737523050979364),(793,70126110225840184721875080),(794,1085495068914720932),(795,1085493417432424617),(800,123705796796551),(801,262474119257666047147430658054),(807,314470925933311828437808439313),(810,2454463750047115234822846666768401),(815,1080995317645164718),(816,1144046262788145326),(817,1144045712428351662),(823,115457101809206640602046526),(830,1085491218409136281),(832,1499311),(834,434217),(835,140754200305833),(837,4686035992510107738141),(838,9445881516150992003248),(842,37783396443447944108728380),(843,1720444882952634419),(847,63140865368410444705342629295335899156),(850,15790962431127678763058),(865,136353804632183),(874,8560262142083107987609),(875,2576168111189302633407583976308806),(882,860288145685758111),(884,1121520012810723476),(886,1711436586065633325),(888,123709487833241),(892,140204444491945),(893,8302025743298779676831),(897,1720444884026638398),(898,1589840494832894014),(899,2576158204948905229210321284620350),(903,9445818463007429894320),(908,6752319071829154103348),(909,1157562001888608368),(915,8486529194685113376822),(923,1751936540138848260),(924,106389936675054051691593757),(925,138548666662967),(926,1787965337157812228),(927,15532572889613377093652),(928,69294061698994426101511834217891659794),(929,1823994134176776196),(930,1842008532686258180),(931,139104932864169),(932,126035128795223068785541180),(933,314474553079800153585719427120),(934,16712081633),(935,3547445),(936,1711437685778645084),(937,7748727257969816292311925057536079),(938,100067638968372),(939,1121528813467279513),(940,314474553264290111771061502000),(941,3350799),(942,140754199847065),(943,7261652348774667611242077862289446),(944,1044949476047913029),(945,123706400833689),(946,631406548532790262012252012680),(947,13208765042928458195045),(948,3252503),(949,9482765963555997745204),(950,9335065932723052249140),(951,38388006967746293205008422),(952,30830486412040401280090116),(953,67797767502730360792979215978949263392),(955,111225787599531549473415216),(956,77078171409717878841925719),(957,314470925933343354736590848032),(958,3547421),(959,3383583),(962,3547423),(964,3252517),(965,76775645027646452603887752),(966,2535581006341135265598331419246660),(968,3252519),(969,136349643374645),(970,3350823),(971,136351656640565),(972,1783483730447679532),(973,1819512527466643500),(974,1842030525603495980),(975,14499618272979467206722),(976,14794766178158820032578),(978,14942340130748496445506),(979,15385134061506068627506),(980,15938536383717355175986),(981,3416373),(982,93394131665628081068408852),(983,720662262310830213),(984,1013402835428253816),(985,5030594705806053840693140885528661),(986,118208842637460),(989,846786653651262990050518294547),(990,122060220833945),(991,3547457),(992,3187015),(994,262473514794756239832709087236),(996,3252551),(998,1843368),(999,3318087),(1001,972894627769245832),(1002,3318097),(1003,14610298737421724516418),(1004,37782916756040584928862237),(1005,80273342496875),(1006,756685010740740136),(1009,1026900988382969956),(1011,16644489257),(1012,108203214782563847118823462),(1014,98966247473193),(1016,9187239744466094071956),(1020,14093884498192760496183),(1022,824257696311443486),(1023,208915598762037),(1024,136904097587353),(1025,954843394345042004),(1030,1153058409375604889),(1031,7896161325634938413108),(1033,13208413748962578186278),(1034,14130642861308592717904),(1035,3449189),(1036,3481957),(1039,309521885453440587979123294228),(1041,3449191),(1042,3481959),(1043,1134987379439861884),(1046,519972560421519405021911862392804667146284),(1047,1143994578694602878),(1048,1080944183911415920),(1049,15101255887),(1052,2393604140929220610521119093817382),(1053,3481969),(1054,118757994471557),(1056,15237560108916392214578),(1057,963850593599782998),(1058,819735405523927094),(1059,1035908187637710950),(1060,684627416702812184),(1063,2535600813381616266739538607964192),(1064,103065538353158300222816316),(1068,1008886589873487968),(1069,810728206269186100),(1070,657604719426961424),(1072,1720444885033213983),(1073,38387896309796549677416479),(1078,314473646385435442613838397520),(1079,37783101318059662709923844),(1084,1711436585125765173),(1087,725163654659670032),(1088,13208413752811003355174),(1092,1117012568181407864),(1108,1121523315238346888),(1116,14093884498193834369118),(1122,1080968925809049744),(1139,711649014467035166),(1140,1148518522373439518),(1144,703187724824897537175839735820),(1151,118208842694809),(1156,13208440776058035019846),(1157,972864940955279495),(1158,14905478176593219559468),(1160,103366404595866019574505497),(1161,15975623494759893843988),(1162,8892344072204706979976),(1163,314474552895283167754157989920),(1164,12215287929),(1171,2048751176628746425861783922286597),(1173,314466089676631058704939343894),(1175,9445872508951267090585),(1177,8855473082259450224692),(1179,139650191056927),(1180,114860497212358231730036813),(1182,70126110225840184721842312),(1188,77380144812924220183224473),(1189,8855464075059792781364),(1190,8458022326779910829354518493823029),(1191,1121527164670107745),(1194,12986944725439730024479),(1197,12282355871),(1203,8855464076159304409142),(1210,1819524075560099884),(1215,1491011),(1223,1148541062563495966),(1228,123314344747336099095494722),(1229,1080990362527146085),(1231,98966516506685),(1233,77380144799411771899838671),(1234,2576175540340953888138649257287712),(1235,17114259628),(1236,86871083065377),(1238,1008875592206434334),(1239,9408924972107942928520),(1240,3189150858733424164177580376726053472253952017),(1241,63477898215840277688793395428265082942),(1242,1071984270166646953),(1246,1148550411634270377),(1248,30076785510776646253000355524079485016),(1263,210466129132569437224426446854),(1271,7748766872050815147554488925798438),(1284,1148549858656649246),(1289,72539681652918763341316112),(1292,7748766888976108686075570149974110),(1303,86871619936289),(1304,103366958043227526810714191),(1305,1008923978503233625),(1306,38388006850629059836379167),(1308,14093884498194169839678),(1309,103367511432038939215175702),(1310,6383316631413488566420),(1311,1148557009174143198),(1312,1720444882952806462),(1315,3416421),(1316,279807698323500494243930701892),(1317,12618009843414641926169),(1318,1148536666665377990),(1319,3383639),(1320,3416445),(1321,309517654397557393561750044704),(1322,309521886043776935682948923424),(1324,7564052382712138514580),(1325,140754602614959),(1326,633902378470230605125892980893),(1328,11806488197315359408159),(1329,3383679),(1330,3137917),(1331,14056991008397483294782),(1332,314474553264204533479919493149),(1333,12282044551),(1334,1144045712428294318),(1335,3121521),(1336,309521886228302930912586989648),(1337,136901278269492),(1339,12147720312),(1340,1013428674085724296),(1341,108203214782563847118823494),(1342,977380083239649332),(1343,119307280253012),(1344,119305065365528),(1345,119307280253024),(1346,119305065463832),(1347,977380085454241844),(1348,3137913),(1350,309519165702405850142901403680),(1351,1013402835629580436),(1352,13023824702788266934294),(1353,3137889),(1354,2393557092557860909359176994029588),(1355,1148557009912398040),(1357,1148554809748234456),(1358,140202229817503),(1359,7969961812729128796212),(1360,119307280056406),(1361,19608344260406572436277187413438677014),(1362,140200014823583),(1363,140754200232105),(1364,17114259615),(1365,3416405),(1366,2892117),(1367,824246153184788504),(1368,1121489226686472340),(1369,1044962120432017577),(1370,1044962121572868265),(1371,5608269612852319682584),(1372,3514721),(1373,240188780625111996147993804832),(1374,716155912091779096),(1375,15503917271),(1376,3449173),(1378,136904298913951),(1382,1720444884831944759),(1383,140202833805527),(1384,8412724170455587283040),(1386,534850247008262335703626612870),(1387,1135007172124975158),(1388,689132662241525788),(1390,977380085454536756),(1391,990910679573176468),(1392,8191070527389791625358),(1393,8892375602349766549640),(1395,2576175540341064627155385100779568),(1396,3023207),(1397,16711122996),(1398,9150274193224595308596),(1400,16979525716),(1401,139100301197364),(1402,16979230772),(1403,13171484234767120597040),(1404,262470492037476332793191841836),(1405,16979525684),(1406,12282306695),(1407,968383332164452484),(1408,631407152995754114171500994708),(1409,14497276039),(1411,104465886945415),(1412,1135033560404377661),(1413,2576175533993503016825790451154975),(1414,7969709598505209856136),(1415,1044953874564694152),(1416,105015844151461),(1417,1116972980930379896),(1418,108203546823956623799140390),(1419,9445872508950931939516),(1420,9445872508949925167261),(1421,119307280253014),(1422,18611342099260499994968268333337944110),(1423,2109620692289638961272484285153300),(1424,29319661241973535297241117),(1425,8855464059666629992472),(1427,1148522920622260386),(1428,240186967125702113058630115348),(1429,3514709),(1430,725165861937872926),(1431,139650057355385),(1432,3449209),(1434,126035128817741066922393660),(1435,3383655),(1436,14093884494344469831742),(1437,77380587521269540660576461),(1438,77380661308242536426627225),(1440,981897982155882520),(1441,77380144857964063808397509),(1442,631421964144834319801950273672),(1443,15503646889),(1444,77379554463061318557016224),(1445,631421964145050500280846778504),(1446,77077876478020121051398280),(1447,9445881514498435940514),(1448,8892375573760652378248),(1449,77380587593332631719485609),(1451,9445818464102981640328),(1452,38388007003775639376035900),(1453,14020088508101866258492),(1454,14020097521897922011165),(1457,972878135564640391),(1458,1715941285405900855),(1459,136901277941812),(1460,118757524570133),(1461,116560447045685),(1462,1044931881915941017),(1463,972865490979594373),(1464,9297978755151536250903),(1465,116559507521589),(1467,3449175),(1468,38388006855147505152417814),(1469,123705796796564),(1471,106692315812007136153272408),(1472,1724948484660625468),(1473,309521885637935054162676383776),(1474,309521885637926044763861516320),(1475,113260906135695),(1476,12618144956902162473030),(1477,103367843486943064869191750),(1478,1139531116677685405),(1479,100065759109144),(1480,2576168112700238546999185020272672),(1481,106389051204313617334009887),(1482,3121495),(1483,3514711),(1484,102762273731957281459183645),(1485,136904230830121),(1486,2393564522011669832017055712854048),(1487,12215287833),(1488,12581116359116990382112),(1489,633901471333153050184327495884),(1490,314466089824209518745889587232),(1491,16711598105),(1492,810733705034899477),(1493,3121493),(1494,940937193163656650380506791956),(1496,119688268305299409180672066),(1498,98967321215001),(1499,14093884491596093440062),(1500,19608222563471558921442954922405707798),(1501,309521886043754414385807376404),(1503,851279847053607069),(1504,1711436584052219964),(1505,2292179711696774801765023678332960),(1506,14093884491596093464607),(1507,114854631251345926030852133),(1508,99516473909395),(1509,1148538865956675741),(1510,123157517115488),(1511,1499199),(1512,1148548761561579679),(1513,725163659088871452),(1514,6715317457704702353462),(1515,63473212966842433723160157218182643756),(1516,1711436586065690677),(1517,1148548761762848927),(1518,14497275999),(1519,62870636653085369849487502),(1521,72845455256526777146785932),(1522,309512818362206001125778497556),(1523,87421711712403),(1524,1148548761762881695),(1525,16711483516),(1527,117659019165749),(1528,9371806272641328906387),(1530,2454463747326773872759900983263261),(1531,14093884496544566927454),(1532,139650191573045),(1533,138550679928885),(1534,136901412487221),(1535,140754200363161),(1536,972864941223780500),(1538,131953610063925),(1539,2150128559605231334346751075393563),(1540,92919471218836),(1541,314470926191642825358326612016),(1542,314470925933311828438882189343),(1543,3137895),(1544,139650795937950),(1545,66497856833787026402869393),(1546,1121500771960406068),(1547,136900338171956),(1548,3121509),(1549,1013430327178879174),(1550,98966248038452),(1551,292182262422707962826025254932),(1552,2941269),(1553,13356163207),(1554,16711868551),(1555,115154538236340215728357417),(1556,314470321470415540720478142508),(1557,1035946675980918952),(1558,972869339471618183),(1559,106389936675054052161806368),(1561,13171484235866900856880),(1562,140200014872738),(1563,9445872500154570481824),(1564,972878135094837383),(1565,309521885785468468857410125844),(1567,103065280022179525270487078),(1568,1121524414547886164),(1569,136354877857879),(1570,14020088513050473963580),(1571,14094316880042885357686),(1572,9372081014208897974367),(1573,1499175),(1574,1121528813870391512),(1576,1724945185656078424),(1577,87971199090833),(1578,972891882009985093),(1579,56497220306621171344277607955120693330),(1580,38388007003775639510253630),(1581,1013428124397019272),(1582,8855473099851636269140),(1583,12282282047),(1584,3166850113202627131669033295454382120826470417),(1585,1013431976379072665),(1586,12281438247),(1587,15503646855),(1588,8191210148874247463057),(1589,62870636594538024132477063),(1591,1144019321397559454),(1593,4686035995259021262879),(1594,2576175540340474259280834415018016),(1595,111225861386506744800010288),(1596,14020088513048594579485),(1597,1026940575633997924),(1598,314472436869243447634991497248),(1599,1711437685778513980),(1600,1499299),(1602,1117018059497611305),(1603,102763306749625409194074141),(1605,2576106208444534865831480120311828),(1606,887303695062114436),(1607,8043748802220791185540),(1608,108202698242201285109932073),(1609,9150589481488032718968),(1610,7261716721353888740840251425882213),(1611,1144034165945630846),(1612,7674638256169058181253),(1613,614081130122138649675026276472),(1614,9445818456959444811989),(1616,106389641527145573804253216),(1617,9445746396616225054880),(1618,85839230736736790065160218),(1619,1040457421293019305),(1620,106390084249003342833516576),(1621,14020097521898996146236),(1622,940910600596194861120471334972),(1623,1032479775865302696979031826468),(1624,118761685901471),(1625,208915598639163),(1627,277330608654923736974124138512),(1628,127008492945623),(1629,1148557009375576286),(1630,1153061707239055519),(1631,262462330902642123870004674578),(1634,13134568226422474448964),(1635,37783433305411993647448093),(1636,59490092511740755843565005894603890720),(1637,1720444884563615838),(1638,1720444884764835899),(1639,9445881505702342918306),(1640,12147720276),(1641,130857454854359),(1642,140203907670231),(1643,108203214755541699463929863),(1645,8892375587506359509128),(1646,299617156656127351710691147814),(1647,991273),(1648,8560113501852780404871),(1649,77078319276465475716628670),(1650,31058303734152935885262388348378034268950423977988),(1652,1013402835428253844),(1653,13577880095875534782568),(1654,1878070871991222332),(1655,981897982156111924),(1656,9335169515514481582200),(1657,972877036053012627),(1658,309519165813126866775161995317),(1659,127008492937429),(1660,123705729687688),(1661,1117025213370474616),(1662,1153061708514517214),(1663,1148554810352263390),(1664,314474552489441286234153910304),(1665,1144031963700273247),(1666,122408425186410819356295234),(1667,215421516141055859897210675204),(1668,702630814726471708),(1670,123706400825497),(1671,215417284015135404566960578564),(1672,9297978721614351212598),(1673,8560262142083711697029),(1674,1044953874766020741),(1675,1711436585126035547),(1676,70126110225840184721735812),(1677,70126110225840185393381574),(1679,240188780772721990180549165076),(1680,9445881515601102094542),(1681,127006345191593),(1683,14093884498194169970782),(1684,1711436586065559597),(1685,2393564522011669832017055712542742),(1686,102763306749625409193877529),(1688,38388007003775639376035869),(1689,13134824933800324931682),(1690,1468220762757849127),(1692,20771662148108893223880573245081559072),(1693,108203214755541699263078479),(1694,1148538315999994054),(1696,140203907670214),(1697,347124904190207610425597335876238062354470),(1698,3969686470582679748221268326546125840978395172),(1700,12987052816779059044381),(1701,2393564522011669832017055712854047),(1702,9445746397715736682656),(1703,9445746394416597434527),(1704,77380661375804227284615342),(1705,940945655644529074519124279397),(1706,20771580998661322183954002371116531734),(1707,1148554810352271576),(1708,972877036053012613),(1710,1148550411701772486),(1711,14905446627756328017964),(1712,126037785274990669888921660),(1713,314474553264218049226603929629),(1714,1589837196834963544),(1715,309514329740872988889463619616),(1716,309514329740854972839673200669),(1718,13134590746619634556964),(1721,1040455223679320279),(1722,9445818456959444779168),(1724,76170738896019683243917379),(1725,8560081978854747472005),(1727,118757994471464),(1729,15100805273),(1730,1148541614467629209),(1731,1376309),(1732,1711437685778513949),(1733,118758598451348),(1734,140204444623079),(1735,14647165178680061501444),(1736,77379554490087314904318097),(1737,14497276111),(1738,761195758468890769),(1739,2576128491667288936085707345477676),(1740,12986944728738600517663),(1741,1135026966690889852),(1742,12986944728738331992096),(1743,1720444885033271351),(1745,1144038015041675390),(1746,8560113505701406646407),(1747,262463237744553761983627837444),(1749,99516138332307),(1750,13872496543862593724504),(1751,8302007694811383079048),(1752,8560262142083242205337),(1753,972895729294246041),(1754,9445881510102470025350),(1755,1121528813467664553),(1756,1711436585126035509),(1758,76775202121113060097900676),(1759,2393564521407059343750802237030431),(1760,123706400776340),(1764,8892375602351109079176),(1765,136903425753172),(1766,8560329682331811217544),(1767,118757994471559),(1769,8560104494653659881605),(1770,8560257638483614703761),(1771,9150292209824074612856),(1772,2535563670948496279326199804018734),(1773,8855513628953506332841),(1774,6235715655576511996049),(1775,1711436585126027349),(1777,1693419987324952664),(1778,12215058553),(1779,138550679928953),(1780,1441256888145936416),(1781,123615801299341883471872004),(1782,1819512527668027438),(1783,1085491218543354009),(1785,72544367756494956485935263),(1786,1013409433303359641),(1787,8412526029114077519893),(1788,9297983264799954337916),(1789,77380587570808034231074973),(1791,684627416702812281),(1795,9371707185752676745312),(1798,631425893485956101556804010141),(1799,108207678930658481849278534),(1800,981897982155915292)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751072 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4f20f7cceb0b95 0x18c5148a010056 0x3a437488de8057 0x6cc3b1447b81aa) (w 0x11ec1c888df0907 0x381a23dca270896 0x1f46472878f8366 0x15ac4308bd30ec5)) (q (w 0x1f4422580210fb2 0x112c31087d90ad6 0xc3c622885f14c6 0x9e406747e18042) (w 0x843f0847a819f 0x18843ec87d088f7 0x112c23d86db144e 0x22ea23dc56b0042))) (q (q (w 0x8439687d185c2 0x18846b680e48fc3 0x1b6c6228865102e 0x1a423340e59182) (w 0x2b0407282b30552 0x1b6c622885f10ca 0xb8416688c1114e 0x11ec3f0830f0896)) (q (w 0x1a6010872d0e46 0x168c0e481ef0431 0x219443388171076 0x188462285f903f6) (w 0x1b3c5138a11132e 0x1a4434986c70d96 0xc3c396872300d2 0x312c04a40698042)))) (q (q (q (w 0x283c0b4853b0676 0x15ac1668995168e 0x1982072c021145a 0x2acc0ff85cb072a) (w 0x10241ce416983f6 0xdbc0f7c3b70776 0x14dc1c48aa28567 0xb8445f447b8d8e)) (q (w 0x289401080e50b47 0xac39180690e5a 0x37dc37488d680d3 0x39615380d501d2) (w 0x112c1c8848311ad 0x120c17088b28907 0x843918a0501ca 0x120e170802081cb))) (q (q (w 0x280a3f0c2cd1311 0x1a6015806901ca 0x2404345804711bd 0x39645d8d0d00fa) (w 0x191c53d847317ed 0x1e2c47d47eb8d8e 0x1fd63068d0d00fa 0x227445a860d02d1)) (q (w 0x298c43087eb0fea 0x394622885f166e 0x39624b84910db6 0x3a455881b311c9) (w 0x15ac3c7416981aa 0x15ec26b8da28f1f 0x4ec1b783bb0b06 0x1df4560815508d2))))) (q (q (q (q (w 0x6146dc886b10ca 0x5a43c788e509e6 0x1834686807d120e 0x39451388c10c42) (w 0x124439687230896 0x229a072c30f092e 0x298c43088ed075e 0xb344c88c4510be)) (q (w 0xc3c24b84910db6 0x1cb439180e517f2 0x191c62585c481cb 0x1e2c50741698b2e) (w 0x2414624833b02d2 0x18345128a2d1a1a 0x39445f8bfb00fa 0x125c396872308e2))) (q (q (w 0x1a2c02388d681cb 0x1f468688f902d3 0x3945018a051166 0x1a424b84910e46) (w 0x1e4a015c0210056 0x18c51480210f66 0x396078817080d3 0x9cc3c4832d06bd)) (q (w 0x724012821f03aa 0x1efc3be82b502ae 0x1fbc5f287ad0c52 0x321c27987d9030a) (w 0x18143d888e101d2 0x112c554890300fa 0x8418785990412 0x1e4c03187251446)))) (q (q (q (w 0x28a401580691456 0x18c3cb802100c6 0xb8445340698042 0xebe17088c082e3) (w 0x1a603486a90055 0x1fbc16387bf1bd1 0xdbc143878b88d2 0x35427983bb112e)) (q (w 0x23840bf8589036e 0x112c3d88137026a 0x288c03e8605061e 0x33a4470478f8e4a) (w 0x1fd606a87eb81d2 0xabc515878f0f2d 0x125c2488a29117a 0x18c01580690d52))) (q (q (w 0x68c213402b8042 0xa9c22a86ba80d3 0x76c5b644278042 0x24ec3c7cc350526) (w 0x1e5c40dc5ff00c6 0x1cbc17088bd084e 0xac01080630e6a 0x27dc5bc88f6884f)) (q (w 0x20a63488b828e5f 0x28ea415c4770322 0x1b1c449cc7f172a 0x1394681882b120e) (w 0x1cbe22584710e5e 0x224a44ac2cd130d 0x265a449c4e50a4e 0x20aa44fc6c70d9e)))))) (q (q (q (q (q (w 0x34cc6e6482b8a52 0x219440b860d0c42 0x301401048ab8dde 0x26c1c88bd2918f) (w 0x27dc542807d026e 0x1cbc0b181210896 0xffc11648cf861e 0x23945f287ad056a)) (q (w 0xb1c0d280d50682 0x132403e8137026a 0x233c27288931286 0x8b6187872f0c12) (w 0x1b1c3658b471421 0x4d457e82e88e5f 0x13cc46a8a8500fa 0x1192467c12100c6))) (q (q (w 0x2194560807d0136 0x27dc4678c7f18e6 0x26e010830f0896 0x12c43289df0e7d) (w 0x112c1aa802318fe 0x30fa39fc4e5061e 0xb24232838703d2 0x4d42cb80d5127a)) (q (w 0x112c22a84c900fa 0x2d1c50884e50e5e 0x8b404d873f140a 0x8403182bd0e5e) (w 0x1cfa04dc6090242 0x149c4498c7f16ca 0x841878bf9045b 0x225444f84e50242)))) (q (q (q (w 0xac01087310136 0x308c49e409b884e 0x183403e813505d2 0x2354397c121150a) (w 0x27a44f886210fb2 0x84031844b08aa 0x69409b489f8e42 0x9c43f888fa919f)) (q (w 0x147c00580d5071a 0x11fc51d8465070e 0x217c4328a4f1582 0x282431087d91b72) (w 0x4840108477168e 0x139402e82bd0e42 0x24f2005c44b113e 0x64409a8b9d070e))) (q (q (w 0x2824264807d0a52 0x1f662948d9884e3 0x13dc66b8aa911f5 0x2ae423280dd0fb2) (w 0x21944348b371582 0x1e346dc837310be 0x18345a382710c42 0x8422584550016)) (q (w 0xaf43908121000a 0x352a005c89f09ca 0xe1c2cd42718a52 0x4dc49e817f1552) (w 0x1834264807d026a 0x139422584550016 0x1fc446c400b913e 0x1f6406a8b4711f6))))) (q (q (q (q (w 0x2b0455c8c8708ca 0x1b2c377886510d2 0x227c272800b0d22 0x2e010830f0896) (w 0x79227bc8950041 0x13246c541e58346 0x2194560846501aa 0x112c46386211b72)) (q (w 0x843f084e50042 0x26c390800b09ee 0x22c2005c4270056 0x84015809b85c2) (w 0x1cfc44944f78016 0x7246b6459b861e 0xa445a3821f116a 0x21ec306881700f6))) (q (q (w 0x18846dc81e510ca 0x23043908c351176 0x228427282bd0b36 0xb845c7802105c2) (w 0x79443d473f8042 0x22ec455862100f6 0x230445a88a70e42 0x1a4c36386cb0d9e)) (q (w 0xb84459873f0d22 0xc3c00584f709ca 0x882005c4270042 0x308c1b644f7834a) (w 0x1cfe07482688d27 0x16c420480090775 0x24f4611878d873a 0x1834264807d026a)))) (q (q (q (w 0x109c2388455168e 0x224e010800b17f6 0xb1244fc2cd0041 0x224c2d148ab964e) (w 0xc9a005c0210016 0x1aa400545a3834a 0x984103400b884e 0x224e10f821b04c3)) (q (w 0x1e32463c2cd11d9 0x1cbc09a893d0212 0x11c422a86a9168e 0x124401082a700c6) (w 0x125c458807d0c1a 0x2c24988950926 0x2e010802b084e 0xae27784df15f1))) (q (q (w 0x1b6c2f686691775 0x201c2b784e50896 0x11943f28aab14c6 0x109e29384e50896) (w 0x67c334c4230af1 0x209443b8a188e5f 0x28a244ac7f7172e 0x1ece03189f30f66)) (q (w 0xe7246ecb471419 0x37bc4d7868d8d1a 0x23be03e82930c16 0xd7c15a8d8f0659) (w 0x288c09e828717ca 0x1df40ab807f11de 0x225c3f787bf0e9e 0x5fc0db8c8709e6))))))) (q (q (q (q (q (q (w 0x37043fa88e10212 0x2aa448187b10ec6 0x11c422a8c350466 0x2c15382090896) (w 0x84514830f1276 0x22f43d98a2b13e6 0x2d2433e407f80c6 0x1e5a3d9c4411bde)) (q (w 0x1fe031802100fe 0x246e63f8a650ff1 0xc3c15b822d1455 0x206c35d422d89ca) (w 0x84153879708aa 0x1f1c1bb481b80c6 0x3ac0dd86270c42 0x294459a84651b72))) (q (q (w 0x20ac40381171556 0xc3c22585290bd2 0x2aa43cb41bb89ca 0x288c0dd89030f8f) (w 0x22f403f822d1036 0x840318a29136e 0x222203fc02105c2 0xabc4f9422d8a82)) (q (w 0x1f1c51542af8926 0x23ba157ca29055e 0x264c61a8dc10212 0x238434582cd1456) (w 0x11c422a87b30366 0x28a44f9893b054e 0x1e2e1b7878a8f67 0x76c10f82490532)))) (q (q (q (w 0x18141438c35168a 0x4f40db8a01112e 0x1a2c0c28a2b0b86 0x1ec447080e909e6) (w 0x1ecc511889f1326 0x112c18782af1206 0x28a449d800b0042 0x1f424989f30922)) (q (w 0x18c03f8497117a 0x4f62618d7480ff 0xe2436e8aab02b1 0x45c5ce8b83100e) (w 0x166a0acc4770fb2 0x14a40ac42998d8e 0x1b2c554889d145e 0xa644608d8d116a))) (q (q (w 0x2a14272805d0eba 0x1415e80630896 0x182436c8021061e 0x22ca02ec00b00fe) (w 0x1fc354805d0eba 0x2abc44e405d8016 0x2a1445d81bb0532 0x840318aa70eba)) (q (w 0x1403f82bd0016 0x2e3a02ec48300ba 0x8403f800b0eba 0x17401082a7173e) (w 0x5663ae88be80bb 0xb8402e800b00fe 0x72415a405d8042 0xe341c483fa8377))))) (q (q (q (q (w 0x1fc0058aa68533 0x2802005c05d0922 0xc34327405d8d5e 0x6dc50688e1112e) (w 0x1d8c5a3817f0366 0x288c0108d0d1206 0x1cac3cb807f80c6 0xabe005802100c6)) (q (w 0xc9c078827f1625 0x20b213fc1a51812 0x5ac38183fd04ba 0x1fec5cb878510ee) (w 0x24ac23b8a3b07b2 0x64463e85270896 0x338212ec6c70676 0x3c45898b071b7a))) (q (q (w 0x9fc604832707b3 0x52c52c838487f7 0x2c4c34183ff076a 0x1f449d8ce1043e) (w 0x138c31843fd8c16 0xb0c0f485c51852 0x1bdc0e481e71822 0x30a2241c5970b32)) (q (w 0xe1c2e28b9d09c6 0x120c10d83fd03d2 0x18c4db844b08aa 0x182c293859900fa) (w 0xff62cb86c718fa 0x26641df82150ae5 0x4a41fe801f0e8a 0x112c5a38a0d0e0e)))) (q (q (q (w 0xcec0c88c7d0a4e 0x45c18082ff0d8e 0xc2c12e83fb0226 0x199413f89030046) (w 0x2384399860b136e 0x166415789f30e7e 0x18c01082a70dee 0x4d407d83d88253)) (q (w 0x1f4153827f0252 0x27cc39f88e10b32 0x1ccc30580630042 0x843cb82af0dee) (w 0x73c6a2412980c6 0x1e9437181ed0f36 0x136c52387a7104a 0x11ec3f987f709c6))) (q (q (w 0x1b1c2258a3b183e 0x191c2cb829f0a4e 0x149c15f8094842b 0x108c33c4215842a) (w 0xe1c1b78a94853f 0x118c67d8760855f 0x17215fc4d90a06 0x4a6031800b0252)) (q (w 0x326414580870451 0x106421188970362 0x1364527880512aa 0x24ec22584771476) (w 0x28aa043c0fb0a52 0x39460442299552 0x240c294818711c2 0x27cc010844b0452)))))) (q (q (q (q (q (w 0xdd457c43d980c6 0x112c55d83010562 0x192c5e781910a52 0x19e42008b47141a) (w 0x293c41d84790c46 0x255440388051016 0x6c444b8423050e 0x30d411989b707b2)) (q (w 0x61c470893b1456 0x112c11489030a52 0xf66031802113e6 0x283440385971299) (w 0xdbc2118b4712aa 0x23c0d8803f112e 0xf640ec832701f6 0x240c294818711c2))) (q (q (w 0x1f4010844b0452 0x1c74511893b186a 0x18c515871f13e6 0x310a047c1290016) (w 0x1e5c0478129968e 0x2c02e80630042 0x23e03188bd00c6 0xa2e148828b0461)) (q (w 0x23e01082e1011d 0x14340d98a850b1d 0x2c01080e911c2 0x27cc28e88bd011e) (w 0x16644a443fd80c6 0x23c03f847b8a3a 0x238428685908907 0x28ac5548903030a)))) (q (q (q (w 0x24ec005817f0906 0x376a2cdc51d00c6 0x1364542858b0852 0x1c541a48a3f08ca) (w 0x1a8415a462393e6 0x6dc3b14631963e 0x1efc1af8287112e 0x238418686230fde)) (q (w 0x28ac38a8329054a 0x11ec511859b0906 0x24ec00580210896 0x27cc28e88bd011e) (w 0x843cb83fd00c6 0x142444443fd80c6 0x1034444447b89f6 0x30dc2c7859309f6))) (q (q (w 0x27ca241c9f3150a 0x166e03188bd0ec6 0x163c6a784fb1111 0x1e5a27dca85186e) (w 0x240c2938a2b197a 0x18c28e808f0a52 0x821fec3fd0042 0x22f403189f30fea)) (q (w 0x19f403f46a180c6 0x119c4c9807f86de 0x28ec3f98aab059a 0x18c22582b71456) (w 0x120c51f46e38042 0x1a84371800b011e 0x18c45e83fd13e6 0x28ec32b8c428907))))) (q (q (q (q (w 0x1e0c5558b770c46 0x225c1e389b10f02 0x6141198483036e 0x23841948b27061a) (w 0x112c1528a3f0e2a 0x23c49d89b70042 0x1b8c00582111206 0x27cc45e83fd0d42)) (q (w 0x2a1461b42a580c6 0x17ec6e6448393e6 0x28ec0e48c430c47 0x1f943a78a4f0c62) (w 0x1c1e22584670fde 0x37042fd81090739 0x1c1c1b783bb0766 0x10d40d988e1061a))) (q (q (w 0x2224542848300fa 0x1154152854b0a82 0x2c01082a708e2 0x27cc35086e3011e) (w 0x1e5c03188bd07fa 0x1872152c0630042 0x298c318847903a2 0x1fbc3f2874f149e)) (q (w 0x26dc010844b08ce 0x1fc0318a2b056e 0x238444b830d078e 0x6dc19d81170226) (w 0x1d8c481817f0366 0x28ac010844b1a1a 0x150c444407f80c6 0x1fc3cb461d9a9e)))) (q (q (q (w 0x27cc1fe88bd0042 0x1fe35082a500c6 0x152c2a0863f1111 0x14340d9859114ba) (w 0x552286c93b186a 0x11e414c814109c2 0xb240fd8c43141a 0x1df4527863103a2)) (q (w 0x119c3f787e50e9e 0x18c4db80210896 0x4245a68db48283 0x1f46e0867d0a72) (w 0xf1c0a0836f150a 0x6142cd81b7112e 0x44c28688e1061a 0x84461a8903044a))) (q (q (w 0xa9c225847108aa 0x22f4047893b0042 0xa9403189f307fa 0x1e5c005807f0d42) (w 0x97203fc0630042 0x108c0a0c0230616 0x6942bb88971206 0x23844db817f0362)) (q (w 0x293c4028a2b0e7e 0x288a0e8c2b71476 0x7f43058a0d112a 0x3c407d8b1307f6) (w 0xb344c981d11812 0x28ac51d873f11c2 0x841538063056e 0xa6453d41d18b32)))))))) (q (q (q (q (q (q (q (w 0x26bc5a78a0d0c8a 0x84649d89b70496 0x84459384cb0ac1 0x20940a382bf0496) (w 0x28ec3f987f71556 0x24ec005844b08e2 0x238407580dd011e 0x2834305802101d2)) (q (w 0x30220a3c063135e 0xe8c5a9421181aa 0x23c005860b028e 0x288c04383d8828f) (w 0x2c03e8135028e 0x240c06a86f70ad6 0x3a44708211034a 0x24ec0e88c350042))) (q (q (w 0x392043c12900c6 0x3960318c09064e 0x288c0a3c2870c01 0x30d452e824b0c3e) (w 0x1fdc26c883b00fa 0x225c49d8a3b183e 0x4a403180e50362 0x21c00581d1011e)) (q (w 0x139c0cd8ba0810f 0x112c04388e11732 0x18c3cb802100c6 0xff403188bd0042) (w 0xac4011408780fe 0x1cfc47081a51206 0x39606a8c091456 0x1e5a094c0630042)))) (q (q (q (w 0x1664153860b07f6 0x84515873f11c2 0x33c0f941d180c6 0x266437a87950c3e) (w 0x2aac41d846509b2 0x9b44388875063e 0x28c402c8bb7012a 0x7e444a83a50652)) (q (w 0x112c15e83fb160e 0x24ec4db800b0412 0x283402082b7011e 0x2c4c032813703fa) (w 0x23841938c0901e2 0x841538a2b0e7e 0x18c0e88a230b32 0x264c19a821480b3))) (q (q (w 0x28340e88a2300b2 0xc9c0788b1303fa 0x16644db82a71812 0x84515873f11c2) (w 0x30a42e2405980c6 0xb2450681e90b2e 0x264c27189b7168e 0x46418583011916)) (q (w 0xdd448180230676 0x4a402c817f034a 0x112c515873f11c2 0x357a02cc0630042) (w 0x197414740cf8656 0x222432c861a8253 0x18ec1498b190a06 0x746191893b1c1a))))) (q (q (q (q (w 0xa1c21182b11575 0x3a447081d11446 0x1cf461a8233065a 0x240c08c81171326) (w 0x5fc0d881a5112e 0x3a407588e10422 0x26dc005802101ba 0x16404780631276)) (q (w 0xef428188e08233 0x92c5a9841919f6 0x310a0e8c07d0c16 0x3c458983d903fa) (w 0x240c0c388e1064e 0x30240e88a231552 0xa9c2258993186a 0x18c49d800b0042))) (q (q (w 0x1bdc2b58599011e 0x1fa20e8c059113e 0x19140f484651842 0x92c5ab821d09b2) (w 0x310c506807d0c16 0x30d431d8293025a 0x18c49d844b1326 0x23c0058021059a)) (q (w 0x2972096c11900b2 0x119433d84d90c3e 0x201c4058aab1076 0x225c14384230aee) (w 0x240c0c388e10362 0x5fc511893b1552 0x46409681d10f2e 0x84031844b00b2)))) (q (q (q (w 0x1fc043808f0016 0x17403188bd07fa 0x13ea02cc00b00c6 0x1fe4f988bd035a) (w 0x1dea043c33b176d 0x120c30e408f850e 0x22f40d68a8500fe 0xb8402c407f93e6)) (q (w 0x1a9c00540598042 0x2cac5cc400b80b2 0x1c4c20a87148233 0x74662f8696825b) (w 0x2c4a0fec0730f5d 0x10645a9421180ce 0x61e2948186842b 0x251212ec5e51165))) (q (q (w 0x2512136c96f0bca 0x20ba147c9770bce 0x298c4f742a581e2 0x20c63042b1966e) (w 0x135417e42bf82ae 0x27fc2ed89f885fb 0xcae0ed8b50864f 0x2d3a108c0730421)) (q (w 0xc7e18f83230cb6 0x1c0437e832f1851 0xcb61a2834c8647 0x1a9c4bc82df12b9) (w 0xd366198d6c868b 0x35421d2c1b1026d 0xbe419243bd825a 0xf665318cca864b)))))) (q (q (q (q (q (w 0xa6a1fdc19b1191 0x37cc5ed429b8c92 0x17041d943fd8696 0x150444484350776) (w 0x1c7c38a812d0e26 0x8b6116858e825b 0x35ca01bc0371919 0x17f431a44d5895a)) (q (w 0x6f639581bc89c3 0x24ba27dc4ab0fa5 0x1cb409e450d8e56 0xd9e1b3844e827b) (w 0x1d62227c5db18ed 0x17541a945918d8a 0x166e362866e86a7 0x1dc22b1c0050ac5))) (q (q (w 0x1b1429545c186ca 0xbde5df82f68a57 0x7b22e2c10d1a1d 0x1c7418f41ed8d9a) (w 0xd8e1b187c4863f 0x9a230dc3650c85 0xd9414c42698926 0xac636282b08533)) (q (w 0xdd214dc6150535 0x1b144f7436588a2 0x1146367853286eb 0xd320c5c49b0315) (w 0x332c5eb434d8baa 0x18760c189b08a67 0xb02191c6c50645 0x245429c42c1898a)))) (q (q (q (w 0xd9e1b38ce48a73 0xd92198c1a70661 0x4340c543658926 0x187e2f089c08317) (w 0x347a29cc71f0a71 0x69447346318896 0x18ee3038bfe8c6b 0x2cb46e782e90265)) (q (w 0x190e29d80868c7f 0x45223ac4750b75 0x1e4c4bc41158a86 0x1cfc11445438d4e) (w 0x25e44f9827f11c2 0x1a9c50b80590ba6 0x150c6868543068a 0x1a9c4bc8797068a))) (q (q (w 0x2e2c1b982988453 0x21cc5558b7708ce 0x2834614870310e2 0x19940a08113168e) (w 0xd9419d8a17136e 0x138c01183010616 0x14ec22581911a3e 0x175446e41419456)) (q (w 0x27cc0a0827f9446 0x240c50b805912f2 0xd1435389930452 0x37bc157867c8283) (w 0x264c0a0827f0896 0x285c1a280590a86 0x240c515853b056e 0xb3402e86a70452))))) (q (q (q (q (w 0x33c20a0c6a712f2 0x1c745ab824b0cb2 0x8c417e85608497 0x296c1258b27199e) (w 0xabe38e893b063e 0x201c61a82150ae1 0x23842738b991556 0x112c238807d055e)) (q (w 0x1642e989791276 0x27cc0c88529142e 0x1a9c4c982291206 0x50438e83450a86) (w 0xd1402c899304fe 0xb3402e86a7142e 0x30d210ac6a712f2 0x8a638f844116a6))) (q (q (w 0x9fe4c985d31276 0x2c9c0f3803d0259 0x7ec6e6821d048a 0x24ec2cc85d5141a) (w 0x1f4262805d0ba6 0x4b613f8a231326 0x1640a08215059a 0x285c4bc83450a86)) (q (w 0x191c2e041418d4e 0x31a406642158c9a 0x1acc0a040cd8dca 0x9fe0a481768283) (w 0x3532116cca30459 0x120c116847b0a96 0x27ca116c9f30e3e 0x1a9c0a084930f9a)))) (q (q (q (w 0xabc24885c2855f 0x1a9c0a08497117a 0x19f400482c085fb 0x1eac0e881ba8583) (w 0x17ec0fd8dcd14c6 0xd7c50687b70f72 0x288c0ddc287181a 0xcec16689930582)) (q (w 0x6dc4708897061a 0x14ec17e817f0366 0x1154238807f1206 0x1f424989f30922) (w 0x50424b88bd055e 0x166435389791456 0x225c18681ba83a3 0x5fc0d981b711c2))) (q (q (w 0x240c29d833b0b86 0x1e5c4bc807d1a1a 0x12440e8872b1446 0x124c4f98497117a) (w 0x25e451582af0282 0x1acc353805d0d4e 0x6ee305822880bb 0x18ca0e8c07d1699)) (q (w 0x8a603e800d1b6a 0x34646da81f91689 0x8a60db807d0452 0x1dfc59b84750c39) (w 0xb043db835e8583 0x70c0f4858b0a3a 0x14e41648329074e 0x8941198db5077a))))))) (q (q (q (q (q (q (w 0x8a46e08c350212 0x112c50083c70b2e 0x5fc03e89b7142e 0x288c1438455025a) (w 0x7446218a0d112e 0x264c238893b0376 0x6cc470830d059a 0x25e438f807f1206)) (q (w 0xabc02e822d036e 0x125c45e849313e6 0x1abc35381410922 0x124c458405d8d66) (w 0x9d41af407f892e 0x5063598344825b 0x30d20ddc2d71149 0x1e5c03e824b1276))) (q (q (w 0x22f407488e10282 0x70e353805d01c6 0x27cc07180e51179 0x25e40a081c301cb) (w 0x28320e1c6a700ba 0x30242ea81b11696 0x174c06a86af1402 0x3a44708a1700b2)) (q (w 0x17407188bd00fa 0x1e5c3538a230282 0x70c07286a712f2 0x1a9c0a0805d12f2) (w 0xa0413c879c81cb 0x1fac35980e48387 0x38c45e80d50282 0x1a9c4bc86a700ba)))) (q (q (q (w 0x39616b899281c7 0x2bea071c6b301c5 0x2a3c0d988e101d2 0x125c24988bd13e6) (w 0x3540a086a701c6 0x974451405d80ba 0x5062b3805c81c7 0x74650285d71421)) (q (w 0x8a64b785d712e1 0x2b444f5422d85c6 0x2e2c1c385cc8497 0x2d1c48c425d949e) (w 0x18c116805d0282 0x30d202ec6af00ba 0x16bc23c41418656 0x176359805c845b))) (q (q (w 0x9d645985d71169 0xc9a157c2d90e4d 0x7ec45542c19336 0x25dc2ed897085fb) (w 0xcae0d98108864f 0x13a1a2c07d1175 0x17021d3cd870fda 0x320420243bd8802)) (q (w 0x29e053817a878f 0x2bc20bdc2630461 0x317c520426380ba 0x976531852704ba) (w 0x972200c2e315e9 0x133c4bc425d83f6 0x13fc2878cee88cf 0x114e22987ba88eb))))) (q (q (q (q (w 0x120e14282871105 0x27ca27fcc111189 0x28c05e450f85c6 0x14e610282c2817b) (w 0x33f22a1c30d1195 0xbb44a845618a82 0xe2453d457193e6 0x12c30d45c18c92)) (q (w 0x11ba23ec47908fa 0x3654461461b81fe 0x18141dd461d90fa 0xdfe1bf84bf00fa) (w 0x2622319c4bf1b15 0x12fc30d464d85b2 0x10ac21b80108c37 0x80610082c28cb3))) (q (q (w 0x196e0cd81a310f9 0x255a32ecb470acd 0x12dc245466f85be 0x26345a3866e8d2f) (w 0x1a8635689728cdf 0x197450b466f8cde 0x19be503898d0cde 0x285c371c6ab1395)) (q (w 0x2a9a383c4a50942 0x12442d68c2b0426 0x1ce03983cc8e27 0x1ed427d81030fb5) (w 0x2c0c176895700fa 0x1c4c50b849f1396 0x26344ee8707116e 0x19be248866f143e)))) (q (q (q (w 0x2b3a383c2e312e5 0x277433789ed0922 0x182c6bd466f943e 0x12bc567471380ea) (w 0x285c17086a08e67 0x2f644b946a185de 0x1a8635088b68e7b 0x1c1a39fc4b50915)) (q (w 0x1d663538a170d66 0x1c1a3b0c4b1159d 0x295427289cb0d72 0x23f430c86130322) (w 0x286c244851d0ab6 0x1b8a383c76113da 0x64452a46e389ca 0x184c28e855b11fa))) (q (q (w 0x285c24486e30c32 0x1d844f68a1b0e0e 0x19bc3508759096a 0x1f32337c9dd143e) (w 0xe1c39f46e3968e 0x312c30b86150b7e 0x185c32e8a068c2f 0xca437f88731046)) (q (w 0x1af430a8619058e 0x14743814617931a 0x1c1e16184890652 0x21c452886ad0e79) (w 0x185430c86130e06 0x1a9c50d82c70652 0x285a309c4b717ba 0x184e4c686130c2e)))))) (q (q (q (q (q (w 0x1a8230bc60b0f99 0x184e4ee866f0c26 0x217a30cc6a913f5 0xcec38143d987b2) (w 0x1a862fb85c88cdf 0x11239ec3191705 0x8941e084370cc6 0x27d43968a248eb3)) (q (w 0x27145ae89d28ec7 0xa1c4e787570d4e 0x65c3db885f06be 0x135c00d4771861a) (w 0x16c40b7816d1006 0x1f45a381d90eb2 0x132402186a90442 0x182414985171b4a))) (q (q (w 0x10140a786f70d4e 0x2d746e54043923a 0xa1c1af87b914a2 0x23cc0cd8043139e) (w 0xca418689c50046 0x6ac4458a79058e 0x2bf41d0896911a2 0x10e09b81a5026a)) (q (w 0x10c0b6caa913a9 0x18246ab404380fa 0x18842f1867483b3 0x1acc171896a8ef7) (w 0x278a3bfc48900ba 0x1dfc02e84890d4e 0x1e063ab87cc8eff 0x10063bf840115e1)))) (q (q (q (w 0x1dfe4b4805d12d5 0x279a131c26313c5 0x1741b447838d7a 0x15146c8479584fa) (w 0x100629f84008f37 0x22123d5c5011795 0xb7c4b447af80f2 0x1ab45b989688f63)) (q (w 0x8a3ddcb470f67 0x1ab43d847c5861a 0x1f1e2638c4c8f63 0x23cc3e9c30f0045) (w 0x23cc293816c8fd7 0xcac616416d8a52 0xb2413382051872 0xcae2638757058e))) (q (q (w 0x10c0d28dcf0409 0x8c6b188f311a2 0xb244ea832904ce 0x1b641878721058e) (w 0x1b2c0b68a811882 0x27244b481210da2 0xcac4e28dcb0cca 0x27520b6c6ad0f76)) (q (w 0x1ecc0ec80430fd6 0xcac4e2816d0142 0x1ab44b481211b96 0x1e3449e40a18f76) (w 0x1c3424482c903f2 0x1eec36c86a9058e 0x2754306807d026a 0x1ab44b4830f0046))))) (q (q (q (q (w 0x298c3b8416d9b96 0x1b6c62e833b0dfe 0x272435689690d8a 0x2752050c0a10f76) (w 0x234444580a10df2 0x1a9c0d981b713a6 0x1f409b816d138a 0x10c3d940a18f66)) (q (w 0x2a02021c0a111e6 0x10e02181210da2 0x36da050c2e11159 0xf9c0b3416d895e) (w 0xec1dd41678782 0xcae03a821f0d06 0xf9e2ab855119dd 0x21123b8c6b10efd))) (q (q (w 0x3c00c8c81059a 0x1dfe356885b002a 0x24ea3c6c7210c75 0x6400780150efe) (w 0x320416c88448eff 0x1dfc00a800f0032 0x56285858c801f 0x121c054841302e9)) (q (w 0x298c62f859a82eb 0x163634a84648827 0x16de2dc8d350b6d 0x19d234ac4dd1a2d) (w 0x175432386db004e 0x13e41e940278c42 0xb4c42243d38a0a 0x1dfe257848485a7)))) (q (q (q (w 0x1bba3d9c55b091d 0x1ab442d44df89be 0xbbc39f8b408f77 0xf3c1e183c906da) (w 0xb8442447eb801e 0x1eec24584b70fdb 0xf241b687eb1112 0x1fae00783cf0786)) (q (w 0x122a3fac2e31625 0x1d0a3fbc00f06da 0x1982070c0d701c2 0x9ae2e685c904d6) (w 0x17262f086b718f5 0xb4a2e6c6ab0fe9 0x2c4c02c85db082e 0xdb43ed8c7b0d52))) (q (q (w 0x9f440182df0fba 0xf0c1e787eb0b9a 0x166248800f0792 0xf3c3f587950d75) (w 0xb4e00783c90786 0x166416984c90fd9 0x1662e682a700b2 0x1f442282dd1091)) (q (w 0x174c2ed83b7082e 0x9f41b6836b00c6 0xf0c1e483cf0fd6 0x200c16f87dd001e) (w 0x1fb2169c0590b9a 0x222430683b700fa 0xb7c3ee805905a6 0xf241e7836d06d6))))))))) (q (q (q (q (q (q (q (q (w 0x1eec02cc00f0786 0x8435c880285a7 0x1f6c1698b130b92 0xf241e787eb04fa) (w 0x16442d800f0786 0x2c4c031880285a7 0x1fac13e86ad0d72 0x3c1e783c30792)) (q (w 0x31ea02cc05910b6 0x179c2f188890d52 0xf3c16987dd00b2 0x16600783c30792) (w 0x33f2169c53f0911 0x7e410b44178e4a 0x1afc5a389da8b93 0x192c1b8853c8b9b))) (q (q (w 0x16e42d0888d0c92 0x1df459b8817036e 0x21ac42f88650272 0x187c37984911466) (w 0x165c4ce89dd0c42 0x14f64e184f30bae 0x16866f787251b69 0x213c28e83431a85)) (q (w 0xffc2d089d71466 0x14f44f0860b043e 0x16a446984f3030a 0xbfc3b281e903ea) (w 0x1acc4e182bb13ca 0x3435c81dd00e2 0x2aa447a85cd1242 0x276c35b89d90bae)))) (q (q (q (w 0x2614171896b168e 0x159c17788af05b2 0x1dc305821e87ff 0x75c14985a90372) (w 0x3cc61a86811812 0x210a29ecaa91242 0x17a229ec53d15fa 0x1acc4f28a391526)) (q (w 0x173468188f50676 0xb644c282e312d6 0x28cc4e189d70ace 0x139469845a18dee) (w 0x6944f285d711a6 0x2d1c60486b313b6 0x159c35b89d90b42 0xb644c282ef115e))) (q (q (w 0x270c4eb82e312d6 0x40442145a19466 0x22bc2d085e781e6 0x2bf4171896b05de) (w 0x16862b382d9130a 0xbbc457810107fd 0x27921ffc2e312d6 0x234c27386b30c3e)) (q (w 0x30d434081d70b52 0x27844ec85cd1242 0x210c29e80f30d6e 0x16844f38afd07fe) (w 0x22bc2b389c31466 0x25ac16c898505de 0x25ac35c89d705c6 0xae46e0453d85c6))))) (q (q (q (q (w 0x25ac17788af0ace 0x179a2d0c53d05c6 0x172235dc2bb15fa 0x210c58384f109fe) (w 0x360c6e081b701e6 0xf5a278c07d1a1a 0x1efc4f0835f0c16 0x31fc446886b0806)) (q (w 0x27644f281b709e6 0x13c435b86b31ab2 0xcec0c286bb05fe 0x1f46fa88f511a6) (w 0x168435c89c31a1a 0xbbc45785670922 0xb644c282e312d6 0x2d621ebc9e70a7a))) (q (q (w 0x234c4ed84f30bae 0x1ae44e18df50c46 0x276403886bb05fe 0x13c435989e50d6e) (w 0x83c16444f193ce 0x13fe2b58aa0841f 0x19f4055876713c1 0x6dc42181f9160e)) (q (w 0x4d453c813701e6 0x16941b7820f09fe 0x21344258a47166e 0x276c2eb85970da6) (w 0x77c0ee89d9168e 0x279c1eb84f10392 0x2614171896b0b9a 0x159c17788af05b2)))) (q (q (q (w 0x3cc6e040ab8a7a 0x2ac57e83ff1086 0x22bc4c2896b0a7a 0xbbc2b382d905c6) (w 0x17dc1ca8d1a8157 0x1a74351881e841f 0x2da41cac7ad056a 0x132418784e50926)) (q (w 0x25f417088c100fa 0x3c42a981b887af 0x1d644178489192e 0x79c6128221072e) (w 0x1aa43da8d190b62 0x132422a83d713ce 0x1d74398807d0c1a 0x1b9c4be82e11182))) (q (q (w 0xe409a43d78ad6 0x230403e84c907ae 0xe121ebc97d05c2 0xf401681e70eb2) (w 0xc8422283bb0772 0x1f439883d70d52 0x15ac22a860d0eba 0xb8446084c90dce)) (q (w 0x124c3ec43d792fa 0x28ac35589d487ff 0x13fe274857889e3 0x311229ec5530911) (w 0x29b402245a18d3a 0x66c28d4045844a 0x275435c8b2e8b4b 0x93401b44f189e2)))))) (q (q (q (q (q (w 0x10bc396858a806f 0x219c2d082b4849b 0x35b440e88190e9e 0xa6c41c42b58c42) (w 0x21e434886dd09de 0x165c3108c450de6 0x361c4be45a18baa 0x86c30188928b9b)) (q (w 0xf5e0e483d68d3b 0x1ed400482a50371 0x1f44a18405026e 0xa940df8206854b) (w 0xa5c14986830776 0x86c10f83e50c06 0x28b42e6807d07ae 0x181c353863b0d5a))) (q (q (w 0x127c2498a2b13ce 0x128446084910ad6 0x19c42d42a589e2 0xf962938d0087af) (w 0x22922e6c07b1109 0x180e0d181a10f5e 0x4231dc4a11951 0xeea351cc8f0726)) (q (w 0x103410745cd8b9a 0x9ae350826b0782 0x134420583e919dd 0x1a86384873089a3) (w 0x2b343808bcf12c5 0x367a35dc6c70db6 0x33ba384c99f1702 0x36ba218c43d0862)))) (q (q (q (w 0xa1c10f88850072 0x25f221ec07104e6 0xa1c51a474f9536 0x2214475899f12d6) (w 0x6dc0d681b30912 0x1b6441e817f0afe 0x1f1c4bb8aeb098e 0x2a6a3a7c4c70e9e)) (q (w 0x317c5734767898e 0x7a40f5828512c6 0x25dc2ea83530fd2 0x25bc26386d90e5a) (w 0xd320f5c6c50d52 0x1c421e821b0392 0x1fa40f481eb128a 0x24cc31085d506a6))) (q (q (w 0x1b1436c872d12ee 0x25bc263876712fa 0x2bac3a789710d52 0xcfc532815e83d7) (w 0x18343e6443d8db6 0x844b441eb83d6 0x174c3e689730d56 0x151c4b5897d0ece)) (q (w 0x131c1c5474f92fa 0x1f345a389708717 0xcec4bb81e9012a 0xe2c36c872d182e) (w 0x1d3c263854911d6 0x258c354896f0a3a 0x267c5c086ba8717 0xe2c4b5851d0e9e))))) (q (q (q (q (w 0xe2e3a7851d0e12 0x1ba40788dcf10b5 0x131c1c5874f8366 0x131c3a7438b83d6) (w 0x13cc5b3474f83d6 0x2bac1c5874f1192 0x131c55387cc8717 0x1e561a989088ecf)) (q (w 0x23ac442899f0c9d 0x29e40bf81b70366 0x1d3c4cf464f826e 0x1e403e8483004e) (w 0x25f4394897b12e2 0x1d9c39689770e46 0x25c432786a912de 0x1ca44bd848912d6))) (q (q (w 0x131c1c5872d12ee 0x120e3b3872312fa 0x360a327c0f10dd1 0x1a2c47586e9835a) (w 0xe6c42d864f1192 0x17dc355896904d6 0x1ca44bd848912d6 0x1d9c396872312fa)) (q (w 0x131c35481eb0716 0x1aa44b741eb8906 0x14843708bf68717 0xe6e3e587c90f3e) (w 0x33ba241c2d51289 0x10ec67745218866 0x14fc218464f885e 0x33ba2cac58f0b2a)))) (q (q (q (w 0x165427e879b0a16 0x166413541b5836a 0xe5c2fb84c30cca 0x25ba285c38b0d56) (w 0x8d46b6459586fe 0x25a2227c625089e 0x1754662472989ca 0x18c23b3c6210e9f)) (q (w 0x24244b8463189ca 0x16da3cdc387072e 0x2cdc531839b8736 0x1eb62fb86d88f3f) (w 0x129c35a8abf0451 0x1f2617689448f77 0x12ec4b5806312d1 0x10cc2e347cb8962))) (q (q (w 0x171e25a84868867 0x123a0cfc19f114a 0xe8e26884890746 0x12d424447db8ee2) (w 0x25aa3fac4d10fbb 0x1afc3608971037e 0x329c2f5828e9033 0x9b403e89ae8bd7)) (q (w 0x36fa136c94b0452 0x195c5ed88eb1352 0xe1c5a3828f088a 0x25b426884d90bd6) (w 0x1e3c4a2428f84da 0xa3c4b883270bbe 0x1f744b5844b04da 0x127c2e984d1121e))))))) (q (q (q (q (q (q (w 0x158a147c81912da 0x28ec01485638096 0x293c232846308f2 0x15bc40388051556) (w 0x25122f5c44b0a4e 0x1f744b5478f968e 0x1064147897d0bd6 0x25b424f84d109b2)) (q (w 0x246440c8121029e 0x25a43ed8517183a 0x206616c8962851f 0xa3c2c28d831839) (w 0x10a426a8cee851f 0x206e2148cee89ab 0xa3c40ec3e909f2 0x20e635a894a9057))) (q (q (w 0x24644de825d12f9 0x22140cc8579100a 0x126426c85011192 0x20e422285d312da) (w 0x1eec4b5882b0832 0x8a23ddc567051e 0x1eee14787bb0d6a 0x1eec677842b1071)) (q (w 0x146a147c3e9051e 0x25b444284990346 0x10646778429085a 0x1b0414783e909b2) (w 0x1eee2688cf712d6 0x25b446484990b49 0x1b043dd84f90a02 0x136420c8cf712d6)))) (q (q (q (w 0x258a2d2c28f09a2 0xb9416e896f0bde 0x2294368857916fe 0x121425a88a50342) (w 0x13541cb896d093e 0x16944b4806312d6 0xfa426884d90832 0x25dc14787db12f6)) (q (w 0xb96244896a85bb 0x307226ac44105b9 0x13441cb8485096a 0xfee28083fa8b4b) (w 0x146c1fd843319dd 0x25ac03186c112d2 0xfa426c84190b4a 0x13544b682dd051e))) (q (q (w 0x25ac67b896885bb 0x25b416e8499093e 0x2c2a16ec4d109aa 0x13443de43fb8a5e) (w 0x127c452896b12d2 0x25b2219c4a50932 0x2292219c433103a 0x18c251896b0fba)) (q (w 0xa3c268843312d2 0x13563fa8c1c8867 0x2740bf83fd11d5 0x25c435f84d90a36) (w 0x103438843fd8cca 0x160c27c840d99de 0x18c4b483e909a2 0x169614784d512d6))))) (q (q (q (q (w 0x24642d283fd12d9 0x10cc16e84d10832 0xff614784d512d6 0x221446487ab0a41) (w 0x2740d1819b11d6 0xfa426c84190a36 0x10cc16e89710d7e 0x13544b5806312d2)) (q (w 0x2761fe8977051e 0x25b2290c4f90c9d 0xff44bb8521013a 0x13544b5806312d2) (w 0x9ec6cb409d851e 0x22145fb86270cf2 0x10c44bb89330612 0x141c27c85211192))) (q (q (w 0x1d44120862f12da 0x29445318ab91076 0x2134425885510a6 0x25f436d8b590da6) (w 0x25ac0318969013a 0x25c435f843309aa 0x1f6c4bd828f05ba 0x136420c897312ca)) (q (w 0x9061f4881a813b 0x267c5d4844b103d 0x90427c84fd12d2 0x29cc36d81eb09b2) (w 0x1344172809d12f2 0x1e6c4b742418b02 0x4f43548b3712ee 0x12144cf86ef10be)))) (q (q (q (w 0x13642148cef09fa 0x16142c083e909a2 0x2744bc8a730db6 0x9ec40e880e84f7) (w 0x2744bc81eb0482 0x25bc20188848483 0x4f4354844312ee 0x29cc4cf858509b2)) (q (w 0x9044be87150652 0x23240c9858309a2 0x25e40f588a509fa 0x1344206896d013a) (w 0x9044be858307d2 0x1024526413d92da 0x9de13b879c8483 0x1c4433f85f71a41))) (q (q (w 0x2744bc83cb0db2 0x27456e427b89a2 0xb761a58b9e851f 0x1bac348818b11d6) (w 0x112c01084630b3e 0x12cc4b5430992e6 0x294417589450612 0x68431d88071556)) (q (w 0x25bc4b4828f114a 0x9ec24886a90d56 0x134426c84190e2a 0x2744bc8a73027a) (w 0x2e402a82c284f7 0x28e4194817702fa 0x20144b188eb14c6 0x126c2ba82d710c6)))))) (q (q (q (q (q (w 0xe8c4b586c70a4e 0x134426c84190342 0x1b6c26983cb027a 0x25e4539827b12fa) (w 0x149c35d4055813a 0x2e64028a6314e6 0x15e405c880112d5 0x2e42ba4177914a)) (q (w 0x1244244896b0a4e 0x124c17240b982ee 0x1b1c2f541778922 0x25a40bb880112d6) (w 0x2e40cd88c90a02 0x9ec4be8055114a 0x4f426884d90832 0x145202ac09d12f2))) (q (q (w 0xfa402a80b98d56 0x29cc09e856b0dce 0xbf202ac09d12f2 0x37344be821d048a) (w 0x5de487825d03f6 0x1a4436d818b0ff9 0x25bc231859f0dd6 0x25a4354844b0016)) (q (w 0x29cc26c89730d56 0x4844b183a70936 0x15e44038a511556 0x68420c84d90936) (w 0x5f604e8979027a 0x15ac05cc3cb0171 0x29cc37383e9027a 0xe9212ec09d12f2)))) (q (q (q (w 0x1aac28b427b80f2 0x1124264827b051f 0x4f42b586e707d2 0xb9604e897914e6) (w 0x145c249814f0bd5 0x25f435586c712d2 0x229412e82e50e42 0x1b9c26c841902fa)) (q (w 0x25e4539813d0ad6 0x23220bec055013a 0x124c0cd89690a02 0x21dc55c856f0aea) (w 0x97626c85270ff2 0x3c407d80a300b1 0x13240d3813115c2 0x25dc0d08603114a))) (q (q (w 0x5e2172c9790e42 0x56c04480b7065a 0x149443786f305fe 0xa406a8d071a56) (w 0x2aac528846308ca 0x69c1728579100e 0x124c225845111d6 0x25940a7850112d2)) (q (w 0x1b3c26884d9121e 0x11244bb84d30996 0x33bc12e897d0e42 0x25e420c8a7302fa) (w 0x15ac1f48055013a 0x15ac373828f027a 0x2744bc8a73027a 0x4f42b583e90172))))) (q (q (q (q (w 0x2744bc8a730dce 0x68440088a480ab 0x25ac2598488816f 0x134404e897900aa) (w 0x276177897880ab 0x25e205cc61b1191 0xa1c57b413d8d56 0x25bc4428621198a)) (q (w 0x5e620c86b50886 0x2bf41c080f500b1 0x11bc3e68919099e 0x15425c817906de) (w 0x1aac23341798bb6 0x298c4d9417d92d2 0x133a12ec647166e 0x171c5d4428f8f7a))) (q (q (w 0x53c24f88510b1a 0x18c4b584f3062a 0xbf6256848885cb 0x18c4b583098a8e) (w 0xe9654e88ea8747 0x217c48c8bcf04b9 0xe1c1d1897d18fe 0x25c435f84f3062a)) (q (w 0x25f45c088b88747 0xe8c6318d850a3a 0x18c4b584f3062a 0x21442c643a392e2) (w 0x22945d484a307fb 0xb941c98d208813 0x213c5ac851d12fa 0x25b439a819b093e)))) (q (q (q (w 0x1b9c33286d10746 0x13cc204806312d6 0x213a1d1c14f062a 0x66c24f82e50a3a) (w 0xe8c1cb84f3062a 0x258a172c06312d6 0xb944b682d90dc6 0xdfc2b342e58746)) (q (w 0x25bc28d8419099e 0x1bcc37786210d22 0x13b41728969062a 0xa3c4b543a38336) (w 0x219459886d30d82 0xc54427851d0746 0x66c27682e512d2 0x1afc0df8970851f))) (q (q (w 0x1ed408187ea8747 0x159c03e8b0309f6 0x1264252896b114a 0xb944b4828f0922) (w 0x102628e8486851f 0x2512206c60b0da9 0xb644bc42cf859e 0x232219fc33f14e6)) (q (w 0x139c26b88eb0292 0x15dc2bc851d0a5e 0x154c4754149893e 0x67e0c7819f0853) (w 0x25e460e81bf0ee1 0x25e411486e714e6 0x19ba218c6e714e6 0x156467744338a5e)))))))) (q (q (q (q (q (w 0x12b420044498aa6 0x10c2237c77112da 0x159c4bc44318d5e 0xd8a268c6e714e6) (w 0xd8e23184650052 0x121a26ac4b5099d 0x1f7426744d78d46 0x29cc4bc87710a3a)) (q (w 0x106c4b644fd8dce 0x23fc3ce8679035a 0xce41ab86e111d6 0x333404384cf0ace) (w 0x21d422787030dfa 0x2cdc4128a47106a 0xe5c3cd89711042 0x10c43b8897312ca))) (q (q (w 0x25e435e86af12de 0x113e27e86e714e6 0x25e43b8873f099d 0x113c280c6e714e6) (w 0x24cc1cb8500889f 0x113e3328771089e 0x12b438f8443035d 0x110e5398466835f)) (q (w 0x2324442871f0369 0x6440c2818d12da 0x6bc44241b58ee2 0x6240ce896d11d6) (w 0x2720d7c7710342 0x1dc2233c6e714e6 0x140623388a50fba 0x2b5228bc2c71231)))) (q (q (q (w 0x108c46488850f5e 0x215455c85770e72 0xe8c24586d30732 0x243c24f85010a3a) (w 0x12d435889690862 0x25e43b88467114a 0x25b21d1c6e714e6 0x229425a83a3159e)) (q (w 0x113c4be877108ce 0x12d40da83a48747 0x25f41d181af114a 0x7320d7c771089e) (w 0x2441fa41b58782 0x317c4b1409186fa 0x2c7411d82d906be 0x25f426d8ccd105a))) (q (q (w 0x14742ad85730aee 0x16ec0f482590152 0x298c55c8a7b1992 0x21543df8a47166e) (w 0x1b4c42b884d1096 0x1bec4b6849f0346 0xe1c218897312ca 0x25c42cb86bf0726)) (q (w 0x2214357896f072e 0x514358896907aa 0x18e4289809110b6 0x1a8c0d78977086e) (w 0x1dc41cc890f171a 0x2463738a7312f2 0x25e404881a5099d 0x162a048c6e714e6))))) (q (q (q (q (w 0x1dac22084ad0eda 0x6bc4bb877112da 0x25e424f8af28153 0x2bca0e6c6e714e6) (w 0x215455c83a38e72 0x2a40cc81cd0da6 0x25c435f83930862 0x29cc4bc8771072e)) (q (w 0x7345fa43a58dce 0x1ac44b689690332 0x232427e83a50a92 0x25c435f84310122) (w 0x29cc4bc8771072e 0x2322048c8850dce 0x1b9c53989790746 0x25c0a181648747))) (q (q (w 0x16ec0f98049000e 0x1e441d1814f19be 0x194c3d087d70eea 0x332419f833d1b3a) (w 0x2cdc5318ab914f6 0x215c42588550f0a 0x63c2b286d30996 0x25cc4b2856b039a)) (q (w 0x1afc1c983870862 0x25bc1cb89710b2e 0x24447588850d5e 0x29cc4bc87710a3a) (w 0xc92003c6f70dce 0x145c3058b530a1a 0x18e437a87cd099e 0x11bc220876d0d46)))) (q (q (q (w 0x243c003896d0ed6 0x1dc41c981af12ee 0x1e3738a7312f2 0x25c435f843117e9) (w 0x29cc4bc8771072e 0x2462024c1cd0dce 0x1244648b19063e 0x1ac44b68969031e)) (q (w 0x25f438e854707ce 0x1dc4487851d000e 0x25dc3738a7312f2 0x2444758885035e) (w 0x30a458e80ec800f 0xcf46ce85771672 0x32ec4be852f0676 0x33242dd864504b2))) (q (q (w 0x2cdc5318ab914f6 0x212c42a87bf148e 0x25943698857109a 0x6bc4bb843112e6) (w 0x25c42cb86bf070e 0x734357896f072e 0xe4c00380a9031e 0x1b9c53989790ee2)) (w 0x1e442809111d6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,548888),(3,1139520119212474420),(4,118760477499525),(5,6235476935654840655957),(7,163),(8,119860593524869),(10,8302034751047588905117),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(16,6235476935654773530676),(17,572010483016966175),(19,38388006967746293205008432),(21,2535563671855448907461402672087084),(22,1121523314164293729),(23,103366240837765),(25,9408911456361258516642),(26,66497598579374392717058196),(27,108312969576589),(33,1121512867729973332),(34,628946386297930153534623686821),(35,1013428673951506568),(39,1376296),(41,118761685328007),(42,121510062096436),(44,80273342496881),(46,16979255381),(49,66527433515093),(52,101553901355195060925857825),(55,1044953874564259973),(57,118761551241349),(63,1008889885388103765),(66,15089778950056423038980),(67,14093884491596093440031),(71,314470925933343354736590716945),(74,38387564200851427920691238),(77,123155503644725),(78,136351521865753),(80,116558433779765),(82,72845455265533977341075596),(83,8191286718314249969809),(85,14362288214),(88,6641544022996950974516),(90,87421443276945),(91,75263823593752275607519265),(92,66498779274584498157027356),(94,62870046294216368882516103),(97,38552277361872608387087029389998825608),(101,117657945423925),(102,549700692145365843807275557009),(103,1819512527802261548),(104,262460819745340580137078677510),(108,314474553264177512983009214495),(111,38388006855147505152417817),(112,14942245541958624911366),(113,8412471985919958523928),(114,136351656640537),(119,7969961802833390149781),(124,117108659953811),(132,954862087519248519),(138,9150598493085333971064),(140,129660873218382780596396061),(143,136901412487222),(145,71282427402458385694621018403612336149),(146,1866199586675566982899421140910088),(147,1843241),(148,1153061707842969759),(150,1000352269719145432245032263712),(158,117110068936756),(160,631422266376496396738885861512),(163,13577312604388730871825),(164,479154130836858841744654183427711544229920),(168,16712015925),(169,136899398893592),(172,9445868009745927864344),(175,14020088513050473963612),(179,5152328797761643523429053203087534),(180,310374907550656654586469102385117411319839),(182,1121528813467656361),(184,100065759117365),(186,549710667369788647087642116230),(187,562185022450957863107620873692565574705204),(188,4564069586451376883132629842190388),(189,860289795288826018),(190,98966247735348),(195,240186967199511615049595871261),(197,35666890761360860283920409),(202,38386973864499874327928857),(207,542282724275522201175669874705),(212,1121528813937500376),(215,139100301434932),(218,1144037465621373086),(221,98966247497780),(222,9335137996365679403184),(223,15503909017),(224,13245334269153927553118),(225,1842034377115516977),(226,108312969494662),(230,1139509668281524276),(232,9371981942711529709673),(233,10773132750418941878276),(234,10773348923201055662084),(236,1148554810352140457),(240,99517413433477),(241,810742502202318980),(242,34156139369260889183813649),(243,1026919682631049348),(245,1121520014354227252),(246,108203030288100962167349295),(247,70126184012817578937352326),(254,87971467567237),(255,127005875363999),(256,127006345191559),(257,72845455238512379174199438),(258,1035923583082487942),(259,1035927981531652230),(262,1711437685778645052),(263,616563963442890313427863593164),(264,1116976830026424440),(265,1157565306464034999),(266,38387564236863727164506116),(272,136900540367001),(273,1751958533056086060),(276,8486529193585601749044),(278,6936876271849708409218719309029458),(279,123709958054041),(280,102266259734690),(284,7261555775244954236806101858033688),(285,13134550210374361653293),(287,106390084249006641502658592),(288,1148536666665394383),(289,136901412159542),(293,8486529217774857560160),(294,75264524615086170844102863),(298,981897982156128310),(299,136900540309537),(302,1022576860198437436877838008382),(303,130870278536229392593764366),(304,1035927981732978822),(305,139104865665144),(308,4685909891720541347860),(309,5152348606011197913644326050234566),(310,631418335559581037092894744628),(312,292183169117072673797705351199),(314,8486529178192438960152),(315,15089914065744040394769),(317,118757793144977),(318,981902380337037398),(319,8191340761509778415773),(325,837766848812695697),(327,445696197539220885902113275933),(332,262474421489161483201370275844),(333,279808000370424893023302664236),(334,428365641083155444199657586746),(335,111225344864159682556985361),(337,124826203092707527279206455),(338,1144046804959764569),(342,314474552673922235021151223861),(343,1035953270835585129),(344,124826276857169123925016614),(345,70126184012817574910804037),(346,309519165776233357734404456468),(347,139654620700759),(351,3166850113202627106908418604445470220431294481),(352,1080990369707925609),(357,1008889887535661109),(359,1116992775226982452),(361,123709756735703),(365,14093884498194169970750),(366,1148522920420827161),(370,445696197539220885901307969565),(372,8264848494286016135264),(376,11275280409),(378,14093884494344268259387),(379,77075699505508196780597405),(382,15101313239),(385,86869472083998),(388,17114603735),(392,1013428674085724308),(400,132502493905041),(401,7748194942240954539450896461873196),(402,860291444757594268),(403,8855473082259047522356),(405,636374026533579363346409496709),(406,1148522919883980959),(408,6383334645262242160775),(418,1080956828496298008),(422,34156213174254881670037540),(425,13245334270803194994789),(426,4686035998007800537158),(432,77078319244940828349309135),(433,56494340003892728147214226691069689932),(434,3579078225700204052500),(435,3791296842547965806306443742599900221635870724),(436,981901280825409620),(437,887298196832829572),(438,896305396087570564),(442,945894393560867997995703713830),(443,1459221259950268420),(447,1031441426616230041),(448,120960574496901),(449,1085493419378417797),(450,1026937276964839556),(453,136901278072884),(455,1468220762757849094),(456,38388006855146405640773652),(458,309512818362206001125912772628),(461,2341921085449179524859513423507037690847414707777910177858),(462,1035945575865442438),(463,15975389308679251820561),(464,815235655193903188),(467,12080971928),(471,139648178307125),(478,4095636590559383044100),(479,15053020595190753755202),(481,923326993851793540),(483,12282331295),(484,932334193106534532),(486,972894627769155717),(487,986377388634980484),(488,12987070831177568526361),(489,1013431426489106595),(491,6641516997551970091060),(492,1715941284936245342),(495,123153356161076),(498,314474552489432276835808804896),(499,9408843898519966613556),(501,6678405983748827086872),(502,1085493419378909320),(504,9445872508952140120269),(509,314474552489432272435614580767),(510,309521583664725558138837106708),(511,12986944727638753320991),(512,1139534415481471191),(513,309519165702405850142901272593),(514,100616857993375),(515,9335047910074916995096),(516,118761685827679),(518,8892303535409879916697),(521,124828343131208805505704039),(523,1148550411634614494),(525,123314603042287727034376258),(531,314474553079750605192651513876),(532,8228234263402434166814),(536,139100301369396),(537,1720444884026662943),(542,314474553079768622890031177759),(545,98966248063028),(548,8228216242956611608628),(552,29319845722928921511911455),(553,103367511432038939214929939),(560,8322482228),(563,139100300935193),(566,9408924968811891458255),(567,1139531114328358964),(570,9335047913926496256052),(571,292183169117072673797705031702),(573,9335169517714511872120),(574,465525886210969631695190647876940898877516),(576,14020088505352013185053),(577,98967321239604),(582,122060287959175),(596,12987070831177568550941),(615,12080840825),(616,139100301885492),(618,119311441494137),(619,8191336272207493562530),(623,14020088513048997437500),(624,132506520756388),(629,933445177517486532621052477519),(632,17046683732),(634,9150287705672744869909),(635,1121489226619396249),(637,968391028141875336),(639,106390084249003342497947680),(640,139103120556084),(645,628948804112653380494432280628),(647,136354475016245),(653,299617156656100325165124681760),(661,14093884496543895789647),(665,7748194942241508022844499318915116),(666,4259615217133407037068699517697311712884391967),(668,8486358058452586397830),(670,120411020517535),(673,819740898182479925),(678,7708197100478707265419444872773700),(679,8301854581220480303134),(688,9445881516150925041883),(689,21460351885657318893985796),(691,1376377),(696,136354475606112),(712,38388006967746293205024816),(714,64382974550754518654287924),(717,14093884498193834369086),(718,6863013048721104756898),(720,4237311747681713644864211030480935110752698406),(721,761195758737367173),(724,6678505071188846551193),(728,70126110225840185325715588),(731,7261909810680282510471119617310798),(734,886422498856803787927416791110),(736,886400735609443500039659511887),(737,118758598508697),(738,26296055177628833498177540),(740,6752301057431852613767),(742,574469467897403976686154186768),(743,8781695141206178586793),(744,631425591512805177070152302751),(755,7896021699202881994838),(756,106390084249006641569767455),(758,14093884498193632993367),(768,111225344855152483302244369),(776,21104030009139818081447655068085469228),(777,7181353014),(779,16175145185),(780,16710983780),(782,51082871952001188873076752),(783,3671482606295977325805707260035160),(785,1040432130579267720),(791,106390158035981836896362576),(792,309514329740854973941332312084),(793,117109331009684),(794,48665057206258985411313694),(795,1085493417432424617),(797,106390084249001693230137369),(799,8265114208863322374174),(800,123705796796551),(801,14093884491596093382687),(806,125356540371044),(807,8892344073304956895284),(810,2454463750047115234822846666768401),(812,132505782591621),(813,85771571437601),(814,15503646841),(815,1080995317645164718),(816,1144046262788145326),(817,1144045712428351662),(820,106389641527147773028466705),(830,1085491218409136281),(832,1499311),(834,434217),(835,140754200305833),(837,4686035992510107738141),(838,5192928280801204129447879286063238),(841,896316942033502340),(842,1711436585126076507),(843,136903627686041),(846,574473699433006102560051069064),(847,63140865368410444705342629295335899156),(848,9482761492950243082463),(849,981902929958592674),(850,15790962431127678763058),(861,115459057173089500084756532),(865,136353804632183),(875,2576168111189302633407583976308806),(881,15503990967),(882,860288145685758111),(884,15100797081),(886,1711436586065633325),(888,123709487833241),(892,140204444491945),(898,1589840494832894014),(899,115460385735011465050447982),(900,54407417838835188703658039),(903,9445818463007429894320),(905,1085464278830751877),(908,6752319071829154103348),(909,1157562001888608368),(915,8486529194685113376822),(916,7822230203911763632180),(919,106389641527147773028409361),(921,140204444491991),(923,1751936540138848260),(924,106389936675054051691593757),(925,138548666662967),(926,2535603287145963963700644466130973),(928,69294061698994426101511834217891659794),(929,1823994134176776196),(930,1842008532686258180),(931,139104932864169),(932,126035128795223068785541180),(933,314474553079800153585719427120),(934,16712081633),(935,13134590746619634556996),(937,7748727257969816292311925057536079),(938,100067638968372),(939,1121528813467279513),(940,76775681921134051743604901),(941,3350799),(942,140754199847065),(943,7261652348774667611242077862289446),(944,140202833797273),(945,9482761497890326970464),(946,631406548532790262012252012680),(947,13134644792563942072388),(948,3252503),(951,38388006967746293205008422),(952,139102583685172),(953,67797767502730360792979215978949263392),(955,111225787599531549473415216),(956,77078171409717878841925719),(957,111225787599531549271654441),(958,3547421),(959,1121520017173307590),(960,136905372737689),(961,1144031961217425494),(962,3547423),(964,3252517),(965,3996087805782187689655381239529492),(966,140204444623001),(967,1040432131316547624),(969,136349643374645),(970,4686036006804967432262),(971,136351656640565),(972,1783483730447679532),(974,1842030525603495980),(975,309054892208587514135781786254548807814840141776257090),(978,14942340130748496445506),(979,15385134061506068627506),(980,15938536383717355175986),(982,140754200355032),(983,810732054760554512),(984,136903425425449),(985,140202162569375),(986,118208842637460),(991,3547457),(992,3187015),(994,572010482547023901),(995,1121528813870391449),(996,98967321780276),(997,68010084050982934709862452),(998,1843368),(999,3318087),(1000,131951596798005),(1001,572025878662783007),(1002,3318097),(1003,14610298737421724516418),(1004,12986944727638820446239),(1006,14899929241),(1008,125356540198965),(1009,1026900988382969956),(1011,16644489257),(1012,108203214782563847118823462),(1014,684627416702812213),(1016,9187239744466094071956),(1019,972895726811005060),(1022,824257696311443486),(1023,208915598762037),(1024,136904097587353),(1025,954843394345042004),(1030,1153058409375604889),(1033,13208413748962578186278),(1034,14130642861308592717904),(1035,3449189),(1036,100067638714420),(1041,3449191),(1043,1134987379439861884),(1044,309520978943570343190795354144),(1047,1143994578694602878),(1048,1080944183911415920),(1049,15101255887),(1053,3481969),(1054,118757994471557),(1056,15237560108916392214578),(1057,963850593599782998),(1059,1035908187637710950),(1060,684627416702812184),(1068,1008886589873487968),(1069,810728206269186100),(1070,657604719426961424),(1072,1720444885033213983),(1078,314473646385435442613838397520),(1079,37783101318059662709923844),(1087,725163654659670032),(1088,13208413752811003355174),(1092,1117012568181407864),(1108,1121523315238346888),(1116,14093884498193834369118),(1123,100066161762334),(1127,972864941223780488),(1139,711649014467035166),(1140,1148518522373439518),(1144,703187724824897537175839735820),(1151,118208842694809),(1156,13208440776058035019846),(1157,972864940955279495),(1158,14905478176593219559468),(1160,103366404595866019574505497),(1161,15975623494759893843988),(1163,314474552895283167754157989920),(1164,12215287929),(1165,38388006895682650913603639),(1171,2048751176628746425861783922286597),(1177,8855473082259450224692),(1179,139650191056927),(1180,114860497212358231730036813),(1182,70126110225840184721842312),(1191,1121527164670107745),(1197,12282355871),(1203,8855464076159304409142),(1210,1819524075560099884),(1215,1491011),(1223,1148541062563495966),(1231,98966516506685),(1233,77380144799411771899838671),(1234,2576175540340953888138649257287712),(1235,17114259628),(1236,86871083065377),(1238,1008875592206434334),(1242,1071984270166646953),(1284,1148549858656649246),(1289,72539681652918763341316112),(1303,86871619936289),(1304,103366958043227526810714191),(1305,1008923978503233625),(1306,38388006850629059836379167),(1308,14093884498194169839678),(1309,103367511432038939215175702),(1310,6383316631413488566420),(1315,3416421),(1316,279807698323500494243930701892),(1317,12618009843414641926169),(1319,3383639),(1320,3416445),(1321,309517654397557393561750044704),(1328,11806488197315359408159),(1329,3383679),(1330,3137917),(1331,14056991008397483294782),(1332,314474553264204533479919493149),(1333,12282044551),(1334,1144045712428294318),(1335,3121521),(1336,309521886228302930912586989648),(1337,136901278269492),(1339,12147720312),(1340,1013428674085724296),(1341,108203214782563847118823494),(1342,977380083239649332),(1343,119307280253012),(1344,119305065365528),(1345,119307280253024),(1346,119305065463832),(1347,977380085454241844),(1348,3137913),(1350,309519165702405850142901403680),(1352,13023824702788266934294),(1355,1148557009912398040),(1359,7969961812729128796212),(1362,140200014823583),(1363,140754200232105),(1364,17114259615),(1365,3416405),(1366,2892117),(1368,1121489226686472340),(1369,1044962120432017577),(1370,1044962121572868265),(1371,5608269612852319682584),(1372,3514721),(1374,716155912091779096),(1375,15503917271),(1376,3449173),(1378,136904298913951),(1383,140202833805527),(1386,534850247008262335703626612870),(1387,1135007172124975158),(1388,689132662241525788),(1390,977380085454536756),(1391,990910679573176468),(1393,8892375602349766549640),(1395,2576175540341064627155385100779568),(1396,3023207),(1397,16711122996),(1398,9150274193224595308596),(1400,16979525716),(1402,16979230772),(1404,262470492037476332793191841836),(1406,12282306695),(1407,968383332164452484),(1408,631407152995754114171500994708),(1409,14497276039),(1411,104465886945415),(1412,1135033560404377661),(1414,7969709598505209856136),(1415,1044953874564694152),(1416,105015844151461),(1417,1116972980930379896),(1418,108203546823956623799140390),(1419,9445872508950931939516),(1421,119307280253014),(1424,29319661241973535297241117),(1425,8855464059666629992472),(1427,1148522920622260386),(1428,240186967125702113058630115348),(1429,3514709),(1432,3449209),(1434,126035128817741066922393660),(1435,3383655),(1437,77380587521269540660576461),(1438,77380661308242536426627225),(1440,981897982155882520),(1441,77380144857964063808397509),(1443,15503646889),(1453,14020088508101866258492),(1457,972878135564640391),(1459,136901277941812),(1460,118757524570133),(1461,116560447045685),(1463,972865490979594373),(1464,9297978755151536250903),(1467,3449175),(1469,123705796796564),(1473,309521885637935054162676383776),(1474,309521885637926044763861516320),(1475,113260906135695),(1476,12618144956902162473030),(1480,2576168112700238546999185020272672),(1481,106389051204313617334009887),(1485,136904230830121),(1486,2393564522011669832017055712854048),(1487,12215287833),(1489,633901471333153050184327495884),(1490,314466089824209518745889587232),(1491,16711598105),(1493,3121493),(1494,940937193163656650380506791956),(1496,119688268305299409180672066),(1498,98967321215001),(1499,14093884491596093440062),(1500,19608222563471558921442954922405707798),(1503,851279847053607069),(1504,1711436584052219964),(1505,2292179711696774801765023678332960),(1506,14093884491596093464607),(1507,114854631251345926030852133),(1508,99516473909395),(1510,123157517115488),(1511,1499199),(1512,1148548761561579679),(1514,6715317457704702353462),(1516,1711436586065690677),(1518,14497275999),(1519,62870636653085369849487502),(1521,72845455256526777146785932),(1523,87421711712403),(1524,1148548761762881695),(1525,16711483516),(1527,117659019165749),(1528,9371806272641328906387),(1531,14093884496544566927454),(1532,139650191573045),(1533,138550679928885),(1534,136901412487221),(1536,972864941223780500),(1538,131953610063925),(1539,2150128559605231334346751075393563),(1540,92919471218836),(1541,314470926191642825358326612016),(1543,3137895),(1544,139650795937950),(1545,66497856833787026402869393),(1546,1121500771960406068),(1548,3121509),(1549,1013430327178879174),(1550,98966248038452),(1551,292182262422707962826025254932),(1553,13356163207),(1554,16711868551),(1555,115154538236340215728357417),(1556,314470321470415540720478142508),(1557,1035946675980918952),(1558,972869339471618183),(1559,106389936675054052161806368),(1562,140200014872738),(1565,309521885785468468857410125844),(1569,136354877857879),(1570,14020088513050473963580),(1571,14094316880042885357686),(1573,1499175),(1576,1724945185656078424),(1577,87971199090833),(1578,972891882009985093),(1579,56497220306621171344277607955120693330),(1580,38388007003775639510253630),(1581,1013428124397019272),(1582,8855473099851636269140),(1585,1013431976379072665),(1586,12281438247),(1587,15503646855),(1589,62870636594538024132477063),(1591,1144019321397559454),(1593,4686035995259021262879),(1594,2576175540340474259280834415018016),(1596,14020088513048594579485),(1599,1711437685778513980),(1600,1499299),(1602,1117018059497611305),(1603,102763306749625409194074141),(1608,108202698242201285109932073),(1609,9150589481488032718968),(1610,7261716721353888740840251425882213),(1613,614081130122138649675026276472),(1614,9445818456959444811989),(1616,106389641527145573804253216),(1618,85839230736736790065160218),(1621,14020097521898996146236),(1622,940910600596194861120471334972),(1623,1032479775865302696979031826468),(1624,118761685901471),(1625,208915598639163),(1627,277330608654923736974124138512),(1628,127008492945623),(1631,262462330902642123870004674578),(1634,13134568226422474448964),(1635,37783433305411993647448093),(1637,1720444884563615838),(1639,9445881505702342918306),(1640,12147720276),(1641,130857454854359),(1642,140203907670231),(1645,8892375587506359509128),(1646,299617156656127351710691147814),(1648,8560113501852780404871),(1649,77078319276465475716628670),(1654,1878070871991222332),(1655,981897982156111924),(1657,972877036053012627),(1658,309519165813126866775161995317),(1660,123705729687688),(1661,1117025213370474616),(1663,1148554810352263390),(1666,122408425186410819356295234),(1667,215421516141055859897210675204),(1668,702630814726471708),(1670,123706400825497),(1672,9297978721614351212598),(1673,8560262142083711697029),(1674,1044953874766020741),(1676,70126110225840184721735812),(1677,70126110225840185393381574),(1679,240188780772721990180549165076),(1680,9445881515601102094542),(1681,127006345191593),(1683,14093884498194169970782),(1684,1711436586065559597),(1685,2393564522011669832017055712542742),(1686,102763306749625409193877529),(1692,20771662148108893223880573245081559072),(1693,108203214755541699263078479),(1694,1148538315999994054),(1696,140203907670214),(1700,12987052816779059044381),(1705,940945655644529074519124279397),(1706,20771580998661322183954002371116531734),(1707,1148554810352271576),(1708,972877036053012613),(1710,1148550411701772486),(1712,126037785274990669888921660),(1713,314474553264218049226603929629),(1714,1589837196834963544),(1715,309514329740872988889463619616),(1716,309514329740854972839673200669),(1718,13134590746619634556964),(1724,76170738896019683243917379),(1725,8560081978854747472005),(1727,118757994471464),(1729,15100805273),(1730,1148541614467629209),(1731,1376309),(1732,1711437685778513949),(1734,140204444623079),(1737,14497276111),(1738,761195758468890769),(1741,1135026966690889852),(1743,1720444885033271351),(1747,262463237744553761983627837444),(1749,99516138332307),(1750,13872496543862593724504),(1752,8560262142083242205337),(1753,972895729294246041),(1755,1121528813467664553),(1756,1711436585126035509),(1759,2393564521407059343750802237030431),(1760,123706400776340),(1764,8892375602351109079176),(1767,118757994471559),(1769,8560104494653659881605),(1770,8560257638483614703761),(1771,9150292209824074612856),(1772,2535563670948496279326199804018734),(1774,6235715655576511996049),(1775,1711436585126027349),(1777,1693419987324952664),(1778,12215058553),(1779,138550679928953),(1781,123615801299341883471872004),(1782,1819512527668027438),(1783,1085491218543354009),(1786,1013409433303359641),(1788,9297983264799954337916),(1789,77380587570808034231074973),(1791,684627416702812281),(1799,108207678930658481849278534),(1800,981897982155915292)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751072 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1afc19081e919b9 0x11bc0de86a28093 0xa5c02481cd12da 0x25bc218890f0c16) (w 0xe5c4b883870d5e 0x1dc40d78977000e 0x13443738a7312f2 0x1f346f784ce800f)) (q (w 0x25b40d78977000e 0x1263738a7312f2 0x1ce426c8dfb1191 0x1b4c42a8ab90ae6) (w 0x99432b89710d7e 0x10c4487868f07e2 0x25dc31c84370e3a 0x1ac44b4849f035e))) (q (q (w 0x1b9c53989790092 0x25e30585668123 0xf9c47581910122 0x25f4280851d0ab6) (w 0x1b9c53989790ee2 0x24602481af12ee 0x352426784b50811 0x110c25a8db08153)) (q (w 0x1dc421b84d10c16 0x1c0d789770dce 0x182c26a8d1a81db 0x1c0d789770ee2) (w 0x29cc4bc86af08aa 0x29cc4bc85670dce 0x5220a1caf50dce 0x67c57a849f1aca)))) (q (q (q (w 0x50c20c8445110a 0x1c0d789770862 0x25e43b880490d7a 0x2a20a1c6e714e6) (w 0x127c36988551572 0x11d428189691192 0x1af400384310ee2 0x1b9c53989790122)) (q (w 0x50c0768cef0092 0x1e04880ed19de 0x119c45284b51b25 0x2f2003c0070ee2) (w 0x1542c7404980be 0x147c1b140558b26 0x112c0c5405f8896 0x1f4167409189ca))) (q (q (w 0x1f40df8c2b0da2 0x19ca054c13d0956 0x2b6458640ed95d2 0x40c34941439192) (w 0x246424584fb026a 0x4f405484ab121e 0xd4c2ea8a7a8153 0x2a460e41498d8a)) (q (w 0x33ba0b2c6ab12f2 0xbd46ec418b8a0a 0x1b6c3808d2704b6 0x6be19d88ea833f) (w 0x6f629f854519dd 0x7365db8c6506e9 0x1cf20c5c4f90315 0x19820f9c6db09da))))) (q (q (q (q (w 0xfb428c425984de 0xf041e5836108da 0x99622083b9073a 0x21e0438c0f1211) (w 0x10941c787c10fbd 0x1d2c02683f7050e 0xd4c2dc814910da 0x165c36286470baa)) (q (w 0x271a026c6210db6 0x91c0bd41499b5a 0x85e10b817b85f2 0x37020a4c6bf0291) (w 0xadc3c1426f8212 0xbd60cd8cc6859f 0x20c212cc2590b95 0x159c45e405980b2))) (q (q (w 0xc860c488c2863f 0xcf6456805d115d 0xcfe447818d11ed 0x25aa1b1c7cb12f1) (w 0xdd64b4897900c6 0xe3e4e8805d13c5 0xf221d1c0bf0371 0x1ca1d2c0f50206)) (q (w 0x131c09b4073897e 0x1a9c13143f1835a 0xb3e36882ce84c7 0x114a1fac5531001) (w 0x7ac1b143f78d9e 0x102636585c086c7 0x332212c5e10da5 0xfbc0b340cd834e)))) (q (q (q (w 0x69e1e0820e82cf 0x972107c4930c61 0x182c195425d8d8a 0x48e24981228657) (w 0x5020c1c183057d 0x332c0cf41418bfe 0x1f426283b8833f 0x174c207840b057f)) (q (w 0x1adc13a43ef80c6 0x173c1f784cf0863 0xbbc3e680630ba6 0x229a1f7c40f082a) (w 0x18c2e983ef057e 0x103c16c82ef0f9a 0x6cc6c143ef8816 0x1744bd868b1192))) (q (q (w 0x10d41bd83ba8817 0x25f42a0826d19de 0x1f42e988eb0816 0xb8c1f78d0d098a) (w 0xe7220ac0630f9a 0x110e03e8d19168e 0x110c00884351a25 0x1f42a08afd0d6e)) (q (w 0x2e8c1604443898a 0x7ec2bf857d0cc6 0x174c6e98d5903ea 0xeea227c4c50f9a) (w 0x113c1c28d830afa 0x13143e6807d0ba6 0x110c2b483c50d6e 0xfbc2e98d0d082a)))))) (q (q (q (q (q (w 0x1154031805d0f9a 0x1d243f9441588e2 0xeec1c3836f08f2 0x150412a8435161e) (w 0x1ba44768c73132e 0x37d456b88cb09e6 0x131420a899512c6 0x112c02e86c100fa)) (q (w 0x18c3e685d3092a 0xfbc28e82e305b2 0x18c5a3843087df 0xfbc6f284cf0f9a) (w 0x2d1c13a43ef85de 0x259c20b8726882b 0x23b434589970d6e 0x258c6fa86e91196))) (q (q (w 0xfbc17182d9132a 0xfbe031805d0f9a 0x105e47d85d711f1 0x10c650785d71405) (w 0x3640e88afd04c9 0x37bc1c384170862 0x2d1c11482c11bea 0x174c24a844b0d82)) (q (w 0x3434262807d05c6 0x18c02e87cd07de 0x5044be40d988e2 0x102c5a3807d064e) (w 0x343406c86b711d6 0x1f3400782e307de 0x1adc26740d980c6 0xbbc06c8de5082a)))) (q (q (q (w 0x158206cc7cd00c6 0x8b469342658e4a 0xfbe5a18ba2845b 0x2cf2205c01100b1) (w 0x44469544158e4a 0xb3468341118342 0x201c55584630052 0x112c11f8d1f1a56)) (q (w 0xca21ac4e50926 0xce113822b0cbe 0x1f72115c6db02bd 0x1cb412c44438ab6) (w 0x2a9c0fd8d230e46 0x2d1c5fd42598986 0x114e4af844f95d6 0x7a419480950ec5))) (q (q (w 0x25616482c70db2 0x1cea043c0870ec5 0x2544ca8087101a 0x14744828453141e) (w 0x12245628a2d070e 0x15ac25787330916 0x257c30686a91406 0x17543b18686810f)) (q (w 0x16c41ce40958ad6 0xeec137800908a7 0x37042c481b3127a 0x1b6445f822100fa) (w 0x2540058491092e 0x1b4453b8a1b0b5a 0x1aac4e986a91406 0x21c4f2895f0c1a))))) (q (q (q (q (w 0x21c2278a0e810f 0x1a8a043c12712be 0x12d465c4015802a 0x9be03a8d7a812b) (w 0x113e04380d91451 0x25ea233c65d1451 0x119c21882e30d6e 0x28a46f38a2900c6)) (q (w 0x238c0c389048863 0x119e5f58430830f 0x1b3c1c6811b1771 0x11be32b894e88db) (w 0x119c50d84930015 0x2fea005c44f13ea 0x283c4a7870b1a46 0x1cc43548a030baa))) (q (q (w 0x174c332844f13ea 0x10c4233800b02b2 0x6c40d581868017 0x113c4fa84930896) (w 0x3c413488e282b3 0x61e22789f501aa 0x22fc23382210861 0x10c43c688be88eb)) (q (w 0x2dc2005c00b144a 0x238c0d280fb1bf2 0x4d406a818704d2 0x119c45f844f13ea) (w 0x5ac04c8dec830f 0x24145e787a50046 0x238c2bb81a5083a 0x138c4ca8785100a)))) (q (q (q (w 0x1fec52784db09ce 0x61c51d8d2b059a 0x1f426481591132 0x2c51686c70a4e) (w 0x112c4dd8a1b08ea 0x10c422789f50926 0x22fa005c8bf08ce 0x2c218846704ae)) (q (w 0x2e2188aeb05c2 0x1a4a04cc3971ba9 0x209a0acc10101e6 0x5ae25a80f31606) (w 0x274c00587b513c9 0x4040b541878d72 0x1ae44e9800b13ca 0x12d46e7416b830e))) (q (q (w 0x5ac2b38a76830f 0x373c1d2813882d7 0x4f609e896884af 0x147c1df841b09fd) (w 0x9b2134c7730a4a 0x1b0436984cf0d6a 0x2b6409a426d92d6 0x1f4003897b09da)) (q (w 0x1f6447443a5928a 0x258c13688551572 0x11c44b483a505b2 0x110420a426d8932) (w 0x25ac176826c882b 0x25b409e89690152 0x1f2220aca87082a 0x83209ec13d00fa))))))) (q (q (q (q (q (q (w 0x2944523862d0476 0x25a4054896a841b 0x129424f8499114a 0x108c0c785788477) (w 0x25c41938de2831f 0xde433e87cc883b 0x25ac67780d912d2 0x25e42a385410a96)) (q (w 0xfb21bcc96d03d6 0x1f3209ec969027a 0x1bcc310896f06fe 0x1f412b43ed92da) (w 0x25a4487818b0ace 0x154392897705ca 0x25b40f5897906c6 0x4d407a871880ab))) (q (q (w 0x2464267807d0702 0x327212bc4b90ace 0x2b743d643638e4a 0x10c63688209074e) (w 0x13943bd8a6f02bd 0x1aac4a789690c8a 0x1f344b68a730bee 0x25c434c82850412)) (q (w 0x2ae43ec444f8b2e 0x25ac475883f0926 0x13940df8aa90ef6 0x1aac4a789690c8a) (w 0x199421887310bee 0x1f344b68a730dce 0x258c10483a7050a 0xa6c3f4443185aa)))) (q (q (q (w 0x72c10583710d22 0x331434a815f1966 0x291c5288caf166e 0x18842f18837106a) (w 0x301c652429b89ca 0x25ac22188eb026a 0xecc1c385bb0d96 0x33140e5820b06de)) (q (w 0x1df459b88171ada 0x1bcc435885f10ca 0x9ec464899f0336 0x107c44287af12fa) (w 0x191c32586490832 0xa6c3bd867b0c02 0x178c4b2897309ca 0x1f344b68a730c42))) (q (q (w 0x10c44b8844f050a 0xa6e10483a70992 0x205c1c38c551989 0x13b43798865184e) (w 0x1ebc13d88c9133e 0x19ec3008419110a 0x25b453986210bc6 0x1b2c26482850f9a)) (q (w 0xa6c4b480a912d6 0x10c44b88209074e 0x9a42398bc284f7 0x2be43ce835d083e) (w 0x2e2134ccb30de6 0x192c13484d909da 0x82c1b787e90b76 0x331434a84090396))))) (q (q (q (q (w 0x294459b8ab91ada 0x20dc41a883f148e 0x2a44b586cb04f6 0x25944b9829b12d2) (w 0x25b453986210bc6 0x8241d382850f9a 0x2e62188971089e 0x2e40e5c2ed12f1)) (q (w 0x82e2f488ea8173 0x25a2134c1a10c75 0x1c5213dc4e502ca 0x104412c429b8e42) (w 0x174c0fd8ab30b96 0x10462ea838a84b3 0x2514010825912e2 0x2e7c3558969024e))) (q (q (w 0x7ae0f588a512e6 0x7ac4bb872d0d0d 0x5b43e641eb8f9a 0x9660f5896b02db) (w 0x26d2218c6870f99 0xf54026444f8bf2 0x306c3bf8cef0a3a 0x1aa44b78795070e)) (q (w 0x29cc257856b1066 0x25dc285897112fa 0x1c8c0f5896b04b2 0x10642e6404d8862) (w 0x894103821c83d7 0xe641be81e7048a 0x22a41dc83bb0d3a 0x344a103c60d00fa)))) (q (q (q (w 0x1e5454f425980ea 0xe5c4b88a73070e 0x81c0dd437d8916 0x2be2103c6a9057a) (w 0x1a540f683130a5a 0x2cdc2018bc31966 0x20dc41a84e514a2 0x1754355860112d2)) (q (w 0x25cc1cb89710b2e 0x68c539862112ca 0xccc143804d12da 0x2c3c03e81ba8863) (w 0x18341be88eb0862 0x10641ea86a912de 0x6ee1038439110a 0x25f40b287290879))) (q (q (w 0x25b4539851d07ce 0xdf44758489009a 0x6ee354896f0376 0x128445280f10f69) (w 0x23ac38481911722 0x1394244853d0a3a 0x1b6c0b2833512d2 0x243c35181d912fa)) (q (w 0x25dc539804d12da 0x1b341cc885b0376 0x2292103c39712e2 0x21dc55c84f707a2) (w 0x14740da87010e12 0xcd44b4848909ca 0x25b44be86db02ca 0x25c43668a73009a)))))) (q (q (q (q (q (w 0x25dc0ec8207072e 0x23aa103c48b0376 0x68c24283fb0892 0x2c3c20c8445110a) (w 0x5944b484e51a2a 0xdf6026896d14e6 0x128445280fb0f69 0x1b6c28e87091722)) (q (w 0x25a427283350d92 0x1344b68a7302ca 0x9621e8c2070912 0x10a212cc0110cb2) (w 0x9641e880b70322 0x1344b6837d0726 0x1d40dd89770c1a 0x7644be40b7840e))) (q (q (w 0x2de0dd8977016e 0x6ee0c8852f1721 0x229447585a31191 0x25b40d081910336) (w 0x9ec5394207809a 0x6ea12cc04d12da 0x1b145c841bb8676 0x12244b883290a3a)) (q (w 0x1344b68abf058e 0x9ee53986db04b2 0xf43988683043d 0x2c3c24283b707ce) (w 0x13453986e71a2a 0x16721bec0750c1a 0xcc145821d04de 0x794442806f07ce)))) (q (q (q (w 0x7644bb86210baa 0xdf41c9827b12fa 0x1d45538ab512e2 0x25b4539890f0c1a) (w 0x1aa44b78207009a 0xce12c80b712c6 0xe4386832b0e61 0x22943da87dd058e)) (q (w 0x2a9c35589690942 0x1b9c01980b712c6 0xce026896d14e6 0x30a43cc844d0e81) (w 0x34a458a862b0ca6 0x29444118cb30dd6 0x1b14380887110e6 0xca4386897d0db6))) (q (q (w 0xe1c16381e90a3a 0x31c24582c90912 0x2c0c4b8885b0b2e 0x1aac4b78969156a) (w 0x2dc4b186a9154e 0x29cc4b289730c1a 0x120c019c03304b2 0xcc34b83a680df)) (q (w 0x31e01983a6816f 0x36340378c2b12c5 0x1aa44b780b912ee 0x56a037c033128a) (w 0x514078815d07e6 0x267c0d28b6f10b6 0x258a0a2ca7305fe 0x32442dd8a3918ca))))) (q (q (q (q (w 0x31fc42f8b3714c6 0x165c2ec8399028a 0xcc4a282590d8a 0x25f405b83870a3a) (w 0x1340da80c714e6 0x18ac61440c780de 0x32cc69486eb14f6 0x21c44398a511046)) (q (w 0x132c475833b1472 0x176406386a30892 0x243c1cb89710d8a 0xcc4a2825912ca) (w 0x1b6c05b83870a3a 0xce539806f12fa 0x1be1cc807915a9 0x121a019c0330715))) (q (q (w 0xcc244406f80de 0xf041e585148067 0x9a439781ea80f3 0xdbc019896b0936) (w 0x139417589450c1a 0x25b453986ab12d2 0x2c1c0f740b7809a 0x23ac4b1834b02ee)) (q (w 0x2e94525891112fa 0x126c0d083b7070e 0xbac4a2860d06de 0x1344b68a7309ca) (w 0x25ac35589690896 0x113a063ca4f0066 0x175433b89710c8a 0xa1c354896f0c42)))) (q (q (q (w 0x1ec4428b9f0846 0x2014405883b018e 0x29cc026896d016e 0x25ac35589690042) (w 0x25cc17589450066 0x1b6c2938d38816f 0x764354897d12de 0x29cc272849b0342)) (q (w 0x25a4010804d12da 0x2514019896b0d56 0x2dc4bb897305d6 0x1cc43858c14816f) (w 0xaf4553844f03f6 0x1754010817c818f 0x31c5cf414592e6 0x484373814512e2))) (q (q (w 0x29cc4bb82eb128a 0xe2c026803312d6 0x118c556823e828b 0x25f4272844b0a4e) (w 0x29cc35581d912d2 0x1344b6849b0342 0x51405b803312d6 0x24f43f840b7976a)) (q (w 0x6ec1c388c911d6 0x1b1c293835505ea 0x139405b88a50db6 0x25ac4b4849314e6) (w 0x1834026896d0066 0x91401c81e6828b 0x24f4016821d0436 0x108c442402d8c1a)))))))) (q (q (q (q (q (q (q (w 0x267c0bf81ab14a6 0x23ac01687f11562 0x25c4063896308a2 0x1e344bb86210baa) (w 0x1b9c2cc814512fa 0x25b42498a7309ca 0x2dc452844b009a 0x25a4019896b0042)) (q (w 0xe2a063c38b12e6 0x22943c689770172 0xdcc2b140b9816e 0x2ddc23184651476) (w 0x124c22583551556 0x25a4438887309ca 0x1b1c05b86ab0d76 0x25ac026896d0a4e))) (q (q (w 0x2e44be8a730066 0x1aac06341458716 0x22940a2894500fa 0x2a443ec4145816e) (w 0x1f4063415b8a52 0xf944be80b9128a 0x2294019896b0d56 0x13b418a819b016e)) (q (w 0x1344b68a73028a 0x2dc2498b66816f 0x1344b6803312d6 0xd542d789a48067) (w 0x258a05bc6cb0a4e 0x112c27281110ffa 0x68405b86cb0122 0xbac4a280210922)))) (q (q (q (w 0x25b453984c9114a 0x25ac3688a7d009a 0x2e64b980330966 0x119433b80e11219) (w 0x202c1898aab1076 0x189c6508a53100e 0x31e0d084e5083e 0xc4c1a8825f15f1)) (q (w 0x19b4338809f0de6 0x201c43482690e5e 0x1d6c3f78aab1656 0x139406383bf00be) (w 0x17a04fc51f0896 0x2e14432841f1582 0x27c36f83051966 0x2440d084e50baa))) (q (q (w 0xb7414d405f8d96 0x147402f8977013f 0xe242d985af0172 0x2444758965071a) (w 0x8405b897d0d96 0x6844b982eb128a 0x12cc4b584c9114a 0x25b4019849114fa)) (q (w 0x17e53986d1009a 0x25f4048809f11d5 0xbac4a28021016e 0x17c5ce851d12e6) (w 0x132445281a10896 0x12cc4b586cb0922 0xcc3688a7d09ca 0x136026896d14e6))))) (q (q (q (q (w 0x84026841112ed 0x132445282eb128a 0x12cc4b586d114fa 0x1d52026c9730066) (w 0x1e3a02fc0330992 0x2294026897105d6 0xce02f80330992 0x2245f1404d813a)) (q (w 0x276376853280bf 0x14742a481af1471 0x27e01989790d7a 0x2e63c780330395) (w 0x25b2026c04d1149 0x14742a3855b0416 0x38611784ce818f 0x25ea088c03312f2))) (q (q (w 0x25f404f8145800e 0x19f40f1409f8a8e 0x13841bd83830eb2 0x383c1f7415d8bfa) (w 0x182c206857f070e 0x8a43e68d831bde 0x208c003815d12de 0x134258809f10e6)) (q (w 0x151c29f81bd0c9e 0x2e44b886bf0222 0x25f204fc03312f2 0xdbc0dd8637186a) (w 0x35468f846b0d36 0x1b4c2b382290f6a 0x201c4048aab1662 0x25c435f890f0bd2)))) (q (q (q (w 0xcc4bc823b0172 0x1c4bd84e50322 0x12d45ee809f12da 0x27e0198979099e) (w 0x22944be807d0281 0x25140c88091016e 0x2c2ef822912da 0x1dc41ba80d9092a)) (q (w 0x1afc487809f12d6 0xcc4bc80b912e2 0x12d4037409f88aa 0x13940c78885099e) (w 0x232422a8375121e 0x2ae4193897705ca 0x25e405c841d10aa 0x25b2037c09f0066))) (q (q (w 0x2ae4063806f01c2 0x11541ba841d10aa 0x25e405c809f064e 0xb4c00a406f8066) (w 0x22942a38d850366 0x124424f84a312da 0x243c17288c900de 0x27c193837512ee)) (q (w 0xcc22a89790172 0x318c4b64015828a 0x2edc5e283870a3a 0x2e44b88a6304ba) (w 0xb94464406f8676 0x25b400381b312f6 0x10742b3849f11fe 0x25f4026806f1096)))))) (q (q (q (q (q (w 0x25dc1938375002a 0x25e422a80b9013e 0x127c05840158066 0xcc4bc8665083a) (w 0x176c35f85bc80df 0x24cc4b8803312f2 0x73204fc0b90cca 0x212c5318b370a3a)) (q (w 0x25c44bc85db00de 0x5447580330172 0x176c24783748163 0x25e405c897108aa) (w 0x27a058c0b10066 0x2c41c3825d0652 0x176c037884b166e 0xcc05c897112f2))) (q (q (w 0x1cd2037c01511d6 0xd2c2ad8715000e 0xdd4378806f12fa 0xcc4bc86650bb6) (w 0x23ac22a80b912e2 0x12241ba406f802a 0xdd425a803308aa 0x51204fc03308aa)) (q (w 0x8ec0d1857309ca 0x159a058c03312f2 0x31e0198979052e 0x3140b980770a71) (w 0x29402480c70182 0x2c4442843f0116 0x2ae46a488c9034a 0x25b411d86d310aa)))) (q (q (q (w 0x27c28e85490892 0x2e44b886bf06ea 0x23ac019897908aa 0x1260378977002a) (w 0x30c01b8ddd0389 0x23fc05180c5043e 0x6ac2228203052e 0x5bc244403780fa)) (q (w 0x25ac25a88ff058e 0x22140d187fd016e 0x34344b6823b006e 0x177c003894512f6) (w 0x1bc4bb80490ba6 0x2e44b8803312f2 0x25e4267801511d6 0x34342b340078066))) (q (q (w 0x560198979099e 0x8ec2f68a890839 0xde499803312f2 0x20ec6a981790b29) (w 0x21c443a856714a2 0x23ac1778643114a 0x24cc01b896d002a 0x25ac4b88977064e)) (q (w 0x5943b8897b0db6 0x56019897912d2 0x216c670804503cd 0x182c6f7837f01ea) (w 0x25e42b38dc100e6 0x1c4b480b90066 0x25e437b84cf0882 0x1c05c80150066))))) (q (q (q (q (w 0x50c5b783d6802b 0x23240d28969097e 0x18cc2b3403781f2 0xbd456c803312f2) (w 0x8ec1778527114a 0x1dc44bd86db12d6 0x25e4003896902ca 0x544b640458066)) (q (w 0xbb41d24015808a 0x25a401b88c8808b 0x25dc193828e806f 0x2e420a803312f2) (w 0x25a4054877112f6 0x25f44758037000e 0xde4528007002a 0x215455c80450fb1))) (q (q (w 0x25e411d86bf0da6 0x25a4054896b0066 0x1142ef826c808b 0x2a44b58037150e) (w 0x25c40198979114a 0x25f400389690172 0x25e44b682ef002a 0x25c1b040378066)) (q (w 0x25a409e83630316 0xda022c03312f2 0x25e4003896904ae 0x19143bb40498066) (w 0xca41bf871712de 0x20ec143835f0ace 0x21ac43388850f7e 0xfb40bf8587036e)))) (q (q (q (w 0x152c464899f00aa 0x12426c818b0a0e 0x25c44bb832702f2 0x15ac00a897d0172) (w 0x2a43b8897b006e 0xcc4bc800712d2 0x1241bc80448093 0x1c4b480a90ee2)) (q (w 0xdc2b5801512fa 0xf6c3754007809a 0x206200ac4e90ade 0x1e0198979000e) (w 0x274a019c3cb1a41 0x1cac59d403789ce 0x1263a9847c808b 0x1364f2800b13a5))) (q (q (w 0x1192019c5510065 0x149c107405589ca 0x96c0258da680df 0x3ac5c88317060e) (w 0xf944d28d2b01ba 0x1bc3638ba50db6 0x25e272844b0a4e 0x2dbc098806700b1)) (q (w 0x2962a88488813f 0x162054c50515bd 0x2c66ac8cf3030e 0x234205cc4b51b65) (w 0xda2060c8d301b2 0xb0a062c27d01b2 0xb4c35140c780a2 0x2a2070c4ad0916))))))) (q (q (q (q (q (q (w 0x3644e440a98972 0x14bc51c411193b6 0x5060b588be827b 0x50e27284ed11a1) (w 0x1a0a2c4e90c21 0x10c456415d9b0e 0x5be2aa827e82cb 0x27d20b9cd6911c9)) (q (w 0x1744eb4177810e 0x5f65d388a682f3 0xb840c5c6ad000d 0x6be264817c831f) (w 0x1a8424241b5968e 0xb84453875d129e 0x17e43568397000e 0x6f65a38987036a))) (q (q (w 0xffc0bf866910fd 0x2ae40168139190e 0x2194434807d1582 0x1c1708db9114e) (w 0x262431084550d5a 0x112c24984e50d52 0x26444ca81bd130a 0x1a9c5a38987036a)) (q (w 0x2e9a016cb470486 0x21842a74139968e 0x2614655885f14c6 0x1c4cb8397061e) (w 0x1aac35686f904d6 0x1a9c4ca8139114e 0x264435489890bf2 0xb60168b47036a)))) (q (q (q (w 0x4e635682df000d 0xb40aec6ad02b9 0x28ec0258214805b 0x149c3638b890bda) (w 0x6640f9404b8926 0x1a145a389508333 0x5f20dac18b130e 0x1b8c0da417d8f8e)) (q (w 0x5f601681b502fa 0x232a0dac30f0315 0x10dc12a41bd85ea 0x12cc55f41cb8856) (w 0x1d4c04e41e3930a 0x2cac5278a6310d2 0x112c24984630fca 0x1b1c29386db09ca))) (q (q (w 0xec41b78243013b 0x72c35489890b5a 0x19940f18cff132e 0x79601685f102fa) (w 0x7941c383550485 0x5f40f18cff132e 0x43c1de41e5805a 0x34ac1b989a50216)) (q (w 0x112c1aa809d0342 0x13244c188a709ca 0x1b1c2938491097a 0x293c53180488217) (w 0x346c20c862f100a 0x124c04e838706e2 0x260c272844b06aa 0x1b1c2938989131a))))) (q (q (q (q (w 0x132c1e286ab0093 0x33fc4cb810b03ca 0x1aa44c485f10b5a 0x78c0be802d0cca) (w 0x36340d3855e813b 0x5f42b5802d0d52 0x42c2378996821f 0x17c42d681cb021e)) (q (w 0xb433286a91312 0x2740f1847102fa 0x1244cb409d8d56 0x132c1e281af1b1a) (w 0x16b40f186ab013a 0xb42f886650d52 0x5745a3811f02fa 0x1263558164805b))) (q (q (w 0x1a04ec6ab0099 0xb34016410b859a 0x112c2498054805b 0x62a087c05d0016) (w 0x1ab4085402d805a 0x291c528854c8217 0xa4025415d8c42 0x298c56083f708c6)) (q (w 0x139442f8865149e 0x149c24984270896 0x5f635381768097 0x149c48d835d0869) (w 0x139436782bd12fe 0x5e60bc89c4834f 0x8aa0d7c6b9000d 0x6ea025c4e50096)))) (q (q (q (w 0x2f1c65741cb8db6 0x78e272862114a2 0x102a0f2c19b1651 0x15ca0f5c01b002e) (w 0x31e465641f38e0a 0x1ab435580070632 0x13cc4ea42038db6 0x188435580071b72)) (q (w 0x80e1018a050d5a 0xdbc1dd807d075d 0x18842bd80070e9e 0x28445028aa70d5a) (w 0x81e261860d005a 0x1f4105c2e11169 0xb8405c8ab6842b 0x103c234839d0896))) (q (q (w 0xeec1dc836f1846 0x272427980e9042a 0x1aac2bd857f000e 0x22e44c58aa70d5a) (w 0x298c5608817040e 0x824101885f10ca 0x21c35484c30c1a 0x80e01686f90a3a)) (q (w 0x1c4e78bcf14d1 0x289c36286ad0d56 0xb41018a0b1322 0x80e043851d0df2) (w 0x22e4103ca651955 0x2394356899f042b 0x80c46f88d911ae 0x147437c802d0d52)))))) (q (q (q (q (q (w 0x11a101c10b010e 0x63c26188bb068a 0x85446040478406 0x170c45a86a91166) (w 0x130c0c786870afe 0x21c28e86f9005a 0x1a9c04381b5008e 0x8d44ba40478e9a)) (q (w 0x166c6b686750f9e 0x298c40b883b0b6e 0x217c43288671a76 0x165c362822b14e2) (w 0x1754310864706a6 0xdbc52441b58db6 0x1f415f83b70832 0x7a4209885e8407))) (q (q (w 0x22cc187876f188a 0x229c35686a9000e 0x1b6c01688b50216 0x80a114c6a7010e) (w 0x18842ea8795070e 0x2762101c6470b2e 0x343447c848902d2 0x1aa403e84c3138e)) (q (w 0x21c261860d0406 0xb344c54169808e 0x8d60d982208407 0x224447d828714c1) (w 0x170c0bf81b7035a 0x13cc63f886b0f7e 0x62c187823511b2 0x21c11481691392)))) (q (q (q (w 0x130c01686ab0d4e 0x1a2c24489e082d3 0x6cc0d688df1202 0x1d5c35589cf0986) (w 0x11c1108747010e 0x11c6db88ba808f 0x13c2023c4c302d2 0x175467a416988aa)) (q (w 0x281400382298b2e 0x13cc1b786a90d5a 0x6cc2c488e50776 0xb450884c30c1a) (w 0x1d743ab8a2700fa 0x5a44ea8747010e 0x1be402388c10442 0x293c531822c808f))) (q (q (w 0x107c3cf40878d8a 0x17540af8a7110be 0x165c36286470c42 0x3b41cd415f8db6) (w 0x14ac0af84e90ada 0x17542cb86c51172 0x3b632386210db6 0xa0431281cf0699)) (q (w 0x124c272846282bf 0x205445c41698896 0x3b4532822a8443 0x29e2ae80a681db) (w 0x1a022c43b0089 0x189c52940fd81fa 0x1b140e5422d883e 0x8d66b38b9c8397))))) (q (q (q (q (w 0x8ee36e84dd1705 0x90e315842114a5 0x95670883151b35 0x95e3f7886b1759) (w 0x13cc12b877d02ad 0x75e0eb800684b3 0x1a0f0c1e1000d 0xaec0034105820a)) (q (w 0x41e083800684b7 0x1a07bc0f7000d 0x40400340f381e6 0x97635980068203) (w 0x1a12fc6b7000d 0x774003426b8572 0x9b618e800683bb 0x79a0efc1df000d))) (q (q (w 0x2efc00341e7854e 0xbe017800684df 0x1a13dcc57000d 0x3344003427d9792) (w 0xa2e6d5800684ff 0x1a147c3a1000d 0xa9c084429b99e6 0xae630f80068213)) (q (w 0x1a15dc3eb000d 0xd400342bf85ee 0xb765808006806b 0xc92172c5a9000d) (w 0x5ac00342a7854e 0x5660ac800682d7 0x1a0a0c141000d 0x179c00340b18162)))) (q (q (q (w 0x1e0f1800685ef 0x78e4e8802d1391 0xff2183c1090265 0xc7606a831789e6) (w 0xc9635e8c511a4d 0xac57c837102b9 0xae3108a511bbe 0x5761378c13057d)) (q (w 0xc9e24b844b1a59 0x8b2158c5270561 0x306434f422d89d2 0x1a6c17a432b998a) (w 0xd363268a00868b 0x1aac07a82e30f25 0x640d780e10152 0xd8617181ae8153))) (q (q (w 0xd8458983810f25 0x12b458186ab035e 0x1b6c29a43638152 0x13e441981ea86d3) (w 0xec21bac3630a0a 0x441b6836b0c2e 0x1104419801707a6 0x13e428280a906ea)) (q (w 0x2a054c4ad06c6 0xc6463c400b80ba 0x30606088e086c7 0xdd603384b50261) (w 0x191c1a98c4b0fd1 0x48402343798d8a 0x81e103859a86fb 0xdf64f1837d0f99))))))))) (q (q (q (q (q (q (q (q (w 0xe12085c10b13c5 0x1014004829302ce 0x279c3e988f512b6 0xdbc11489e103b2) (w 0x270c4f281ef09ca 0x27640c5826315fa 0x1aa430686ab00fa 0xb44ed89211636)) (q (w 0x42c4c2837d13ae 0x1a9c4f2410b93c6 0x3b627280ec82cf 0x278c0858bef0315) (w 0x67a0ecc0ab0217 0xbc418f419f802a 0xb4e25782d284c7 0x2a178c68b0015))) (q (q (w 0xc1401541a7834e 0x21c413c82810057 0xc162848b168503 0x242218fc53f1111) (w 0x18458941c18382 0xa1405d804f00da 0xeb4245406d84e6 0xe1c32280ab0d12)) (q (w 0x9d440987e900c6 0x87c0f481fb116a 0x37940eb82930432 0x2ee30588b305c6) (w 0xb2445a86470471 0x86646088bb168e 0x16ec4608ced1041 0x122445883870a8e)))) (q (q (q (w 0xff4248849f0916 0x35415d831509e6 0xb8c16481e90d7e 0x2940a6437d9bca) (w 0x1b4c4608abd0922 0x2cdc528884b18fe 0x226c27980bb1042 0x96c17f826f04a6)) (q (w 0x34c17d823103ae 0x22cc13a859706fa 0x22840d7825f115a 0x2d1c45a86bf05b2) (w 0x22fc34082c715fa 0x1b4413182e304ba 0x1c4c11840bb9bca 0x94e45082f902f6))) (q (q (w 0x127c3058dc91161 0xc5427983fd0922 0xbc06a803b0576 0x77413a825304b6) (w 0x21240d788ad04be 0x1a0412e88bf0176 0x98c5a38afd058e 0xbe6f282e30da2)) (q (w 0x22b4031825f04e9 0xb8c12f403b835e 0xbc01d88ae8177 0xb8c3688263168e) (w 0x8f4603402f9bca 0x1924325815702aa 0x1d9444e8239030a 0x35b41b888c11552))))) (q (q (q (q (w 0x188c45a832b036a 0x18c45b88a1000a 0x217c59b886b0efa 0x13cc3798865102e) (w 0x86201dc621062a 0x217c4588b37159e 0xc5c3798491093e 0x22fc310831509e6)) (q (w 0x2c8c03180ab04ba 0x98c15d80bb1166 0x22ec6f282e30da2 0x6d606a88ad005e) (w 0xb1210cc25f1645 0x205c3b34217842e 0x1bcc15c845f10ca 0x9bc44d84f30076))) (q (q (w 0x188403a821703ea 0x97412d88bf05fe 0x97c45988a103ba 0x38439a403b8d7e) (w 0xb740a683c50066 0xbec1bc88c1157a 0x97416380d3117e 0x2d1c45a803b1092)) (q (w 0x2bf40da825f1166 0x228445680630156 0x22ec16c86d104c6 0x3794171802f0432) (w 0x22c201dc2e3035e 0x1b7426f41b58f9a 0x86601d88bc842f 0x238a11ccd111305)))) (q (q (q (w 0x260a01bc143006e 0x1744f3414397aa 0x3644c2405d93aa 0x32a129c9871306) (w 0x2ac4f140cb8216 0x9d610f804e84c7 0x2c4a0efc1df009d 0xae625a81870536)) (q (w 0x37aa17cc25d02d5 0x5a400540e781ce 0x271429488f282d3 0xdf60b289d08657) (w 0x2622032c065009d 0x11c3e6437f8d6a 0x86e10d804e808f 0x18c47a84b50265))) (q (q (w 0x6bc12f88f3082e 0x342418180fd1552 0xc0e37b82bd1552 0x644181818b0431) (w 0x22f2181c17f0336 0xc0c0da43818316 0xaec16e82c6836b 0x75c2e443839136)) (q (w 0x1841628b270522 0x21ec0da838303f2 0x2aa444e8185031a 0x316c4694061801e) (w 0x234446d88d50042 0x8462d88f4836b 0x61447b88fd11e6 0x6bc17285d3036a)))))) (q (q (q (q (q (w 0x89414881d7043e 0x3c61a807702fe 0x860308aa90606 0x5fc0808071025d) (w 0x21740c688e6836b 0x87c0798c08843f 0x2bf4554817f036a 0x240a010c0610042)) (q (w 0x6d647a88f301b2 0x30b46c284bb098e 0x1a04164820500ae 0x5fc0c288f71552) (w 0x840308aa90606 0x361426380c0843f 0x4bc07e810511aa 0x8140288057185a))) (q (q (w 0x8410f86810592 0x860bf830300c2 0x624028caa91185 0x239a030c0210326) (w 0xb740fc81e101ee 0x2aa464082c9186a 0x62403087cd058e 0x6240d0898f0042)) (q (w 0x61444e40218042 0xc8444d40618326 0x624458406180c2 0x7210fca2f11ee) (w 0x230a16ec8590336 0x2352181c19b0322 0xc8618189ad030a 0x82030caa900c1)))) (q (q (q (w 0x174445743838dc6 0x101c28888ad00c6 0x21ec053815d1682 0x22c415d80e30346) (w 0x5bc0a7802d117a 0x71c175821f02fe 0xd2c10081ff154a 0x97c0308383043e)) (q (w 0x1860108b47009e 0x26a4447818d1359 0x2e1c28a83e917be 0x2c4451e807909a6) (w 0x3f40d782e5006a 0x5fc15e832104ba 0x1a045548b470dee 0x89c16382c9001e))) (q (q (w 0xd60108061134e 0x3cc00e818511cd 0x1f3401a401d8202 0x6d2010c021168e) (w 0x131c25880c1030a 0x5fc09940358976 0x1845b1801c80c3 0x222a00ec17f006a)) (q (w 0xd6446889701b2 0x1902030c44b0721 0x36417b407982fe 0x3cc14784b11626) (w 0x4bc09b83f10202 0xbdc06c8888814f 0xf243fb83cf0316 0x3cc095828f0786))))) (q (q (q (q (w 0x1f32071c00f0202 0x3040cb80351b2a 0xc4425d84c70962 0x7403c80a701c6) (w 0x3f45bd401d82fe 0xcfa00ec17f003a 0x65c46a40359352 0x1a04172865b111e)) (q (w 0x404097806b0062 0xc600e800f02fe 0x4bc5358be710b1 0x159c1ef406b81fa) (w 0x23540cb888f1b2a 0x740bf803100d6 0x275c030816a80f3 0x15c2030c9c502f2))) (q (q (w 0x12440308afd096e 0x41407982dd1216 0x65c447807901aa 0x23dc4fb806b11aa) (w 0xc400e802102fe 0x43c04387e480c3 0x234c031844b0a4e 0x236456c80d5030e)) (q (w 0x2382035c0fd18ce 0x9740b5806b0992 0x239416e890b0922 0x3f407983030cb6) (w 0xc400e802102fe 0x159c470406b8336 0x62c0d1819b0c3a 0x217203cc06100d6)))) (q (q (q (w 0x314c01a8a6b17ce 0x68c035812f00f2 0xc400e817f00c2 0x62c03b85708063) (w 0xd446a80fd025e 0xc40b181850322 0xea00ec17f003a 0x18600e803185de)) (q (w 0x1ae43d81a1111d 0x1e60ce81a31161 0x1841ef81a10701 0x741c04087803a) (w 0x62c44b40a780c2 0x38e03080a7033a 0x31c08a808b0179 0x28c02f86e5019a))) (q (q (w 0x2c4a02fc4471276 0x22e37281e104fa 0x17e49d805f058e 0x22e163893b0115) (w 0x13c2ec8ae708c1 0x2241988a0100da 0xb1c19486e504be 0x28c50686c50c8e)) (q (w 0x288c045801318ce 0x240c49d8a2b00be 0x38c05381890316 0x840bf8061010e) (w 0x23840c988bc8027 0x7400980610316 0x7639583048027 0xdaa010c1211bc9))))))) (q (q (q (q (q (q (w 0x182c027405f801e 0xb8c353888880c3 0xf241e18827079e 0x12d4658406d801e) (w 0x226193800a810f 0x2a035c07900d5 0x1754204407986aa 0x1be037800a8117)) (q (w 0x32e200cc01901c1 0xab400540a38aae 0x2f60168d20814f 0x2a063c23f0015) (w 0x24400540cd841e 0x2c625a80b08123 0x338a025c04b0015 0x7c423640e1805a))) (q (q (w 0x41613d8aec81c7 0x2da08ac5270245 0x25c00540b78926 0x48e2ea8378812f) (w 0x21a422584930231 0x46600586db06c6 0x13a095c609009d 0xa4c027414f8522)) (q (w 0x5ae0eb804e82bb 0x13a0b7c60d009d 0x17d402741798c0a 0x6262fd804e830f) (w 0x13a0c6c297009d 0x1dc0274193851a 0x1ee03d804e80ef 0x13a03ec07d009d)))) (q (q (q (w 0x774027407180e2 0x6d60fa804e833b 0x13a0e3c1f7009d 0x76c02741d783f6) (w 0x1d603a804e83b7 0x13a0eec1f9009d 0x824102404f843a 0x7d6104860e83e3)) (q (w 0x1fda0fbc6c506d1 0x1b412e41f98962 0x14742f4406d904e 0x12d403e83b683f7) (w 0x18403d8cda83ff 0x1840ff8dfe80f7 0x8061b6805900be 0x81603e8061076d))) (q (q (w 0x239a104c4c91a31 0x1ecc2428ab903f6 0x1b4c4218855096a 0x211c35f806d00c6) (w 0x127c02c836d1a82 0x175c12f87e283f7 0xdb46a0884703f6 0x8120fdc2e300b2)) (q (w 0x200c25f81af05ce 0xdb402f805903f6 0x1b6c0dd863483f7 0x24c41782cf02c2) (w 0x5ac100807b03f6 0xbfc12a80fd04b6 0xf241b6805f00b2 0x3c1e783c30a2a))))) (q (q (q (q (w 0x216424f806d0dce 0xf92049c3611006 0x217441788430346 0x16403d81fb0402) (w 0x3c1b6806d00be 0x24c1b08803093e 0x804062409390b2 0xf3c1e183610126)) (q (w 0x312049c00f0792 0x24c272885903f2 0xf0c03683611006 0xbb400783c9079e) (w 0x131c0d4406d85c6 0xdb410240938256 0x132402c800f00be 0x62c16f806d1626))) (q (q (w 0x2c4a02cc06d1626 0x1643f6405f8316 0x37fa02fc05f00db 0x13a02fc05f00b2) (w 0x1f410d40c580fa 0x7e60ee805e82c3 0x8c20fdcb1b090d 0x135a102c15d0326)) (q (w 0xf04238893b1636 0x13946dc420f8796 0x4d45818dd6843b 0xdda10fc07d096a) (w 0xee2113c6270c42 0xc7a11fc07d00c2 0x75c16442558a8a 0xa36078805e84f7)))) (q (q (q (w 0xa32148c077026d 0x20f409b813300a6 0xb1c1a481f0851b 0x1f403381bf0592) (w 0x52c0694067826a 0xa4e10286888297 0xba214bc3611389 0xab603e8135184a)) (q (w 0x7c20c7c18f13e5 0x54436c42bb891a 0x27ca0a8c2130316 0xb764e282cf8d56) (w 0x8a622f845d0451 0x261c3b381dd0565 0x168443282cd102e 0x86c13a81e904e6))) (q (q (w 0x8a415a81c9039e 0x1f40b786ab138a 0x27ac24889a105be 0x27ca114c30f005a) (w 0xb3a159c2ed0272 0x1c41e642b586c2 0xba621f80be859f 0x12441668151130d)) (q (w 0x77442c41518a1e 0xbde164810101e6 0x27cc16c898700ce 0xacc24881510316) (w 0x27c411489e882a3 0x27cc3c686a90316 0x5444eb8a330016 0xb2c0a8c2b5138a)))))) (q (q (q (q (q (w 0x8a60d786ab13e6 0x8a44e284a307bd 0x54404d81511162 0x14740f4875e82a3) (w 0x2cdc53181cd0e0e 0x77416441cd8c8e 0x124417b81348453 0xace5e682e305da)) (q (w 0x8143d4891304e9 0xeda165c2f30542 0x2c541c38d19007a 0xf6027827503d2) (w 0x9cc0c6803506bd 0x208c31f8163007a 0xb2c61486ff10e6 0x117422b821711aa))) (q (q (w 0x4ac35589c509e6 0x165c31086ed13e2 0x124449289a10b32 0x27cc01689eb0d8a) (w 0xf8c18782df0566 0x5444fb86db17b2 0xaa431685a6806b 0x115c16588411852)) (q (w 0x1334277845d08b6 0x298c40b82db0e02 0x268401a885f10ca 0x1b6c2cb86c5124a) (w 0x27c409586ab138a 0x27dc35489e9040e 0xc3c01689eb02a2 0xd615989f305be)))) (q (q (q (w 0xaac2028c3b0539 0x14c442088f70542 0x12244eb844b0a76 0x298c16d87010a3a) (w 0x165c36289251342 0x27a435589c50db6 0x5444fb84910d52 0x261c187802d13d6)) (q (w 0xd463f4163859a 0x27dc0b187b710be 0xc3c15989f302a2 0xd61668987179e) (w 0x27cc01a86a713e9 0x67412d40358566 0xd40c541638202 0x27ca01ac2b313e6))) (q (q (w 0xd4458818b05de 0xa7601a88b105c2 0x14e14e849100a5 0xa8614e82d500f9) (w 0xb24163826703e1 0x1f40df82a1130e 0x63a029c053053a 0x271402988b10946)) (q (w 0xb9c0d74053856a 0x14c5cd89f31466 0x7c403e829c83e3 0x1fc24e82dc83e3) (w 0x7c402989d71162 0x9d4130821a80a7 0x77e16681de83e3 0x4ac130c15d04e9))))) (q (q (q (q (w 0x240f74267880a 0x1f40168471001a 0x822006c4c902de 0x1aa40ee86ab08a6) (w 0x13240b7807d005a 0x1f4355820883df 0x7c402b86a902de 0x1f4016821b03de)) (q (w 0x340ef820982de 0x79c0c541df88e2 0xe7402b804f048a 0x1f40168d190b62) (w 0x1aac10484c902de 0x11c4006898703be 0x77c0f782c883bf 0x4e4006c471001a))) (q (q (w 0x27cc03182968273 0x2ec12541df8272 0x4e44f985ad03be 0x7be0d789c483bf) (w 0x77e0ef827b13d5 0x27a42f2806303dd 0x4e44f981df04be 0x4e44f981df05ce)) (q (w 0x4e609c89f3179a 0x77e0eb8187009d 0x63a0f7c59f0de5 0x63e09c88b105de) (w 0x82619c865305b5 0x4400b801b00bd 0x5e2a289a28023 0x1b200dc42f0021)))) (q (q (q (w 0x9d2032c06500e2 0x275a036c249049e 0x18c4c242458272 0x70c1df42499306) (w 0x92e0b582e48387 0xc2127c2d91305 0xbe401842978ec2 0x92c15f429d85c6)) (q (w 0x12d407780668543 0xa7e143829e81df 0x7e20a8c49f02a1 0x4bc16181fd01e2) (w 0x7e60d2807d0696 0x13140fec1b31afd 0x1bcc014886e8553 0x232c59a8217062e))) (q (q (w 0x108c44381b115ae 0x8e42b9857907f2 0x2ae44268a51130e 0xa60bf86e710aa) (w 0x19c08080f30401 0x12d405880290452 0xc4332800f02a2 0x54436982e3053a)) (q (w 0x2c2418e88d88053 0x283c25a80ef00ce 0x1afc4c5825d0062 0x544171800f0052) (w 0x3bc0dc80b08053 0x148c5098031015e 0x15cc48083f91272 0x139455480130a36)))))))) (q (q (q (q (q (q (w 0x2aac00789f11322 0x215455c884d14a2 0xff2057c1510da6 0x4d406a80fd15ae) (w 0xc4373807d096a 0x3be37389870472 0x97c03381591279 0x982100c07d096a)) (q (w 0x804018426182d6 0x184077800f0403 0xa4171829d015e 0x18410040af82a2) (w 0x1afc505892d1316 0xa61718029015e 0xa2057c1a30ca9 0xa603180ab05b2))) (q (q (w 0x3be56b84811195 0x1bca014c3090051 0x2ec410b87d70c4e 0x18c01480aa8403) (w 0x29445e080548053 0xb0202ac4e51556 0x85e01482e304be 0x269a14ec25f055d)) (q (w 0x30d2125c6810496 0x3c2e9807d04c2 0xb8c10b829d0062 0xb6412940298052) (w 0x94e014824e842f 0x260c114828f00cd 0xb8c01884b505b2 0x92c4c1429d8052)))) (q (q (q (w 0xa448e82e305b2 0x12a413f424b8062 0xb644c18aa90656 0x2ec0a488551572) (w 0x270c17189c51466 0x92c46889c9053a 0x77414740bb8052 0x131412982c9026a)) (q (w 0xa4171807d0176 0x15c0f840298062 0x91445840578436 0x28c58781ea8177) (w 0x62403e84b51a7a 0x10ec00840a3872e 0xa405180308293 0x35720f5c02919aa))) (q (q (w 0x71c027421b830e 0x2aa027c1870326 0x9220c9c1eb0016 0x9ec16c825f12ce) (w 0x71e0f582e30052 0x23b2122c2450061 0xa841ae83871b7e 0x167c07786f30436)) (q (w 0x1b9c5558a5102d2 0x232a077c44b09ca 0x2fa4150851d0952 0x86e27283ff11da) (w 0x8c410d80ef100d 0x195c03e8261009e 0xc412f8989030e 0x9ec3618249130a))))) (q (q (q (q (w 0xb8c014800f0da2 0x64c0e381eb02a2 0x3be0f5824505b2 0x3bc06c80ab052e) (w 0x93c13d80288157 0x262014c2ed0156 0xd840144099888a 0x122c27d8afe8157)) (q (w 0x1ce253807d00e6 0x20ba02cc10300b1 0x2832077c0f101f6 0x87c3c9410384f6) (w 0x2daa0c9c6a702a3 0x139c57841c786fa 0x64e353819311c2 0xb84470821f1179))) (q (q (w 0x7ae0c98a2909da 0xb841be82cd0471 0x64c0f586ab09ca 0x5bc10986d88437) (w 0x1cc436c42138966 0x84c4ca421f8dee 0x12cc10f82cd145a 0x64c2b5821b02de)) (q (w 0x29b4149421f83d6 0xd0437284370c7a 0x14f41638011068e 0x4ac016848b1b26) (w 0x16fa122c00f0966 0xb341c389951896 0x208c01e8683047e 0xc04614843310e6)))) (q (q (q (w 0x1b1448280230616 0x233c26d84e30b2e 0xdc4e98a030e36 0x1aac35486d900fa) (w 0x283c25982e1117e 0x1994095821b1376 0x64c0f5802d043e 0x20dc0a3403785be)) (q (w 0x2dbc02f403d912e 0x10c5b5419386ea 0x52210dc6ab03d7 0x90405e414985a6) (w 0x2f639185470b16 0x26a050c6ab0141 0x12dc156421f806e 0xdc10f82df0483))) (q (q (w 0x12bc09581a8843f 0x22cc19d82068493 0x1f4435482e1113a 0xb4562820b061e) (w 0x12bc05e420b8492 0x92410583af017b 0x87c25782df03fa 0xdc26c86a702ee)) (q (w 0x162c126814883fb 0x12bc3918547017a 0x1aa409188d6817b 0x92446f82cd1196) (w 0x5f427988d911ca 0x28404d80bd05be 0x7f4016803709b2 0x2354279817c8137)))))) (q (q (q (q (w 0x26c090821b008e 0x1e4c04dc03703fa 0x12c40d9828c8143 0x26c4f980a1017b) (w 0x30441534123806e 0x100400b80108293 0x1e5a00bc72b008a 0x95400e8149058e)) (q (w 0x1bdc25880170a92 0x760db8290802f 0x7444b808f0205 0xc341668993024e) (w 0x61428e8a230962 0x8bc2a489030676 0x238426c8017008b 0x26c4f980a10246))) (q (q (w 0x2a44f94149806e 0x28a427989d1006e 0x26c09188e10292 0x5263b08a2a8247) (w 0x26c4f980a10246 0x13944e74037806e 0x13944e4409b944a 0x5bc36c40a1941e)) (q (w 0x420d9c4b30247 0x3c11841fd8a7a 0x86e007826e8417 0xb9210fc00f0dc9) (w 0x3c1964231801e 0x5ee007817a8493 0x562125c00f199d 0x3c57f4159801e)))) (w 0x49b 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,548888),(3,8458131272757476334895087089262644),(4,118760477499525),(5,8322211925),(6,9187487439142970384424),(7,163),(8,14631420108),(9,12281348129),(10,940940819941250607205258559565),(11,344406966280476911413578995436773035671605),(12,123709488201875),(13,1085491219885859020),(14,1013428673683005480),(16,12214804505),(17,572010483016966175),(19,38388006967746293205008432),(20,17114497145),(21,4649875533854591027643909413584288548414406700),(22,2040039),(23,132501352685592),(24,1245305),(25,9445881515601102069975),(26,1008890438298107993),(27,118205553811509),(29,10201538584),(30,1030041071399455283038194040929),(33,1121512867729973332),(34,5030631860934481390066026112524317),(35,16711950360),(36,136901479268376),(37,38387564191842029173121079),(38,138552828133500),(39,1085494515534463016),(40,1148518520762646556),(41,15033172057),(42,126035128817741066922328084),(43,70126183936238790938525736),(44,959350843269857414),(46,1144053407936053374),(47,9798992004),(48,16175145000),(49,66527433515093),(50,689131016530862120),(51,9408812373321165512852),(52,101553901355195060925857825),(53,123155504037921),(54,1067480666646577192),(55,4685909891720541372436),(56,84121834528808),(57,968391028745904168),(58,9195003944),(59,84122371432488),(60,572010484829167686),(61,1085476375001964584),(62,10268778536),(63,1008889885388103765),(66,15089778950056423038980),(67,118211392823449),(68,1531271707766267929),(69,13208377720165559361615),(71,314470925933343354736590716945),(72,4353868498393769435161),(73,1121528813467148328),(74,127008492937369),(75,2576128492271788788931211150401568),(76,8892375605649576501393),(77,9298239993615932465245),(78,138555176960124),(79,72543518890979855319597202),(80,9298194957618987671645),(81,9408920468510462910504),(82,140202431152343),(83,38387158345452511361024053),(84,15101255893),(85,2089081),(87,299617156988173246438335774737),(88,1080982118807576628),(90,87421443276945),(91,314474552784629726558865236000),(92,118209782218905),(93,123159664394264),(94,123709487816857),(96,9150598488138068492316),(97,38552277361872608387087029389998825608),(98,1044931881714524200),(99,12986944728738264948768),(101,117655797940277),(102,3579091736499086163988),(103,1819512527802261548),(104,262460819745340580137078677510),(108,123703179010133),(111,38388006855147505152417817),(112,9408974511706595901630),(113,257522661627172376928806428679),(114,136351656640537),(115,15089819494548569759750),(118,21104030014092485154350856367311069250),(119,9371653138708589232254),(121,84122639949876),(123,86321663205428),(124,117108659953811),(126,86321931657268),(128,84122639835188),(129,1116993320955723816),(130,6896633329747963785767876806983732),(131,86321663090740),(132,954848892909838389),(133,117658012811350),(135,1531277205459083284),(136,8486515701484524347494),(138,1062190941012775680964485652501),(140,4685909891720541544477),(143,136901412487222),(145,140754200231976),(146,1866199586675566982899421140910088),(147,1843241),(148,1153061707842969759),(149,136905372803112),(150,1000352269719145432245032263712),(156,123155570753623),(158,115457101809206639527968799),(160,138546787024920),(161,7822239228153448603702),(162,2576175538225075449395465035399212),(163,13577312604388730871825),(164,9150598488683864637560),(165,102814874501267),(167,97318390079528),(168,9150553420799538536488),(169,136899398893592),(172,896316941429547060),(173,29319845722928920706408470),(174,132503030833192),(175,4169459613248996679725),(176,1044926384022167592),(177,846760851511083048),(178,1121512867729408024),(179,136903559970902),(180,1531277205459083332),(181,95118829191208),(182,136905372737751),(183,16712015912),(184,100065759117365),(185,42206153234067921036152533420232581152),(186,549710667369788647087642116230),(187,138555176222816),(188,15638241320),(189,12819341489),(190,16711123040),(193,386578382959305066761281567924922548912145),(195,132506789404712),(196,15638257704),(197,2039860),(198,132503030603816),(199,15033172055),(201,65289927079803932852256914),(202,38386973864499874327928857),(204,314474552489441284032781590545),(206,90718635196456),(207,285881050824717964453704521780609528907154425010208829),(211,4685909891720541560860),(212,1121528813937500376),(215,1744948),(217,140754200223784),(218,100617059360808),(221,38387896309796549945917471),(222,450657327019078901515644764214),(223,15503909017),(224,38387896287281850947977286),(225,279806488733480985624857493553),(226,108312969494662),(227,954829097337790488),(229,38388006922706997792669727),(230,8377170021391626054008298485383271),(232,9371981942711529709673),(233,10773132750418941878276),(234,10773348923201055662084),(235,127005875298344),(236,14362550358),(237,125905692565544),(238,100616522227752),(239,8892371075659052679208),(240,95118292983860),(241,116556286443604),(242,29319698135461683722952724),(243,1026915284114505781),(245,1121512865716142133),(246,108203030288100962167349295),(247,114852565022341691370676284),(248,70126183859667699789512744),(249,314470019017617731374748778528),(250,9150666052579048063017),(251,63473212974265539158703144723340951583),(252,9408663723745391878184),(253,8191322751508845363286),(254,972895730838110367),(255,8560257632985922347048),(256,8032775075259019681438149892390972),(257,126456051843125),(258,1085469776657268776),(259,38388006967746293205024828),(260,14093884498194169913391),(261,12483674284),(262,126035202730826948493983789),(263,9150584977888606625912),(264,1116976830026424440),(265,1148554808607039528),(266,38388006967746293205286972),(267,963886880704634976),(268,16644243480),(269,103915527053364),(270,14020088505352818696245),(271,105015642783903),(272,2576175538829538359203331123642448),(273,1751958533056086060),(275,11954053171846933159940),(276,12282028072),(277,14020097521898996146268),(278,37783101264015367602667552),(279,123709958054041),(280,783716505653289012),(282,20771580998661322183954002371787849760),(284,9298113876332685008950),(285,37782510954695860020543520),(287,8892303535410014003240),(288,75263897380715929820463144),(289,2535551293664240172732358511034385),(290,76775977109563379929047080),(292,140200551743647),(293,1153061707239055532),(294,118210855846020),(295,116560447348820),(299,130568600618777928190623764),(300,309511609325593316669022961676),(301,103365100077108),(302,2072628),(303,1876020),(304,8892375573758436868136),(305,16644751446),(306,1148550411634614491),(307,616566984096998168695237836840),(308,12987070831176964505625),(309,11074183220),(310,103916399468596),(312,292183169117072673797705351199),(314,1044931881580167208),(315,15089914065744040394769),(317,15503646760),(318,87421711704116),(319,8322187316),(320,521333357602486625273169214227205371437105),(325,84672664199220),(327,689132665597231156),(332,262474421489161483201370275844),(333,972865490711109684),(335,13577312605488242499601),(336,631402014286158415112230567976),(337,124826203092707527279206455),(338,1144046804959764569),(340,123705595469864),(344,1022576860013929463193937829926),(347,139654620700759),(348,74961333636718765817135156),(349,69521425955105633276846121),(359,972894627769131048),(372,72845344589564887233036424),(376,572004987136368669),(378,4612235510914550005789),(382,15101313239),(387,65289816399338940839026741),(388,17114603735),(401,7748194942240954539450896461873196),(402,38388007003778938716274776),(414,1139528367697231896),(418,4612122919274195607581),(422,136354744156260),(425,13245334270803194994789),(434,3579078225700204052500),(435,3791296842547965806306443742599900221635870724),(447,117110202990646),(455,1139547059529613432),(456,38388006855146405640773652),(458,309512818362206001125912772628),(463,15975389308679251820561),(465,4543774787472993519448473048547464),(479,15053020595190753755202),(483,12282331295),(492,1715941284936245342),(498,314474552489432276835808804896),(503,633901471333153050184327495877),(506,1121516718168203417),(511,12986944727638753320991),(513,309519165702405850142901272593),(525,123314603042287727034376258),(530,13872496543863264813144),(531,314474553079750605192651513876),(542,314474553079768622890031177759),(545,140202162249881),(552,29319845722928921511911455),(560,8322482228),(571,292183169117072673797705031702),(573,9335169517714511872120),(629,933445177517486532621052477519),(634,9150287705672744869909),(670,120411020517535),(673,819740898182479925),(712,38388006967746293205024816),(717,14093884498193834369086),(738,26296055177628833498177540),(756,106390084249006641569767455),(758,14093884498193632993367),(777,7181353014),(780,16710983780),(817,1144045712428351662),(832,1499311),(838,5192928280801204129447879286063238),(842,1711436585126076507),(843,136903627686041),(850,15790962431127678763058),(875,2576168111189302633407583976308806),(903,9445818463007429894320),(923,1751936540138848260),(929,1823994134176776196),(930,1842008532686258180),(932,126035128795223068785541180),(933,314474553079800153585719427120),(934,16712081633),(940,76775681921134051743604901),(944,140202833797273),(947,13134644792563942072388),(948,3252503),(956,77078171409717878841925719),(958,3547421),(960,136905372737689),(964,3252517),(965,3996087805782187689655381239529492),(966,140204444623001),(969,136349643374645),(971,136351656640565),(978,14942340130748496445506),(979,15385134061506068627506),(984,136903425425449),(991,3547457),(994,572010482547023901),(1000,131951596798005),(1001,572025878662783007),(1002,3318097),(1004,12986944727638820446239),(1006,14899929241),(1008,125356540198965),(1011,16644489257),(1023,208915598762037),(1033,13208413748962578186278),(1035,3449189),(1041,3449191),(1044,309520978943570343190795354144),(1049,15101255887),(1053,3481969),(1054,118757994471557),(1072,1720444885033213983),(1088,13208413752811003355174),(1092,1117012568181407864),(1123,100066161762334),(1144,703187724824897537175839735820),(1163,314474552895283167754157989920),(1171,2048751176628746425861783922286597),(1179,139650191056927),(1182,70126110225840184721842312),(1203,8855464076159304409142),(1210,1819524075560099884),(1215,1491011),(1234,2576175540340953888138649257287712),(1235,17114259628),(1284,1148549858656649246),(1303,86871619936289),(1304,103366958043227526810714191),(1305,1008923978503233625),(1306,38388006850629059836379167),(1308,14093884498194169839678),(1320,3416445),(1321,309517654397557393561750044704),(1329,3383679),(1331,14056991008397483294782),(1340,1013428674085724296),(1341,108203214782563847118823494),(1343,119307280253012),(1344,119305065365528),(1345,119307280253024),(1346,119305065463832),(1350,309519165702405850142901403680),(1355,1148557009912398040),(1364,17114259615),(1365,3416405),(1372,3514721),(1375,15503917271),(1376,3449173),(1383,140202833805527),(1387,1135007172124975158),(1393,8892375602349766549640),(1400,16979525716),(1409,14497276039),(1415,1044953874564694152),(1417,1116972980930379896),(1421,119307280253014),(1424,29319661241973535297241117),(1429,3514709),(1434,126035128817741066922393660),(1435,3383655),(1453,14020088508101866258492),(1460,118757524570133),(1461,116560447045685),(1474,309521885637926044763861516320),(1475,113260906135695),(1481,106389051204313617334009887),(1486,2393564522011669832017055712854048),(1493,3121493),(1511,1499199),(1512,1148548761561579679),(1518,14497275999),(1523,87421711712403),(1528,9371806272641328906387),(1531,14093884496544566927454),(1532,139650191573045),(1534,136901412487221),(1536,972864941223780500),(1538,131953610063925),(1541,314470926191642825358326612016),(1544,139650795937950),(1551,292182262422707962826025254932),(1559,106389936675054052161806368),(1569,136354877857879),(1571,14094316880042885357686),(1580,38388007003775639510253630),(1582,8855473099851636269140),(1587,15503646855),(1589,62870636594538024132477063),(1591,1144019321397559454),(1594,2576175540340474259280834415018016),(1599,1711437685778513980),(1602,1117018059497611305),(1603,102763306749625409194074141),(1609,9150589481488032718968),(1610,7261716721353888740840251425882213),(1613,614081130122138649675026276472),(1621,14020097521898996146236),(1625,208915598639163),(1627,277330608654923736974124138512),(1631,262462330902642123870004674578),(1641,130857454854359),(1642,140203907670231),(1660,123705729687688),(1661,1117025213370474616),(1666,122408425186410819356295234),(1676,70126110225840184721735812),(1685,2393564522011669832017055712542742),(1696,140203907670214),(1706,20771580998661322183954002371116531734),(1707,1148554810352271576),(1712,126037785274990669888921660),(1713,314474553264218049226603929629),(1716,309514329740854972839673200669),(1718,13134590746619634556964),(1724,76170738896019683243917379),(1727,118757994471464),(1732,1711437685778513949),(1743,1720444885033271351),(1756,1711436585126035509),(1764,8892375602351109079176),(1767,118757994471559),(1778,12215058553)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2751072 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x99a129c00f0541 0x3c1024255801e 0x3e0078072840b 0x1d413a81c51b91) (w 0x2fa039c06100be 0xe40f34075852a 0x11c428e81fa8073 0x73441a829e838b)) (q (w 0x16aa0e6c6c50c8e 0xf1c0edc06d03b6 0x174c2ea8a0106f6 0x6ac4448897039a) (w 0x1f1448180870a7a 0x7363c9807d096a 0x2fa107c557041d 0x2224056808d0872))) (q (q (w 0x2aa40dc814f041e 0x28ac4d380a5044a 0x3c09a8109039a 0x12d4511807d0172) (w 0x27cc1668993141a 0x3e16f879311c2 0x1f144818c9303f5 0x6240518b0f1456)) (q (w 0x1e4c25a847100fa 0x27cc00782df072e 0x1143c9400f91c2 0x238400787930292) (w 0x57404682e8801f 0x11609b89a70372 0x2e619d813f03ed 0x15240d6830702e9)))) (q (q (q (w 0x20404180b91206 0x298c0aa81570276 0x31fc435885f0efa 0x12c418689b7006e) (w 0x3a444b81970f26 0x5a041c8e113a2 0x574344401788f6 0x6d41e386630c7a)) (q (w 0xb7c04380610592 0x264c29e8cfb1112 0x8c4818087059a 0x1e4c25a800f1456) (w 0x222205cc8e1061a 0x83c0528b87008a 0x110c16689930592 0x1e4c25a800f00fa))) (q (q (w 0x6fc16f89f30172 0x5c00740458f26 0x3e02287931066 0x1e4c25a801d0105) (w 0x3c51480450152 0x1d845068a2b05be 0x1e4c0df80450f26 0x5e032812e801f)) (q (w 0x4dc09980f100c9 0x5440074045834a 0xe4c11f400f85be 0x2222032c4b50856) (w 0x22ca041c20f014a 0x1a9c00740a58d52 0x10e02189828173 0x3c05c87310365))))) (q (q (q (q (w 0x2fe17080468173 0x229a05cc00f0172 0x2e416682e10426 0x1cc205cc2df001e) (w 0x1a9c0d98121008e 0x72402b81fe808f 0x1f43b38d6d06de 0x84c5fe41098c42)) (q (w 0x4241014133808e 0x18846dc8865102e 0x84c0998c050fc2 0xb4354816f008e) (w 0xdc00780b905be 0x229c16f8244808f 0x23043e9889d059a 0x22c205cc6a7117e))) (q (q (w 0x11c17080b90e9a 0x181c2598d57001e 0x231a05cc047001e 0x3ec12641098fa6) (w 0x91447d40fb81e2 0x28444c58a0f0fa6 0x238a099c6a7005a 0x4d448287c501f6)) (q (w 0x28b44ca82450d2e 0x3ee03e86a7096e 0x440f887590071 0x4241fa8b03026a) (w 0x194354807d005a 0x1f7201cc4b70c0e 0x298c01c82c7188e 0x4cc3628c7f10be)))) (q (q (q (w 0xe616680fb061e 0x5fc28e80ef02e5 0x2c0c09b87dd026a 0x10c07d8039054a) (w 0x12dc03e86ab059a 0x1474191403985be 0x11341b887dd039e 0x3a4643846b072a)) (q (w 0x219446a8a631582 0x1b6c63f824110be 0x27dc4f589e9138a 0x1aa404980350d56) (w 0x484002802d00fa 0x1a9c01c8177061e 0x11c05c878d05be 0x1b5a007c037001e))) (q (q (w 0x70201ac3890a6e 0xde36d83890a6e 0x1840ae806d0e1d 0x326a01cc7250496) (w 0x3552023c445031a 0x3d402c40659052 0x1b65788a2880b3 0x3fc0d280f9002d)) (q (w 0x2e63588a28802f 0x274400b88e10332 0x285c4db81a3012e 0x3c4f18a2b0a4e) (w 0x3c402340178f26 0x109c08c8a2311c2 0x4dc06a8a7f0016 0x5c44b81ab025e)))))) (q (q (q (q (q (w 0x1f4515800f13c6 0x3fc09a40178f26 0x25c47089d114fe 0x5c48181910f8a) (w 0x278c50b89b700fa 0x5e5158793001e 0x3e407f82110261 0x11e0d289d114fe)) (q (w 0x2e200bc2df002d 0x77416183291ac6 0xb3c09a80f51626 0x124429382b700fa) (w 0x278c00b849313a2 0x264c3c98a2b001e 0x1b205cc2df059a 0x238402389030fa6))) (q (q (w 0x28ac00b84930172 0x5e3c9800f13c6 0x66c27683451739 0x1b60c48a0c808f) (w 0x12fc09a822900b1 0x2e63c9879700fa 0x66c6b440ef85be 0x8743e1822681e3)) (q (w 0x45c52887490e6e 0x19440380dd01d6 0x124c0c885e9019a 0x196005830f09ca) (w 0x1e5c00b877901e1 0x3bc4e8800b0926 0x872078c00f13c6 0xa64528874907c2)))) (q (q (q (w 0x2e74403811301d6 0x17a423b80cd0476 0x7e448181910a52 0x283462180f111c2) (w 0x5c3c98a1704f6 0x1394249844b0f2e 0x3bc4e8800b061e 0x5e16f800f13c6)) (q (w 0x2832077c17903b5 0x2cdc0eb81830116 0x21ac42f82c30efa 0x100c6dc8329066e) (w 0x1e2c0778a010c42 0x269c00e8897050e 0x112c5118a17136e 0x2c18c84f301d2))) (q (q (w 0x240c1788a2b030a 0x2384262807d14f2 0x1e5c00b89f30552 0x274400789e30f26) (w 0x30440f3408b8172 0x1640ee81610586 0x28ac17889d10d6a 0xaa4470800f13c6)) (q (w 0x2409a8a791206 0x1f42628dc90f2e 0x18400b89f30f26 0x57434640098116) (w 0x2439289a70452 0x1843cb800f04f6 0x13140458441047e 0x49c00b89f30f26))))) (q (q (q (q (w 0x2812004c01713e6 0x63c4eb40178d52 0x2e635580088117 0x142077c5291411) (w 0x3c06540518a52 0x3c62938bf88197 0xce441a80d10561 0x221c047829f065e)) (q (w 0x4dc02c81ab0082 0xb7c476807d026a 0x150c2ea815f0f8a 0x260c453864706fe) (w 0xb344c689971316 0x2c01682e11502 0x301400480cb01e2 0xb4408f40418336))) (q (q (w 0x2a5c04e40598012 0x2a0416f808f82de 0x2c004800f00b2 0x122020c0cb0082) (w 0x104004800b05c2 0x8f404240418196 0x108c20f841b004a 0x2c841b28259072a)) (q (w 0x13b418c849301d2 0x1662648122804b 0x21600486ab16d5 0x21401282cd1319) (w 0x32c0208c0512fe 0x21a43ff40858336 0x3a408780251656 0x332012c0050092)))) (q (q (q (w 0x273c39880e901de 0x22ec16f86ab00b2 0x32c00482e1004a 0x66c04280410dce) (w 0x2c35588d0804b 0x2aa403288c28083 0x1640b2873100a2 0x10437382df0d56)) (q (w 0xb8444d82cd1196 0x237c00788d30012 0x3c0458025119a 0x10608588ae804b) (w 0x92024c56b02f9 0x22012c009017e 0x10b40084051817e 0x16404787308023))) (q (q (w 0x1ac445f84c1117e 0xb7c007800905c2 0x274c0f5833c810b 0x2400781670016) (w 0x24024808505c2 0x21635489f88093 0x75443486290439 0xc3c08783951656)) (q (w 0x8ac1b3408b89ca 0x107c1c68aab14a2 0x3ac11086d710e2 0x149c01a85ed01ba) (w 0x112c36d8647084e 0x71a01ac4e50926 0x11447d408f8172 0x36e44348ab907fe))))))) (q (q (q (q (q (q (w 0xb435489f90c42 0x22d416f84c909ca 0x2aa444e409d805a 0xb8405fc8c102e2) (w 0x1f43548d188197 0x11fc1c380cb0992 0x7c0018001023a 0x18843b487890116)) (q (w 0x28c41ff821d0402 0x2cac3f9880710d2 0x2e40878055059a 0x1394249844b061e) (w 0x27401a816f0d96 0x1040478009004a 0xb84002800f0176 0xd405f40018092))) (q (q (w 0x94024809d059a 0x2ec020808f0012 0xe1708005001e 0x132400fc07d0269) (w 0x2400080d50006 0xe29480648003 0x22dc47e84c90089 0xc01280090002)) (q (w 0x3c05d8041011e 0x616f82e1000a 0x26441ff81f91201 0x124c02a82cd100e) (w 0x1f43988b69061e 0x2401284c900b2 0x3c4f089cf0136 0x12437389f10fa2)))) (q (q (q (w 0x616f80010172 0x2001c2e1011d 0x10c456400180a2 0xd628f823a804b) (w 0x9616686ab0049 0x1ec560836f02d1 0x31fc1c3806b10ca 0x2ec2728079012e)) (q (w 0x418788b7000a 0xb8402080030016 0x292021c74d001e 0x2302022c00905c2) (w 0x2400082e10086 0x126034856e8087 0x18ac0b48bab0439 0xa62028c00b06e2))) (q (q (w 0x9c4066811301d6 0x227401a852908ee 0xb340b88aa9145e 0x112c05d84e500a2) (w 0xb445a86cb116e 0x104001800b061e 0x10c022800f05c2 0x24000874d0012)) (q (w 0xb4042404385be 0xd6453340458012 0x1b6c293809718fe 0x2c18784e5000a) (w 0x3c17080410006 0x1e3400b861900a3 0x400480450d96 0x10c00782e10082))))) (q (q (q (q (w 0xb8402080430272 0x24f46004017801e 0x4641c388fb11b2 0x132403e80a70046) (w 0x4e422a802d1422 0xc3c00b85990086 0xb8402080030016 0x24000812b001e)) (q (w 0x10c0288138802f 0x3c17080410d96 0x9541ff89068047 0xe5402a81c9100e) (w 0x1f4005830f09ca 0x4e400482cd132e 0x10400180430002 0x1f45b4800f05c2))) (q (q (w 0x11602180090992 0x149c63f83d90045 0x139400b86cb008a 0x2c0218139061e) (w 0x3c17080410006 0x164021400385be 0x2400080030e42 0x24021878105be)) (q (w 0x1fc0a940038002 0xb8402080090006 0xc24881a9001e 0x5e00480010256) (w 0x24c00684930049 0x1040008009002e 0xb7c001800f05c2 0x6d4162400185c6)))) (q (q (q (w 0x2605589968007 0x6a006c0ab13ed 0x10e4008400f8876 0x5e014805c8023) (w 0x7f200dc02913a9 0xd3a011c4b5010e 0xb240a582c7036a 0x10600081ae804b)) (q (w 0x97a021c0010315 0x76445740458002 0x2616c800880a3 0x27a02cc4b50105) (w 0x12d407e81a504fa 0x1b6c0de405d8002 0x19624c852705b2 0xcd40d3819b18e9))) (q (q (w 0x2c27284930a4e 0x1ae3d1828880d3 0x16d419c8cbf0d49 0x269406b81150626) (w 0x1bc1f2807918ea 0x68425086db0a4e 0x59a03cc0010896 0xb644e8407b8016)) (q (w 0x20e00081e080ff 0x3ca042c00104b5 0x408040878002 0x23e00081d28117) (w 0x9aa049c00104b9 0x413640978002 0x27600084608137 0x41204fc0010435)))))) (q (q (q (q (q (w 0x413e40a58002 0x2e6000827e814f 0xa2a05dc001197d 0x414d40bf8002) (w 0x34600085c48197 0x56206bc0010461 0x40a040dd8002 0x2c600080b081d3)) (q (w 0x3da003c001000d 0x414740eb8002 0x3c600080fc81df 0xae2079c001020d) (w 0x40ce40f58002 0x4e000801281ef 0x58a07cc00102d5 0x412940fb8002))) (q (q (w 0x6000826081fb 0x373c41e80cb00bd 0x3ce079805e8197 0x22f4481807d19f1) (w 0x13403d838e81ff 0x6e00d89d080f7 0x279a006c00d13e5 0x14a080c9e30052)) (q (w 0x12840294105893e 0x13400b807a80a7 0x1361c888e0802f 0x13203dc0d501e2) (w 0x1b244c9404d89ea 0x2b5c63f41078d7a 0x3624470410985b2 0x24dc09e41098212)))) (q (q (q (w 0x17cc04c410b8dee 0x10412789d08133 0x8601080e4822b 0x4d449e839901dd) (w 0x11425a807d00c2 0x46602089d081df 0x273c01882ed01dd 0x3be13181190082)) (q (w 0x317444083530171 0x7a4176827b1392 0x1144e386650592 0x454077804113a2) (w 0x29c078819281df 0x24c0744115896a 0x212c531810b023b 0x93449e410b8da6))) (q (q (w 0x1f409a80870116 0x47e02284b500c2 0x379416c899108aa 0x221a091c0ef0fce) (w 0x2c40a181ab015e 0x114332896700ba 0x261c4b3810b11da 0x48c3328de505b2)) (q (w 0x3bc082810708aa 0x240a02ec2ef008a 0x66c0c888e1022a 0x2c6c00f40af82fe) (w 0x1f9c02e88bd01e2 0x264c21e809c803f 0x22f408f8a231402 0x191c0364105808a))))) (q (q (q (q (w 0x108c1268c0b1a32 0x225c043808b050e 0x41448181ab026a 0x1f44f98993066a) (w 0x22f408f80b11446 0x191c14f406d808a 0x2cdc5068897106a 0x240c64a83970356)) (q (w 0x2804036852f038a 0x47c0588a2313e6 0x240a036c045117a 0x71458781050046) (w 0x174c2ea8a0d072e 0x1f408f8a2300da 0x22f450084551636 0x7c47084e70fce))) (q (q (w 0x114077805d13e6 0x17c20c8c6a803f 0x354043808b03ca 0x63403b81ab025e) (w 0x264c16b801e8047 0x22c02f401f80ba 0x12d403e8135010e 0x3e4105405d8452)) (q (w 0x21c05f808505f6 0xc2036c0fb00be 0xaec164403180ba 0x1de34084b5012a) (w 0x87a018c2ed0061 0x29c163805f0106 0xc400f40838452 0x25602e88bc8063)))) (q (q (q (w 0x2fc458d82110269 0x22f434082c701e2 0x225c04c8a0c814f 0xa1414186c51446) (w 0x1efc531835f1472 0xc5463f886b10be 0x4c03b851d013a 0x139c45e82c70652)) (q (w 0x1bdc04a80a711c2 0x288c0c38cd280ef 0x72c3228621141a 0x14bc27281f3122e) (w 0x24c4818a290676 0x11450080130106 0x3414059806a8133 0x21c41ee835f0412))) (q (q (w 0x15412c8b850f72 0x1b1407686db062a 0x8cc0498a0d1452 0xb1c164821f03ae) (w 0x2f3c0ca852f1206 0x26447084f509ce 0x1dc090805305d6 0x26dc50089f30026)) (q (w 0x7c15e86130062 0x7e131804501de 0xc618d808104b1 0x7a035c0eb01e5) (w 0xb64500401f8086 0x462040c04500ef 0x7c36382d900d2 0x26603080c480d3)))))))) (q (q (q (q (q (q (q (w 0x5143ea8049185d 0x83455c801512ea 0xcbc30a865114a2 0x3164192884d10aa) (w 0x1b1c2eb85970da6 0x5624c86db0a4e 0x271a024c0b700c5 0x4c02480a78082)) (q (w 0x11400280151312 0x560d2812e800b 0x8e403e81bb11da 0x126436d86e70d8e) (w 0xd441f2404981e2 0x149c36380a118ea 0x4c13d84990dce 0x28402480648143))) (q (q (w 0x16002803b0082 0x194c31680bb0f4d 0x31d469580c9100e 0x1bc06389a5122e) (w 0x274422584e50926 0x149c36385970082 0x4c5008a170db6 0x264c08180451326)) (q (w 0x1a400f811d000a 0x12600580b8800b 0xbbc0024065803e 0x139403c810280df) (w 0x285c4c9804113a2 0x1a4002806500de 0x16021801f0d8e 0x6940978be70421)))) (q (q (q (w 0x6ec17a890311c2 0x112c272849300f6 0x1b1c17689d1117a 0xbac36d801f0a4e) (w 0x10c00280650082 0x32ac34a819e800b 0x13ac5288a631572 0x1784426884b10aa)) (q (w 0x149c3638d79084a 0x11431086db0dce 0x1fc025808080d3 0x124c51989d08097) (w 0x4c48b406f88e2 0x245a03cc9d11326 0x4c03189a50cce 0x1b1c50089c71312))) (q (q (w 0x1ee022804b0a4e 0x1ec310806900f1 0x194020804b00de 0x10c002801f0a4e) (w 0x140c7801e800b 0x7e054811e800b 0x12e022804300ed 0x172032c16d1401)) (q (w 0x26244598005024e 0xbbc02289d90096 0x27fc00289d900ca 0x364053404b808a) (w 0x114025800500cb 0x12c0218a008097 0x6b46bf404b808a 0x26c04240698962))))) (q (q (q (q (w 0x1cc02f820501ee 0x96035802500d6 0x9203bc4ad157d 0x1425682290dee) (w 0x1e605e88bc804b 0x1b203dc0bd0076 0x8a4163868118de 0x1fe01788bc80db)) (q (w 0xbc0028127003d 0x2f746cf401f85de 0x13cc084885f14c6 0x1b407489930232) (w 0x24c47084b100d2 0x49c37b8079117a 0x20c012402f800a 0x1409382d71326))) (q (q (w 0x28341ea81f6804b 0x12b403980770032 0x5541398237027e 0x1df4531835f02ae) (w 0x31fc435885f0f7e 0xcec4e884f509e6 0x4844db8041062a 0x27411488e10302)) (q (w 0x240c0728005024e 0x152417e4019804a 0x1400f802f0032 0x98a00cc00502da) (w 0x6600280190e9a 0x1a403682d91321 0x278400281270dee 0xbbc45d401f8032)))) (q (q (q (w 0x288a00fc019003e 0x6600c801f0086 0x6b445e8a850195 0x27441788903003f) (w 0x10415480c1042e 0x1409384710ad6 0x10c00c802100fe 0x7a440989c8804b)) (q (w 0x9cc411809903be 0x23cc4308a3510e6 0x4c00c804b01b2 0x29e4220823f070e) (w 0x14262812700fa 0xbc4481402f804a 0x12418a802f13a2 0x131403e80c114f2))) (q (q (w 0x49c00c84710552 0xbe03f8041000a 0x240a025c27b0221 0x125c02680df0106) (w 0xbbc4e8800b0896 0x64020802f0242 0x10c0128005024e 0x36402089ce804b)) (q (w 0x9400c80051446 0x147411740198086 0xcec42f8a631472 0x262456b88ed1956) (w 0x1b9c00280690032 0xe7c4354025808a 0x6140db8cab112e 0x23844818d7f062a)))))) (q (q (q (q (q (w 0x9416c83351402 0x1ec2588069023a 0x41c00281270032 0x1a40364025808a) (w 0x49c37b8219004a 0x81a012c051000a 0xbe00c859106b6 0x272012c0430049)) (q (w 0x40a026c02505de 0x845e78a01005e 0x1141778005024e 0xbc1ab802680a3) (w 0x10c02840278032 0xbc1a8802680a3 0x94028804c804f 0x88c3c3808e804b))) (q (q (w 0x1406c80b8805f 0x10410b404d804a 0x1401284710ad6 0x14032802480a3) (w 0x1040254065808a 0x11c40288065004e 0x14093804d004a 0x22f41548004804f)) (q (w 0xbc407f404b804e 0x144e8804b0182 0x104013802508e2 0x49c02180210086) (w 0x124012404b800a 0x2fdc140874a8093 0x26dc50b853b042a 0x9401b86210db6)))) (q (q (q (w 0x9c50085d50092 0xaa026c0450032 0x1644119887104f2 0xca410f859b040e) (w 0x17540268903058e 0x1244db8a17006e 0x27440258a010032 0x11401280270082)) (q (w 0x49c02580270206 0xd32002c043000a 0x140044019808a 0x96010811c8013) (w 0x3c40d880070079 0x8f401740278c42 0x116422f82a311e2 0x2a343358a7a8057))) (q (q (w 0x240c1d98333070e 0x6ac008802b14a6 0x51c1b78373112e 0x20ec0f687671ada) (w 0x219c3be8b37102e 0x1bcc435885f10ca 0x165c01388e1062a 0x1f44c986cd142e)) (q (w 0x64012862109ca 0x288c39a80330baa 0x35fc020801b023e 0x642d68b1b015e) (w 0x22f451580250dce 0x142b5800913c6 0x443b0800c8023 0x2451588bd13c6))))) (q (q (q (q (w 0x6a008c021000a 0x642eb80630082 0x52013c0050022 0x5645e807d01e2) (w 0xae2928389008d 0xaa4006804100dd 0x1401388bd0022 0x15c04b8134805f)) (q (w 0x1f42208061047e 0x100c00e88968067 0x6140198a23003b 0x22f44c989030666) (w 0x1400d84f3062a 0x124c006801f803e 0xbc47080410036 0x4401280190b5a))) (q (q (w 0x142488027117a 0xa8c13b835e805f 0x95c3f280cf0f7e 0x1d1406d810f0062) (w 0x90c49383bf0f4a 0xc5401a84e50896 0xdbc06140318336 0x6ac011818d088a)) (q (w 0x2cd2011c06100fa 0x11fc3f98a5103de 0x165c08d838d01c6 0x22f2019c4e50896) (w 0x8e00a88e10046 0x219456080e7021d 0x188411686f3077e 0xc444b80231446)))) (q (q (q (w 0xac0cd80350066 0x240c00a88e1062a 0x165c4bf84e508a2 0x310c2388019004a) (w 0x9c4c98a170b5a 0x10400d844b005e 0x2382008c0050022 0x3454182a9003e)) (q (w 0x642d680410022 0x1401388bd004a 0x17408040118042 0x56002803b0082) (w 0x6c01481d100c5 0x442d680150082 0xa00ac005008a 0xbbc00a40038692))) (q (q (w 0x5404a8010802b 0x28ac07c89a68033 0x27c042401f800a 0x2b3c029402380d6) (w 0x70c65b40258922 0x14b41ee80b3027e 0x17a45c9826902aa 0x1ee4403877d06be)) (q (w 0xc5402a825704b2 0xc24006402789e6 0xca40028025004e 0x26dc50b8013058e) (w 0x48427a8aa91206 0x7c01188e10032 0x4040498a290452 0x28ac020801b0006))))))) (q (q (q (q (q (w 0x360028011002a 0x9d426283ab0745 0x2b403e8135025e 0x91c128814d0796) (w 0x35c043808501a6 0xd0c0ee80f900be 0xc16382c9134e 0x660028a2b1552)) (q (w 0x94413a83a9007d 0xb1c4d3813502f6 0x3dc07d80710116 0x5451588bd0032) (w 0x8a00cc0050022 0x269c16480f903ba 0x540088a2b0006 0x2d6c5114003800a))) (q (q (w 0x147402d88690072 0x22460f81251656 0x238427a831509e6 0x24408689f30006) (w 0x28040098aa91206 0x484225800b1886 0x10400d8019092e 0x16b400880151456)) (q (w 0xe0228005001a 0x28ac0018cd51419 0x2832006c00513c6 0x28ac4f180030146) (w 0x14004800d117a 0x35841da400d8042 0x8d40638387100e 0x66c18a851d19f6)))) (q (q (q (w 0x92447080e117a2 0x1f4027800101fa 0x240c1c788bd0d9e 0x11c400b84e508a2) (w 0x112c4c9856b00de 0x61c006804103c6 0x28ac0018a0d0cae 0x2d2000c0050012)) (q (w 0x108c5608897014a 0xc543798a5310ca 0x4a407e88e10336 0x451187350c42) (w 0x112c27284511206 0x78c00b838f00de 0x283450088bd0082 0x264c2388a2b0006))) (q (q (w 0x1400680090ad6 0x2b8a000c021008a 0x99400783ef00fa 0x28340c386570e4a) (w 0xc00089f31456 0x342388041071e 0x140228009117a 0xc540c2801c801f)) (q (w 0xaa419988e109e6 0x264c50080ff098a 0x78c00b800113e6 0x3423880030082) (w 0x240078a23117a 0x60108045000a 0x9ec00280ab1421 0x408180010006))))) (q (q (q (q (w 0x1f9c000c0430006 0x2617580008007 0x402087b10035 0xb44fc400d800a) (w 0x464285e30bba 0xbb4515400f808a 0x7d2002c0050002 0x24f4046843900ea)) (q (w 0x3d41088c670372 0x3740438b8700be 0x16410780f10116 0x2aa44d380670592) (w 0x278c00488bd1636 0x400280290006 0x310a004c041008a 0x56c69583871a82))) (q (q (w 0x2c272844b0926 0x4b2008c00d0a52 0xb1c18a87430652 0x4408b80d10226) (w 0x29440b48cb306e6 0x204440387bf1556 0x240c29487d9019a 0x28044db8a171552)) (q (w 0x139424980130052 0x11400680010016 0x27cc00480030082 0x4602080050052) (w 0x33440380d5000d 0x2aa448185290fb2 0x124c00980291402 0x34007800b09ca)))) (q (w 0x445118041008a 0xa44f980090006 0x40938041000a 0x86) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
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
  intro h28 h32 h64 h75 h100 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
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
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751072 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3752,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z982,Z4145,Z982,Z982⟩,(R u37 Z1970 37),(R u100 Z2687 100)⟩,⟨⟨Z261,Z3899,Z261,Z261⟩,(R u32 Z1197 32),Z2195,Z2892⟩,⟨⟨Z499,Z3977,Z499,Z499⟩,(R u32 Z1501 32),Z2362,(R Z3234 u64 64)⟩,⟨⟨Z778,Z4052,Z778,Z778⟩,(R u100 Z1753 100),Z2472,Z3462⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3786,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 Z1057 21),Z4161,(R u21 Z1057 21),(R u21 Z1057 21)⟩,Z2026,Z2764⟩,⟨⟨(R Z323 u5 5),Z3921,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u57 Z1242 57),Z2236,(R u57 Z2927 57)⟩,⟨⟨Z565,Z3998,Z565,Z565⟩,Z1543,Z2385,Z3295⟩,⟨⟨(R u32 Z796 32),Z4085,(R u32 Z796 32),(R u32 Z796 32)⟩,(R u100 Z1848 100),(R Z2562 u58 58),Z3543⟩⟩,⟨⟨⟨Z88,Z3833,Z88,Z88⟩,(R u21 Z1085 21),(R u100 Z2054 100),Z2803⟩,⟨⟨Z403,Z3939,Z403,Z403⟩,Z1367,Z2265,(R u57 Z3002 57)⟩,⟨⟨Z622,Z4015,Z622,Z622⟩,Z1591,Z2411,Z3323⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4102,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u101 Z1889 101),Z2626,Z3620⟩⟩,⟨⟨⟨Z173,Z3874,Z173,Z173⟩,(R u85 Z1156 85),Z2135,Z2856⟩,⟨⟨Z474,Z3958,Z474,Z474⟩,(R u32 (R u28 Z1406 28) 32),Z2336,(R u57 Z3117 57)⟩,⟨⟨Z723,Z4033,Z723,Z723⟩,Z1659,Z2430,Z3415⟩,⟨⟨Z926,Z4129,Z926,Z926⟩,(R u37 Z1911 37),Z2658,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3760,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z989,Z4149,Z989,Z989⟩,(R u101 Z1985 101),Z2691⟩,⟨⟨Z287,Z3905,Z287,Z287⟩,Z1205,(R (R (R Z2219 u75 75) u105 105) u123 123),Z2908⟩,⟨⟨Z510,Z3981,Z510,Z510⟩,Z1510,Z2369,Z3245⟩,⟨⟨(R u32 Z783 32),Z4057,(R u32 Z783 32),(R u32 Z783 32)⟩,Z1782,Z2481,Z3491⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3810,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u85 Z1064 85),Z4165,(R u85 Z1064 85),(R u85 Z1064 85)⟩,(R u100 Z2042 100),Z2768⟩,⟨⟨(R Z349 u69 69),Z3926,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u28 Z1290 28),Z2252,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z604,Z4002,Z604,Z604⟩,Z1553,Z2389,Z3302⟩,⟨⟨Z807,Z4089,Z807,Z807⟩,(R u100 Z1858 100),(R u122 Z2587 122),Z3560⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3854,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1106 85),Z2061,Z2812⟩,⟨⟨(R u1 Z408 1),Z3944,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R (R (R Z1391 u75 75) u89 89) u92 92) u123 123),(R u100 Z2269 100),(R u57 Z3012 57)⟩,⟨⟨Z648,Z4020,Z648,Z648⟩,Z1597,Z2415,Z3331⟩,⟨⟨Z883,Z4117,Z883,Z883⟩,(R u101 Z1894 101),(R (R Z2641 u113 113) u123 123),Z3642⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3878,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1167 85),(R Z2142 u58 58),Z2862⟩,⟨⟨Z478,Z3963,Z478,Z478⟩,(R u28 Z1410 28),Z2343,Z3178⟩,⟨⟨Z748,Z4039,Z748,Z748⟩,(R u37 (R u1 Z1678 1) 37),Z2434,Z3425⟩,⟨⟨Z936,Z4133,Z936,Z936⟩,(R u101 Z1933 101),(R Z2673 u36 36),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3764,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1021,Z4153,Z1021,Z1021⟩,(R u101 Z1996 101),Z2700⟩,⟨⟨Z291,Z3911,Z291,Z291⟩,Z1220,Z2223,(R u57 Z2919 57)⟩,⟨⟨Z522,Z3985,Z522,Z522⟩,(R u32 Z1514 32),Z2373,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u32 Z787 32),Z4061,(R u32 Z787 32),(R u32 Z787 32)⟩,(R Z1788 u36 36),Z2485,Z3501⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2046,Z2778⟩,⟨⟨Z363,Z3931,Z363,Z363⟩,(R u28 Z1300 28),Z2256,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R Z613 u75 75),Z4007,(R Z613 u75 75),(R Z613 u75 75)⟩,(R u32 Z1558 32),Z2394,(R Z3314 u96 96)⟩,⟨⟨Z814,Z4094,Z814,Z814⟩,(R u100 Z1865 100),Z2601,Z3570⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3861,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1110 85),(R u57 Z2076 57),Z2823⟩,⟨⟨(R u65 Z437 65),Z3950,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u28 Z1397 28),(R u101 Z2304 101),Z3052⟩,⟨⟨Z676,Z4025,Z676,Z676⟩,(R u32 (R u28 Z1607 28) 32),Z2420,Z3341⟩,⟨⟨Z903,Z4121,Z903,Z903⟩,(R u101 Z1901 101),(R (R Z2646 u113 113) u123 123),Z3651⟩⟩,⟨⟨⟨Z181,Z3882,Z181,Z181⟩,(R u85 Z1171 85),Z2170,Z2878⟩,⟨⟨Z486,Z3968,Z486,Z486⟩,(R u28 Z1414 28),Z2347,(R Z3183 u58 58)⟩,⟨⟨Z766,Z4043,Z766,Z766⟩,Z1729,Z2457,Z3441⟩,⟨⟨Z956,Z4137,Z956,Z956⟩,(R u101 Z1938 101),Z2678,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3780,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1037 u92 92),Z4157,(R Z1037 u92 92),(R Z1037 u92 92)⟩,Z2011,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z308,Z3916,Z308,Z308⟩,(R Z1229 u96 96),Z2229,(R u57 Z2923 57)⟩,⟨⟨Z531,Z3992,Z531,Z531⟩,Z1519,Z2380,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z792,Z4081,Z792,Z792⟩,(R u100 Z1800 100),Z2541,Z3521⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3828,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1080 21),(R u100 Z2050 100),Z2793⟩,⟨⟨Z388,Z3935,Z388,Z388⟩,(R u122 Z1334 122),(R u100 Z2260 100),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨(R Z617 u92 92),Z4011,(R Z617 u92 92),(R Z617 u92 92)⟩,(R u32 Z1562 32),Z2400,Z3318⟩,⟨⟨(R Z827 u96 96),Z4098,(R Z827 u96 96),(R Z827 u96 96)⟩,(R u100 Z1869 100),Z2616,Z3615⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3866,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u21 Z1142 21),Z2119,Z2840⟩,⟨⟨Z465,Z3954,Z465,Z465⟩,(R u32 (R u28 Z1401 28) 32),Z2329,(R (R Z3103 u92 92) u123 123)⟩,⟨⟨Z708,Z4029,Z708,Z708⟩,(R u32 (R u28 Z1612 28) 32),Z2426,Z3385⟩,⟨⟨Z921,Z4125,Z921,Z921⟩,(R u37 Z1907 37),Z2651,Z3666⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3886,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u32 Z1191 32),Z2191,(R Z2884 u64 64)⟩,⟨⟨Z492,Z3973,Z492,Z492⟩,(R u85 Z1475 85),Z2356,Z3226⟩,⟨⟨Z774,Z4047,Z774,Z774⟩,(R u100 Z1749 100),(R Z2461 u64 64),Z3449⟩,⟨⟨Z970,Z4141,Z970,Z970⟩,(R u37 Z1960 37),Z2682,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z983,Z4146,Z983,Z983⟩,(R u37 Z1971 37),Z2688⟩,⟨⟨Z262,Z3900,Z262,Z262⟩,(R u32 Z1199 32),Z2196,Z2905⟩,⟨⟨Z500,Z3978,Z500,Z500⟩,(R u32 Z1503 32),Z2365,(R Z3235 u64 64)⟩,⟨⟨Z779,Z4054,Z779,Z779⟩,(R u100 Z1754 100),Z2475,Z3463⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3787,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4162,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,Z2031,Z2765⟩,⟨⟨Z331,Z3922,Z331,Z331⟩,(R u57 Z1248 57),Z2239,(R u57 Z2928 57)⟩,⟨⟨Z566,Z3999,Z566,Z566⟩,Z1546,Z2386,Z3296⟩,⟨⟨(R u32 Z797 32),Z4086,(R u32 Z797 32),(R u32 Z797 32)⟩,(R u100 Z1849 100),(R Z2563 u58 58),Z3550⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3835,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1102,(R u100 Z2055 100),Z2804⟩,⟨⟨Z404,Z3940,Z404,Z404⟩,(R (R (R Z1388 u75 75) u89 89) u92 92),(R u100 Z2266 100),(R u57 Z3003 57)⟩,⟨⟨(R Z643 u5 5),Z4016,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1592,Z2412,Z3325⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4114,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u101 Z1890 101),Z2627,Z3632⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3875,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1157 85),(R Z2138 u58 58),Z2858⟩,⟨⟨Z475,Z3959,Z475,Z475⟩,(R u32 (R u28 Z1407 28) 32),Z2340,(R u57 Z3118 57)⟩,⟨⟨Z724,Z4034,Z724,Z724⟩,(R u37 (R u1 Z1666 1) 37),Z2431,Z3418⟩,⟨⟨Z930,Z4130,Z930,Z930⟩,(R u37 Z1913 37),Z2660,Z3694⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3761,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u28 Z991 28),Z4150,(R u28 Z991 28),(R u28 Z991 28)⟩,(R u101 Z1986 101),(R u100 Z2692 100)⟩,⟨⟨Z288,Z3907,Z288,Z288⟩,Z1214,(R (R (R Z2220 u75 75) u105 105) u123 123),Z2909⟩,⟨⟨Z516,Z3982,Z516,Z516⟩,(R u32 Z1511 32),Z2370,Z3246⟩,⟨⟨Z784,Z4058,Z784,Z784⟩,Z1783,Z2482,Z3495⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3816,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u85 Z1066 85),Z4166,(R u85 Z1066 85),(R u85 Z1066 85)⟩,(R u100 Z2043 100),Z2770⟩,⟨⟨(R Z350 u69 69),Z3927,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u28 Z1291 28),Z2253,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z606,Z4003,Z606,Z606⟩,(R u32 Z1554 32),Z2390,Z3304⟩,⟨⟨Z808,Z4090,Z808,Z808⟩,(R u100 Z1861 100),(R Z2590 u113 113),Z3564⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3858,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1107 85),(R u57 Z2067 57),Z2813⟩,⟨⟨(R u1 Z411 1),Z3945,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R (R Z1393 u75 75) u89 89) u123 123),Z2276,(R u57 Z3013 57)⟩,⟨⟨Z650,Z4021,Z650,Z650⟩,Z1598,Z2416,Z3333⟩,⟨⟨Z896,Z4118,Z896,Z896⟩,(R u101 Z1895 101),(R (R Z2642 u113 113) u123 123),Z3644⟩⟩,⟨⟨⟨Z178,Z3879,Z178,Z178⟩,(R u85 Z1168 85),(R Z2143 u58 58),Z2869⟩,⟨⟨Z479,Z3964,Z479,Z479⟩,(R u32 (R u28 Z1411 28) 32),Z2344,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z749,Z4040,Z749,Z749⟩,(R u101 (R u65 Z1692 65) 101),Z2435,Z3427⟩,⟨⟨Z945,Z4134,Z945,Z945⟩,(R u101 Z1934 101),Z2674,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3775,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1022,Z4154,Z1022,Z1022⟩,(R u101 Z1997 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z296 u69 69),Z3913,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1221,Z2224,(R u57 Z2920 57)⟩,⟨⟨Z525,Z3986,Z525,Z525⟩,(R u32 Z1515 32),Z2375,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u32 Z789 32),Z4062,(R u32 Z789 32),(R u32 Z789 32)⟩,(R u100 Z1796 100),Z2486,Z3505⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3825,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1076,Z2047,Z2790⟩,⟨⟨Z369,Z3932,Z369,Z369⟩,(R u28 Z1302 28),(R u100 Z2257 100),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R (R Z614 u75 75) u92 92),Z4008,(R (R Z614 u75 75) u92 92),(R (R Z614 u75 75) u92 92)⟩,(R u32 Z1559 32),Z2395,(R Z3315 u96 96)⟩,⟨⟨Z816,Z4095,Z816,Z816⟩,(R u100 Z1866 100),Z2604,Z3572⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3862,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1111 85),(R u57 Z2080 57),Z2824⟩,⟨⟨(R (R (R Z455 u75 75) u89 89) u105 105),Z3951,(R (R (R Z455 u75 75) u89 89) u105 105),(R (R (R Z455 u75 75) u89 89) u105 105)⟩,(R u28 Z1398 28),(R u101 Z2311 101),(R (R Z3073 u58 58) u64 64)⟩,⟨⟨Z678,Z4026,Z678,Z678⟩,(R u32 Z1608 32),Z2421,Z3349⟩,⟨⟨Z904,Z4122,Z904,Z904⟩,(R u101 (R Z1904 u69 69) 101),Z2647,Z3661⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3883,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1182,Z2175,(R Z2880 u64 64)⟩,⟨⟨Z488,Z3970,Z488,Z488⟩,Z1447,Z2348,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z770,Z4044,Z770,Z770⟩,Z1732,(R Z2458 u64 64),Z3445⟩,⟨⟨Z957,Z4138,Z957,Z957⟩,(R u101 Z1940 101),(R u100 Z2679 100),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3782,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1039 u92 92),Z4158,(R Z1039 u92 92),(R Z1039 u92 92)⟩,Z2019,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z309,Z3918,Z309,Z309⟩,(R Z1230 u96 96),Z2230,(R u57 Z2924 57)⟩,⟨⟨Z532,Z3995,Z532,Z532⟩,Z1520,Z2381,Z3291⟩,⟨⟨(R u32 Z793 32),Z4082,(R u32 Z793 32),(R u32 Z793 32)⟩,(R u100 Z1801 100),Z2547,Z3524⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3829,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1081 21),Z2051,Z2794⟩,⟨⟨Z400,Z3936,Z400,Z400⟩,(R (R Z1335 u89 89) u92 92),Z2262,(R u122 Z2998 122)⟩,⟨⟨Z618,Z4012,Z618,Z618⟩,(R u32 Z1563 32),Z2401,Z3319⟩,⟨⟨Z830,Z4099,Z830,Z830⟩,(R u100 Z1870 100),Z2618,Z3616⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,(R u21 Z1144 21),Z2128,Z2841⟩,⟨⟨Z466,Z3955,Z466,Z466⟩,(R u28 Z1403 28),Z2330,(R u57 Z3106 57)⟩,⟨⟨Z718,Z4030,Z718,Z718⟩,(R u32 (R u28 Z1617 28) 32),Z2427,Z3390⟩,⟨⟨Z922,Z4126,Z922,Z922⟩,(R u37 Z1908 37),Z2652,Z3668⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3895,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1192,Z2192,(R Z2885 u64 64)⟩,⟨⟨Z496,Z3974,Z496,Z496⟩,(R u85 Z1487 85),Z2358,Z3231⟩,⟨⟨(R Z775 u75 75),Z4048,(R Z775 u75 75),(R Z775 u75 75)⟩,(R u100 Z1750 100),Z2469,Z3454⟩,⟨⟨Z971,Z4142,Z971,Z971⟩,(R u37 Z1961 37),(R u100 Z2683 100),Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3758,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z985,Z4147,Z985,Z985⟩,(R u37 Z1972 37),(R u100 Z2689 100)⟩,⟨⟨(R Z270 u5 5),Z3901,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u32 Z1200 32),(R (R Z2217 u105 105) u123 123),Z2906⟩,⟨⟨Z501,Z3979,Z501,Z501⟩,(R u32 Z1504 32),Z2366,(R Z3236 u64 64)⟩,⟨⟨(R u32 Z780 32),Z4055,(R u32 Z780 32),(R u32 Z780 32)⟩,Z1763,Z2476,Z3467⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3789,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u85 Z1060 85),Z4163,(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R Z2033 u36 36),Z2766⟩,⟨⟨Z334,Z3923,Z334,Z334⟩,Z1256,Z2242,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z587,Z4000,Z587,Z587⟩,(R Z1547 u96 96),Z2387,Z3298⟩,⟨⟨Z804,Z4087,Z804,Z804⟩,(R u100 Z1852 100),(R Z2565 u58 58),Z3557⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3840,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1103 85),(R u100 Z2056 100),Z2806⟩,⟨⟨Z405,Z3942,Z405,Z405⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),(R u100 Z2267 100),(R u57 Z3010 57)⟩,⟨⟨Z645,Z4017,Z645,Z645⟩,Z1595,Z2413,Z3327⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4115,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u101 Z1891 101),Z2630,Z3635⟩⟩,⟨⟨⟨Z175,Z3876,Z175,Z175⟩,(R u85 Z1159 85),(R Z2140 u58 58),Z2859⟩,⟨⟨Z476,Z3960,Z476,Z476⟩,(R u28 Z1408 28),Z2341,Z3129⟩,⟨⟨Z746,Z4036,Z746,Z746⟩,(R u37 (R u1 Z1672 1) 37),Z2432,Z3420⟩,⟨⟨Z932,Z4131,Z932,Z932⟩,(R u37 Z1915 37),Z2662,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3762,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1016,Z4151,Z1016,Z1016⟩,(R u101 Z1987 101),(R u100 Z2693 100)⟩,⟨⟨Z289,Z3908,Z289,Z289⟩,Z1215,(R (R Z2221 u75 75) u123 123),Z2910⟩,⟨⟨Z519,Z3983,Z519,Z519⟩,(R u32 Z1512 32),Z2371,Z3247⟩,⟨⟨(R u32 Z785 32),Z4059,(R u32 Z785 32),(R u32 Z785 32)⟩,Z1785,Z2483,Z3496⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3820,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1068 85),Z4167,(R u85 Z1068 85),(R u85 Z1068 85)⟩,(R u100 Z2044 100),Z2771⟩,⟨⟨(R Z352 u69 69),Z3929,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1294,(R u100 Z2254 100),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z609,Z4004,Z609,Z609⟩,(R u32 Z1556 32),Z2391,Z3307⟩,⟨⟨Z810,Z4092,Z810,Z810⟩,(R u100 Z1862 100),Z2594,Z3566⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3859,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1108 85),(R u57 Z2070 57),Z2814⟩,⟨⟨(R u1 Z414 1),Z3947,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u32 (R u28 Z1395 28) 32),(R u37 Z2278 37),(R u57 Z3014 57)⟩,⟨⟨(R Z668 u69 69),Z4023,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1599,Z2417,Z3337⟩,⟨⟨Z898,Z4119,Z898,Z898⟩,(R u101 Z1896 101),(R (R Z2644 u113 113) u123 123),Z3645⟩⟩,⟨⟨⟨Z179,Z3880,Z179,Z179⟩,(R u85 Z1169 85),Z2161,Z2871⟩,⟨⟨Z480,Z3965,Z480,Z480⟩,(R u32 (R u28 Z1412 28) 32),Z2345,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z753,Z4041,Z753,Z753⟩,(R u101 (R u65 Z1698 65) 101),Z2437,Z3430⟩,⟨⟨Z954,Z4135,Z954,Z954⟩,(R u101 Z1936 101),(R u100 Z2676 100),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3776,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1025,Z4155,Z1025,Z1025⟩,(R u101 Z1998 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z298 u69 69),Z3914,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1224,Z2226,(R u57 Z2921 57)⟩,⟨⟨Z528,Z3990,Z528,Z528⟩,(R u32 Z1516 32),Z2376,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z790,Z4063,Z790,Z790⟩,(R u100 Z1797 100),Z2487,Z3506⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3826,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1077 21),(R u100 Z2048 100),Z2791⟩,⟨⟨Z378,Z3933,Z378,Z378⟩,(R Z1313 u58 58),(R u100 Z2258 100),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨(R (R Z615 u75 75) u92 92),Z4009,(R (R Z615 u75 75) u92 92),(R (R Z615 u75 75) u92 92)⟩,(R u32 Z1560 32),Z2398,(R Z3316 u96 96)⟩,⟨⟨Z818,Z4096,Z818,Z818⟩,(R u100 Z1867 100),Z2606,Z3613⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3863,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1130 21),Z2117,Z2829⟩,⟨⟨Z459,Z3952,Z459,Z459⟩,(R u32 (R u28 Z1399 28) 32),(R u101 Z2317 101),(R u122 Z3089 122)⟩,⟨⟨Z694,Z4027,Z694,Z694⟩,(R u32 Z1609 32),Z2424,Z3352⟩,⟨⟨Z906,Z4123,Z906,Z906⟩,Z1905,Z2648,Z3663⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3884,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u32 Z1187 32),Z2179,(R Z2881 u64 64)⟩,⟨⟨Z489,Z3971,Z489,Z489⟩,(R u21 Z1449 21),Z2353,(R Z3208 u125 125)⟩,⟨⟨(R Z772 u75 75),Z4045,(R Z772 u75 75),(R Z772 u75 75)⟩,(R Z1734 u36 36),(R Z2459 u64 64),Z3446⟩,⟨⟨Z967,Z4139,Z967,Z967⟩,Z1957,Z2680,Z3719⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3783,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1040 u92 92),Z4159,(R Z1040 u92 92),(R Z1040 u92 92)⟩,Z2020,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z318,Z3919,Z318,Z318⟩,(R Z1232 u96 96),Z2233,(R u57 Z2925 57)⟩,⟨⟨Z533,Z3996,Z533,Z533⟩,Z1532,Z2382,Z3292⟩,⟨⟨(R u32 Z794 32),Z4083,(R u32 Z794 32),(R u32 Z794 32)⟩,Z1817,Z2551,Z3525⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1082 21),Z2052,Z2795⟩,⟨⟨Z401,Z3937,Z401,Z401⟩,Z1341,(R u100 Z2263 100),(R u57 Z3000 57)⟩,⟨⟨Z619,Z4013,Z619,Z619⟩,Z1569,Z2408,Z3321⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4100,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u37 Z1873 37),Z2619,Z3618⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3871,(R Z165 u36 36),(R Z165 u36 36)⟩,(R u21 Z1145 21),Z2130,Z2850⟩,⟨⟨Z469,Z3956,Z469,Z469⟩,(R u28 Z1404 28),Z2332,(R u57 Z3111 57)⟩,⟨⟨Z720,Z4031,Z720,Z720⟩,(R u32 (R u28 Z1618 28) 32),Z2428,Z3399⟩,⟨⟨Z923,Z4127,Z923,Z923⟩,(R u37 Z1909 37),Z2654,Z3670⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3896,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u32 Z1193 32),Z2193,Z2888⟩,⟨⟨Z497,Z3975,Z497,Z497⟩,(R (R Z1496 u89 89) u125 125),Z2359,(R Z3232 u64 64)⟩,⟨⟨(R Z776 u75 75),Z4049,(R Z776 u75 75),(R Z776 u75 75)⟩,(R u100 Z1751 100),Z2470,Z3458⟩,⟨⟨Z972,Z4143,Z972,Z972⟩,(R u37 Z1962 37),(R u100 Z2685 100),Z3742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3759,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z988,Z4148,Z988,Z988⟩,(R u37 Z1974 37),(R u100 Z2690 100)⟩,⟨⟨Z284,Z3902,Z284,Z284⟩,(R u32 Z1202 32),(R (R Z2218 u75 75) u105 105),Z2907⟩,⟨⟨Z502,Z3980,Z502,Z502⟩,Z1507,Z2368,Z3237⟩,⟨⟨Z781,Z4056,Z781,Z781⟩,Z1765,Z2477,Z3488⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3797,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u85 Z1062 85),Z4164,(R u85 Z1062 85),(R u85 Z1062 85)⟩,(R Z2034 u36 36),Z2767⟩,⟨⟨Z335,Z3924,Z335,Z335⟩,Z1288,(R u100 Z2251 100),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z602,Z4001,Z602,Z602⟩,(R Z1550 u96 96),Z2388,Z3301⟩,⟨⟨Z805,Z4088,Z805,Z805⟩,(R u100 Z1856 100),(R Z2566 u58 58),Z3559⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3841,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1104 85),Z2057,Z2811⟩,⟨⟨Z406,Z3943,Z406,Z406⟩,(R (R (R (R Z1390 u75 75) u89 89) u92 92) u123 123),Z2268,(R u57 Z3011 57)⟩,⟨⟨Z647,Z4018,Z647,Z647⟩,Z1596,Z2414,Z3328⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4116,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u101 Z1892 101),Z2639,Z3641⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3877,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u85 Z1166 85),(R Z2141 u58 58),Z2860⟩,⟨⟨Z477,Z3962,Z477,Z477⟩,(R u28 Z1409 28),Z2342,Z3158⟩,⟨⟨Z747,Z4037,Z747,Z747⟩,(R u37 (R u1 Z1677 1) 37),Z2433,Z3424⟩,⟨⟨Z934,Z4132,Z934,Z934⟩,(R u101 Z1932 101),Z2665,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1018,Z4152,Z1018,Z1018⟩,(R u101 Z1995 101),Z2695⟩,⟨⟨Z290,Z3909,Z290,Z290⟩,Z1218,(R (R (R Z2222 u75 75) u105 105) u123 123),Z2911⟩,⟨⟨Z521,Z3984,Z521,Z521⟩,(R u32 Z1513 32),Z2372,Z3257⟩,⟨⟨Z786,Z4060,Z786,Z786⟩,(R Z1787 u36 36),Z2484,Z3500⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3822,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1073 85),Z2045,Z2777⟩,⟨⟨Z353,Z3930,Z353,Z353⟩,Z1296,Z2255,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R (R Z612 u75 75) u92 92),Z4006,(R (R Z612 u75 75) u92 92),(R (R Z612 u75 75) u92 92)⟩,(R u32 Z1557 32),Z2392,(R Z3313 u96 96)⟩,⟨⟨Z812,Z4093,Z812,Z812⟩,(R u100 Z1863 100),Z2600,Z3569⟩⟩,⟨⟨⟨Z113,Z3860,Z113,Z113⟩,(R u85 Z1109 85),(R u57 Z2074 57),Z2815⟩,⟨⟨(R u1 Z420 1),Z3948,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u28 Z1396 28),(R u37 Z2290 37),(R u57 Z3015 57)⟩,⟨⟨Z671,Z4024,Z671,Z671⟩,(R Z1603 u96 96),Z2418,Z3339⟩,⟨⟨Z901,Z4120,Z901,Z901⟩,(R u101 Z1898 101),(R Z2645 u123 123),Z3649⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3881,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1170 85),(R Z2165 u105 105),Z2875⟩,⟨⟨Z481,Z3967,Z481,Z481⟩,(R u32 (R u28 Z1413 28) 32),Z2346,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z760,Z4042,Z760,Z760⟩,Z1712,(R Z2456 u64 64),Z3433⟩,⟨⟨Z955,Z4136,Z955,Z955⟩,(R u101 Z1937 101),Z2677,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3778,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1036 u92 92),Z4156,(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R u101 Z2000 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z305,Z3915,Z305,Z305⟩,Z1227,Z2227,(R u57 Z2922 57)⟩,⟨⟨Z530,Z3991,Z530,Z530⟩,Z1518,Z2378,(R Z3261 u125 125)⟩,⟨⟨(R u32 Z791 32),Z4064,(R u32 Z791 32),(R u32 Z791 32)⟩,(R u100 Z1799 100),(R u57 Z2490 57),Z3517⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3827,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1079 21),(R u100 Z2049 100),Z2792⟩,⟨⟨Z383,Z3934,Z383,Z383⟩,(R u122 Z1333 122),Z2259,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R (R Z616 u75 75) u92 92),Z4010,(R (R Z616 u75 75) u92 92),(R (R Z616 u75 75) u92 92)⟩,(R u32 Z1561 32),Z2399,Z3317⟩,⟨⟨Z821,Z4097,Z821,Z821⟩,(R u100 Z1868 100),Z2615,Z3614⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3864,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1133 21),Z2118,Z2837⟩,⟨⟨Z463,Z3953,Z463,Z463⟩,(R u32 (R u28 Z1400 28) 32),(R (R Z2325 u105 105) u125 125),(R u122 Z3090 122)⟩,⟨⟨Z697,Z4028,Z697,Z697⟩,(R u32 (R u28 Z1611 28) 32),Z2425,Z3380⟩,⟨⟨Z920,Z4124,Z920,Z920⟩,(R u37 Z1906 37),Z2649,Z3665⟩⟩,⟨⟨⟨Z184,Z3885,Z184,Z184⟩,(R u32 Z1190 32),Z2188,(R Z2883 u64 64)⟩,⟨⟨Z491,Z3972,Z491,Z491⟩,(R u21 Z1458 21),Z2354,Z3211⟩,⟨⟨(R Z773 u75 75),Z4046,(R Z773 u75 75),(R Z773 u75 75)⟩,(R Z1735 u36 36),(R Z2460 u64 64),Z3447⟩,⟨⟨Z969,Z4140,Z969,Z969⟩,(R u37 Z1959 37),(R u100 Z2681 100),Z3721⟩⟩⟩,⟨⟨⟨⟨Z35,Z3784,Z35,Z35⟩,⟨(R Z1041 u92 92),Z4160,(R Z1041 u92 92),(R Z1041 u92 92)⟩,Z2025,Z2753⟩,⟨⟨(R Z322 u5 5),Z3920,(R Z322 u5 5),(R Z322 u5 5)⟩,(R u57 Z1239 57),Z2235,(R u57 Z2926 57)⟩,⟨⟨Z536,Z3997,Z536,Z536⟩,Z1536,Z2383,Z3293⟩,⟨⟨Z795,Z4084,Z795,Z795⟩,(R u100 Z1847 100),Z2553,Z3528⟩⟩,⟨⟨⟨Z87,Z3831,Z87,Z87⟩,(R u21 Z1083 21),Z2053,Z2799⟩,⟨⟨Z402,Z3938,Z402,Z402⟩,(R u28 Z1349 28),(R u100 Z2264 100),(R u57 Z3001 57)⟩,⟨⟨Z621,Z4014,Z621,Z621⟩,Z1572,Z2409,Z3322⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4101,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u37 (R Z1888 u5 5) 37),Z2620,Z3619⟩⟩,⟨⟨⟨Z172,Z3873,Z172,Z172⟩,Z1154,Z2132,Z2855⟩,⟨⟨Z472,Z3957,Z472,Z472⟩,(R u32 (R u28 Z1405 28) 32),Z2335,(R u57 Z3112 57)⟩,⟨⟨Z722,Z4032,Z722,Z722⟩,(R (R u32 Z1630 32) u64 64),Z2429,Z3412⟩,⟨⟨Z924,Z4128,Z924,Z924⟩,(R u37 Z1910 37),Z2656,Z3689⟩⟩,⟨⟨⟨Z258,Z3897,Z258,Z258⟩,(R u32 Z1196 32),Z2194,Z2891⟩,⟨⟨Z498,Z3976,Z498,Z498⟩,Z1500,Z2361,(R Z3233 u64 64)⟩,⟨⟨Z777,Z4051,Z777,Z777⟩,(R u100 Z1752 100),Z2471,Z3460⟩,⟨⟨Z980,Z4144,Z980,Z980⟩,(R u37 Z1969 37),Z2686,Z3746⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
