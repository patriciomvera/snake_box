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
private def s2751072 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1613893) (lf 69826438291535) (lf 136350717116456)) (node (lf 46730922074117) (lf 1712209) (lf 1711436586065690716) (lf 46730922074117)) (node (lf 1368227) (lf 123709622509769) (lf 3522881) (lf 1368227)) (node (lf 1482805) (lf 13134550210374361710628) (lf 3539321) (lf 1482805))) (node (node (lf 10000343173) (lf 56630687883271) (lf 13577312605488242360368) (lf 139650057355316)) (node (lf 117658348568710) (lf 132505178579145) (lf 1153061708313116862) (lf 117658348568710)) (node (lf 127005875314855) (lf 68725987057693) (lf 3490127) (lf 127005875314855)) (node (lf 991285) (lf 1071984270166769830) (lf 98965710602256) (lf 991285))) (node (node (lf 40133852209157) (lf 119310502125705) (lf 811091) (lf 126457259802696)) (node (lf 1302559) (lf 12544200349672429731908) (lf 3326211) (lf 1302559)) (node (lf 1417261) (lf 69825364418591) (lf 3440993) (lf 1417261)) (node (lf 8389107741) (lf 136904835915977) (lf 15301640216) (lf 8389107741))) (node (node (lf 43432789811215) (lf 7315497029) (lf 8523800631) (lf 131956428636256)) (node (lf 2214830105) (lf 53332287348821) (lf 3227943) (lf 2214830105)) (node (lf 11879702695) (lf 123710025179345) (lf 3342703) (lf 11879702695)) (node (lf 105015642808479) (lf 1941613) (lf 92369580261406) (lf 105015642808479)))) (node (node (node (lf 1597573) (lf 55531042021381) (lf 132507192058031) (lf 13087703092)) (node (lf 46732801122309) (lf 62127843434513) (lf 1711436585126035516) (lf 46732801122309)) (node (lf 88255274378863047984037892) (lf 136904298930377) (lf 3227975) (lf 88255274378863047984037892)) (node (lf 3557072917) (lf 61029942616135) (lf 3416479) (lf 3557072917))) (node (node (lf 13221666949) (lf 127007486189767) (lf 141303419363505) (lf 136351656640566)) (node (lf 32437673631771) (lf 123709085524113) (lf 141304358969569) (lf 32437673631771)) (node (lf 1384489) (lf 123709890977949) (lf 3424597) (lf 1384489)) (node (lf 991273) (lf 66527500755045) (lf 10603446296) (lf 991273))) (node (node (lf 92918464454791) (lf 8560262142083443769480) (lf 2072825) (lf 138551887888456)) (node (lf 12819112095) (lf 12544200349672429617172) (lf 3514795) (lf 12819112095)) (node (lf 7315365933) (lf 123710025162959) (lf 3342691) (lf 7315365933)) (node (lf 103915996946589) (lf 136904835899561) (lf 16107044888) (lf 103915996946589))) (node (node (lf 7674566190327676371080) (lf 15906480269) (lf 8121147481) (lf 131956697071716)) (node (lf 6509830169) (lf 53332287348809) (lf 3309867) (lf 6509830169)) (node (lf 16040583343) (lf 9445746397716005126304) (lf 3457393) (lf 16040583343)) (node (lf 4228358193) (lf 68727060930605) (lf 11275624488) (lf 4228358193)))) (node (node (node (lf 1597587) (lf 125907571875973) (lf 1974385) (lf 123157382692916)) (node (lf 954862087049461892) (lf 53331750363153) (lf 14093884496544902398014) (lf 954862087049461892)) (node (lf 125905424130181) (lf 14967087323) (lf 3408201) (lf 125905424130181)) (node (lf 12819292327) (lf 108203214782563847118798886) (lf 3539325) (lf 12819292327))) (node (node (lf 2617319431) (lf 8486466157489704943750) (lf 9445818464106941382832) (lf 15436636262)) (node (lf 120407194837147) (lf 5839167571) (lf 1157564759124345056) (lf 120407194837147)) (node (lf 1044928033423917192) (lf 53332690001999) (lf 3359063) (lf 1044928033423917192)) (node (lf 12819341499) (lf 62129454227529) (lf 12080021528) (lf 12819341499))) (node (node (lf 110512261111941) (lf 1679555) (lf 2072757) (lf 126458065109076)) (node (lf 1318945) (lf 12617996333166656897094) (lf 3326223) (lf 1318945)) (node (lf 12684992677) (lf 140202699612319) (lf 3457381) (lf 12684992677)) (node (lf 8523341883) (lf 132506789159081) (lf 98966515908636) (lf 8523341883))) (node (node (lf 3422724115) (lf 7449731143) (lf 17249018073) (lf 136354877866086)) (node (lf 123705863954577) (lf 66526963769429) (lf 3277107) (lf 123705863954577)) (node (lf 7583703057) (lf 106993846205060452603936802) (lf 3506547) (lf 7583703057)) (node (lf 499745) (lf 132507057627309) (lf 15436374118) (lf 499745)))) (node (node (node (lf 2483101701) (lf 56630687899719) (lf 62129454063665) (lf 15772057652)) (node (lf 12282224775) (lf 132505178595529) (lf 140203773386943) (lf 12282224775)) (node (lf 88858040197222780681601030) (lf 51133398294557) (lf 3244363) (lf 88858040197222780681601030)) (node (lf 450585) (lf 130857454854342) (lf 3441023) (lf 450585))) (node (node (lf 13355786375) (lf 99135754527523827993837576) (lf 974931) (lf 116561655005256)) (node (lf 6936696433977169445004) (lf 5839151123) (lf 3227907) (lf 6936696433977169445004)) (node (lf 10994736881380318609442) (lf 69825364451415) (lf 3490135) (lf 10994736881380318609442)) (node (lf 68723570860085) (lf 128108608659625) (lf 13422362648) (lf 68723570860085))) (node (node (lf 86321394720901) (lf 1679437) (lf 8121147495) (lf 125358687682646)) (node (lf 2214846489) (lf 14564384967) (lf 3326241) (lf 2214846489)) (node (lf 15906218125) (lf 1843297) (lf 3424615) (lf 15906218125)) (node (lf 8523341855) (lf 876643) (lf 125354795368476) (lf 8523341855))) (node (node (lf 46730922074131) (lf 16040730831) (lf 8389615675) (lf 136355548954736)) (node (lf 319523) (lf 66526426865689) (lf 3350935) (lf 319523)) (node (lf 97318390276241) (lf 55531981545509) (lf 3424633) (lf 97318390276241)) (node (lf 680003) (lf 69826572574823) (lf 98967321215016) (lf 680003))))) (node (node (node (node (lf 1106053) (lf 46734412161093) (lf 110620845065368920025317422) (lf 139649252048936)) (node (lf 46732801155093) (lf 53331750412361) (lf 1711436586065690684) (lf 46732801155093)) (node (lf 1351717) (lf 136904298930391) (lf 3547567) (lf 1351717)) (node (lf 3557187621) (lf 13134568226422339960868) (lf 3187075) (lf 3557187621))) (node (node (lf 11074084997) (lf 98530627489893313900199942) (lf 13577312604388730732592) (lf 109963377180726)) (node (lf 117659959181446) (lf 114912724066449) (lf 140203706269886) (lf 117659959181446)) (node (lf 127004935774343) (lf 68725718556749) (lf 3178833) (lf 127004935774343)) (node (lf 3557105689) (lf 130857387475110) (lf 123154966773776) (lf 3557105689))) (node (node (lf 40133852274697) (lf 8560262142083443769540) (lf 811059) (lf 13422649416)) (node (lf 10551960982613844549658) (lf 12544200349672429731860) (lf 3350935) (lf 10551960982613844549658)) (node (lf 3288703013) (lf 69825364353055) (lf 3473761) (lf 3288703013)) (node (lf 68723570810909) (lf 136904835915945) (lf 15435874328) (lf 68723570810909))) (node (node (lf 9961593097067841052678) (lf 7315628109) (lf 7986798679) (lf 136354475212896)) (node (lf 6509830173) (lf 48934106603593) (lf 3309863) (lf 6509830173)) (node (lf 12819243183) (lf 9445746397716005191888) (lf 3375473) (lf 12819243183)) (node (lf 140200551833775) (lf 68727060930661) (lf 98966650126366) (lf 140200551833775)))) (node (node (node (lf 1335431) (lf 97926681079912863791333380) (lf 140203907735759) (lf 109963242962996)) (node (lf 99516339626131) (lf 53331750395977) (lf 2089087) (lf 99516339626131)) (node (lf 99517413531813) (lf 1008925627905638600) (lf 3293511) (lf 99517413531813)) (node (lf 11363464594523139899412) (lf 57731273252903) (lf 3441021) (lf 11363464594523139899412))) (node (node (lf 13221798021) (lf 127008023060679) (lf 132507191877809) (lf 138550679928886)) (node (lf 50029859676187) (lf 132505178546321) (lf 141304358904033) (lf 50029859676187)) (node (lf 22542605918217) (lf 123709890863261) (lf 3473749) (lf 22542605918217)) (node (lf 991257) (lf 57731273498697) (lf 286744) (lf 991257))) (node (node (lf 110512261111943) (lf 8560262142083443753096) (lf 2040037) (lf 139651399532616)) (node (lf 10671579279) (lf 1761367) (lf 3383707) (lf 10671579279)) (node (lf 11879686309) (lf 140202833862871) (lf 3375461) (lf 11879686309)) (node (lf 139100905971885) (lf 128108474212521) (lf 16643981336) (lf 139100905971885))) (node (node (lf 7674638256168252850316) (lf 5436465223) (lf 8121032793) (lf 136354743648356)) (node (lf 6509830161) (lf 53332287348761) (lf 3326251) (lf 6509830161)) (node (lf 1450033) (lf 9445746397715736690848) (lf 3482023) (lf 1450033)) (node (lf 4228358177) (lf 68726792429645) (lf 12080021539) (lf 4228358177)))) (node (node (node (lf 873787397950718084) (lf 8412670172895966150788) (lf 62129856946257) (lf 125356405981236)) (node (lf 12282224787) (lf 62127843385361) (lf 14093884496544365527102) (lf 12282224787)) (node (lf 99517413499013) (lf 1810525) (lf 3424585) (lf 99517413499013)) (node (lf 12752183462) (lf 108203214755541699262988326) (lf 3359103) (lf 12752183462))) (node (node (lf 4765048839) (lf 1646665) (lf 9445818463007429755056) (lf 16643981379)) (node (lf 1286173) (lf 6107603027) (lf 1157563659344281824) (lf 1286173)) (node (lf 1044931881915957384) (lf 69825498701911) (lf 3408215) (lf 1044931881915957384)) (node (lf 104466222637210) (lf 66527500738633) (lf 12214255640) (lf 104466222637210))) (node (node (lf 110512261177481) (lf 1695939) (lf 1876149) (lf 131955623329876)) (node (lf 18144022470681) (lf 12618104422856315822162) (lf 3408153) (lf 18144022470681)) (node (lf 11611185293) (lf 140202699579599) (lf 3506533) (lf 11611185293)) (node (lf 8523341879) (lf 136904835670185) (lf 109961632350236) (lf 8523341879))) (node (node (lf 1220755) (lf 7449862223) (lf 140754200363224) (lf 139653412798566)) (node (lf 123705863938193) (lf 53332287332377) (lf 3309875) (lf 123705863938193)) (node (lf 97318524493969) (lf 1876069) (lf 3252619) (lf 97318524493969)) (node (lf 1441185969645944864) (lf 9298240007368015970476) (lf 16643981347) (lf 1441185969645944864)))) (node (node (node (lf 2483134469) (lf 47833655336967) (lf 13577312605488510992464) (lf 131953475846196)) (node (lf 14429708423) (lf 132506252353743) (lf 140754603065566) (lf 14429708423)) (node (lf 100617059377319) (lf 53332555767885) (lf 3293515) (lf 100617059377319)) (node (lf 991287) (lf 130857454854310) (lf 3473791) (lf 991287))) (node (node (lf 1630343) (lf 99135754527527676485877768) (lf 1007715) (lf 117661166649416)) (node (lf 8117288054694580748428) (lf 1744981) (lf 3252619) (lf 8117288054694580748428)) (node (lf 1532077) (lf 52232909938719) (lf 3318163) (lf 1532077)) (node (lf 68723570860061) (lf 136905372803303) (lf 14227767320) (lf 68723570860061))) (node (node (lf 112710479126669) (lf 5436448837) (lf 8121147479) (lf 126458199326806)) (node (lf 53328528793625) (lf 14967038151) (lf 3178789) (lf 53328528793625)) (node (lf 7449468967) (lf 12986944728738600517712) (lf 3457383) (lf 7449468967)) (node (lf 69823216672799) (lf 1007723) (lf 126454307012636) (lf 69823216672799))) (node (node (lf 46731190509587) (lf 14966972615) (lf 2072701) (lf 139654083887216)) (node (lf 417827) (lf 53332287234073) (lf 3375425) (lf 417827)) (node (lf 132503030833321) (lf 59930430971973) (lf 3449251) (lf 132503030833321)) (node (lf 811075) (lf 62129856897103) (lf 100066832859176) (lf 811075))))) (node (node (node (node (lf 1204357) (lf 55531042054213) (lf 140203907735783) (lf 100067638165556)) (node (lf 46731190509573) (lf 44535523123217) (lf 1711436586065559612) (lf 46731190509573)) (node (lf 55528894275589) (lf 136903762043081) (lf 3227973) (lf 55528894275589)) (node (lf 33538661834773) (lf 1062977070777794724) (lf 3375485) (lf 33538661834773))) (node (node (lf 13221568645) (lf 98531217785703672605851654) (lf 141303419363561) (lf 126456051843126)) (node (lf 10330573015638421438472) (lf 123709085556881) (lf 141304359002361) (lf 10330573015638421438472)) (node (lf 127005875364007) (lf 51132995575837) (lf 3375445) (lf 127005875364007)) (node (lf 8120606745) (lf 1908841) (lf 136349106503696) (lf 8120606745))) (node (node (lf 40134926082057) (lf 8560226109437932765320) (lf 679987) (lf 131954818023496)) (node (lf 10551960982613844549646) (lf 12544182333624451366932) (lf 3416479) (lf 10551960982613844549646)) (node (lf 3020201997) (lf 123710025195735) (lf 3490145) (lf 3020201997)) (node (lf 103916399665309) (lf 128108608430249) (lf 876568) (lf 103916399665309))) (node (node (lf 96217938927759) (lf 7315496973) (lf 7986667575) (lf 126459138850916)) (node (lf 2214797329) (lf 66526426882133) (lf 3162411) (lf 2214797329)) (node (lf 16040468655) (lf 8302034753247350751392) (lf 3408241) (lf 16040468655)) (node (lf 140200551833759) (lf 62129722662989) (lf 136350046027806) (lf 140200551833759)))) (node (node (node (lf 1597575) (lf 125907840344261) (lf 8855513644349823500462) (lf 116560312827956)) (node (lf 99516339626117) (lf 62128917192781) (lf 14093884496544902529118) (lf 99516339626117)) (node (lf 95119098552453) (lf 1117015867454570708) (lf 3342663) (lf 95119098552453)) (node (lf 103366241058964) (lf 61029808365639) (lf 3473789) (lf 103366241058964))) (node (node (lf 7231862348606289805445) (lf 7896134315035445444742) (lf 141303419117745) (lf 139650191573046)) (node (lf 87421711769747) (lf 132506252353681) (lf 141304224751857) (lf 87421711769747)) (node (lf 792726454291169416) (lf 1826911) (lf 3490133) (lf 792726454291169416)) (node (lf 8120508441) (lf 62129454243913) (lf 1335320) (lf 8120508441))) (node (node (lf 92918464454789) (lf 12175328519692063703106) (lf 2040021) (lf 123159530176596)) (node (lf 12819095707) (lf 52232775721031) (lf 3178761) (lf 12819095707)) (node (lf 12685025453) (lf 123710025162911) (lf 3391845) (lf 12685025453)) (node (lf 1135011022429913260) (lf 136905372803273) (lf 16912449560) (lf 1135011022429913260))) (node (node (lf 7674638256168252850312) (lf 7449747535) (lf 1693419988264484952) (lf 139653278580836)) (node (lf 87046200935750735069642768) (lf 48934106505241) (lf 3522863) (lf 87046200935750735069642768)) (node (lf 7583703087) (lf 9445746396616225063072) (lf 3359091) (lf 7583703087)) (node (lf 516145) (lf 68726792429613) (lf 12080930868) (lf 516145)))) (node (node (node (lf 1089541) (lf 1630279) (lf 62129722695761) (lf 126455917625396)) (node (lf 14429708435) (lf 62128917192721) (lf 14093884494345342271550) (lf 14429708435)) (node (lf 8412526040113556504708) (lf 53332555817045) (lf 3457353) (lf 8412526040113556504708)) (node (lf 450613) (lf 108203214782563847118569510) (lf 3383707) (lf 450613))) (node (node (lf 1122439) (lf 44535120453701) (lf 1007735) (lf 16644595832)) (node (lf 85837127663781805736280084) (lf 5704933395) (lf 3162371) (lf 85837127663781805736280084)) (node (lf 1044931881915941000) (lf 53332690001951) (lf 3424599) (lf 1044931881915941000)) (node (lf 1548349) (lf 66528037642313) (lf 548888) (lf 1548349))) (node (node (lf 42333143965709) (lf 1794243) (lf 1745077) (lf 136353669906516)) (node (lf 18144022470673) (lf 12618104419557713788998) (lf 3522845) (lf 18144022470673)) (node (lf 15906218149) (lf 140202699579551) (lf 3359079) (lf 15906218149)) (node (lf 4228243487) (lf 893035) (lf 116558702215196) (lf 4228243487))) (node (node (lf 1269907) (lf 100949364644900102929432590) (lf 8523849851) (lf 16643981419)) (node (lf 88521290514576) (lf 66526426865737) (lf 3424565) (lf 88521290514576)) (node (lf 132503030849705) (lf 59930162520133) (lf 3375481) (lf 132503030849705)) (node (lf 565315) (lf 9298226494919463764140) (lf 16644333688) (lf 565315)))) (node (node (node (lf 4630683653) (lf 56629748359175) (lf 13577312605488510992432) (lf 136351522422836)) (node (lf 14429905055) (lf 123709085573265) (lf 140754603065534) (lf 14429905055)) (node (lf 127005338443943) (lf 68725987057749) (lf 3342667) (lf 127005338443943)) (node (lf 434217) (lf 1071984270166769830) (lf 3506559) (lf 434217))) (node (node (lf 1122313) (lf 99135754527527676485861384) (lf 1007699) (lf 123158724870216)) (node (lf 8117414157133615939732) (lf 48933972254741) (lf 3260675) (lf 8117414157133615939732)) (node (lf 1532079) (lf 69825364418639) (lf 3375457) (lf 1532079)) (node (lf 8389107765) (lf 132506789404873) (lf 14362001432) (lf 8389107765))) (node (node (lf 95118293049477) (lf 6241787981) (lf 8523800679) (lf 136353804124246)) (node (lf 2214846481) (lf 122060287959238) (lf 3227941) (lf 2214846481)) (node (lf 7449600047) (lf 12986944728738600517664) (lf 3342701) (lf 7449600047)) (node (lf 105015911309471) (lf 1941739) (lf 136349911810076) (lf 105015911309471))) (node (node (lf 46732801122323) (lf 16040714439) (lf 68727732019293) (lf 138555109113976)) (node (lf 811043) (lf 66526426767385) (lf 3408193) (lf 811043)) (node (lf 132503030800529) (lf 13134568226422340206660) (lf 3473785) (lf 132503030800529)) (node (lf 1614019) (lf 62129856897071) (lf 13087604776) (lf 1614019))))) (node (node (node (node (lf 1335429) (lf 55531042086981) (lf 132507192058063) (lf 12080144436)) (node (lf 46732801187861) (lf 62128917192783) (lf 14020088513050138345532) (lf 46732801187861)) (node (lf 88253503491431971867082756) (lf 136903762026697) (lf 3162439) (lf 88253503491431971867082756)) (node (lf 29140480991253) (lf 1892455) (lf 3391869) (lf 29140480991253))) (node (node (lf 11074183301) (lf 118211393167559) (lf 141303419363537) (lf 131953610063926)) (node (lf 17044376608787) (lf 132506252353737) (lf 141304358969585) (lf 17044376608787)) (node (lf 127005875298439) (lf 68725718556701) (lf 3391829) (lf 127005875298439)) (node (lf 335897) (lf 62129454243941) (lf 10469212184) (lf 335897))) (node (node (lf 79791760605864921497911300) (lf 8560262138234951729288) (lf 13651140118577370775602) (lf 136352864600136)) (node (lf 10805829787) (lf 12544200348022960848916) (lf 3449251) (lf 10805829787)) (node (lf 7315234853) (lf 140202833862875) (lf 3514795) (lf 7315234853)) (node (lf 139100906021045) (lf 132506789388457) (lf 1925144) (lf 139100906021045))) (node (node (lf 44531361882121) (lf 14027432133) (lf 2039929) (lf 15301697636)) (node (lf 53328528744465) (lf 48934106603545) (lf 3244331) (lf 53328528744465)) (node (lf 16040452263) (lf 9445746397716005191840) (lf 3441009) (lf 16040452263)) (node (lf 516157) (lf 68727060930637) (lf 138549069316126) (lf 516157)))) (node (node (node (lf 1335443) (lf 112713432342661) (lf 9372026984762365821102) (lf 117659824472116)) (node (lf 954848892909928580) (lf 62128917192777) (lf 14093884496544902529086) (lf 954848892909928580)) (node (lf 99517145063557) (lf 6376104027) (lf 3375433) (lf 99517145063557)) (node (lf 1499191) (lf 108203214782563847118798918) (lf 3506557) (lf 1499191))) (node (node (lf 1105927) (lf 8486430125394151096454) (lf 9445818464107210014928) (lf 13423370312)) (node (lf 102815008792731) (lf 8855378520966094717072) (lf 141303956250849) (lf 102815008792731)) (node (lf 1044931881915957412) (lf 53332690034775) (lf 3539285) (lf 1044931881915957412)) (node (lf 4228341811) (lf 66528037642341) (lf 11274616856) (lf 4228341811))) (node (node (lf 110510650499205) (lf 1695949) (lf 2039989) (lf 125358553464916)) (node (lf 14966841503) (lf 103367511432038939215151174) (lf 3326221) (lf 14966841503)) (node (lf 15906250925) (lf 140202699612375) (lf 3424613) (lf 15906250925)) (node (lf 1564735) (lf 136905372803241) (lf 17046683672) (lf 1564735))) (node (node (lf 7674638256168252833928) (lf 6375989319) (lf 17249018089) (lf 131956831289446)) (node (lf 123705863954589) (lf 53332287332425) (lf 3227955) (lf 123705863954589)) (node (lf 7583703085) (lf 6913040483) (lf 3391859) (lf 7583703085)) (node (lf 499761) (lf 110016382146554406048989228) (lf 13423108168) (lf 499761)))) (node (node (node (lf 872488965) (lf 56630151028807) (lf 62129722499121) (lf 12080472116)) (node (lf 14429905043) (lf 101553310987325458780586000) (lf 141304358887615) (lf 14429905043)) (node (lf 1368103) (lf 68725718605909) (lf 3490121) (lf 1368103)) (node (lf 3691421721) (lf 131407277777095) (lf 3408255) (lf 3691421721))) (node (node (lf 11208302727) (lf 99135754527527676485877828) (lf 974947) (lf 16913031292)) (node (lf 85837127663781805736230924) (lf 6107619411) (lf 3187075) (lf 85837127663781805736230924)) (node (lf 876603) (lf 69825498701855) (lf 3473751) (lf 876603)) (node (lf 8389107771) (lf 62129453998121) (lf 1597464) (lf 8389107771))) (node (node (lf 9887797121270329483268) (lf 1053962173398220994) (lf 8523817079) (lf 138552693194836)) (node (lf 2214846493) (lf 12618104422856315822150) (lf 3522847) (lf 2214846493)) (node (lf 15906349229) (lf 140202699514015) (lf 3408231) (lf 15906349229)) (node (lf 8523341871) (lf 909419) (lf 117658213859356) (lf 8523341871))) (node (node (lf 1220629) (lf 14027448519) (lf 8389615707) (lf 16644923512)) (node (lf 303139) (lf 48933972287513) (lf 3506485) (lf 303139)) (node (lf 132503030849681) (lf 59930162520101) (lf 3408249) (lf 132503030849681)) (node (lf 581699) (lf 1957999) (lf 16912769148) (lf 581699)))) (node (node (node (lf 9463472261) (lf 56630687948871) (lf 13577312605488510795824) (lf 138550545711156)) (node (lf 14429905031) (lf 123709085556937) (lf 140754602934462) (lf 14429905031)) (node (lf 100616656707719) (lf 53332555767837) (lf 3457359) (lf 100616656707719)) (node (lf 434201) (lf 127558852591782) (lf 9663873040) (lf 434201))) (node (node (lf 40133852209159) (lf 110514274869385) (lf 1007667) (lf 125357748158536)) (node (lf 8117414157133615890572) (lf 51132995510293) (lf 3293443) (lf 8117414157133615890572)) (node (lf 1053944579064430754) (lf 52232641437727) (lf 3408225) (lf 1053944579064430754)) (node (lf 8389107757) (lf 132506789404841) (lf 15033171992) (lf 8389107757))) (node (node (lf 25840603766799) (lf 6241755205) (lf 8523800663) (lf 126458870415456)) (node (lf 6509830175) (lf 1777753) (lf 3309861) (lf 6509830175)) (node (lf 91277957943850287122137102) (lf 12986944727638820388896) (lf 3285391) (lf 91277957943850287122137102)) (node (lf 140200551866551) (lf 1958123) (lf 138548935098396) (lf 140200551866551))) (node (node (lf 46731190542357) (lf 16040845519) (lf 68726792364093) (lf 139654620758136)) (node (lf 1351843) (lf 136903762043093) (lf 3473729) (lf 1351843)) (node (lf 92484965266054652776169490) (lf 13134568226422340206628) (lf 3506553) (lf 92484965266054652776169490)) (node (lf 1630403) (lf 69826572574767) (lf 117659019165736) (lf 1630403))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a0610c82e9059d 0x1a0e10f8331059d 0x23408981c90319 0x234087818c8227) (w 0x1a1e23a84908d0b 0xb4a0edc46103b6 0x54c05c44618562 0x10f4160415382a2)) (q (w 0xf1412246898902 0x1a362c4854c8d17 0x10e4168468f8aca 0xcd417582d185ae) (w 0x1a461a982dc85af 0x143c349c5950a61 0x1a5e2c485868d2b 0xd7424086998a7e))) (q (q (w 0x1a761fc848e8d37 0x1a7e15882e30585 0x1614350c5950b25 0x1a9634b85648d47) (w 0x187a353c41b0902 0x1aae30e86a98892 0x1ab622784510cf9 0x1832357c36f071d)) (q (w 0xc1e30e860b060e 0x172c2dc83090b7d 0x164c2ca85748d63 0x14c42ca85248d67) (w 0x1ade2c484fc8d6b 0x164c35cc5950a79 0x1af635a82c48d77 0x15b6265856d088d)))) (q (q (q (w 0x14da35fc4a508e5 0x11ca360c55b0ad6 0x162429346c387a6 0x14c2363c53f0d8b) (w 0x1b2616786b98d72 0x8ac365c121073d 0x16f42dc85af0d9b 0x1512367c5b30b86)) (q (w 0xf1436745458a8e 0x1b3e2e185b90b5e 0x1232294c57b0a51 0x74c24846d1887a) (w 0x1b4e2ca858483a7 0x158a36ac3cd08e5 0x113c35446d78b2a 0x13a429d851a8db3))) (q (q (w 0x182a36dc139049a 0x42c0c646dd889e 0x4e426184ea8dbf 0x91c133824889d7) (w 0x1b860a5813e84cf 0x18d62fa86350025 0x1b8e2a8856b0a55 0x1702372c6c706bd)) (q (w 0xe82373c5c9075e 0x77c09f46e98242 0x1bb637282c88dd7 0x15da377c5470a59) (w 0x16542aa46f18d8a 0x13a627481388de7 0x123c2c9c6d70b25 0xf1409181328daf))))) (q (q (q (q (w 0x1bde378846c8deb 0x122237cc57b0b15 0x10d424246fb87c6 0x16e417785ba8dfb) (w 0x1ade35b85868dff 0x14d2380c0df0b51 0x1c162cc87038af6 0x15ec2894707859e)) (q (w 0x12e2385c5410e13 0x72c09f470d8ae6 0x1c3428c41c7838e 0x12120e5c24d0002) (w 0x1c3e1af870d8d32 0xb3a388c5730a31 0x1c5622f87138666 0x1c5e29385890a21))) (q (q (w 0x124238cc1950b65 0x130c260471b8d76 0x130e220837c8983 0x1314293854d0582) (w 0x1c7634985848a9b 0x1a1a38fc5470a71 0x16641ae848503d6 0x132c263853d0b0a)) (q (w 0x117c16785310a6a 0x7ae18e84750562 0xb0a265c4750901 0xd7a390c31f010e) (w 0x4842d746998d32 0x16c40ca819d0b66 0x1b241ae4723889e 0x1c960cc86048d93)))) (q (q (q (w 0xd72393c28f06bd 0x53c217470d8e1a 0x1ae41ae47298862 0x10bc39483f48e57) (w 0x1ca61f4848287eb 0x151c28b472d837a 0x1c960cf87248a2f 0x814160472f889e)) (q (w 0x1cce03f85d08e63 0xb0a39ac5290b15 0x14b439bc485087a 0x13dc26384c90b16) (w 0x12e400044c789ea 0x1ad438944b98976 0x12ee158845f0586 0x7aa217c281085d))) (q (q (w 0x81430941eb8666 0x13ac2b044f58c16 0x1586130848089ef 0x1812389c1a70bf1) (w 0x69c0cc85f90242 0x1c8e391844f033e 0x17e239cc70b06bd 0x139c09c473b833e)) (q (w 0x1cf639a82c289cf 0x10ec1be473f8902 0x146628c824c8e83 0x1d0e0e481c5027d) (w 0x121235bc6b70911 0x161c1608745887a 0x15a2262c4c50a4e 0x108c2a185278ad6)))))) (q (q (q (q (q (w 0x1c2c11b456986be 0x8141d8858786be 0x40c0c6470b851e 0x8141d882368e8f) (w 0x1d2e34685108e93 0x1cca28ac56b0a29 0x1b1426947338106 0x12dc25a80008e9b)) (q (w 0x12de3a682c2896b 0x1cea2ffc1a70bfd 0x1cac38a473b889e 0xac438a472b8666) (w 0x1326264858e8e9f 0x128a3a8c1bd0905 0x154c1c1475383ca 0x1b9439047558a8e))) (q (q (w 0x1242372c2b1063e 0xf8c240449183b2 0x100c07e84f68e43 0x614136815d088e) (w 0xf540a484130372 0x12141ad848d0d0e 0x14f42cc85710902 0x16542bd85470b0a)) (q (w 0x12ec29885350a72 0x11d422f82b10e9e 0xd6a0a4c333063a 0x14c4168415d8d72) (w 0xb3a0c2c53d0b2a 0x5c40f944038e06 0x12ee226860c8827 0x107227bc58f0e41)))) (q (q (q (w 0x74a29ac48d0b26 0x74e22f833308ea 0x16c430682e70c1d 0x122439a82c08a73) (w 0x113c308474f840a 0x16562ca854a8eaf 0x1212248c3410921 0x21c193869f0e6a)) (q (w 0x1b5c20e47598386 0x3c00580a08daf 0xb54220838e8017 0x1d6e193869e801f) (w 0xb0a3aec3f90919 0x2ac36d475f864e 0x1d3405247618152 0x1d8e2bd85988e9b))) (q (q (w 0x1d9600280030141 0x1d9e22781930c09 0x120c3b4c6f90a9d 0xd1416e476b8706) (w 0x1dbe04b86348edb 0x1dc623086b50585 0x155225bc4b70149 0xf8c1c884830da6)) (q (w 0x1cf4242455586de 0x103a39ec3270da7 0x1d2c11c477384fa 0x1a5634a82388eeb) (w 0x10742b3c57b0acd 0x15523bbc3910ab2 0xb522aac47507f2 0x864171869f0d6a))))) (q (q (q (q (w 0x1dda34fc2b108c6 0x1de61b783f907c6 0x121a347c68f0839 0x1df6163877b8e6a) (w 0xdf22a7c57b0a9d 0x2ac05a46e38dc6 0x1d8e3b185588157 0x1d822adc56b0ab5)) (q (w 0xf8c241405f80be 0x8141f1876a8eff 0xf8c3aa852c8ed7 0x15462b585508eab) (w 0x1e0625783bb08e5 0x64a289c5670a25 0x1be42bc4125824a 0x11d437cc46d090a))) (q (q (w 0x1e1634985748f07 0xb4a359c6b308d9 0xb94158846d0f0a 0x2be05781b28f0b) (w 0x1ace22b86b30d0d 0x1e1e01080230319 0xb0a3c4c0770e8d 0x196a378c46d0de2)) (q (w 0x14c23c5c6510562 0xb541c085318b2a 0x16561b78219040a 0xe7a370c1630dc1) (w 0x116c3c2478d8072 0x130626080008f0b 0x64a375c1e30dd5 0xdbc1c8478f82ce)))) (q (q (q (w 0xb9437b875e8f23 0x159c2bc46f78562 0x15e60da87468acf 0x140237bc45b0ded) (w 0xa4c21145018a06 0x1be156806e8e8f 0x8643c9c36f0725 0x124438282d28f2b)) (q (w 0x1c1622f84750682 0x12123cac4630f29 0x1d34164479788ea 0x1d563aa82c48e9b) (w 0x172a2acc57b0ab1 0x15ee0d481a7089e 0x1d7a3ccc44f0be9 0xac43b8479b810e))) (q (q (w 0x1e7610c82ce8ee3 0x100e2cc83410805 0x1ade1f186b703e5 0x132629684c90911) (w 0x1b5226bc50309ad 0x69c2d8452d8612 0x15ee0ce857b0dab 0x1412248c4750921)) (q (w 0x82e105824d0e22 0x8c2282c3410d0d 0xf7c206423183fe 0x8be0ff822e881b) (w 0x84a116c1ff0459 0xf7c207421383fa 0xf761ee83f2881f 0x1b8208ac0ff0229))))))) (q (q (q (q (q (q (w 0xf7c3b943f381fe 0x14b6257852c87bf 0x4621f7c3d507dd 0x3ec0bf40f981f2) (w 0x4660fb822281f7 0x41a0bfc1f70449 0xf641b8410781ee 0x3de07b81088447)) (q (w 0x1e52084c04b0de9 0x118c34042258756 0x1a0622e869c86e3 0x1242341c4630d05) (w 0x115c3c1449188be 0x141622f85048dc3 0x1de2372c2e10dc9 0xe9c2aa46f5874e))) (q (q (w 0x1c2e177870a8aab 0x7aa0a4c2e10291 0xec43b541eb85c2 0x165623185948e23) (w 0x225fc4bf0001 0x139409c4001897a 0x57e276815e8273 0x3ea25ec4ef01f5)) (q (w 0x13cc07d44e589e2 0x13b628d824c81f7 0x9d2126c51d0499 0x147c13a44ef8a42) (w 0x88e2a4822284eb 0x111a278c56f088d 0x162427844478ae2 0x9d62b5827489e3)))) (q (q (q (w 0x1352277c54709dd 0x140c0af44d58a06 0x13ce2c1850682bf 0x137209cc5830271) (w 0x15cc27044dd8ae6 0x140e2b9850889c3 0x225ec5730979 0x14ec28540018abe)) (q (w 0x12fe29d84be8a0f 0x1342276c53b09d9 0x13e426744d189f2 0x136627c84d8899f) (w 0x4a129c2530025 0x7fc00941fd83fa 0x946128801283ff 0x4a12ac2550025))) (q (q (w 0x18bc00944f98bfa 0x142e31b80128a13 0x4a28dc6310025 0x1824009451d8b6e) (w 0x4600882568027 0x95a004c00904ad 0x3f4111400d801a 0x88e2f484f881fb)) (q (w 0x142a12bc5ef0a11 0x17c428d44f98bee 0x142e2d6851c8a13 0x1bd2009c5ed0025) (w 0x11742aa451b88ba 0x147e1d585948a3b 0x2400680110c69 0x21c34f45218cee))))) (q (q (q (q (w 0x52c08a453b864e 0x48c1e281090262 0x5c41f187468213 0xa9c1e882488a8f) (w 0x66c0d086048a93 0x182c10c86148aab 0x186c1fc86148abf 0x6f40e085d08ad7)) (q (w 0x64c0ef83f28adf 0x4841df81330262 0x30c02f80c487e7 0x108a02fc0c500c2) (w 0xed4149846d0ace 0x316090839a8187 0xdfa1dac3c7080a 0xbec39343c78aa2))) (q (q (w 0xdfc21d84808acf 0x72a2b8c68d0d2e 0xb220e5c2b50566 0x1ce411e42b580fe) (w 0xa1c146824c8ae7 0xfdc196849a850f 0x162635d835c8b07 0x8f22cac3f70841)) (q (w 0xfe41c745138a26 0xa341af45b786de 0x17be18e835e8bd3 0x12122f8c4750efd) (w 0x6ee0dd85f788f2 0xb022fec09f0edd 0x127a304c1f903ea 0x12f4273462f83ca)))) (q (q (q (w 0x6dc2fb41af835e 0x139e2a8857c897b 0x10c2139c273071d 0xdbc1be4631880a) (w 0x1a7e11583988c6f 0x1e4a37ac2ab0489 0xddc2b6472788b2 0x1d04241437788fa)) (q (w 0x1d1e01581fc8e73 0x127c25184050965 0x1dbe22c87908ed7 0xdf207fc0ff0e8d) (w 0xe6a1ecc3d507b2 0x1e5a3a3c3bd080a 0x1bac24f47738d2e 0xace15982c08ef3))) (q (q (w 0x124e24a84350925 0x2742f244958d42 0x1e4e3b4837c8f07 0x126a2c4c5890d0d) (w 0x11d43864795880a 0x125624a853c8f3f 0xd723d0c3e30845 0xf8c2a647a3863a)) (q (w 0x5dc03547a5863a 0x1e9e107824a82ef 0x90a027c04f0546 0x90a012c249004a) (w 0x1b1c16142138426 0x5a4206424986ba 0x1e42151c49f0936 0x1aec24647a987ee)))))) (q (q (q (q (q (w 0x11d424646bb86ba 0x4960f081248f57 0x4623d6c07f0ebd 0x81c34447af8066) (w 0x1a2634b86c507d6 0xe3a1bdc37b0d35 0x1aa136c26d04d6 0x64a00fc06d003e)) (q (w 0x51c083406b8236 0x10e421e86f880db 0x1be6391839a828f 0xe5e1cb827d045d) (w 0xec13d82db0459 0x1c8e2a2857e85b7 0x1ec61fc84750d4d 0x11741fc84750a69))) (q (q (w 0xf8c23a86d68a6b 0xb9415886f08daf 0x11b42c786fc8de3 0x1bf636285770dde) (w 0x144e14985130a8d 0x1df621d84410ef9 0x10f42a986ef058d 0xb1e3be848706fa)) (q (w 0x122201bc0370f19 0x121e0de83e30f26 0x1ae61ae86b905a5 0x15a3bec4a708e5) (w 0xa542b44057899e 0x85c1c744cf82e2 0x10f435c456987f6 0x1a64244478d8e1a)))) (q (q (q (w 0x1e8e17987a28d33 0x88a3c7c1690f1d 0x1182111c0930132 0x1cec30047b388c6) (w 0xad22d7c5af0356 0x5ac20e42b5840a 0x1c6c1ae460187ee 0x1cee226830a8e37)) (q (w 0x1b041c747b588e6 0x1d7622e875c8f6f 0xfe43ae85930835 0x1ee622f87708b27) (w 0x3e34986f3001d 0xb123ddc2a70865 0xbdc15a47bd8dc6 0x1efe26182c4856b))) (q (q (w 0x1f061b783a706fd 0x1282273c4e708d9 0x84a250c40b06ae 0xa741b54213804a) (w 0x1296252849e8f87 0xb723e2c0df06b9 0x36c1ae47c78076 0x5660ac83dc8f93)) (q (w 0x10821eec1bf0e51 0x11ca149c1710526 0x1222210c4af079e 0xcd41ae4729837a) (w 0x8be11782dc8f97 0x4c23e6c2a70495 0xa041b447cf8242 0x13c21b4c313065a))))) (q (q (q (q (w 0x1440984187830e 0x103a3e8c3c509e3 0xe4118416582ca 0xe6121824b04fa) (w 0x89410c812b0471 0x98c187824c8257 0xe8620283a084c7 0x1a6e18e84750d35)) (q (w 0xe3c1c9815b01f1 0xf8c273837c8fa7 0xc7423a86ba89cf 0x15a61d685688d77) (w 0x1c023eac19f0e31 0x224260470181d2 0x4428547d780fa 0x1f662e38009001a))) (q (q (w 0x1f6e01380210259 0x147a1dcc3b90d95 0x4840c9451f8562 0x17cc0d585aa8fbb) (w 0x1d405045f3889e 0x1b4416947df823e 0x11d4199848c85a7 0x1f86148835e8da3)) (q (w 0x1f8e1cd827d0459 0x16ac2f9819f0bd5 0x17ae06d87ca8b57 0x91a2f9c10d0269) (w 0x101437c47cb8462 0x17a618d85e8880b 0x1d72202c3bb0809 0x7ec07e47e58ec6)))) (q (q (q (w 0x566134815881fb 0x1dba0fdc3a90e4d 0xf5413142698752 0x16de1d385b684c7) (w 0x1a222a3c3b10a8d 0x119416a46898646 0x147e171851e8e4f 0x1bc2084c0030211)) (q (w 0x118c00746f188b6 0x139e1d784e6801f 0xb4a289c3b10a25 0x6a42d742d388be) (w 0x16de22e85b68edf 0x422368c45f0da1 0x61c16241098096 0xe3c2c182ce8fcf))) (q (q (w 0x160e2ab85330432 0x86417682b905a9 0xf2409742b988c6 0x116c231867085db) (w 0x1fae10c838e8fd3 0xc407c47ed86de 0x11b4391835e8063 0x118c10c82d481f3)) (q (w 0xf961f2837c8e47 0x1b1419185610581 0xa7400445618d2e 0x16ac3b047ef854a) (w 0x12d62d584b48ec3 0x72a000c5ab0001 0x16ac26041cb8b56 0x12e62d584b88983)))))))) (q (q (q (q (q (q (q (w 0x13a225fc5ab097d 0x16ac02f44e98b56 0x13ae2d584ea80bf 0x1b6a09cc5ab0271) (w 0x16ac0d746db8b56 0x16ae2d587d6835f 0x1f5e2e582ff0b79 0x1fc61e183c90cc9)) (q (w 0x1a1c3f9c4490b99 0x16ea3fac1d9066e 0x67c3fa47d78fae 0x1fd60d0819f0b96) (w 0x1f5a3fbc19d0b5d 0x67c2de47d788ce 0x170c1e186f88ff3 0x67c22e849307ee))) (q (q (w 0x1fdc0ec83370fea 0x1fd422b819f0b96 0x1fee22685ba8feb 0x1fca3fec7f3063a) (w 0x1a5c0cf87fd0f2e 0x67c2e587f50b2e 0x12d426647f38342 0xc541244047808e)) (q (w 0x13041264315865e 0x1fd6028850a899b 0x8e0998023025d 0xbf617e82f70ca9) (w 0x115e22b84590ce5 0x11823bac77506f9 0x1bac25147fd85ce 0x200618e87c48fff)))) (q (q (q (w 0x140e28c850302fd 0x1b5a34ec4750d39 0x1b1416046d787f2 0x20161f486da9007) (w 0xb42403c219046d 0x15ec2d74809842a 0xc0c184822c9017 0x203e0d585c6901b)) (q (w 0x20461bf8209020d 0x19dc0cf844f0c31 0x1b5a2e3c5c7101e 0x1f1c1174619874e) (w 0x11dc18b8480845f 0x1b5e1fe86da8cef 0x203e18e82e106b9 0x1f4c271c4bf09c5))) (q (q (w 0x10740f486808fa7 0x1a5c2b1859b0efe 0xf8c2ab86f30ab6 0x8da0f4c47507f2) (w 0x1cc22cdc37d0e96 0x1d2e24086818e6a 0x1c1e22e87070eb9 0x166422085590fd5)) (q (w 0xfe422e875d0e0e 0x81416245598432 0xe04036837c9027 0x81418b82b280db) (w 0x8f6022823c8567 0x1d72116c03b0459 0x814273481588ea 0x5b427444e786de))))) (q (q (q (q (w 0xc6e18d835e902f 0x7460eb81d109d1 0xb52274c2b10ac1 0x15b22b0c4c10442) (w 0x4de1ed813709ca 0x14643d9821f04e5 0xac400084b9026e 0x5fa000c6f30d26)) (q (w 0x1304286824d0566 0x5fe23c8482826f 0x1d420d6c1ad0b5d 0x932139c3d507b6) (w 0xce419e847509d2 0x3e607480f88567 0x17320bfc1b702fd 0xc9426643db88a2))) (q (q (w 0x106a18cc0850632 0x932192c26b04e2 0x4dc07e441b8406 0xc5c28c40fd8982) (w 0x106c16044838646 0x40608081928837 0x16ac126826f05a9 0xc62137c5b50562)) (q (w 0x171c09f431980f6 0x12e62e38742827f 0x1baa1fac5c707e9 0x171c0e344e58b8e) (w 0xfce2e383f2838f 0x32004c5c70011 0x171c008400d8b8e 0x14362e387788023)))) (q (q (q (w 0x1ffa2d5c5c70fdd 0x1c8c10545c78b8e 0x1d0e00480128dd7 0x15c62b885790911) (w 0x16c22bcc78f0b8d 0x1a5c2b843db87b6 0x15c61f1846d0aee 0x12da35ac6b50e45)) (q (w 0x343a14779807a 0x31c3ef47438022 0x31e09f81b30326 0x109401c81a109e9) (w 0x12cc100876b0946 0xaec23382cb061a 0x16a404185e28ed7 0xaac1e8824a8f1f))) (q (q (w 0x1cc42cf85b900a6 0x3e41af85c101d6 0xb04100857f0a8a 0xaae23685770d8a) (w 0x151632087910415 0x8d410583730ed5 0xb9422d82b105aa 0x15fe12d8281003a)) (q (w 0x170c24482610dd5 0x16c41b983b5037a 0x15fc07c82ab0b9a 0xcb43c7855503ca) (w 0x1a5c1978331066a 0x7430485750d26 0x11b42bb86c50582 0x1bc417282b108b6)))))) (q (q (q (q (q (w 0xb2c186876f0966 0x3e61ac82bb08ce 0x15121dac1ab0b65 0x8d41fb84250072) (w 0x45c09082d50946 0xa0410082cb0326 0x6ac2d4403984b6 0xed401c81e504b7)) (q (w 0x3e422982ab0336 0xcbc1988335065a 0x18242ba86f30d26 0x15dc36282c1003a) (w 0xb94158845b08da 0xc343b784b30de2 0xd6415d84670596 0x3e602c802c8073))) (q (q (w 0xaae0d5819b0b65 0xaac0d5862f0b51 0x173c01c8335065a 0x6ac2e640398356) (w 0xcc60cd862a861b 0x5ec0c681570f75 0xf44255850d0216 0x1cc42b885b90b92)) (q (w 0x16fc2e785ad0b82 0xcb43b781ab08a6 0x1b1437880770072 0xac422d846d0aee) (w 0x16c201cc2ab05ca 0xe40abc1ab0342 0xed60d585b08073 0x46c27c84b90d09)))) (q (q (q (w 0x4040c980990126 0xe4186442583ca 0xe061b783808073 0x16c201cc4510071) (w 0x12ce39985a7010e 0x9ba041c0830b81 0xe40ab426f8442 0xa040b585948073)) (q (w 0xf143458023073a 0x114419844f98242 0x177a198c039063a 0x169a212c5e7084a) (w 0x114421245458356 0xc7c18e83350ede 0xe0a18fc3310072 0x6ac2df433187c6))) (q (q (w 0x6ac285431f863e 0x46c25c86850707 0x26408081930126 0x15143b7825b03ca) (w 0x31a080c039064e 0x63408584e50af2 0x12e4272806a818f 0x120a063c0c70392)) (q (w 0xff428141c989ba 0x167c061841d0db6 0x6ac23f81b70b92 0x4b40b5817b03e6) (w 0x73c27281410216 0xbc08f80350326 0x1604280800b0142 0xbe236857d0a4e))))) (q (q (q (q (w 0x1a4c16281f505aa 0x11b42bb85750d8a 0x3cc06380770116 0xc3c172845b0562) (w 0xcb401c876f0646 0x404060800b067e 0x34416582ab063e 0x139425c86de8187)) (q (w 0x1d405e40c783c6 0x47c08d80a10972 0x2f600580c70326 0x5e401780dd0b3d) (w 0x139416a810b025a 0x142c08f8193006a 0x22c04681ab0b6a 0x11b42ba8693017a))) (q (q (w 0xcfc00585450186 0xac416581010182 0xc8c18782e508b6 0xc4c15583270ede) (w 0x6ac1ed400b8072 0x2e0d083b50016 0xbe0ba817b027d 0x4fa01cc3770e71)) (q (w 0x173a05ec1e103ba 0x2e3c2800b0356 0x9ec060c27d0935 0x40c1bf40c38462) (w 0x406228830c81bb 0x169c045808d0a15 0xc3e1bc856c861b 0xc7e09083c50741)))) (q (q (q (w 0x1b2a1bbc3fd0839 0xe862848379878a 0x106a212c11b027d 0x21403d83190982) (w 0x12e405e806a80f7 0x1302035c6850226 0x3ea042c0790102 0x132c1ba856d00e2)) (q (w 0x7415f820b097a 0x169a038c4ed08ea 0x3ee2d6850b00d6 0x176a12bc3a104ad) (w 0x1aa15fc5d306f2 0x158412b82bf000e 0xc9c07d80790102 0x116c15880710582))) (q (q (w 0xcf419c869305ca 0x3ea003c21503ee 0x1c038c6f70356 0xacc3b786970d8a) (w 0x15d434982d503ee 0x11b42bb84e90562 0x2c23a845b05ca 0x1e15580990126)) (q (w 0x1c403d808501f5 0x1dbc36280070436 0x7dc159833d0672 0xac42ba869305aa) (w 0x116c005846d0aee 0xaac04c809305ca 0x404005834104b6 0x114c2e040078336))))))) (q (q (q (q (q (q (w 0x1c61ff848e8017 0x6841da80070f09 0x85402884f8800f 0x1ee04982d50a16) (w 0x3ee10c8695059d 0x45c09082690b85 0x95e12e82368203 0x1e00381ab0b89)) (q (w 0x1e6c19381c30ef5 0x179422785e284b7 0xace3cc85ec84d3 0x18d215fc7570cc5) (w 0x113c18cc0990126 0x1cc4305437580d6 0x162c02886130a52 0x5343cb812d05da))) (q (q (w 0x2ec05c8313036a 0x2f4066815300ba 0x26404980130326 0x1c8c360822480bb) (w 0x14b40a9c60b019b 0x1e42112c51d0c36 0x14b430d856b03d2 0x112c30980cd0c16)) (q (w 0x17408b81210c2a 0x3bc22f82b30562 0xdd4176c0070c3a 0xdd600380770566) (w 0xde61e187e3073d 0x172a1d0c3df0735 0x113c1efc5dd00fe 0xd0413483750966)))) (q (q (q (w 0xccc00382bf000e 0xffe35686aa86eb 0x6ca1bac00706ea 0x42c31a813f00ea) (w 0x47c25c818d0d0a 0x19fc06381930236 0x1c20dc44f018f 0x1abc3608722891f)) (q (w 0x8cc30a855f08c6 0x132e01d839e8983 0x8cc26083c306f2 0xc2436144e98596) (w 0x6441fb84e889f3 0x112c24f849b0c26 0x12a427c860b0562 0x1884281c0070c3a))) (q (q (w 0x142600382b3091e 0x9e402882010489 0x182c2ab87a504fa 0x3343c8861b081a) (w 0x184c253846f07ee 0xac4225849f0946 0x1c30e84a50c3e 0xb2237c61508c6)) (q (w 0x4a016c38502b2 0x45c08d812108de 0x79404c81930126 0x142430886210bc6) (w 0x142420d8611066a 0x56619680070566 0x64c096814d09c9 0x113c00383de870b))))) (q (q (q (q (w 0xdd40ac84b30837 0xac4382437580ee 0x1c228867d094b 0x155615886b88a8b) (w 0xc622b0c31d08be 0x1514035c5e500d6 0x1c1ef80070566 0xbb41344545889e)) (q (w 0x1dc00382b10e0a 0x151430e86d90a8a 0x3a42d84269800e 0x1b2a2b0c5610adb) (w 0x1c7c23045798786 0x158436c457d88be 0x18741ba82690c22 0x151425980070a8a))) (q (q (w 0x1dc247841a84d3 0xfc27180308837 0x118c06680fb02b6 0x15e430386150982) (w 0xb6c2d880790102 0x18740c781290562 0x13e427a860b000e 0x142422584a90c26)) (q (w 0x1884003861d00ee 0x185410a86ca81f7 0xf4c16dc7b305a2 0x1b1434982c109ea) (w 0xc74407853f0a7a 0x123e158844b0db2 0x3ec30885b101d2 0xdd4134841b0c3a)))) (q (q (q (w 0x106c25980070566 0x3ee00382b304d2 0x114433e870500d5 0x1ae00385f50562) (w 0x9a623a81c10e79 0x1c15885dd0d5a 0x144a035c0fb00d6 0xb12159c2050086)) (q (w 0xdd6362868d1022 0x7cc20e81b70dad 0x13741ba84fd0aca 0xdbc1f183230906) (w 0x107410386d686eb 0x6dc2a8852706fa 0xdd416186b70a56 0xf8c158833f0676))) (q (q (w 0xfec13a433f86de 0xdd4144821f00c2 0x1dc43fe83170a6e 0xf143f48671067e) (w 0x19e42d282b30c8e 0x1ab40b5802f02f2 0x364098812d0cd6 0x17940a0810b08a6)) (q (w 0xd40e781df09ca 0x18d408f81930632 0x31c045808d0b96 0x18cc07d81290562) (w 0x1c035867f0bea 0x1bcc3d484a2818f 0x1d7c3b88525065a 0x45c33e8275864e)))))) (q (q (q (q (q (w 0xac40f2819308a2 0x19c43f484530cd6 0x8840004289800e 0x12240538265002e) (w 0x163c05a80b705aa 0x1bbc19d84d50d26 0x12dc3b8852f0a4a 0x1ab415883270ebe)) (q (w 0x19c41b782890bca 0x19ac319818f0fd2 0x1de2000c00708a6 0x42c33e8385064e) (w 0x64c0f184e5038e 0x17d415880010242 0x200bc1b5000e 0x42c0e084e50fba))) (q (q (w 0x17d400b818d0d5a 0x600385dd01c2 0x114c33582750d59 0x45c09087e90ce2) (w 0x23c3b281e50326 0xac416582bb00e6 0x172c00080070bba 0x1c035867f018e)) (q (w 0x1d8c1ca400181f6 0x200bc3f90d3a 0xdbc3ba4001889e 0x182c27a855f07c6) (w 0xf0c1e9861b0c2a 0x4b4097803d079e 0x6c40e68151029a 0x184c36c84490322)))) (q (q (q (w 0x1ae003861d0896 0x1844199831d0ee1 0x23e23182b1044a 0x1844063c4a909f1) (w 0x5643108771063a 0x118c066860b011e 0x1d9c08b81210c2a 0x112c36c861300d6)) (q (w 0x1c30e818f0562 0x32402e41c7836a 0xccc18e87b880bb 0x1c142f182ed0c22) (w 0x407d81c68193 0x30c2158244838f 0x1f2a061c4a7093a 0x1274251847106ae))) (q (q (w 0x186c1f1877707ee 0xf4c09a816b0186 0xdbc047860b0c42 0x9c3b28463019a) (w 0x4c30a80210052 0x184c08b811f0242 0x112c36c806b0326 0x1c30e82b10596)) (q (w 0x184a035c073036a 0x23e1e483d302a6 0x407d806b038d 0x1c1402e85e280d7) (w 0x63c15886d90ece 0xf4c278405d8bda 0x402e861c8187 0x13e427a405d800e))))) (q (q (q (q (w 0x1b1430882c50952 0x1ecc3b88533063a 0x1b6422582b108c6 0x14f44008610819b) (w 0xb6c24c86930a12 0x33430a83c30736 0x1b643b381e50bc6 0x1884003861d031e)) (q (w 0x407d805d02b2 0x1b6415880c880bb 0x1882064c0070c3a 0x18540648159019a) (w 0x187407d805d0242 0x13a202ec0070002 0xbc30583790ad6 0x24408687db0186))) (q (q (w 0x178c04c80bd03ba 0x1b643b386130e0a 0x17b40c782cb0896 0x187415882bb00e6) (w 0x24602e80070002 0xcb419a85030c21 0x1b2c01d80a08187 0x30c06686150786)) (q (w 0xb2c3b381e50bc6 0x1cc003861d031e 0x407d80910c42 0x2bc017409180ba) (w 0x1b64309851b0c36 0x18540b585ed0896 0x1842017c0070c3a 0x334196850308de)))) (q (q (q (w 0x188430a80070c3a 0x1d940478135005e 0x4c30a8021004e 0x46c08f81210322) (w 0x1740398091022e 0x3ec15882cb00d6 0x9e00380010c3a 0x1b62017c4030921)) (q (w 0x178a02ec2b104d2 0x123c2f5832d0c5e 0x16c406380e10c22 0x129c30a85830c16) (w 0x10ec1f1861b080a 0x163c2428489086a 0x1d7c36286ef0a7e 0x1b64309856f064e))) (q (q (w 0x17431082b10896 0x9c003861d0ba2 0x172a000c00101f6 0x14e4173844f000e) (w 0x616582bb0002 0x172a013c6a50efd 0x1c02ec6290332 0x17741ef826880d7)) (q (w 0x1ae000806a811f 0x1f82048c4090735 0x5d409a40af81d6 0x37c35c40c387a2) (w 0x1ad439840c7866a 0x1a0424240c98562 0x3ee2578472819b 0x17220a9c7410e41))))))))) (q (q (q (q (q (q (q (q (w 0xfdc217415987c6 0x64610c87ed046e 0x201206dc0db0d71 0x113c03541c787ce) (w 0xde4001811480d7 0x73609881330296 0x776194832b0021 0x13da112c6e30581)) (q (w 0xb0411286ef0876 0x1c942d8426587c6 0x6000806b04d3 0x1202035c33501b5) (w 0x894377843b0b1e 0x36e1f582070582 0xdbc0c883e10449 0x145429286f3040a))) (q (q (w 0x64615887310a56 0x1f9a112c2050449 0x1c8c28f85330d8a 0xdbc10282e30562) (w 0x172a144c00104eb 0x400382db833e 0x86c03e80fc85db 0xb54162837d064a)) (q (w 0x1a4c294854f0a4e 0x4142c2858b0b1a 0x814388877f04ea 0xac41f1874f0646) (w 0xc9410d813681fb 0x1bbc2b2872305aa 0x152c2a9868d0d26 0x1ef41be807d0112)))) (q (q (q (w 0x1d3c19180fd0876 0x1f61f182b1040a 0x172207ec6010735 0x42578105833e) (w 0x170c084807a826f 0xcc43e085b90402 0x1a4c1f182b10e22 0x149c2c5854f0b0a)) (q (w 0x173c23a877f0b1a 0x60c18782c48213 0x12442d481090312 0x16142c586a10a52) (w 0x173c2d984750efe 0x604158819f032a 0x42548137037a 0x40c07e812e8213))) (q (q (w 0x16342a7852706fe 0x1dfc1e181210b16 0x19ec339862d07c6 0x10dc22f846308ca) (w 0x12bc2548109086a 0x189a07ec001037a 0x8a42074109832e 0x48436581250736)) (q (w 0x92c13b8230826f 0x8642db4183848e 0xc3e0cf85cc8437 0x3f617680fd0002) (w 0xc96000819f0b81 0xc9219dc19f0001 0xb343ae40fd81fa 0xb3622f83f90d5e))))) (q (q (q (q (w 0x16a42e183d3026d 0x1a8424882cd0b72 0x17243bf85850de6 0x173c17182e708ea) (w 0x6f417384af0952 0x4dc1738718826f 0xb9c2e082e70b9a 0x3f600082ed01fa)) (q (w 0x16ca09bc12106f1 0x67c35842cd833e 0xcfe0cf85ce864b 0x3f21abc7d50001) (w 0x1c3207ec2ed0896 0x31c06f8375886a 0x1e5c38e8460872b 0x19021e4c31d0666))) (q (q (w 0xe52201c3c307a6 0x3743e74395866a 0x153c066840307c6 0x1f1206ec4850b16) (w 0x14443a44409866a 0x10ae07584ce8837 0x3f4217c19f0b7d 0x9bc2e1446f8002)) (q (w 0x1184161807b065e 0x1a4c294852705aa 0x16e42c2858b0b1a 0x99403e87290402) (w 0x129c04c85c907c6 0xf2406385cf0b52 0x40cf85b5037a 0x1ee158831d01b6)))) (q (q (q (w 0x1f0206dc1bd0791 0x1ec38c426f8206 0x167a03dc001033e 0x3741f180530856) (w 0x16cc2dc84a70b92 0x119406685cf0b86 0x10d421b845f08c6 0xc740cf85c100f6)) (q (w 0x415881bd08de 0x13940c9407b85da 0x403d830e819b 0x16fa03dc2ed0896) (w 0x1ec06ec2e105ce 0xf8c3de407b81fa 0xc8c18b86da81fb 0x99610282648793))) (q (q (w 0x576147815d06e1 0xd7a1b8c43b0f6d 0xdf2073c0e7052a 0x9d4064846188fa) (w 0x14cc346836f040a 0x74a13ac2b10e46 0xe520e9c7970d46 0xe5618e81bd0562)) (q (w 0x170c090809906f1 0x173c22f84750512 0x1c16586b10b82 0x112c27c84210676) (w 0xd5c176835900f6 0x11be38285a886f3 0xcfc000819f0562 0x11821bcc3790002)))))) (q (q (q (q (q (w 0xdbc2c182890d1a 0x170c10284630322 0x13e420285c10b72 0xf3c03d82b10896) (w 0xc3c19d837905da 0xf0c23941918002 0x172403e85b88513 0x20c00081bd0b6a)) (q (w 0xbb4000844b09f2 0x163c01c407d80f6 0x14ac37784430aa2 0xb143aa87bd0a4a) (w 0x170413283e3040a 0xac403e85c90b72 0x40de844b09f2 0x1dfa01cc07b05da))) (q (q (w 0x16e41f182050f26 0x112c27c80830b92 0x81407e407d837a 0x100c3f8866f0107) (w 0x20c2e040fd8786 0x3f423986b10b92 0x10d421b846300fa 0x400382b10072)) (q (w 0x1ec176844b06b2 0x73201cc5cd0322 0xde0908137006e 0xe6000819f0071) (w 0xde22583c3006d 0xf3c16582330f69 0x36a03ec2ed00f6 0x1b043c8408388be)))) (q (q (q (w 0xcb41fb81170f66 0x79424f849d0326 0x31c2d440db88c6 0x170c23180db018f) (w 0xc7404185cf080a 0x1c158807d0d62 0xbb41e784730002 0xbb422585c100f6)) (q (w 0x19bc18e826480fb 0x9d400040fd8cbe 0x16e415880fd08c6 0x40c082cb006e) (w 0x170a01bc07d05da 0x79406d81930242 0xe5404185a90b9e 0xdc11986c30d62))) (q (q (w 0xbb403d8001000e 0xe4176844b0b82 0x67c2e683570676 0x101431640378002) (w 0x90409940398c4a 0x133203ec1210d96 0x16e2041c221043e 0xbb403d86c305ce)) (q (w 0xde01b82df05c6 0x1ee0bc8173027d 0x107206dc3c50f9d 0x6d405f40fd82da) (w 0xbb42248036817f 0x1c1c1b882ce806f 0x5ce22f83f90432 0x1faa0c0c1a30b5d))))) (q (q (q (q (w 0x14b4305419188c6 0xd6a0d1c6110c36 0xe841cf41cd8a7e 0x9d634787c084cb) (w 0x1b5a162c4630f39 0x7e40e542cf87f6 0x7e622e86188397 0x1a720f4c3a703d1)) (q (w 0xb8c06442ed88ba 0x7d60fa820a8193 0xaca105c45909cd 0xf1403e42b385ee) (w 0x71e1ea81c680fb 0xb3a041c1f70105 0xadc18a41f787ae 0xb3e1d68558856f))) (q (q (w 0x5ca0aec2e902b9 0xbac0354173875a 0x9d61d3827480d7 0x17a095c3ab0255) (w 0xbd4105405f81aa 0x82e17082b681ab 0x92215bc3af0ae1 0xb6c30e42498562)) (q (w 0x16c2187c4510892 0x66431443158332 0x1c5410a839e8677 0xed418743578d26) (w 0xc3e228830f0342 0xd6e2e083a90b85 0x16ba066c1210199 0x1a21b8c7f70daa)))) (q (q (q (w 0x1a605880cb0b56 0xf0c09b803b0d95 0x8c0aa81148197 0x58c09f4023825e) (w 0xfdc404839c826f 0xccc1ab843d091a 0x1b2a0b1c6a10d26 0x4343e7435783fe)) (q (w 0x2640498357017a 0x164077806886f3 0x8541fb83a280d3 0x1a4c35082d105a6) (w 0x117c090816281df 0x8f61db823c82c7 0x10e2d280430c8d 0x5ce167843d02e5))) (q (q (w 0xa6614c82a10011 0x1bcc10c82b90fa5 0x8143d242a18d26 0xc0416e42b98762) (w 0xc0c23942cf8696 0xe5c1e6840c85a3 0x127c24d81e304fa 0x12a423982dd0f8e)) (q (w 0xf62169c3030696 0xf041cc4395840a 0x98613083ee872f 0x8b21cec3cf0ef9) (w 0xe6c1cf840705b2 0xbe417a85b8845b 0x13d43df86128743 0xea611382dc8747))))))) (q (q (q (q (q (q (w 0x191a1d7c68d0c6d 0xed615d82f905fa 0xea21dbc2050c6d 0x1f0a1d4c3490602) (w 0xeb440343d58692 0x27c04b81fc87af 0xedc29882c483fb 0xb72162c2b105c6)) (q (w 0x6f43f943d983fe 0x100e0cf85ba87df 0x101e201844f0c19 0x1f3a039c0730141) (w 0xc0c21040a18786 0xd4c1a78742886b 0x95e12f8256869f 0x8de1368217046d))) (q (q (w 0xb0a12fc3f9001d 0x6ac2d64353828e 0x67c22785ec8887 0x118622185f50b5a) (w 0xa3c18e82b90399 0xe443d7838e839b 0x12360e782ec871f 0x10721e3c43b078d)) (q (w 0xe9c1fc8475004e 0xc0c16e402787c6 0x124618b8484891f 0x1f6224cc44f0025) (w 0xbbc0e6449d833e 0x148424e8498839b 0x95412882530706 0x8d41be425188c2)))) (q (q (q (w 0x1e404084be846b 0xe640b3840e84a7 0xf1c2954167873e 0x106a1bec2c30e7e) (w 0x1e521c1c28f0572 0x1c5c1eb43998956 0xf1e15882e30582 0x89621e843b0449)) (q (w 0x6ac2de441b8902 0x126610e81ca887b 0x84e1e082290425 0x62c21f84450da5) (w 0xb84204418b898e 0xfc23182a08453 0x12ac31840418082 0x12a414482d28543))) (q (q (w 0x1e7a144c80b0606 0x14c2d0443f8666 0x127617985ee888b 0x84a222c4450495) (w 0xe5c0b3824f04f2 0xa9414e874282cf 0x9e6112874a8427 0x184a1cbc1e90b6d)) (q (w 0x27439244a38896 0xf6225fc5e30967 0x84a04ac09b012a 0x26e1b3836d068a) (w 0xca41ea832b0e85 0x59a04dc0f30136 0xf04184841106e6 0x128c305844d0456))))) (q (q (q (q (w 0x21410e823882cf 0x153c11a86ae810b 0xdbc2c2858b0de6 0x1aa40e684a2846b) (w 0xe4421c873086cf 0x45c2a985570dde 0xf8401183b70a9a 0xeac218843307ee)) (q (w 0xe9c31b402386de 0xc7412443c187c6 0xd9e1b3860c8493 0x1cc439084410f25) (w 0x184c27a83e30762 0x9dc34843d58466 0xf660f2872484ef 0x4cc0a5c14b0199))) (q (q (w 0x58c09087cf0c42 0x6ac30e41638bda 0x55c226861c87c3 0xd4a220c60d0863) (w 0x740fa43538dfa 0xb0200ec2c10586 0x72040c0810396 0x1aa00ec2b1065e)) (q (w 0x1592035c31d0562 0x151c1f181cb875e 0xe9c35741f58756 0x1f221d7c45d03d2) (w 0xd243a144c1866e 0x1a5c39c4345868a 0x5a420743498d1a 0xe9c0e5841c82d3)))) (q (q (q (w 0x184c1f183a28397 0x204a1d1c68d0d8a 0x1b1410283e30986 0x13cc291440f8d1a) (w 0x9ac0b882970232 0xebc2c985350066 0xfe41d381e90722 0xf8c23a836f08ba)) (q (w 0x6c40a681368067 0x16ea09bc12d0233 0x5a41cd41b185fa 0xa5e3b785ca84d7) (w 0x22e045808d04a1 0xb22130c55d04c1 0xbbc15c40818102 0xe4609481808573))) (q (q (w 0x9221c1c2ef0705 0xeac11a424985c2 0xebe170857c846b 0xd6a020c0450081) (w 0xe94374815708a6 0x9fc0d5880b000e 0x66c0d585b304f6 0x8c41f986e6808b)) (q (w 0x99c125803b041a 0xc7c1ad427b874a 0x83611f820d0dce 0x48422987470dcd) (w 0x12c10682430462 0xd1c3ec829f04f6 0x55c0d5880b074a 0x1c142e7420d8556)))))) (q (q (q (q (q (w 0xb9415882cb041a 0xc3c2e68045000e 0xb9425240458356 0x332106c30f0b9a) (w 0x1b9c1ad82a102f6 0xd8410685cf08a6 0x202c00383a5008a 0xaac0ab81ab0b5a)) (q (w 0xd6c06787dc808b 0x1c02285a908a6 0xaac0ab81ab1016 0x16e41d9800a808b) (w 0x1c0ab80450017 0x2c0ab40458356 0x114c0ab400b8356 0x2643fa8378819f))) (q (q (w 0x173c10685a90126 0x1b9c1ad83990fba 0x11400582ab019e 0x1c1d281ab0b5a) (w 0x110c272400b9016 0x55e0048250808b 0xc6a056c0b1015a 0xb842aa420d8516)) (q (w 0x10342e3423f863a 0x1c8209dc13b027a 0xab40bb413d88ea 0x9ee25482d082ef) (w 0x1c8a13fc19f0db1 0x1732145c2b10d7a 0xde43ee427f84fe 0xa7e00287650146)))) (q (q (q (w 0x1f7425484af04d5 0x9ae18486c30242 0x8b2150c0510be5 0x19f2156c12100fa) (w 0x127a168c5cd0356 0x9fc168431b86a2 0xc7e0fb819085a3 0x1272094c12906e1)) (q (w 0xc74220434781d2 0xd86253849e86a3 0x1b2c1cd827d04d5 0x112c30983b10c16) (w 0x128a135c3a50242 0x9ac30a8399874e 0x18342bd85f90002 0x16c430b8725089a))) (q (q (w 0x32c1d5861484d7 0x112c27c81a30c26 0x1134306800104d2 0x12bc16583590c2e) (w 0x68e405826b0c36 0x183c135c4351015 0x132415a43f38346 0x26c2e8856f064e)) (q (w 0x184c1f182b30b42 0x16c4226844b0c1a 0x186c0d1860f0606 0x182a04dc6a907e6) (w 0x26e405809b09f2 0x11d41ea87350279 0x1dc1d143d58c26 0x1643a480bb0a22))))) (q (q (q (q (w 0x1db40588095042a 0x3c41b282810426 0x184c1d885ed069a 0xd0c1e440958c16) (w 0xf740bf80710d0e 0x143c21b86970d42 0x8543a4859b0a22 0x185c14082130eda)) (q (w 0xf8c27a84750c0e 0x2542f181d90762 0xf5418983270ba2 0x112c30982b30b42) (w 0x18342d8860b05ee 0xc0c1f9861b0862 0x188435481a30c1e 0x2fa038c09b0952))) (q (q (w 0x1a5c1d1877f00ee 0x2c630586130762 0x15ac05fc3c30189 0x76c249860507ee) (w 0xd1402d80b10b2e 0x7640388365065a 0x174404a80f30bc6 0x16841ea8313064e)) (q (w 0x184c09482b30bf2 0x16c430582f70896 0x11d41f9861b0606 0x1884218860d0d52) (w 0x68c307809b0952 0xcb412c803280b7 0x8543b6848f0e86 0xea42258613072e)))) (q (q (q (w 0x1884354830306b2 0x186c11981670c2a 0x12a40d1860f07e6 0x1112019c05b0136) (w 0x1443d3405b8502 0x1c6a038c0090532 0x184204ac0df066e 0x1aa204dc0330ada)) (q (w 0x2c6019861106a2 0x3162b382b90a7d 0x200a04ac1d90129 0x130404a853f0872) (w 0x188423a809d0bc6 0xcc3088473094e 0x112c27a86a90162 0x1aa4062861b079e))) (q (q (w 0x184c04d80330c22 0x2c418a86050896 0x4d204dc5b10c16 0xd3c01584b1085a) (w 0x9413382dd048e 0xf4c01986a908f6 0x2542f1402b80a2 0x184423a845d013a)) (q (w 0x3c605886a90066 0x1ec09982a10849 0x1684027834f0276 0x186c1f183a70856) (w 0x89c0788621073a 0x1b0c36686150056 0x1aa42f683d300a2 0x112c30980330c22)))))))) (q (q (q (q (q (q (q (w 0xae05883150c0a 0xae015809b0975 0x113430682f30b61 0xae01986110056) (w 0xac04f80970025 0x106c3b483b68057 0xcb410a82dc809f 0x9a203dc1cd0706)) (q (w 0x16a015c3710056 0x183c175834701ce 0x17e41e982010056 0x1134306831d034e) (w 0x16e01986110d52 0x18140b180990305 0x85416b87270bc6 0xf4c10082eb048e))) (q (q (w 0xcc30881a70bf2 0x183c226860d0562 0x2fa04dc6930056 0xe9c20f861507ee) (w 0x5c4225861307c6 0x14c2d08725052a 0x14f42a185270136 0x1aa4019861100b6)) (q (w 0x183c226860d0002 0x185c0d385f90056 0x11d4199837a80b7 0xe7422586210c26) (w 0x1aa418e82eb01d2 0x183400080330c22 0x17e4015860f089a 0x16c30d8617034e)))) (q (q (q (w 0x112c27a860c80b7 0x1d9a02dc05b089a 0x2fc09084b1092e 0x2fe06585f88137) (w 0x1c241eb8615047a 0x3a405885670a82 0x16c015860f05d6 0xcc308828f0466)) (q (w 0x1b0a078c7250c36 0x110204dc18f0136 0x4a630b83a70002 0x4a430a809b0e49) (w 0x17e4078860b08f6 0x183c354861b034e 0x26e25180330056 0xccc16086c7101d))) (q (q (w 0x1834310831d0562 0x3a4354844d073a 0x183c019861105d6 0x1c4c04d805b0056) (w 0x614204402b8b62 0x69c05f405b866a 0x26e2d881990c0a 0x1cc416084eb04c1)) (q (w 0x1eac249843903ae 0x1b1435086f907ee 0x14f40db81bf0776 0x1a6c386861b0a7e) (w 0xb7c30b83670f46 0xcc30880e90056 0x2fe35484750c1a 0x12fa078c53f0419))))) (q (q (q (q (w 0xbfc05880bf066e 0xcc30885b10056 0x2fe04d860b0c42 0xdc439282d90771) (w 0x101430d80c50c26 0xbfc058860d017e 0x182c01586a90136 0xcc30885b101d2)) (q (w 0x2c4062860c8137 0x3a401586a905fe 0xc2a05fc0330c22 0x178c2d882bb0966) (w 0x185422e831d012a 0x11d401582df0136 0x31601986110d52 0x1102078c68901e1))) (q (q (w 0x85c2c340c5818a 0xb2c39d41298506 0x202099c0330056 0x15cc29f803f0d8a) (w 0x8a09dc0e9068e 0x16841b883cf02fa 0x4a409d82810522 0x186c27a80f1094e)) (q (w 0xbfc05880bf0c1a 0x31431081330c1e 0x3a401582df0c2e 0x1aa401986110b62) (w 0x185430586130756 0x1aea011c44b0136 0x118c19981eb0712 0xac418e86b88137)))) (q (q (q (w 0x16c416f80e908c6 0xc1c01986110d52 0xc1430784670466 0x205a058c02b0046) (w 0x149c161841f04a6 0x14fc2a181bf0d8a 0xa341f385e90d32 0x1b6a05fc0e9063a)) (q (w 0x12240df81e702be 0x39c20a841900c6 0x1bbc29f858f068e 0x74268852f0d8a) (w 0xac418e80bf049a 0x14a400e4063865e 0x12f4387858b051a 0xe9c0318479036e))) (q (q (w 0x118c03580e9063a 0x18e1ec8360803b 0x2c4196801d0c36 0x88410f838b0712) (w 0x118c03585e30c0e 0x17e4000809b0c42 0x16c40748617034e 0x8cc18383050c1e)) (q (w 0x184401582df0046 0x7635484670066 0x188403580630bc5 0x69c2fc80010136) (w 0x74364832d0c2e 0xb7c2d880e90562 0xc74182860f08c6 0x119c0118233060e)))))) (q (q (q (q (q (w 0xcc30886a90056 0x741cc861a803b 0x16c40d385f90002 0x183c2338233060e) (w 0x185c0158023060a 0x4c08687d0803b 0x48406680990126 0x18540d385f90bda)) (q (w 0xac43958621003a 0x16c2f185b101d2 0x8cc183831d05be 0xac01183050c1e) (w 0x119c01986110d52 0x1b2c134401384d2 0x7430a8013042a 0x16c40d385f907a6))) (q (q (w 0x4e2d883e10046 0x92200ec31d0585 0x117c35c40238666 0xae18e82b10666) (w 0xce04f809704a1 0x16e34684df00d9 0x92031c34b0a19 0xdb204dc3bd0456)) (q (w 0x1752058c36b0622 0x90a05fc5d70016 0x27c04b81fd03fe 0x39e0cb8622818b) (w 0x282078c27d1019 0x9f412081650296 0x1184365839b00fa 0x5a203ec1210786)))) (q (q (q (w 0x1f413e86c3092e 0xf0c0c986cb0736 0x125c239407d8242 0x9f4065816905b2) (w 0xf0c0c986cb0736 0x544097410d8242 0x1f40864133829a 0x43639a841a80fb)) (q (w 0x4ee1f183b104f1 0x4a0a5c72f0b65 0x5460cf814d889e 0x4ea03ec07d0295) (w 0xbdc086415f863a 0x4361f18327056a 0x1f40b1c44f06e1 0x5960c085bc80fb))) (q (q (w 0xfd20b3c42f0299 0x3c4406824f0536 0x32c40540f1895e 0x1f43c0852d0606) (w 0x17ec21a80a282d3 0x1403e857b02d2 0x14b411640058006 0x101430181210f02)) (q (w 0xe403e857b0776 0x3c201cc07d070e 0x24c23740a38076 0x3c615882df0a16) (w 0xac438283910bc1 0xe441114169880e 0x101c16f80f102d2 0x32c1cf812702ca))))) (q (q (q (q (w 0x14b413f80a30606 0x113c00984490f02 0x112c00280390296 0x59c03e83bb089a) (w 0x28414f8114800b 0x8ac120817b08c2 0xe7c156822d0076 0x113c225812108e6)) (q (w 0x58c03e83bb0296 0xee065814a8073 0x16a2050c5bd0bfe 0x4c1f7819f013a) (w 0x2840a58005089e 0x1f401c84ad04fe 0x284165803a8143 0x16f201dc14d0fee))) (q (q (w 0x12142c286a10da2 0x4c23a81bd063a 0x11342dd83f7089e 0x1be421385ad018a) (w 0xec01c8471000a 0xb4403e83bb0296 0x28603e8039095a 0xb4410a81490b79)) (q (w 0x16ec050809b004a 0x113401d84ad070e 0x109c227801308e2 0x1f41dd80050df2) (w 0x113c009819f0072 0x140a885ce800b 0x1603e8039094e 0x12012c1950025)))) (q (q (q (w 0xb8400e4005832a 0xe618782d10562 0x92002c0050299 0x1a5c0a94025889e) (w 0x167a01dc3e30d1a 0x89412d407d8a8e 0x26e1d883e3064e 0xccc0e981f1047d)) (q (w 0xd22050c31d08ca 0x4a051c3e3040a 0xac40af40c588aa 0x25623a80948197) (w 0x1fe193807f0e7d 0x774194800d02ad 0x16415740f18656 0x2b600180ad0176))) (q (q (w 0x2ee17982fb0c71 0x103c19881b50f11 0xec4102868d0146 0x4361d8810c822b) (w 0x1082093c49506b9 0x4c1ac8467064a 0xe9c01b4149889e 0x112c13d863f0c76)) (q (w 0x18e400286410c86 0x13e40a48645089a 0xdc31c41498952 0x14169844d0c76) (w 0x5241e98643074a 0xb74060822e806f 0x188c0ca86dc8183 0xde0a483d3006e))))))) (q (q (q (q (q (q (w 0x18fa060c34b0181 0x67c2e141498896 0x54e35185f08297 0x9740fb4157902a) (w 0x7420afc41d0846 0x1f0420e85070286 0x153c293838f05da 0x162c2c6826d0d42)) (q (w 0x117409e86a70b0a 0xf8c1fc81e906de 0x1b720a1c475074e 0x12320b1c5b9033e) (w 0x45c2c281930d42 0x17040de851d0efe 0x16cc227844b0026 0x11d400285c3004a))) (q (q (w 0x1722012c44904fe 0x58c18480250842 0xdbc1d38486804b 0xdc01285ce82c7) (w 0xb8418e82c0804b 0x1d6c16840378562 0x117404a4165861e 0x59e25384a0812b)) (q (w 0x1cda0b4c1e50635 0x2da0b8c52f0b22 0x5c6193817109aa 0x4a085c10b0025) (w 0x63400941138226 0x60e34280128303 0x4a046c08d0025 0x114c009418588a2)))) (q (q (q (w 0x43e0878012831b 0x4a0cbc1c50025 0x1e1c00941a38972 0x73615b8012838b) (w 0x4a0e9c30d0025 0x454009408b8116 0x195400286508027 0x76e1938352822b)) (q (w 0xf2436d82070075 0xee1f186970cee 0x77617382b10f59 0x7a626d80a70969) (w 0x7c631b8769058d 0xde41ab81330389 0x1f740498099017a 0xc3c16841338242))) (q (q (w 0x2fe05f85dc83fb 0x13a0a9c15305d9 0xc7417783ad07c6 0x6b60d68296809f) (w 0x7f2018c0310475 0x6dc01d40a18142 0x165c0b6816f0077 0x119c17a81b082df)) (q (w 0x6c41d086388363 0x190c1ca86668363 0xe841da85ca83ff 0x84e22485ca841b) (w 0x10f2111c7e50b6d 0x142c1ad8007012e 0xa84097811f0242 0x684155810b02f6))))) (q (q (q (q (w 0x75402f422587a2 0x9c42e386db065a 0x45c08081fb07ee 0x11406681930b86) (w 0x17142d685b5044a 0xfb40ac85c10556 0x11dc0c685c107d6 0x1bcc24281bb0912)) (q (w 0x15dc2ba84d70d2e 0xc9c0e081a10b02 0x173c3b98556808b 0xf443e685be80bf) (w 0x3142dd40cd85e2 0xc7409980c682b3 0xac42df83a506b6 0x7f400582e5000e))) (q (q (w 0x564099c45b0b5a 0x119c0d682ab031a 0x1f3c1ad41bb8342 0x3340d841d5874a) (w 0xc9c0ea835305be 0x1dc01485cd0382 0x16ec0c085a7030a 0x3140878183038a)) (q (w 0x10f404f80970a16 0x119c0d6818d0376 0x17a014c2ab0342 0x2c41c983270956) (w 0x85407a836f0b4e 0x5f42e181a300e2 0xea42a482a7022e 0x4c409a87cf0186)))) (q (q (q (w 0x11a41e880510b7e 0xb7c0d8846b05e2 0xaec01481b50b5a 0x27c285810f013a) (w 0x119c0d682ab012e 0x1142d3405f8342 0x11b40be81a30b3e 0x14422c81350186)) (q (w 0x173c2dc86cf07a2 0x51c37e86e10e62 0x6d40cd81a90b5a 0x16a022c1a1021e) (w 0x8141a1857709da 0x16e4359846d06de 0xf442e784570b86 0x4bc0e781e3077e))) (q (q (w 0x68c08d81750326 0xc9c19183170b4e 0x17142d685b5008a 0x43c00a82ab0352) (w 0x4843e840458342 0x17041d9835b0b72 0xa402f804480b7 0x119c0d6809f0a16)) (q (w 0x10f404e85a9012e 0x43c02d83db0556 0x10f404f80970a16 0x68423381ad0266) (w 0x142a014c5c10556 0x562022c09f012e 0x6840c681a10052 0x2d40a287608053)))))) (q (q (q (q (w 0xfec1fe805b816e 0xe142d4810101ae 0x1f0410385cf013a 0x36c2e181f10286) (w 0x1c2e285ad0b6a 0x164426a81db05ea 0x162c2a785850de6 0xf8c0e083270912)) (q (w 0x56c1fd805a80bf 0x16a41c986af01ae 0x173c167809d042a 0x7c40a187c1040e) (w 0x8406d85c306de 0x1bcc2a78045021e 0x16142c585bf09aa 0xbd417884690b22))) (q (q (w 0xc9c0ed84890362 0x6142e683e30382 0x17043738007087a 0x17142da81d3019e) (w 0xaac0d08467035a 0x1dc2dd80290b92 0x16e0c686e68043 0x4b42b2804d00f9)) (q (w 0x16e40da81190146 0x6143e881810b9a 0x1f740908033021e 0x6342e085c90b5a) (w 0x1f609b819280e3 0xaf42c5854f0781 0xc9c02f8489039a 0x1f408d81a30b4e)))) (q (q (w 0xf8c06a85b900a2 0x6140c085cd036a 0x6342e085ad021e 0x1c42e1804508b2) (w 0x1c21e809f0042 0x172423381ad0b76 0xaac0d0802900b6 0x1242003c1a1018a)) (w 0xeac1db402188ee 0x8b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6235476935654773530676),(2,2040039),(3,991256),(4,119860593524869),(5,123703179010133),(6,119860593524871),(7,124825649627337670391423046),(8,119860593524883),(9,1032479775865289179032518729780),(11,2576175540341064600133235500367910),(14,102763306790159455309414420),(15,7674638256168252850309),(16,1711436583985127484),(17,38388006895679902000087060),(18,1121520013615366168),(19,38388006967746293205008432),(20,16174227480),(21,38388006895680451890552864),(22,5111761501465224958596606862622853),(23,314474553264177512983009214495),(24,446499316638704860130174583087850481582119),(25,14429905028),(27,12544348973408069525572),(28,1531277205459083284),(29,4649875533854591027643909413584288548414406700),(32,68623504908040331697814292930874253321),(33,9150485859658302169097),(34,13134568225872584286281),(35,178283314408939000453610389508),(39,37783101291044113534853193),(43,15089778950056423038980),(46,16644489336),(49,77380661308241984993198242),(52,68007944125088694094856325),(53,37783285731455555479003161),(54,7221260807318735326679160785797124),(55,72846082459336082153635976),(57,117658348593286),(61,534855081346283545791690350665),(63,309521886043736398337828691993),(64,56494339984084478408316045981397491718),(65,262474421489161483201370275844),(66,4560948860846965955004340085469353832419074056),(69,86321663098932),(70,86321663090740),(71,614065412278549597540030521426),(72,1085495069048692902),(74,38388006922706997792669727),(77,2535581005433961254012946357854237),(80,572010484829167671),(85,703177750965524787600768081940),(86,326707630253518710233325391745822972084357),(87,12986944727638820331537),(93,954873078675611673),(94,860288145685758111),(95,9150598488138068492316),(96,77380661330765482903134408),(98,1744948),(99,391224719304941528278498951192),(100,3800484193329906098249),(101,309519165702428382436501659721),(110,123151275712597),(115,900819985864499225),(119,124830114018639879542079575),(120,123709890871453),(123,10773348923201055662084),(124,59243416400319521383055493),(125,1121528813937500376),(126,13577312605488510992431),(127,108312969494662),(130,16107044917),(131,10773132750418941878276),(132,1080963973643673625),(133,95119098552372),(134,37783101282028116576018457),(135,92919806599220),(137,95118292983860),(138,116556286443604),(140,105016045478050),(146,127005875363999),(147,314470019017617731374748778528),(148,2109625643747712235351666214862880),(149,59489605696771159777096836939048624165),(156,1751958533056086060),(157,309519165702405864438230564937),(158,14020097521898996146268),(159,102266259734690),(161,2576175538829649066693219435855944),(164,136902620250184),(165,15435874357),(166,2039860),(168,2039833),(169,38388006967746293205024828),(171,38388006967746293205286972),(174,279805582297442758076450619465),(175,500914421643819640010615308132436888911916),(177,37783101291044113199169589),(178,12544177830024219697172),(179,9408961006404130816159),(180,1153061707037728927),(183,521333357602486625273169214227205371437105),(184,309511609325593316669022961676),(185,38387564200847579227545673),(187,72846082454832482526281868),(191,208915598770235),(192,103365100077108),(195,1032478869355378394698168442901),(197,309512818362206001125912772628),(198,1876020),(200,108202919607636519910301769),(203,103916399468596),(209,851275997957562420),(215,262462330902642123870004674578),(226,103363288014900),(227,309519165997544756919495245870),(228,88558428450222707931988034),(229,34156213174254881670201392),(232,1819524075560099884),(238,12544348967910376710169),(244,88556251396616849887117316),(245,4686035998007800537158),(248,20771378191899166632398626289141383188),(250,37783101291044111924101137),(251,279808000370424893023302664236),(252,38388006967746293205024816),(254,124),(255,13135108711154585501781),(261,3579078225700204052500),(262,136352864346197),(265,16979525656),(269,108203546837467422882717769),(273,38387896287281850947977286),(276,12986944727638753320991),(280,1035945575865442438),(282,943345977305908542641271349321),(283,59489605733910268203474826212166672452),(287,37783285731459403904360480),(294,15053020595190753755202),(296,9798992004),(298,986377388634980484),(299,99135754550050072937701446),(303,1022576860013929463193333850182),(305,15053034108739421585474),(306,9372026980913873535142),(309,136905372737751),(311,13134824936549372452965),(313,208915598762037),(314,34156213174254881670037540),(315,1148536666665394383),(319,16913473660),(323,123314603042287727034376258),(324,1148554809278390455),(325,31133086873893575854686228),(329,13577312605488242302993),(332,1085487370991116421),(337,9445881515601102094542),(341,1491065),(345,37783101282028116575985681),(346,102762421323924269040902169),(351,123153356161076),(354,267426484357436314166170918985),(358,12214255669),(365,16643981365),(374,14093884498193834369086),(382,1117009261793714201),(391,253),(396,1116993323573215352),(399,3991987215448883082576913226881419789734461484),(413,136351656640537),(415,17046683701),(436,9445746363622755115089),(442,309520978943570343190795354144),(443,111225344855152483704897583),(446,20771378191898561837429411250211946516),(448,13134550211474074664996),(471,15827878425728094232661),(483,279805582112943788293202976836),(495,1116978477548609557),(498,107598567378292548068548676),(503,572025878662783007),(511,8322482228),(513,14227767349),(515,16711843924),(521,11806425148020893155345),(533,34156139369260889183813649),(535,15033172021),(542,14362288214),(543,314474552489432276835808804896),(547,15790962431127678763058),(560,163),(577,119688268305299409180672066),(588,2150190459327906030924700880265220),(590,106390084249001693230137369),(603,227807566732857297717214478344),(610,126035128795223068785541180),(613,127558852329607),(618,3547421),(620,3350817),(622,3252517),(624,3252519),(626,1148522920622260386),(630,14942340130748496445506),(631,129661352860747545828704270),(640,3547457),(642,14093884498192089202719),(646,9445881505702342918306),(650,3481929),(651,3514697),(652,14610298737421724516418),(659,3481969),(660,3449173),(662,136905372737737),(666,314474553079800153585719427120),(669,37782732284096247601995805),(679,3449189),(680,3481957),(685,3481959),(692,108203214796074095909396553),(701,41),(708,2576175540340474259280834415018016),(717,2190757759251544668352068463411268),(727,1376296),(760,14020097521898996146236),(763,1711436584052031547),(766,1117010917369872504),(791,1153061707239055519),(833,103366958043227526810714191),(835,14093884498194169839678),(838,3416421),(841,3383639),(843,3416445),(845,314474552895283167754157989920),(847,1071984270166909129),(859,309519165702405850142901403680),(861,2576175540340953888138649257287712),(863,1148557009912398040),(866,3416405),(882,29319661241973535297241117),(886,240188176162224716727684694036),(887,3514709),(889,3383655),(890,72846340826363998915141768),(893,14020088508101866258492),(895,954873078675611672),(896,10603995169),(897,3449175),(898,4686035993059998187551),(899,2576168111189302633407583976308806),(901,279804977834523939713378205728),(913,12618036865563303231561),(916,1711436585126035509),(918,14020088513050473570349),(920,102762421323925919114084425),(930,1711436584052219964),(934,227807566732794247322431291400),(936,1711436586065690677),(937,1148548761762848927),(940,37783433260371048564957213),(942,14093884496544566927454),(948,3121509),(952,35666780080896968118411284),(958,1148554810352271576),(961,1117010917369774110),(965,1035945576267300947),(966,2535593383625649680658447555067936),(971,1711437685778513980),(976,111225787599528250737033264),(977,106390084249006641368006681),(984,314474553079800153585719410768),(989,77380144848956865694474416),(998,72846340934460285912645768),(1002,1490997),(1003,1121515609998917656),(1012,136354877857879),(1020,14362001461),(1021,16710795288),(1022,12618104422856248696857),(1024,106390084249006641569767455),(1029,168)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751072,get4 s2751072 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751072 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x197202dc0070b95 0x4d42d7405f887a 0xde01b81fc80e3 0x16ba012c0251015) (w 0x1432d407d8262 0x2c60a685ca8147 0x1640e280690171 0x2e60d5800680d3)) (q (w 0x30e2cf80e90b45 0x33607280eb0b7d 0x2e415f80e90161 0xaa407880ac819f) (w 0x7c0bb829d054a 0x944032808d00b2 0x64c049809902c2 0x234034401f83c2))) (q (q (w 0x1940a6831880cb 0x7e00f84610346 0x1962f280d90b95 0x2e4068801f029a) (w 0x2e4058401f819e 0x3940a685a480d3 0x7e05c801f00d2 0x5342ee80e10b95)) (q (w 0x16ba00fc01f0172 0x2ec37f406987a2 0x2c60ee81fc815b 0x7f205dc0cd0185) (w 0x8c0fe40c383d6 0x3363ac81fc8047 0xb12067c0050545 0x1ac0fe40d18756)))) (q (q (q (w 0x18e255806280d7 0x7f2065c2e30195 0xb8c14540d58a76 0x36619983ae81af) (w 0x61a015c02b03f9 0x118c064804508fa 0x4ac2d7800106de 0x7fc29b855b0a2a)) (q (w 0xe0406b823306e6 0xb8c39185330d1a 0x8140fe83ab0562 0x3261e785ae8003) (w 0x16ba06bc1790b5d 0x42c2d740db82f6 0x3961e985ae81c3 0x16ba075c3cb0b5d))) (q (q (w 0xf142d740f1877e 0x4060be85ae81eb 0x16ba085c1750b5d 0x1342d7405380a6) (w 0x12602485ae809b 0x16ba025c04b0b5d 0x46c2d7410f821e 0x46e08e85ae822f)) (q (w 0x16ba08ec1230b5d 0x4442d741218242 0x14602885ae8223 0x16ba08fc11f0b5d) (w 0x4b42d74123825e 0x1a402986f48257 0x404079806e80a7 0xf7c055405980b2))))) (q (q (q (q (w 0x42c09f406f8bba 0xc7439440ab81b6 0x444108802c8217 0x3be09080ee805b) (w 0xbe432681a50189 0x54433141118b7e 0x4462df8111025b 0x1c2097c10100e1)) (q (w 0x8140fa413181b6 0x5e1d680168267 0x4b62df81ab0259 0x4660c981190245) (w 0x48a097c04d025d 0x46c048412381c2 0x44128409181e2 0x1c2004c009001a))) (q (q (w 0x202006c14f02aa 0x3ac0164011843a 0x2060708130805b 0x57a075c20707c9) (w 0x122208dc31708fe 0x120c010851907ce 0x1a5c3a2801c8043 0x170200ec31d0d8a)) (q (w 0x1ee2dc85c900f6 0x77c27280ab0245 0x48e07881210326 0x17da098c31702bd) (w 0x67c10941358372 0x51e0cf85cd026f 0x67c2dc414f863a 0x170c1d685b882a3)))) (q (q (q (w 0x113418e840282ab 0x53c32b415985b6 0x4dc16d8159089a 0xd54253862e829f) (w 0x57e18180fa82b3 0xd2c1b18277019d 0x5ac03840cf8952 0x53e0a7842e82c3)) (q (w 0x5d618180c901f5 0x54a0bbc09d0fa9 0x67c2d485c103b2 0x52c0de81050896) (w 0x52e0ba800502ee 0x52c19f8303019d 0x9fc0a7819d02ea 0x33e16d83130892))) (q (q (w 0x11ca0a5c4d30149 0xb20a7c30501ca 0x118409f402d80a2 0x5d623081a2827f) (w 0x9520bcc46109c9 0x118405e417b88c2 0x5f6230850c817b 0x2aa031c46100c5)) (q (w 0x118408c40ab88c2 0x48e23081228233 0x14403880ff0f99 0x170207fc06904a2) (w 0x1bb410281838896 0x172414782db019e 0x65404e85b2830b 0x6160c28701030f)))))) (q (q (q (q (q (w 0x12620d1c18305b5 0x1c2c39880eb0252 0x1a340d1820506de 0x33c1af853f0d8a) (w 0x142e183ad0b8a 0x3ae2e4828f05b6 0x22407581770e01 0xb2c0cf87d7030a)) (q (w 0x10bc0a882db05be 0xb6a044c2db0606 0x113416d40eb8896 0x3ac03d87fa8253) (w 0xb6c0cf81370b9a 0x8d43d8407b8112 0xf8c09e83f908ba 0x170c2e781550306))) (q (q (w 0x9fc00280cf033e 0x22608282db026e 0x112c2e0820502c5 0x140cf85c30b76) (w 0x19841448108827b 0x4a4044813d0b92 0xb6c067813704fe 0x50c0a4408980f6)) (q (w 0x190c16584490c92 0x192c32280050c82 0x42414480e68213 0x33c04485b90c7a) (w 0x53a03dc07b05b6 0xb6c03d81370962 0x67c11980248113 0x1ec16d808901cf)))) (q (q (q (w 0x1e8408181608113 0x153c293828106fe 0x8042c5858d0496 0xf8c0b180510e52) (w 0x170412883a706de 0x16cc225809f012e 0x140cf85c30b9a 0x65418280e50d7e)) (q (w 0xb6c03d8089019e 0xe0203dc19d020a 0x14a42a782c90312 0x17340de87970b16) (w 0x16ec05682050892 0x170c2dc83ab089a 0x57c2df4089800a 0x67c2e785c10112))) (q (q (w 0x33c0ce844b0192 0x302044c07b05b6 0x5ec00440c18606 0xfc404b8049009a) (w 0x126c219840b001a 0xd7c196828102fa 0x5642d487011002 0x167c08081950b66)) (q (w 0x6f4262853f015e 0x170410284490b9a 0x16e425380c90896 0x67422680ad0b76) (w 0x12406085be8093 0x33c04484a7033e 0x12603d82db000a 0x173c1f781870b51))))) (q (q (q (q (w 0x16fa044c4490b9a 0x1240cf80890a5a 0xc143be82db00f6 0x1ec16d8049079a) (w 0x1ee10c825e8093 0x22610f833d0e0d 0x11d410f833d0445 0x36c00687ba815b)) (q (w 0x36255817d00d2 0xb8406f83750f19 0x2be0fe81bd063a 0x169a060c44b0cd9) (w 0x1243fc40cf833e 0x6c0a2805681b7 0x62c14a828d050e 0x21c372820b02e2))) (q (q (w 0x6e19081c305c2 0x6c377858f04e5 0x16d43fd80870072 0x36c16d819f0b92) (w 0x4b406780e303fa 0x1e2c171809a8037 0x112c332844d0b76 0x1242de82db000a)) (q (w 0x1ca40ad81c680af 0x163c0c883930ad2 0x10ec23b84790de6 0x59406685250dde) (w 0x11342dd8087064e 0x15c2318219075a 0x1242de85b505b6 0x6c0a382db004a)))) (q (q (q (w 0x3543294057833e 0x1914002866f089a 0x1240cf85bd00ae 0x67c012405785b6) (w 0xb6c073801a810f 0x42ec405780ae 0x175400285db0896 0x1242eb8129010e)) (q (w 0x6e02b801b05b6 0x197c32880cb0c81 0x15c225866480af 0x7f409482db000a) (w 0x15e024819f0b7a 0x3dc2c783e90215 0x6f401c818b0dde 0x10ec18f4087863a))) (q (q (w 0x42c242813507d2 0x14cc29b86970ab6 0xf1c10183ad037a 0xac40ae832f051e) (w 0x16ec1588723063a 0xb6c0a485b505d2 0x16f42df81fd0252 0x26e02b8049033e)) (q (w 0x4a416d804f080d 0x15c04d85b903fa 0x942027c19f0b7e 0x4a42dd40578126) (w 0x26e00285c28127 0x16a402bc09900ad 0x21c00a819f059a 0x42c01083e309ba))))))) (q (q (q (q (q (q (w 0x14fc2c786830452 0x740ca86ef0a66 0xb8415881bd0072 0x24c16d809b063a) (w 0x16d402485bf0b7a 0x9ba01cc1fd033e 0x162c2cf80f90a9e 0x58c394842b0402)) (q (w 0xb42e083e3074e 0xb342d4805700a2 0x1dc18e82e108f6 0x7f404d8039032a) (w 0x16f404982db0036 0x13c0cf80490b7e 0xe619a80ae805b 0x24c01c85c50059))) (q (q (w 0x67c02485bf0b7a 0x24a016c105033a 0x105c0184039833e 0x74400b81f302da) (w 0xeb401084e109da 0x98c26c80ed04e6 0x1d4439682570526 0x161428785630f2e)) (q (w 0x22419c807b09f6 0x8641718173005e 0x6f41ac80b3075a 0x65423182b10b6a) (w 0x26c01283f908ea 0xb406d819f0072 0x5e16d801b03fa 0x167c22581330b81)))) (q (q (q (w 0x4060402181e6 0x4ec1b4859a805f 0xf8c1b7820501a2 0xb8c10c83ad0562) (w 0xbc254844b0b82 0x67c01c809b0042 0x6c0fe802d01b6 0x67c012801705b6)) (q (w 0x5e2bd802d05b6 0x41200dc0410471 0xbac0884017802e 0x8c410782448043) (w 0x59c00180510012 0x5a40f280570532 0x1702004c0c9000a 0x142e180eb0002))) (q (q (w 0x1240cf85bd0072 0x80401b402585b6 0x2ec2c580530a52 0x30c0158797042a) (w 0x6f42dc85bf063a 0xe40fe8017004a 0x14b4024819f0b7a 0x940cf85b90b9e)) (q (w 0x31a015c2db002e 0xc740ca82cd0012 0x118c2dc82b10b7e 0x7f401280050b86) (w 0x1240cf85bd0072 0xb6c00b802b094e 0x5c01285b90a5a 0x260ce819f05b6))))) (q (q (q (q (w 0xb6c00480dd0ff5 0x3ec024819f0b7a 0x5c064800905be 0x260d0819d05b6) (w 0x132a00bc1170325 0x240624025823a 0xb6004814c8057 0x111a017c0090319)) (q (w 0x6fc1c681d7035e 0x162435d807901b2 0xccc011843f0186 0xac407482f308ea) (w 0x2408940238012 0xde00481808063 0x65a01cc009020d 0x241ff40418012))) (q (q (w 0x13e00481748093 0x1b2029c0090389 0x24045406d8012 0x4e004801280f3) (w 0x43a03dc0090119 0x2400f40878012 0x22600480e0803f 0x48a040c0090101)) (q (w 0x13402c40098012 0x22e051865c80b3 0x198a046c0b90ca9 0xbcc08840938172) (w 0x28e0ec87828137 0x1952057c2ab0675 0x2ee05c80b38056 0x172060c30f0b99)))) (q (q (q (w 0x1a7c323405d8556 0x19c433c873101e2 0x10e41fb83e30d8a 0x49c34d853f012a) (w 0xcdc400831d0b12 0xc3c2f2867d03b2 0xbc335801f013a 0x198c2e5809b034e)) (q (w 0x17c05d805d0172 0x9440438036812b 0xb404a40bb80f2 0x66c05080b2812b) (w 0xac32740a1812a 0xac11f86548167 0x18a400f833308be 0x28404a80c1000e))) (q (q (w 0x19c2060c1ab000f 0x1e8c011853d01de 0x3a40158655063a 0x7f406086750c52) (w 0x117c05080070042 0x1e01680950666 0x1c0d381a90b95 0x19aa003c12d005a)) (q (w 0xbc2e0402184d6 0x1c32c80210356 0x2ca010c02f0cd2 0xbc01080070016) (w 0x84016866a8043 0x1da40224021805e 0x10401b40238902 0x3fc12880ab010e)))))) (q (q (q (q (q (w 0xc0404f809700f2 0x6ac0244041800e 0x8dc008404580b6 0x14442ab85290472) (w 0x121426283eb0b16 0x461b782050046 0x1a3428b80850295 0x93426e806d0aa6)) (q (w 0xc5c1b782050906 0x13bc2ce40238646 0x18420082170d0e 0x440118343050a) (w 0x13c048867108ba 0xdc2d28043036a 0x1ec02c8647041a 0x17f40208015010e))) (q (q (w 0x1954032862903b2 0x66433a86330bca 0x11423a802b0172 0x46003857b00b6) (w 0x3fa011c0290b95 0x5ac3238301012e 0x140429481f3056a 0xc9c24285910b16)) (q (w 0xac0ec86550382 0x11d404f85dd01a6 0xcec003857b0092 0x16c0d580438bca) (w 0x18a2008c0210022 0x172c022c199013a 0xb402f80110172 0xa60d580288023)))) (q (q (q (w 0xdc33881210231 0x1e432380870756 0x18a404f80410bfa 0x1061d2857b0332) (w 0xf7c19382050e99 0x1262ee865505fa 0x172c02280410085 0x9ac00880210052)) (q (w 0xeac31d4029800e 0x17c002852d0cb6 0x1c01080110052 0x140d585c8800b) (w 0x4401686788023 0x21c18c4005800a 0x4604c8079006e 0x460088017009d))) (q (q (w 0x8605e80310631 0x2bc01140298022 0xa42f24031805a 0xac4173808f0e0a) (w 0x8c0d5865503fa 0xc42bd80050056 0xac3294023805a 0x1400386790016)) (q (w 0x54a002c02d0046 0x2e00281f903de 0x1772011c02d00b5 0xa60da81c10176) (w 0x5ac2d2804d0255 0x164428081f30826 0x17f404380290be2 0x2c3388121012e))))) (q (q (q (q (w 0x28c335801f013e 0x6ac2bd8005015e 0x7b40134029805e 0xa2013c0050016) (w 0x79c0134029805a 0xa432c808b0016 0xbc01181ab03fa 0x4e426d80388017)) (q (w 0x9e016805c8047 0x55c3ae816f0a69 0x11d431986750682 0x7f400580ad07c6) (w 0x1405c866b074e 0x5b401d4029805e 0x54c0fc81410b2e 0x440e780bd05da))) (q (q (w 0x172c173807f017e 0x2b41d380290bca 0x18cc33a82cb000e 0x140fe83e308ea) (w 0x195415880270cd6 0xbc00580b90056 0x1c0c3fe85ca8023 0x117c1a085050b32)) (q (w 0xac32a81fd0016 0x19c40908193039e 0xa601380b90022 0xa42f2812504c9) (w 0x44338812101ea 0x2e400284110916 0x842f24011804e 0x4840c981cf0a0a)))) (q (q (q (w 0x165c05f821b0ce2 0x4ec00983270aae 0xac4008864705c6 0xb2c003802b0caa) (w 0x2e433580270016 0x15ec017800503fa 0x78c00b4005805a 0x2e04385fc800f)) (q (w 0x4603c804f006d 0x17405c85fd00bd 0x8c0fb80fc8027 0x2dc1bf80a9028a) (w 0x153c293806f016a 0x162c2c6820709aa 0xf8c24481f10b22 0x19d400f8679074e))) (q (q (w 0x1794335836f0c66 0xc9c0e083df013a 0x27c00580110bba 0x1c02f830f0cfa) (w 0x2e433f802b011a 0x14009801500ba 0x19c24e4017805e 0x5c4269853f014a)) (q (w 0x18c049809b003a 0x1a409780810b4a 0x2341ef801f00a2 0x442ee81c100b6) (w 0xc3c33e809f0016 0x19fc003802b00be 0x5c00980b900ba 0x7a40364017800a)))))))) (q (q (q (q (q (w 0xfc26a8551016a 0xad4024852f0a56 0x5c32383ab040a 0x7041938013002a) (w 0x2c00885dd07be 0x1794187867d00b6 0x7c02f809d013e 0x234003836f0c66)) (q (w 0x19ac02e867f0056 0x2e01780050172 0x87c10481c90071 0x158c00781cb04ea) (w 0xf8c0db811b03ee 0x3e0fe8323062e 0x1a5c293817f0261 0x3c0f984fd09fe))) (q (q (w 0xdda007c1fd07c6 0x640db80230a4e 0x12dc35b837d0a56 0x19e41f1800f0586) (w 0x1dc0b580ab074a 0x22401b812b00fa 0x73c0ef81790282 0x7c08f804b0326)) (q (w 0xac40fe86330cea 0x4323805b05ce 0xac046866b0016 0x1405c805d0cfe) (w 0x6cc09f400f805e 0x4403a808902f2 0x1c027800f04a2 0x1405c805d0cfe)))) (q (q (q (w 0x3437d8678801f 0x1bbc196803d0b1e 0xc9c0588771096e 0x3c2ee83df0382) (w 0x1ac33180010c8e 0x19ac00f80570bca 0xb9c15881fd0fd2 0x19fc015808d00b6)) (q (w 0x2c1c3805d0172 0x11a000c02f000a 0xb54041822100aa 0x19d403780a7096e) (w 0xac41c387e90c66 0x2d4292869305ce 0x2c429784d5016e 0xf7c0fe85dd064e))) (q (q (w 0x1a42148070801b 0xf8c33c8753093e 0x19fc0f2866b0912 0x1dc4196802f000a) (w 0x8cc028800d0bca 0x5417387e9003e 0x7f419381c107be 0x177405886ef0b1e)) (q (w 0x400180870022 0x19fc015808d000e 0x2c1c3805d0172 0x6a006c00500b6) (w 0x191c1d58219040a 0x14942958515001a 0x21c00885dd0162 0x16c17380010006))))) (q (q (q (w 0x1c015808d0016 0x18cc335867f06de 0x1402e818f0172 0x4640294001805e) (w 0xe090808700fa 0x177407a810d0c8d 0x45400880030017 0x19ac015809f0066)) (q (w 0xc3c33e8679000e 0x5e404485cb0012 0x19c409081930cfe 0x1692001c02f000a) (w 0x3d406b86470566 0x1cc01a80250256 0x2433c866b006e 0x4542e5830f0cfa))) (q (q (w 0x2240f280030056 0x4840c9867f02f2 0x405c805d0ce2 0x2a001c02f000a) (w 0x4540018119009e 0xc3c33e85cb0056 0x19e40c981790112 0x19c400380090242)) (q (w 0x17405c866b0cfe 0xb401780050002 0xb405c85cb034e 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h32 h64 h75 h76 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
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
  have good : Claims4 f s2751072 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1712,Z2823,Z4031⟩,⟨Z474,Z2011,(R (R Z3179 u58 58) u64 64),Z474⟩,⟨(R u85 (R u65 Z868 65) 85),Z2254,Z3619,(R u85 (R u65 Z868 65) 85)⟩,⟨Z1288,(R Z2565 u58 58),Z3864,Z1288⟩⟩,⟨⟨(R u65 Z63 65),Z1785,(R Z2884 u64 64),Z4049⟩,⟨(R (R u75 Z560 75) u76 76),Z2049,(R Z3261 u125 125),(R (R u75 Z560 75) u76 76)⟩,⟨Z971,Z2345,Z3686,Z971⟩,⟨(R u32 (R u28 Z1407 28) 32),(R Z2645 u123 123),Z3901,(R u32 (R u28 Z1407 28) 32)⟩⟩,⟨⟨Z156,Z1853,(R u57 Z2926 57),Z4107⟩,⟨Z724,(R Z2138 u58 58),Z3327,Z724⟩,⟨Z1076,Z2401,Z3760,Z1076⟩,⟨(R u32 Z1516 32),Z2681,(R Z3932 u76 76),(R u32 Z1516 32)⟩⟩,⟨⟨Z309,(R u37 Z1911 37),(R u57 Z3012 57),Z4137⟩,⟨(R u32 Z789 32),Z2224,Z3501,(R u32 Z789 32)⟩,⟨(R u85 Z1156 85),Z2466,Z3825,(R u85 Z1156 85)⟩,⟨Z1596,Z2753,Z3963,Z1596⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1732,Z2839,Z4037⟩,⟨Z479,Z2021,(R (R Z3184 u58 58) u64 64),Z479⟩,⟨Z906,Z2266,Z3645,Z906⟩,⟨(R u28 Z1302 28),Z2600,Z3875,(R u28 Z1302 28)⟩⟩,⟨⟨(R u65 Z70 65),Z1797,Z2894,Z4062⟩,⟨Z621,Z2055,Z3296,Z621⟩,⟨Z989,Z2359,Z3710,Z989⟩,⟨(R u32 (R u28 Z1412 28) 32),Z2649,(R Z3919 u76 76),(R u32 (R u28 Z1412 28) 32)⟩⟩,⟨⟨Z173,Z1869,(R u122 (R u121 Z2973 121) 122),Z4112⟩,⟨(R u75 Z756 75),(R Z2143 u58 58),Z3337,(R u75 Z756 75)⟩,⟨(R u21 Z1085 21),Z2413,Z3774,(R u21 Z1085 21)⟩,⟨Z1543,Z2688,(R Z3936 u76 76),Z1543⟩⟩,⟨⟨Z401,(R u101 Z1941 101),(R u28 Z3062 28),Z4144⟩,⟨(R u32 Z796 32),Z2228,Z3524,(R u32 Z796 32)⟩,⟨(R u85 Z1170 85),Z2485,Z3829,(R u85 Z1170 85)⟩,⟨(R u32 Z1608 32),Z2768,Z3982,(R u32 Z1608 32)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1754,Z2859,Z4041⟩,⟨(R Z509 u76 76),Z2029,(R Z3234 u64 64),(R Z509 u76 76)⟩,⟨Z925,(R u101 Z2304 101),Z3653,Z925⟩,⟨(R u75 Z1384 75),Z2616,Z3879,(R u75 Z1384 75)⟩⟩,⟨⟨(R u1 Z91 1),Z1817,Z2910,Z4090⟩,⟨Z648,(R u57 Z2067 57),(R Z3314 u96 96),Z648⟩,⟨(R Z1039 u92 92),Z2387,Z3716,(R Z1039 u92 92)⟩,⟨(R u85 Z1475 85),Z2659,(R Z3923 u76 76),(R u85 Z1475 85)⟩⟩,⟨⟨Z183,(R u101 Z1890 101),(R u122 (R u121 Z2979 121) 122),Z4117⟩,⟨Z777,(R Z2192 u11 11),Z3390,Z777⟩,⟨(R u85 Z1107 85),Z2424,Z3780,(R u85 Z1107 85)⟩,⟨(R u32 Z1557 32),Z2692,Z3944,(R u32 Z1557 32)⟩⟩,⟨⟨(R u1 Z414 1),(R u37 Z1970 37),(R u122 Z3090 122),Z4151⟩,⟨Z812,Z2235,Z3559,Z812⟩,⟨(R u32 Z1202 32),Z2511,Z3840,(R u32 Z1202 32)⟩,⟨(R u32 (R u28 Z1618 28) 32),Z2795,Z4004,(R u32 (R u28 Z1618 28) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1773,Z2878,Z4045⟩,⟨(R u75 Z555 75),Z2043,Z3257,(R u75 Z555 75)⟩,⟨Z957,Z2336,Z3665,Z957⟩,⟨(R u32 (R u28 Z1400 28) 32),(R (R Z2641 u113 113) u123 123),Z3883,(R u32 (R u28 Z1400 28) 32)⟩⟩,⟨⟨(R u65 Z118 65),Z1842,(R u57 Z2921 57),Z4103⟩,⟨Z718,(R u57 Z2080 57),Z3321,Z718⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2394,Z3722,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1507,Z2677,(R Z3928 u76 76),Z1507⟩⟩,⟨⟨Z284,Z1905,(R u57 Z3001 57),Z4125⟩,⟨(R u32 Z783 32),(R u75 Z2205 75),Z3475,(R u32 Z783 32)⟩,⟨(R u85 Z1112 85),Z2435,Z3787,(R u85 Z1112 85)⟩,⟨(R u32 Z1563 32),(R u37 (R u21 Z2719 21) 37),Z3953,(R u32 Z1563 32)⟩⟩,⟨⟨Z463,(R u101 Z1987 101),(R u57 Z3112 57),Z4162⟩,⟨(R u21 (R u1 Z842 1) 21),Z2239,Z3613,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1220,Z2551,Z3860,Z1220⟩,⟨(R u37 (R u1 Z1677 1) 37),Z2811,Z4017,(R u37 (R u1 Z1677 1) 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1723,Z2829,Z4033⟩,⟨Z475,Z2016,(R (R Z3180 u58 58) u64 64),Z475⟩,⟨Z883,Z2255,Z3620,Z883⟩,⟨(R u28 Z1290 28),(R Z2567 u58 58),Z3866,(R u28 Z1290 28)⟩⟩,⟨⟨(R u65 Z64 65),Z1787,(R Z2885 u64 64),Z4053⟩,⟨(R (R u75 Z562 75) u76 76),Z2050,(R (R Z3263 u123 123) u125 125),(R (R u75 Z562 75) u76 76)⟩,⟨Z972,Z2346,Z3689,Z972⟩,⟨(R u28 Z1408 28),(R (R Z2646 u113 113) u123 123),Z3909,(R u28 Z1408 28)⟩⟩,⟨⟨Z159,Z1865,(R u57 Z2927 57),Z4108⟩,⟨(R Z747 u11 11),(R Z2140 u58 58),Z3328,(R Z747 u11 11)⟩,⟨(R u21 Z1077 21),Z2402,Z3761,(R u21 Z1077 21)⟩,⟨Z1519,Z2682,(R Z3933 u76 76),Z1519⟩⟩,⟨⟨(R Z322 u5 5),(R u37 Z1913 37),(R u57 Z3013 57),Z4138⟩,⟨(R u32 Z793 32),Z2225,Z3505,(R u32 Z793 32)⟩,⟨(R u85 Z1157 85),Z2482,Z3826,(R u85 Z1157 85)⟩,⟨Z1597,Z2764,Z3964,Z1597⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1735,Z2840,Z4038⟩,⟨Z491,Z2022,Z3211,Z491⟩,⟨Z920,(R Z2271 u76 76),Z3649,Z920⟩,⟨(R Z1313 u58 58),Z2604,Z3876,(R Z1313 u58 58)⟩⟩,⟨⟨(R u65 Z71 65),Z1799,Z2895,Z4063⟩,⟨Z622,Z2056,Z3298,Z622⟩,⟨Z992,Z2370,Z3712,Z992⟩,⟨(R u32 (R u28 Z1413 28) 32),Z2650,(R Z3920 u76 76),(R u32 (R u28 Z1413 28) 32)⟩⟩,⟨⟨Z177,Z1870,(R u122 (R u121 Z2974 121) 122),Z4113⟩,⟨(R u75 Z761 75),Z2170,Z3341,(R u75 Z761 75)⟩,⟨(R u85 Z1103 85),Z2414,Z3775,(R u85 Z1103 85)⟩,⟨Z1544,Z2689,(R Z3937 u76 76),Z1544⟩⟩,⟨⟨Z403,(R u37 Z1959 37),(R u28 Z3072 28),Z4145⟩,⟨(R u32 Z797 32),Z2230,Z3525,(R u32 Z797 32)⟩,⟨Z1182,Z2486,Z3830,Z1182⟩,⟨(R u32 Z1609 32),Z2770,Z3983,(R u32 Z1609 32)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1763,Z2862,Z4042⟩,⟨(R u75 Z550 75),Z2030,(R Z3235 u64 64),(R u75 Z550 75)⟩,⟨Z926,Z2329,Z3654,Z926⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),Z2618,Z3880,(R (R (R Z1389 u89 89) u92 92) u123 123)⟩⟩,⟨⟨(R u1 Z104 1),Z1818,Z2911,Z4097⟩,⟨Z671,(R u57 Z2070 57),(R Z3316 u96 96),Z671⟩,⟨(R Z1040 u92 92),Z2388,Z3718,(R Z1040 u92 92)⟩,⟨(R (R Z1496 u89 89) u125 125),Z2661,(R Z3924 u76 76),(R (R Z1496 u89 89) u125 125)⟩⟩,⟨⟨Z186,(R u101 Z1894 101),(R u122 (R u121 Z2981 121) 122),Z4120⟩,⟨Z778,(R Z2193 u11 11),Z3433,Z778⟩,⟨(R u85 Z1108 85),Z2425,Z3782,(R u85 Z1108 85)⟩,⟨(R u32 Z1560 32),Z2693,Z3949,(R u32 Z1560 32)⟩⟩,⟨⟨(R u75 (R u65 Z434 65) 75),(R u37 Z1972 37),(R (R Z3103 u92 92) u123 123),Z4153⟩,⟨Z818,Z2236,Z3560,Z818⟩,⟨Z1214,Z2541,Z3854,Z1214⟩,⟨(R (R u32 Z1630 32) u64 64),Z2803,Z4011,(R (R u32 Z1630 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1774,(R Z2880 u64 64),Z4046⟩,⟨(R u75 Z556 75),Z2045,(R (R Z3258 u123 123) u125 125),(R u75 Z556 75)⟩,⟨Z967,Z2340,Z3668,Z967⟩,⟨(R u32 (R u28 Z1401 28) 32),(R (R Z2642 u113 113) u123 123),Z3884,(R u32 (R u28 Z1401 28) 32)⟩⟩,⟨⟨(R u75 (R u65 Z129 65) 75),Z1843,(R u57 Z2923 57),Z4104⟩,⟨Z719,Z2117,Z3322,Z719⟩,⟨(R u85 Z1062 85),Z2395,Z3756,(R u85 Z1062 85)⟩,⟨Z1510,Z2678,(R Z3929 u76 76),Z1510⟩⟩,⟨⟨Z288,(R u37 Z1906 37),(R u57 Z3002 57),Z4126⟩,⟨Z784,(R u75 Z2214 75),Z3488,Z784⟩,⟨(R u21 Z1142 21),(R Z2456 u64 64),Z3789,(R u21 Z1142 21)⟩,⟨Z1572,(R u37 (R u21 Z2720 21) 37),Z3954,Z1572⟩⟩,⟨⟨Z466,(R u101 Z1995 101),Z3158,Z4164⟩,⟨(R u21 (R u1 Z847 1) 21),Z2241,Z3614,(R u21 (R u1 Z847 1) 21)⟩,⟨Z1221,Z2553,Z3861,Z1221⟩,⟨(R u37 (R u1 Z1678 1) 37),Z2812,Z4018,(R u37 (R u1 Z1678 1) 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1726,Z2837,Z4034⟩,⟨Z477,Z2018,(R (R Z3181 u58 58) u64 64),Z477⟩,⟨Z903,Z2257,Z3635,Z903⟩,⟨Z1294,(R Z2590 u113 113),Z3873,Z1294⟩⟩,⟨⟨(R u65 Z65 65),Z1788,Z2890,Z4058⟩,⟨(R Z587 u11 11),Z2052,Z3291,(R Z587 u11 11)⟩,⟨Z980,Z2347,Z3707,Z980⟩,⟨(R u28 Z1410 28),Z2647,Z3915,(R u28 Z1410 28)⟩⟩,⟨⟨Z161,Z1867,(R u57 Z2928 57),Z4110⟩,⟨(R Z749 u11 11),(R Z2141 u58 58),Z3331,(R Z749 u11 11)⟩,⟨(R u21 Z1082 21),Z2409,Z3762,(R u21 Z1082 21)⟩,⟨Z1532,Z2683,(R Z3934 u76 76),Z1532⟩⟩,⟨⟨Z334,(R u37 Z1915 37),(R u57 Z3015 57),Z4141⟩,⟨(R u32 Z794 32),Z2226,Z3517,(R u32 Z794 32)⟩,⟨(R u85 Z1159 85),Z2483,Z3827,(R u85 Z1159 85)⟩,⟨Z1598,Z2765,Z3978,Z1598⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1750,Z2855,Z4039⟩,⟨Z502,Z2025,(R Z3232 u64 64),Z502⟩,⟨Z921,(R Z2272 u76 76),Z3651,Z921⟩,⟨(R (R Z1335 u89 89) u92 92),Z2606,Z3877,(R (R Z1335 u89 89) u92 92)⟩⟩,⟨⟨Z87,Z1813,Z2905,Z4064⟩,⟨Z645,Z2057,Z3301,Z645⟩,⟨(R Z1036 u92 92),Z2382,Z3713,(R Z1036 u92 92)⟩,⟨(R u28 Z1414 28),Z2653,(R Z3921 u76 76),(R u28 Z1414 28)⟩⟩,⟨⟨Z179,(R u37 (R Z1888 u5 5) 37),(R u122 (R u121 Z2975 121) 122),Z4115⟩,⟨(R u75 Z762 75),Z2175,Z3351,(R u75 Z762 75)⟩,⟨(R u85 Z1104 85),Z2415,Z3776,(R u85 Z1104 85)⟩,⟨(R Z1548 u96 96),Z2690,(R Z3938 u76 76),(R Z1548 u96 96)⟩⟩,⟨⟨Z404,(R u37 Z1961 37),(R (R Z3073 u58 58) u64 64),Z4147⟩,⟨Z799,Z2232,Z3543,Z799⟩,⟨(R u32 Z1191 32),Z2487,Z3833,(R u32 Z1191 32)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z2771,Z3984,(R u32 (R u28 Z1611 28) 32)⟩⟩⟩,⟨⟨⟨Z35,Z1765,Z2871,Z4043⟩,⟨(R u75 Z551 75),Z2031,(R Z3236 u64 64),(R u75 Z551 75)⟩,⟨Z934,Z2330,Z3656,Z934⟩,⟨(R u32 (R u28 Z1395 28) 32),Z2619,Z3881,(R u32 (R u28 Z1395 28) 32)⟩⟩,⟨⟨(R u75 (R u65 Z116 65) 75),Z1819,(R u57 Z2919 57),Z4098⟩,⟨Z694,(R u57 Z2074 57),Z3317,Z694⟩,⟨(R Z1041 u92 92),Z2389,Z3719,(R Z1041 u92 92)⟩,⟨Z1500,Z2664,(R Z3926 u76 76),Z1500⟩⟩,⟨⟨Z262,(R u101 Z1898 101),(R u122 (R u121 Z2982 121) 122),Z4121⟩,⟨Z779,(R Z2194 u11 11),Z3458,Z779⟩,⟨(R u85 Z1109 85),Z2427,Z3784,(R u85 Z1109 85)⟩,⟨(R u32 Z1561 32),(R u37 (R u21 Z2710 21) 37),Z3950,(R u32 Z1561 32)⟩⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z1983,(R u57 Z3106 57),Z4156⟩,⟨(R (R Z824 u76 76) u96 96),Z2237,Z3566,(R (R Z824 u76 76) u96 96)⟩,⟨Z1215,Z2547,Z3858,Z1215⟩,⟨(R u37 (R u1 Z1666 1) 37),Z2804,Z4012,(R u37 (R u1 Z1666 1) 37)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1775,(R Z2881 u64 64),Z4047⟩,⟨(R u75 Z557 75),Z2046,(R (R Z3259 u123 123) u125 125),(R u75 Z557 75)⟩,⟨Z969,Z2341,Z3670,Z969⟩,⟨(R u32 (R u28 Z1405 28) 32),(R Z2643 u113 113),Z3885,(R u32 (R u28 Z1405 28) 32)⟩⟩,⟨⟨Z141,Z1844,(R u57 Z2924 57),Z4105⟩,⟨Z720,Z2132,Z3323,Z720⟩,⟨(R u85 Z1066 85),Z2399,Z3758,(R u85 Z1066 85)⟩,⟨(R u32 Z1513 32),Z2679,(R Z3930 u76 76),(R u32 Z1513 32)⟩⟩,⟨⟨Z290,(R u37 Z1907 37),(R u57 Z3010 57),Z4130⟩,⟨(R u32 Z785 32),(R (R Z2217 u105 105) u123 123),Z3491,(R u32 Z785 32)⟩,⟨(R u21 Z1144 21),(R Z2458 u64 64),Z3817,(R u21 Z1144 21)⟩,⟨Z1591,(R u101 (R u85 Z2736 85) 101),Z3958,Z1591⟩⟩,⟨⟨Z469,(R u101 Z1996 101),Z3166,Z4165⟩,⟨(R u21 (R u1 Z849 1) 21),Z2243,Z3615,(R u21 (R u1 Z849 1) 21)⟩,⟨Z1227,(R Z2562 u58 58),Z3862,Z1227⟩,⟨(R u101 (R u65 Z1692 65) 101),Z2813,Z4021,(R u101 (R u65 Z1692 65) 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1729,Z2838,Z4036⟩,⟨Z478,Z2019,(R Z3183 u58 58),Z478⟩,⟨Z904,Z2263,Z3642,Z904⟩,⟨Z1296,Z2594,Z3874,Z1296⟩⟩,⟨⟨(R u65 Z69 65),Z1796,Z2893,Z4061⟩,⟨Z619,Z2054,Z3295,Z619⟩,⟨Z982,Z2348,Z3708,Z982⟩,⟨(R u32 (R u28 Z1411 28) 32),Z2648,(R Z3918 u76 76),(R u32 (R u28 Z1411 28) 32)⟩⟩,⟨⟨Z164,Z1868,(R (R u57 Z2929 57) u58 58),Z4111⟩,⟨(R u75 Z751 75),(R Z2142 u58 58),Z3333,(R u75 Z751 75)⟩,⟨(R u21 Z1083 21),Z2411,Z3763,(R u21 Z1083 21)⟩,⟨Z1533,Z2686,(R Z3935 u76 76),Z1533⟩⟩,⟨⟨Z366,(R u101 Z1932 101),Z3052,Z4142⟩,⟨Z795,Z2227,Z3521,Z795⟩,⟨(R u85 Z1168 85),Z2484,Z3828,(R u85 Z1168 85)⟩,⟨(R u32 (R u28 Z1607 28) 32),Z2767,Z3979,(R u32 (R u28 Z1607 28) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1751,Z2856,Z4040⟩,⟨(R Z507 u76 76),Z2028,(R Z3233 u64 64),(R Z507 u76 76)⟩,⟨Z923,(R u37 Z2278 37),Z3652,Z923⟩,⟨Z1341,Z2615,Z3878,Z1341⟩⟩,⟨⟨Z88,Z1814,Z2906,Z4080⟩,⟨Z647,Z2060,Z3307,Z647⟩,⟨(R Z1037 u92 92),Z2383,Z3715,(R Z1037 u92 92)⟩,⟨(R u21 Z1458 21),Z2658,(R Z3922 u76 76),(R u21 Z1458 21)⟩⟩,⟨⟨Z180,(R u101 Z1889 101),(R u122 (R u121 Z2976 121) 122),Z4116⟩,⟨(R u75 Z769 75),Z2191,Z3380,(R u75 Z769 75)⟩,⟨(R u85 Z1106 85),Z2420,Z3778,(R u85 Z1106 85)⟩,⟨Z1553,Z2691,(R Z3939 u76 76),Z1553⟩⟩,⟨⟨Z405,(R u37 Z1969 37),(R u122 Z3089 122),Z4150⟩,⟨Z807,Z2234,Z3557,Z807⟩,⟨(R u32 Z1197 32),(R u57 Z2490 57),Z3835,(R u32 Z1197 32)⟩,⟨(R u32 (R u28 Z1617 28) 32),Z2776,Z3994,(R u32 (R u28 Z1617 28) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1771,Z2875,Z4044⟩,⟨(R u75 Z554 75),Z2033,Z3246,(R u75 Z554 75)⟩,⟨Z936,Z2335,Z3658,Z936⟩,⟨(R u28 Z1397 28),Z2626,Z3882,(R u28 Z1397 28)⟩⟩,⟨⟨(R u65 Z117 65),Z1839,(R u57 Z2920 57),Z4100⟩,⟨Z697,(R u57 Z2076 57),Z3318,Z697⟩,⟨(R u21 Z1057 21),Z2392,Z3721,(R u21 Z1057 21)⟩,⟨(R u32 Z1504 32),Z2666,(R Z3927 u76 76),(R u32 Z1504 32)⟩⟩,⟨⟨(R Z270 u5 5),(R u101 (R Z1904 u69 69) 101),(R u57 Z3000 57),Z4122⟩,⟨(R u32 Z780 32),(R Z2195 u11 11),Z3467,(R u32 Z780 32)⟩,⟨(R u85 Z1111 85),Z2428,Z3786,(R u85 Z1111 85)⟩,⟨(R u32 Z1562 32),(R u37 (R u21 Z2716 21) 37),Z3951,(R u32 Z1562 32)⟩⟩,⟨⟨Z459,(R u101 Z1985 101),(R u57 Z3111 57),Z4157⟩,⟨(R u21 (R u1 Z836 1) 21),Z2238,Z3569,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1218,Z2548,Z3859,Z1218⟩,⟨(R u37 (R u1 Z1672 1) 37),Z2806,Z4014,(R u37 (R u1 Z1672 1) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1782,(R Z2883 u64 64),Z4048⟩,⟨(R u75 Z558 75),Z2048,(R (R Z3260 u123 123) u125 125),(R u75 Z558 75)⟩,⟨Z970,Z2342,Z3684,Z970⟩,⟨(R u32 (R u28 Z1406 28) 32),(R (R Z2644 u113 113) u123 123),(R Z3895 u76 76),(R u32 (R u28 Z1406 28) 32)⟩⟩,⟨⟨Z150,Z1848,(R u57 Z2925 57),Z4106⟩,⟨Z723,Z2135,Z3325,Z723⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2400,Z3759,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u32 Z1515 32),Z2680,(R Z3931 u76 76),(R u32 Z1515 32)⟩⟩,⟨⟨Z308,(R u37 Z1910 37),(R u57 Z3011 57),Z4134⟩,⟨(R u32 Z787 32),Z2223,Z3495,(R u32 Z787 32)⟩,⟨Z1154,(R Z2461 u64 64),Z3823,Z1154⟩,⟨Z1592,(R u101 (R u85 Z2742 85) 101),Z3959,Z1592⟩⟩,⟨⟨Z472,(R u101 Z1998 101),Z3178,Z4166⟩,⟨(R u85 (R u65 Z862 65) 85),Z2252,Z3617,(R u85 (R u65 Z862 65) 85)⟩,⟨Z1256,(R Z2563 u58 58),Z3863,Z1256⟩,⟨(R u101 (R u65 Z1698 65) 101),Z2815,Z4024,(R u101 (R u65 Z1698 65) 101)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
