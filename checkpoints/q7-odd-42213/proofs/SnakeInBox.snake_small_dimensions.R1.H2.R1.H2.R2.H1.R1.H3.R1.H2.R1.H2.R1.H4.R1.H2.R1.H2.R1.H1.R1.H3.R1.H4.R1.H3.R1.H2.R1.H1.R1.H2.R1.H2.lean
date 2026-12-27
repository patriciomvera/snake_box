import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2353793 : Store4 := (node (node (node (node (node (lf 155655) (lf 3288670225) (lf 6510338141) (lf 3375481)) (node (lf 15944596496403) (lf 4094124061) (lf 1957999) (lf 11274838056)) (node (lf 50029859676187) (lf 99135754527527676485861384) (lf 3244301) (lf 50029859676187)) (node (lf 55528894341157) (lf 120960776315076) (lf 3260741) (lf 55528894341157))) (node (node (lf 2617319431) (lf 93091568025196665124454420) (lf 107598678058756990325784612) (lf 9664552976)) (node (lf 86321931657349) (lf 4228309039) (lf 1007667) (lf 12080513076)) (node (lf 85837127663781805736280076) (lf 1053962173398220994) (lf 3440925) (lf 85837127663781805736280076)) (node (lf 88859811084653856798556166) (lf 66526426882073) (lf 3342667) (lf 88859811084653856798556166))) (node (node (lf 79791760605864921497911300) (lf 11437260579116744491030) (lf 57731273498665) (lf 98966515908636)) (node (lf 47832446984211) (lf 581699) (lf 13946297033705294348346) (lf 123158724870216)) (node (lf 1318945) (lf 5436465223) (lf 3309863) (lf 1318945)) (node (lf 483373) (lf 1810525) (lf 3359067) (lf 483373))) (node (node (lf 96217938927759) (lf 66524279119897) (lf 66527500509225) (lf 10604036126)) (node (lf 101715631349911) (lf 1630279) (lf 3187075) (lf 138553498501216)) (node (lf 123705863938201) (lf 123709085556937) (lf 3408183) (lf 123705863938201)) (node (lf 4228243471) (lf 139103053652125) (lf 3424613) (lf 4228243471)))) (node (node (node (lf 1204359) (lf 97318457409680) (lf 1013431976714764496) (lf 3506553)) (node (lf 46732801122323) (lf 4094074909) (lf 13503516619794991923246) (lf 125355600674856)) (node (lf 837756402579759250) (lf 8560262142083443769480) (lf 3178773) (lf 837756402579759250)) (node (lf 99517413531813) (lf 12617996333166656897094) (lf 3211591) (lf 99517413531813))) (node (node (lf 4765048839) (lf 103366442524836) (lf 127558718357668) (lf 85772107743256)) (node (lf 117110136316053) (lf 34638307647519) (lf 13651140117477859147826) (lf 13422362678)) (node (lf 8117414157133615890572) (lf 7315529805) (lf 3490079) (lf 8117414157133615890572)) (node (lf 22542605918217) (lf 123709622493337) (lf 3375445) (lf 22542605918217))) (node (node (lf 92919001325701) (lf 66524279136309) (lf 66527500755017) (lf 125354795368476)) (node (lf 84022336846697872777953286) (lf 1630403) (lf 139104127525053) (lf 13422690376)) (node (lf 2214846489) (lf 5302181903) (lf 3522857) (lf 2214846489)) (node (lf 10994736881380318609442) (lf 53332555767885) (lf 3342685) (lf 10994736881380318609442))) (node (node (lf 82209907429036952849055752) (lf 101716973658265) (lf 893035) (lf 11275624488)) (node (lf 101715631349909) (lf 56630687948871) (lf 3260675) (lf 138553766936676)) (node (lf 303139) (lf 6107603027) (lf 3162431) (lf 303139)) (node (lf 16040468655) (lf 53332690001951) (lf 3457383) (lf 16040468655)))) (node (node (node (lf 1597587) (lf 3959873587) (lf 1013431976446263456) (lf 3219847)) (node (lf 46730922074117) (lf 139100906021021) (lf 7584211025) (lf 11275272232)) (node (lf 33537051025429) (lf 876621) (lf 3375385) (lf 33537051025429)) (node (lf 1368103) (lf 12617996332616565440534) (lf 3375433) (lf 1368103))) (node (node (lf 22541666164743) (lf 31339772796967) (lf 13208364209916567371846) (lf 123155503644696)) (node (lf 30238247673875) (lf 4228358177) (lf 8389566549) (lf 983094)) (node (lf 52231030431767) (lf 100344827939109294114897932) (lf 3227941) (lf 52231030431767)) (node (lf 89464347826477860678565896) (lf 1794139) (lf 3490133) (lf 89464347826477860678565896))) (node (node (lf 110512261177481) (lf 31339772715033) (lf 62129454227529) (lf 138548935098396)) (node (lf 86871620378758) (lf 46734143692805) (lf 15973728446) (lf 14228062292)) (node (lf 2214830097) (lf 16040730831) (lf 3326251) (lf 2214830097)) (node (lf 3288703013) (lf 105181121531399715726917660) (lf 3318163) (lf 3288703013))) (node (node (lf 1543675923) (lf 4228341787) (lf 1941739) (lf 15302156388)) (node (lf 6789122479188201341064) (lf 113263121064130) (lf 3416479) (lf 917611)) (node (lf 1351843) (lf 48933972254741) (lf 3408193) (lf 1351843)) (node (lf 1450033) (lf 15101321435) (lf 3260783) (lf 1450033)))) (node (node (node (lf 4630618117) (lf 93089501971846011145191444) (lf 1876069) (lf 3391869)) (node (lf 46732801122309) (lf 851282596235411612) (lf 958563) (lf 109963242962996)) (node (lf 51131384602653) (lf 12175328519692063703106) (lf 3522841) (lf 51131384602653)) (node (lf 56628540153895) (lf 66526426882133) (lf 3195211) (lf 56628540153895))) (node (node (lf 22541666230281) (lf 11437260579666835947558) (lf 1908841) (lf 10201530392)) (node (lf 30238247673863) (lf 499761) (lf 8121032761) (lf 1597552)) (node (lf 87421577519247) (lf 15906480325) (lf 3162407) (lf 87421577519247)) (node (lf 8560118005452542083208) (lf 8255168603) (lf 3424599) (lf 8560118005452542083208))) (node (node (lf 42333143965709) (lf 3825639449) (lf 57731139051561) (lf 13087522846)) (node (lf 84628054252200188107210772) (lf 97926681079912863791333380) (lf 991345) (lf 15033221216)) (node (lf 123705863954589) (lf 1712209) (lf 3391797) (lf 123705863954589)) (node (lf 15906349229) (lf 139103322218701) (lf 3309923) (lf 15906349229))) (node (node (lf 10134659219) (lf 12685107355) (lf 68726792429645) (lf 1335416)) (node (lf 7969822190145161576584) (lf 40136939708425) (lf 3383707) (lf 983152)) (node (lf 55528357437477) (lf 102762974726248130400632852) (lf 3522881) (lf 55528357437477)) (node (lf 3288703017) (lf 15101321375) (lf 3482023) (lf 3288703017))))) (node (node (node (node (lf 9518817198302440767492) (lf 7583703081) (lf 53332690051105) (lf 3408249)) (node (lf 29138736029715) (lf 33539064504349) (lf 62129856897071) (lf 13087604776)) (node (lf 10404369013426501156891) (lf 8560262142083443769540) (lf 3457297) (lf 10404369013426501156891)) (node (lf 55528894275589) (lf 120960776315028) (lf 3293509) (lf 55528894275589))) (node (node (lf 4764803079) (lf 93091568025198314593222676) (lf 130307766132933) (lf 9664593936)) (node (lf 99516339658901) (lf 4228309023) (lf 811091) (lf 12080578612)) (node (lf 85837127663781805736230924) (lf 1679437) (lf 3522845) (lf 85837127663781805736230924)) (node (lf 88859811120685952352403462) (lf 48933972287513) (lf 3440973) (lf 88859811120685952352403462))) (node (node (lf 92918464454791) (lf 1515577) (lf 66528037642343) (lf 10469425180)) (node (lf 47830836371463) (lf 680003) (lf 2072701) (lf 125357748158536)) (node (lf 18144022470673) (lf 6376005711) (lf 3326247) (lf 18144022470673)) (node (lf 876589) (lf 53332555817045) (lf 3178845) (lf 876589))) (node (node (lf 96217938911367) (lf 8120639529) (lf 128108474212521) (lf 10604118046)) (node (lf 119307280507017) (lf 47834058006599) (lf 3195139) (lf 15301656676)) (node (lf 123705863938193) (lf 123709085524113) (lf 3473719) (lf 123705863938193)) (node (lf 91277957943850287122137102) (lf 1826911) (lf 3457381) (lf 91277957943850287122137102)))) (node (node (node (lf 1335431) (lf 3691421747) (lf 8302034753247350751392) (lf 3539321)) (node (lf 15944596496389) (lf 4094009373) (lf 16040714415) (lf 11275124776)) (node (lf 981886983952629915) (lf 8560262142083443753096) (lf 3195157) (lf 981886983952629915)) (node (lf 99517145063557) (lf 12617996333166656897046) (lf 3227975) (lf 99517145063557))) (node (node (lf 13355901063) (lf 101167217803412) (lf 1062977070777794724) (lf 98966247473176)) (node (lf 117110136283269) (lf 11732412989545260630046) (lf 8121131109) (lf 15033172022)) (node (lf 1302559) (lf 6241755205) (lf 3522847) (lf 1302559)) (node (lf 89464347826477860678582308) (lf 123709622395033) (lf 3391829) (lf 89464347826477860678582308))) (node (node (lf 110511187370117) (lf 3825655849) (lf 66527500754985) (lf 10469818396)) (node (lf 87421443301523) (lf 1613893) (lf 16980476124) (lf 13422755912)) (node (lf 2214846481) (lf 7449862223) (lf 3195179) (lf 2214846481)) (node (lf 1433773) (lf 68725718556749) (lf 3211615) (lf 1433773))) (node (node (lf 6493974569610265067656) (lf 12416614568) (lf 909419) (lf 12080930868)) (node (lf 119307817394325) (lf 56630687883271) (lf 3293443) (lf 917606)) (node (lf 319523) (lf 5704933395) (lf 3211583) (lf 319523)) (node (lf 12819226791) (lf 52232909938719) (lf 3506535) (lf 12819226791)))) (node (node (node (lf 873787397950718084) (lf 3691405331) (lf 1013430876934635680) (lf 3277179)) (node (lf 46732801155093) (lf 139100905971885) (lf 7584210993) (lf 138549740404776)) (node (lf 51129237069845) (lf 745551) (lf 3408153) (lf 51129237069845)) (node (lf 30239724216359) (lf 1777753) (lf 3457353) (lf 30239724216359))) (node (node (lf 40133852209159) (lf 34638307680279) (lf 13208364209916567371814) (lf 10201382936)) (node (lf 47830433718291) (lf 516157) (lf 7852564565) (lf 16912449590)) (node (lf 86441664369572614550798358) (lf 14027432133) (lf 3260709) (lf 86441664369572614550798358)) (node (lf 6789194545579406164104) (lf 6376104027) (lf 3539285) (lf 6789194545579406164104))) (node (node (lf 110512261243017) (lf 66524279136297) (lf 62129454227497) (lf 10940039198)) (node (lf 1253401) (lf 55531042086981) (lf 8389599345) (lf 917590)) (node (lf 2214797329) (lf 14966972615) (lf 3522863) (lf 2214797329)) (node (lf 4094009381) (lf 105181121517887267174711324) (lf 3342687) (lf 4094009381))) (node (node (lf 3422724115) (lf 8254906427) (lf 1958123) (lf 917539)) (node (lf 7969714099905612644488) (lf 113263053914246) (lf 3482023) (lf 1925232)) (node (lf 1368227) (lf 51132995510293) (lf 3440961) (lf 1368227)) (node (lf 3288719401) (lf 123710025195679) (lf 3285391) (lf 3288719401)))) (node (node (node (lf 2483200005) (lf 93091568025198314593337380) (lf 55531981545509) (lf 3416479)) (node (lf 83417800140907063963435012) (lf 1564735) (lf 958547) (lf 123157382692916)) (node (lf 51129237020685) (lf 1695949) (lf 3244315) (lf 51129237020685)) (node (lf 56627600613383) (lf 48934106603545) (lf 3244363) (lf 56627600613383))) (node (node (lf 40133852274697) (lf 11437260579666835947542) (lf 62129454243941) (lf 138548666662936)) (node (lf 47830433718279) (lf 401441) (lf 13872496542763149099064) (lf 983107)) (node (lf 8191075032088930599054) (lf 15906611405) (lf 3211559) (lf 8191075032088930599054)) (node (lf 8560118009301034123400) (lf 8255135771) (lf 3473751) (lf 8560118009301034123400))) (node (node (lf 9887797121270329483268) (lf 8120639541) (lf 66528037642313) (lf 109961766567966)) (node (lf 84628054252196339615170568) (lf 117111747322053) (lf 991329) (lf 15033262176)) (node (lf 88521357598865) (lf 62127843385361) (lf 3506485) (lf 88521357598865)) (node (lf 1433647) (lf 139103322218653) (lf 3342691) (lf 1433647))) (node (node (lf 10403094675) (lf 12819325083) (lf 139104127590605) (lf 16912769148)) (node (lf 7969822190145161560200) (lf 99135754527527676485877828) (lf 3178761) (lf 16912449648)) (node (lf 29139809902597) (lf 102762974708232082422267924) (lf 3547567) (lf 29139809902597)) (node (lf 26941055115281) (lf 14967070879) (lf 3359091) (lf 26941055115281))))) (node (node (node (node (lf 1335429) (lf 7583703057) (lf 123710025179297) (lf 3449251)) (node (lf 46730922074131) (lf 68723570860061) (lf 13503521126143666995278) (lf 109962437656616)) (node (lf 10404369013426501148690) (lf 7969930299079227113608) (lf 3522833) (lf 10404369013426501148690)) (node (lf 88255274378863047984037892) (lf 120960574849172) (lf 3342661) (lf 88255274378863047984037892))) (node (node (lf 2617368583) (lf 103916265447573) (lf 130307766132901) (lf 9664659472)) (node (lf 117108525703317) (lf 4228243487) (lf 811059) (lf 138550545711156)) (node (lf 103914654638229) (lf 5436448837) (lf 3359007) (lf 103914654638229)) (node (lf 96218610196615) (lf 66526426865689) (lf 3178833) (lf 96218610196615))) (node (node (lf 92919001325703) (lf 3825655861) (lf 62129454243913) (lf 109961632350236)) (node (lf 47832447049751) (lf 811075) (lf 68726792364093) (lf 13422608456)) (node (lf 2214846493) (lf 6375989319) (lf 3424553) (lf 2214846493)) (node (lf 483375) (lf 68725718605909) (lf 3244381) (lf 483375))) (node (node (lf 113810124955783) (lf 8120639513) (lf 15638233288) (lf 10604183582)) (node (lf 119309428007063) (lf 56630687899719) (lf 3227907) (lf 15301738596)) (node (lf 123705863905425) (lf 941365585509941392) (lf 3506487) (lf 123705863905425)) (node (lf 11879702695) (lf 53332690034775) (lf 3539301) (lf 11879702695)))) (node (node (node (lf 1597575) (lf 3959857203) (lf 1013431976714764448) (lf 3162491)) (node (lf 29139004497941) (lf 33538661785629) (lf 131407344681134) (lf 11275165736)) (node (lf 981886983818403986) (lf 647245) (lf 3211543) (lf 981886983818403986)) (node (lf 125906229469349) (lf 12617969311018801217558) (lf 3260743) (lf 125906229469349))) (node (node (lf 7305658333200028598407) (lf 103366241058964) (lf 57731273252903) (lf 10200989720)) (node (lf 1237015) (lf 12819325087) (lf 8121131093) (lf 835638)) (node (lf 52229017165847) (lf 7315497029) (lf 3178789) (lf 52229017165847)) (node (lf 89464347826474012186542088) (lf 123159866671304) (lf 3424597) (lf 89464347826474012186542088))) (node (node (lf 110512261111941) (lf 3825655833) (lf 57731273269289) (lf 10469900316)) (node (lf 87421443301511) (lf 46734412161093) (lf 16980476092) (lf 138551887888456)) (node (lf 18143888220177) (lf 14027448519) (lf 3244331) (lf 18143888220177)) (node (lf 1532079) (lf 51132995575837) (lf 3277151) (lf 1532079))) (node (node (lf 7674638256168252833928) (lf 12416516248) (lf 876643) (lf 1335350)) (node (lf 119307280490633) (lf 98531217785703672605851654) (lf 3326211) (lf 983142)) (node (lf 417827) (lf 1744981) (lf 3350935) (lf 417827)) (node (lf 12819226767) (lf 52232641437727) (lf 3539303) (lf 12819226767)))) (node (node (node (lf 1409359877) (lf 92484965266054652776169490) (lf 6913040483) (lf 3309947)) (node (lf 46731190509573) (lf 139100905971869) (lf 7584161841) (lf 12080037940)) (node (lf 51131384569883) (lf 876623) (lf 3473689) (lf 51131384569883)) (node (lf 56628003282983) (lf 53332287348821) (lf 3490121) (lf 56628003282983))) (node (node (lf 40134925950983) (lf 30239992635415) (lf 13208337187768711561254) (lf 10201423896)) (node (lf 30238650343447) (lf 4228259873) (lf 7852564533) (lf 13423370312)) (node (lf 86441664369572614550798350) (lf 15906513101) (lf 3309861) (lf 86441664369572614550798350)) (node (lf 8560118009301034123428) (lf 8255152219) (lf 3359063) (lf 8560118009301034123428))) (node (node (lf 15944059559941) (lf 66524279136281) (lf 66527500738633) (lf 92369580261406)) (node (lf 18143619768341) (lf 55531042021381) (lf 1024121) (lf 983126)) (node (lf 6509830169) (lf 16040714383) (lf 3277107) (lf 6509830169)) (node (lf 3020201997) (lf 139103322218715) (lf 3514795) (lf 3020201997))) (node (node (lf 3422740499) (lf 8254873627) (lf 1941613) (lf 1335408)) (node (lf 7969822190145161576596) (lf 1646665) (lf 3514795) (lf 983147)) (node (lf 1351717) (lf 102762974726248130400632900) (lf 3473729) (lf 1351717)) (node (lf 26941189333009) (lf 15101321423) (lf 3342703) (lf 26941189333009)))) (node (node (node (lf 4630683653) (lf 93091568025198314593337364) (lf 107598678076773038304280644) (lf 3383707)) (node (lf 99516071190675) (lf 4228341815) (lf 958515) (lf 125356405981236)) (node (lf 51131384569877) (lf 1794253) (lf 3326235) (lf 51131384569877)) (node (lf 56628540203047) (lf 66526426882121) (lf 3260747) (lf 56628540203047))) (node (node (lf 40134926082057) (lf 11437233557518980268054) (lf 66527500755045) (lf 86871887822876)) (node (lf 47832447000599) (lf 11806195463340117327904) (lf 8389615675) (lf 1597560)) (node (lf 8191210140627843072142) (lf 15906480269) (lf 3227943) (lf 8191210140627843072142)) (node (lf 8560118009301034107016) (lf 104576584825608357357961242) (lf 3490135) (lf 8560118009301034107016))) (node (node (lf 86321394720901) (lf 31339638497305) (lf 66528037642281) (lf 123155906297886)) (node (lf 84628054252200188107210760) (lf 125908377215173) (lf 925793) (lf 15033303136)) (node (lf 123705863954585) (lf 101553901350691461298487312) (lf 3522869) (lf 123705863954585)) (node (lf 3288719399) (lf 139103053717709) (lf 3375461) (lf 3288719399))) (node (node (lf 84672462880915) (lf 1548349) (lf 139104127590573) (lf 98967321215016)) (node (lf 1269787) (lf 99135754527523827993837576) (lf 3211529) (lf 16912449656)) (node (lf 55528894308389) (lf 102762974726246480931749908) (lf 3178821) (lf 55528894308389)) (node (lf 3288702993) (lf 14966972575) (lf 3391859) (lf 3288702993))))) (node (node (node (node (lf 1597573) (lf 97318524493969) (lf 123710025113761) (lf 3473785)) (node (lf 46731190509587) (lf 4094074925) (lf 13503521126143666798638) (lf 123156577386536)) (node (lf 120407194837147) (lf 8560262138234951729288) (lf 3490067) (lf 120407194837147)) (node (lf 88255274414894044026257412) (lf 52232641372183) (lf 3162439) (lf 88255274414894044026257412))) (node (node (lf 4764917767) (lf 103915996881045) (lf 129757943210148) (lf 138548129792016)) (node (lf 99516071190661) (lf 34638576148511) (lf 679987) (lf 1597494)) (node (lf 8117288054694580748428) (lf 6241787981) (lf 3440927) (lf 8117288054694580748428)) (node (lf 1384489) (lf 123709622493385) (lf 3211601) (lf 1384489))) (node (node (lf 110512261111943) (lf 31339772813337) (lf 62129454243881) (lf 123155772080156)) (node (lf 47832446984199) (lf 1614019) (lf 114852565098911132447113276) (lf 13422649416)) (node (lf 18144022437905) (lf 7449731143) (lf 3457321) (lf 18144022437905)) (node (lf 876603) (lf 51133398294557) (lf 3277149) (lf 876603))) (node (node (lf 82209907429036952849072140) (lf 66524279021593) (lf 15638003880) (lf 138549069316126)) (node (lf 88520954912905) (lf 47833655336967) (lf 3252619) (lf 15301804132)) (node (lf 725166411895472272) (lf 5839167571) (lf 3522871) (lf 725166411895472272)) (node (lf 12819243183) (lf 53332690001999) (lf 3359079) (lf 12819243183)))) (node (node (node (lf 1335443) (lf 3557187603) (lf 1013431976714698912) (lf 3187075)) (node (lf 46731190542357) (lf 139100906021045) (lf 7584211053) (lf 11275206696)) (node (lf 1286173) (lf 745549) (lf 3277079) (lf 1286173)) (node (lf 125906229436549) (lf 12617996333166656798742) (lf 3342663) (lf 125906229436549))) (node (node (lf 1122313) (lf 846777897163456660) (lf 56631493189671) (lf 109961363914776)) (node (lf 17044108140563) (lf 12819226783) (lf 8121131061) (lf 917558)) (node (lf 52231030448159) (lf 7315628109) (lf 3195173) (lf 52231030448159)) (node (lf 89464347826477860678582280) (lf 119311240331416) (lf 3473749) (lf 89464347826477860678582280))) (node (node (lf 110511187435657) (lf 8120639543) (lf 66528037642341) (lf 10469965852)) (node (lf 86871620378770) (lf 55531042054213) (lf 16980345020) (lf 14227996756)) (node (lf 2214830105) (lf 14966989007) (lf 3309867) (lf 2214830105)) (node (lf 1053944579064430754) (lf 68725718556701) (lf 3293535) (lf 1053944579064430754))) (node (node (lf 1204243) (lf 8254890043) (lf 1007723) (lf 13423108168)) (node (lf 101715631349897) (lf 113812943986823) (lf 3350935) (lf 16912449638)) (node (lf 811043) (lf 51133264076869) (lf 3375425) (lf 811043)) (node (lf 16040452239) (lf 12913153249393756454942) (lf 3244399) (lf 16040452239)))) (node (node (node (lf 4630585349) (lf 1482805) (lf 106993846205060452603936802) (lf 3342715)) (node (lf 46732801187861) (lf 139100905906333) (lf 111225344864161882050265136) (lf 13087703092)) (node (lf 51129505521685) (lf 876635) (lf 3490073) (lf 51129505521685)) (node (lf 30239321546759) (lf 48934106603593) (lf 3162443) (lf 30239321546759))) (node (node (lf 22541666164741) (lf 34638307581975) (lf 13208364209916567142438) (lf 10201464856)) (node (lf 47830836387863) (lf 516129) (lf 7852433461) (lf 917571)) (node (lf 86441664369572614550765582) (lf 14832738501) (lf 3326245) (lf 86441664369572614550765582)) (node (lf 8560081976655523119240) (lf 6376087635) (lf 3408215) (lf 8560081976655523119240))) (node (node (lf 24740957921293) (lf 3825639465) (lf 66527500738601) (lf 98966650126366)) (node (lf 13745439023113) (lf 97926090784102505085681668) (lf 1024113) (lf 125359358771296)) (node (lf 88521357631641) (lf 8781650092566125265038) (lf 3375413) (lf 88521357631641)) (node (lf 7315234853) (lf 139103322218709) (lf 3162467) (lf 7315234853))) (node (node (lf 82814444134824463330082835) (lf 12819341499) (lf 62129722662957) (lf 983075)) (node (lf 7969822186296669536392) (lf 44535120453701) (lf 3547567) (lf 1925240)) (node (lf 29140078370853) (lf 102762089264516544363790356) (lf 3506497) (lf 29140078370853)) (node (lf 3288719377) (lf 123710025097375) (lf 3457393) (lf 3288719377)))) (node (node (node (lf 4630814725) (lf 93091568007182266614972436) (lf 107598678076773038304280612) (lf 86871082516496)) (node (lf 117110136283283) (lf 4228341791) (lf 1007715) (lf 12080472116)) (node (lf 85837127663781805736280084) (lf 1695939) (lf 3375389) (lf 85837127663781805736280084)) (node (lf 56628540137479) (lf 48934106505241) (lf 3293515) (lf 56628540137479))) (node (node (lf 79791760533807327459983364) (lf 11437260579666835849238) (lf 57731273498697) (lf 92369446043676)) (node (lf 47830836371475) (lf 565315) (lf 8255135803) (lf 16913031292)) (node (lf 8191210140077751713934) (lf 1695823) (lf 3260711) (lf 8191210140077751713934)) (node (lf 385069) (lf 122060556427418) (lf 3539287) (lf 385069))) (node (node (lf 43432789811215) (lf 66524279119913) (lf 62129453998121) (lf 125354929586206)) (node (lf 84628054252200188107194376) (lf 8412670172895966150788) (lf 3162371) (lf 15033368672)) (node (lf 123705863954577) (lf 123709085573321) (lf 3359031) (lf 123705863954577)) (node (lf 3154436111) (lf 139103053717661) (lf 3391845) (lf 3154436111))) (node (node (lf 1220629) (lf 4094124085) (lf 1067481769849749676) (lf 11274731560)) (node (lf 32437673631771) (lf 99135754527527676485877768) (lf 3326217) (lf 32437673631771)) (node (lf 55528088969221) (lf 102762974726248130400518164) (lf 3227973) (lf 55528088969221)) (node (lf 7583703085) (lf 1843297) (lf 3252619) (lf 7583703085))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19fa260c46f0981 0x1aba37fc263049e 0xe2a380c6ad0886 0x186c2ef470386ce) (w 0x12dc049821c8e0b 0x18742da47078416 0x8f22c8c5910e13 0x17a42b28435094a)) (q (w 0x16ec2de84f309ea 0xb942268199071e 0x13ce30e855e871f 0x82c06c823b0a22) (w 0x186c30c44f58126 0x2f41cd80d88abf 0x1c2e38485108c33 0x8ea386c4a70715))) (q (q (w 0xde2387c0c50416 0xe32388c367072e 0x1c4e1b38397018a 0x3e229fc5f30a7d) (w 0x105421840f982ba 0x1b7c1d586ca8e2b 0xe0a38cc6390e2f 0x18742d4471b8152)) (q (w 0x186c2b8471d8b6a 0x13e42fd84a88e3f 0x17ee134869089f3 0x16ea390c293099d) (w 0x155a391c5e90bf2 0x186c2d5472589e6 0x1ca6124821e8e4f 0x41238fc71f0ab1)))) (q (q (q (w 0x16b213ac3bb04ea 0x48c1be85210c0a 0xb6e16d838086fb 0x3221ddc5fb0d45) (w 0x13cc2b7450d8a1a 0x7840ef82388a43 0x19141d5864683bf 0x16b6105872883c3)) (q (w 0x866111849d0431 0x2a635080a90d9d 0xc642a785d10b3d 0x126c1bf42238392) (w 0x13bc2a8437786ee 0xa54267437f8392 0x1ca61ef83828aa3 0xc2618383330611))) (q (q (w 0x4a199c61b0ab1 0x156a35ec6790d7a 0x87c395c5b10baa 0x17e42d7472d86f6) (w 0x1cbe210837b0bc6 0x19722d8c5d50b61 0x6e232ec16102ae 0x179a398c17102e6)) (q (w 0x129c1bd45e78c3a 0x153e2a781c88e67 0x1cd60ae83f90821 0x18da39bc3db0aa1) (w 0x1964009473989b2 0x13c07946538ca6 0x19662ff84e4809f 0x73a39dc0030a9a))))) (q (q (q (q (w 0x18142a2473d8526 0x1cf6147873c8a8b 0xc6400186590b35 0x1cfe2ff859a8cb3) (w 0x73a3a0c20b0471 0x13b23a1c291052e 0x128c20e44ed89de 0x13c42d585df06ea)) (q (w 0x13c62ea85bc89df 0xd9c1c445ab8aca 0x1d162d5823c8bbf 0x14622cac5d50b29) (w 0xb3c1ba451989ee 0x139c27280028e8f 0x1a64167869c89cb 0x152627b854889cf))) (q (q (w 0x15722b3c4f70acd 0x1cec0e444f789ee 0x15362a681c88abb 0x17da2cdc59b0631) (w 0x41c1df45f78bf2 0x186c289410787f6 0x17e42c945598ab2 0x144a34cc5150b27)) (q (w 0x137c001473b8e4e 0x17e42a344df89c2 0xe322a3c51509c3 0xd9c05e86190e16) (w 0x1d163a2838c8e93 0x1d2e1bc873b01b1 0x8fa05cc0b901b9 0xbc06e474d8546)))) (q (q (q (w 0x1d4602980fa8e9f 0x90612085ab0719 0x6aa392c7250439 0x18742ee47538a92) (w 0x1d5e252841e8eab 0x151c06f4759843e 0x151e01e845f035e 0x10c23a4c39b0e91)) (q (w 0x88a3adc38d0946 0xde23aec0ff0202 0x10d23afc7030e3a 0x164417e47618946) (w 0x1c4438e838c8b23 0x1d8e1b382e5072e 0x12942ea85eb0869 0x9061c682410b7a))) (q (q (w 0x16f61ec83610825 0x17a22f0c6050bc1 0x17e42f145e98bf2 0x17ae3b0838c8bc7) (w 0x1b223b0c7090c01 0x16d23b2c6d305ca 0xb3c1c684210eaa 0xa3aac41505ca)) (q (w 0x15c3ae44ed89da 0x15e0a1811f0246 0x47e22e84570dc9 0x198a091c2e50481) (w 0x4f20a1c6af018a 0x63c115406180c2 0x1d9e26b86f88ebb 0xdec1ba81130265)))))) (q (q (q (q (q (w 0x187430285a90a4e 0xb3c1c585b50b72 0x149e2598367072e 0x10ca125c24b0d61) (w 0x98c12545b5882a 0x80c10086228497 0x15e62bd857884c7 0xb942dcc4150869)) (q (w 0x1da61cf86ca8c0b 0x260688009019d 0xe22067c3670ebd 0x15ec29540d185ca) (w 0x18ac13386a28a57 0x97c12e86388ebf 0x1cfc2bf425d8ebe 0x1bea2bfc2d90632))) (q (q (w 0x1d7e26a873f89b2 0x1186230845d0d91 0x1dae33380c50d65 0x1db633080c50d59) (w 0x1ba636682cf0dd1 0x1232179c2c905e5 0xb24178447388e6 0xb1e16382de8593)) (q (w 0x68a16fc47108fd 0x5ac0d041a382d6 0x5b60b6821482d7 0xbb20d0c2bf05b1) (w 0x11ac24342158582 0xb5e15f82d685b3 0x1212176c46b0911 0x11b420b42f188d6)))) (q (q (q (w 0x6160b48184882f 0x1c1a0b4c169030d 0x12bc2d64187848e 0x11fe21f860488e3) (w 0x13d2242c0c50e99 0x13ac0014487848e 0x123627180028913 0x1da001c4e90005)) (q (w 0x152c0e440778a0e 0x78e2a981e28393 0xc620b6c55502d9 0x166418c44e38b2e) (w 0x13ae2ce831889d3 0xc6227ac59f0631 0x168c19843198b42 0xef62e083bc8663))) (q (q (w 0x105a283c5db082d 0x175c20b454b8bb2 0x12a62fe84a8882f 0x13022a9c6130981) (w 0x185426045558c2e 0x130630684c08b2f 0xef2292c61d0a49 0x186c25443bd8c3a)) (q (w 0x140e2fc85028953 0x14a228bc5d50a2d 0x175403b45298baa 0x148e2bd852280ef) (w 0x78a282c57b0a09 0x183c2b441e38af6 0x14e630785388ad3 0x138a2bdc60f0b0d))))) (q (q (q (q (w 0x183c20b44e38c1e 0x130630784c0882f 0x14ba285c6110a15 0x1844246452f8c22) (w 0x72630881c8891b 0x14c2274c61109d1 0x17fc29e45318bfe 0x161e2ff858a8a7b)) (q (w 0x17c2299c5f30a65 0x17cc2c0458b8be6 0x16362f9858c8b03 0x13aa001c5f30005) (w 0x17442c144eb8be6 0x16662e885ce8b07 0x13d2244c5d10911 0x15b429b44f58ba2))) (q (q (w 0x14762b6851c8a6f 0x13fa2a1c56d0a85 0xc7c00944ff8ada 0x15b63418012863f) (w 0x4a2cec6b50025 0x1ae4009459f8d7e 0x168e35380128b43 0xc82009c6970025)) (q (w 0x1c19040118022 0x360068320800f 0x152a190c16f0a0d 0x5bc20b450782de) (w 0x105e334856c82df 0x167a2a5c66f0b39 0x19d42d0456d8cf6 0x167e33685a28b3b)))) (q (q (q (w 0x1d52009c66b0025 0x5f43ac443f887e 0x1c3c29082bc8b43 0x8342ae45218546) (w 0x86410e817b041e 0x3400886bc8b47 0x8ea2d6c6f7000e 0x8ea2e0c2a3018a)) (q (w 0xfd400645cf8ace 0x76426745d187e2 0xe0a2ebc2df0bab 0x79c10445d987ae) (w 0x93c12d86948413 0x113c22d86c28bb7 0x17ce1cc87028be3 0x17e621e844f0dd5))) (q (q (w 0x1a722ebc5d70995 0x175a2fec4ab095e 0xf5c26583810672 0xb5402a837c8bff) (w 0x91429040558966 0x1c9438745218512 0x181615182450416 0xdae1b583690cb1)) (q (w 0x872306c73b06ed 0x183e19987270e66 0x18460ca819b0ab9 0x8ea2dac1990b69) (w 0x2c605886138426 0x185622e84530dcd 0x36230bc1a30355 0xb7a057c085015e))))))) (q (q (q (q (q (q (w 0x129c11d433b8676 0xb6e1ee82da8c37 0xc021eec179083d 0x8f230ec03d059e) (w 0xafc1ba4659832e 0x138c2d2466b8586 0xb5c27685848b4b 0x107a16bc2bf003a)) (q (w 0xb4c277466d88da 0x24406f447988f2 0x178c303467b806e 0x12ac20a84bb083e) (w 0xddc169836a8d07 0x182a1b5c66b06f2 0xa6c11c466b8a32 0x21404083d28d2f))) (q (q (w 0x166c27584e50b8e 0xcbe197841c87a7 0x19b2353c03d05fd 0xc405c466d88d2) (w 0x5fc01b81b08173 0xc9419484ee8d6b 0x11a4236841c864b 0x7cc0fc854e8653)) (q (w 0xda61b4837489df 0x1ae626e84db0df1 0x16722f6c5670bd9 0x1afe3798011001a) (w 0xc1e18482c7060d 0xc2605a82a30475 0x1c1e05a82a3026d 0x1c96150819d0471)))) (q (q (q (w 0x10d2399c1750455 0x143c064474d833e 0xd7c20840c98006 0x3ea1fbc3f70a1f) (w 0x1a4a025c04b014e 0x1bfc34840fb89aa 0x1d661e0840c8eab 0x113e344844f0d1d)) (q (w 0x6823b7c0c50be5 0x1a3a3b8c4df0afa 0x12cc3a3477388b6 0x1c8e39184348e8f) (w 0xb761d382dd0701 0x1d6e38485e70eb5 0x4ca3bac1e909a1 0x10ec20f4777822a))) (q (q (w 0xedc1bc4779882a 0x2f41c643b78766 0x183630680d88ef7 0x1df6126815501b1) (w 0x4f23bfc72b0439 0x1c6a3c0c4d103de 0x136435b471b8752 0x63411747838d76)) (q (w 0x14ac2df478584d2 0x1e2604b821c8f0f 0x17922e7c5cf0b7d 0xf6c26745e58ea6) (w 0x13e0ad804e8f17 0x15920adc08f0e91 0xc2415181330a52 0x4ca294c24d016a))))) (q (q (q (q (w 0x10323c6c2a30296 0xec06e478f82b2 0x5741fc840c8f23 0x29605287288f27) (w 0x12ea394c20b0439 0x12ea22bc25308ae 0x3623cac4ad0732 0x1dfc1bd4797829e)) (q (w 0xefe1f883be8eff 0xd461a7835109a1 0x10aa3ccc35f0811 0x1d841c6442b82ea) (w 0xb0e16182c10976 0x8aa3cdc3d70995 0x1bf23cec18d013a 0x186226bc6f909ae))) (q (q (w 0x1c3411e479f8126 0xa74038855c8f43 0x157611c8725047a 0xbf2392c18d0451) (w 0x1e8e23f82e50352 0x13b23d2c49d0475 0x1f23d3c0890132 0x9ec086407d813e)) (q (w 0xd7c1b0800c821b 0x112422d86ea84f7 0x98425784ba8893 0x2f4386823a84c3) (w 0x1afa22dc70909e6 0x4ea35fc6f3000e 0x7c064410d821a 0x87410c820b041e)))) (q (q (q (w 0x19640c240c986e6 0x15342448531018e 0xd54239413b8a9e 0xa41c6435583de) (w 0x18042b38709047a 0x165a298c0c70c16 0x19ac25d465989ea 0xd9c21f466b81b2)) (q (w 0x19de26c8676887f 0x1d42386c2490975 0x14c1d647518756 0x8523d4c0f501e2) (w 0x14c07947ab8b12 0xd3e1a7841281e7 0x19ca3d6c72b06f1 0xb1428346738cee))) (q (q (w 0xc8616283208a0f 0x16e20b7c2c502dd 0x12ac22b42c5887a 0x16e6134879c88af) (w 0x1a0a290c1450a41 0x94405c443d887a 0xc2612683088173 0x1e7a33bc1490e0d)) (q (w 0xe5c21f4247848e 0x183e25b860e887f 0x11e230ec4590c39 0x12cc19244798962) (w 0x12c60a48528864b 0x152294c4b50b41 0x11042da4055812a 0x10fe259843e8b43)))))) (q (q (q (q (q (w 0x11e21d1c3a30c39 0xc9c19244798796 0x1a440288624864b 0x1a4402386bc8b6b) (w 0xf0c1e48318808f 0xa541ef84ce8787 0x153423b82d887bf 0x17be33985ef08d6)) (q (w 0x1dc230ec183043d 0x1cac10c46838ce6 0x13341e0827d06f2 0x1e8c21047078996) (w 0x16bc2f385930bc6 0xe5c1b387470b52 0x1e823b8c4b3082a 0x104a3cec4f30e12))) (q (q (w 0x1c2c381479f86c6 0xb94218470b81b2 0x95405e80da8f43 0x13a42e583ee8f47) (w 0x1ec6172838c8f5f 0x1ece06082130479 0x19cc26f85090135 0x1ea613487a88a13)) (q (w 0xb8c2ef834305fd 0x7460e881688bbf 0x2f422b879d0c01 0x1e523cec2530742) (w 0x17ce2f987618ec2 0x17c437284550d91 0x17c60d281b288ab 0x14221a7c34f0819)))) (q (q (q (w 0x1ed605e80c1018e 0x1ede1af83f5081d 0x180c27b87050a51 0xe9404982610c16) (w 0x163c10a426184be 0x14a623e84ca874b 0x52406e47b98bae 0x19cc02b47bb816e)) (q (w 0x168e33985a280af 0x137a308c6730c21 0x19cc00144df8ce6 0x1236339848c8007) (w 0x1392276c67309d9 0x19cc24444e58ce6 0x153e339854e8913 0x15321bfc67306fd))) (q (q (w 0x19cc0e4454d8ce6 0xdae339836a8393 0x13ba111c6730445 0x19cc1e944ef8ce6) (w 0xb5e33982d687a7 0x3222aec6730ab9 0x19cc3d340c98ce6 0x4ee339813a8f4f)) (q (w 0x19ce244854102d5 0x13ea12bc2570ea9 0x122429a44fb89be 0xed432c47bd830a) (w 0xdae39384a906d6 0x23c32cc0bd0e15 0x1efe27683188e17 0x1c0a12ec25d0ea9))))) (q (q (q (q (w 0x6c3de47c18736 0xc823e1c21b043a 0x1f1617282e70f4e 0xa62286c48d0a19) (w 0x14220e5c1cb039a 0xf942cd41cd80e2 0xa243c443e587ce 0x2ac1c24789896e)) (q (w 0x166c2c382148f8f 0x94c3a9860a8b0f 0x314120445788ae 0x66405a823e8ea7) (w 0x1f2628c80da816b 0x6ba3cec1990f39 0x107a3e5c2530332 0x13b41d2441f8bca))) (q (q (w 0x8f4253877a874b 0x92e12587548bcb 0x159c05e861b0ef5 0x186e30087090c16) (w 0x1bce37b84d90de5 0x1bde1628387047d 0x17aa27dc4fb007d 0x1e722f5c2eb018e)) (q (w 0x182c2b381990dee 0x1dc23cec6010bce 0x7fc1114771889a 0x5f425a821a8f9b) (w 0xb3c1e283688f9f 0x184630884348fa3 0x1f4e0bc81f90361 0x10822d2c5a506b9)))) (q (q (q (w 0xb120bfc17f05aa 0x102a162c19b05d6 0x2ec27647d586c6 0xa6c26847d78166) (w 0x8c01085e48fb3 0xd8c1d745e5817a 0x13b23edc40f081a 0x9c408147dd8052)) (q (w 0x8640bb85a28207 0x127e24f843284e3 0x17aa3efc29d0a99 0x5e42a745eb833e) (w 0xc405d80da8fc3 0x1f9601481ae8fc7 0x17cc1c480270399 0x1804384839906ce))) (q (q (w 0x19aa0e6c7830f2a 0xdd23f3c149016e 0xbac1c647e98d06 0xda23f5c7d709da) (w 0x161418c81a10766 0xb4c197837486d3 0x71c0b684f8865f 0x1cdc3af416d88de)) (q (w 0x10ca0e3c6dd0c9a 0xed427c47ed85b2 0x13ac2e383d08fdf 0xedc2e483d08fe3) (w 0x1c241c683890fae 0xdec19582bf0c02 0x180c393836706f2 0x1fd618983d08fe7)))))))) (q (q (q (q (q (q (q (w 0x1aba0e3c4d9038d 0x13541e847f789b2 0xc6427f80408ff3 0x1ff604781c68ff7) (w 0x13b41c680310fc9 0x11b40b647e58fae 0xca41d983d28fff 0xb3c3a382e7064a)) (q (w 0x1c1439383670746 0x24430485950c06 0x1f4410a43d3868a 0x163e276858f0632) (w 0x3ee343873701f5 0x16843d9846b0f7d 0x19b427447d18332 0x8543d985890352))) (q (q (w 0xb542f287d1074a 0x1e8c1db832b059e 0x159c256837906f6 0x1c14393860b0a32) (w 0xd143c185e70c06 0x1f041cc83670ef6 0x1e543008709017a 0x15340bc843c89d3)) (q (w 0xa74150846b0bde 0xb143ce85a109ca 0x163a21ec6010bce 0xb3c1e983250652) (w 0x1c1439383a50746 0xd1430485950c06 0x6ba192c0850122 0x65c018823f056a)))) (q (q (q (w 0x21421e83250172 0x159c25684e90122 0x1e0c30585490a32 0xe641b3877b068a) (w 0x180438480bd0f82 0x17943fd40b98f2a 0xcac16782d502a6 0xdec30c87a3076e)) (q (w 0xd143c184ad06f2 0x1f041cc83670ef6 0xf9407d42b5817a 0x1054175832f09ca) (w 0x1dec3c18705095a 0x2f43e0839906ce 0x23c31f80850122 0x1804384868d056a))) (q (q (w 0x159c28c86030e4e 0x1fdc05c87950c16 0x1cdc34940fb8dfe 0xf0c18c868708f2) (w 0x13b41d287470766 0xd9c3bd83450f06 0x24405e87c10732 0xad4047863f010a)) (q (w 0x1c9c30087090d1a 0x182c2b385190c06 0x1bfc3fb80b90f2a 0xadc11f40b981f6) (w 0x2e42f2802901ba 0x1c243fb80bd0ef6 0x182c30085670a32 0xe641b386ff0f2a))))) (q (q (q (q (w 0x6c40ee81a28173 0xd1427140fb835a 0xedc1e887f30b86 0xd9c1bc837b0656) (w 0x6b20eec6030e4e 0x2ec018838d0052 0x51c08180768063 0x1040588213029a)) (q (w 0xc6428e84ff09da 0xcac16782d50bca 0xdec30c87a3076e 0x1dec1a284ad06f2) (w 0x2f43e0839906ce 0x2c615d81b08083 0x5a40d781bf0345 0xaf207dc0fb03a2))) (q (q (w 0x7040df81d30556 0x1aca0a3c1d102d2 0x2f43fb42ab89aa 0xade13382b58be6) (w 0x1ffc35383430631 0xafc3eb80030d06 0xc961c380b3017a 0x5c2a4801f0161)) (q (w 0x1f8c19583250cf6 0x18242ca837b076e 0x146410b80b90c02 0xe6425683790c16) (w 0x1e54301872706ce 0x19ea058c2b704ce 0xd8c20743a38576 0x15fc36386db0c42)))) (q (q (q (w 0xdc01c81410806 0x36c3358345007a 0xafc19580b1071a 0xde41bd83b70782) (w 0x2e41cc8367095a 0x180c393860b0a32 0x99c3ca86010e12 0x1fe201cc2b707c6)) (q (w 0x170c272808f07ca 0x180400187ff09be 0x24404284ad06ce 0xecc10b80bd0176) (w 0xfba058c2670f2a 0xecc058830d0792 0x12342e580b7056e 0x2ec01c8091010a))) (q (q (w 0x804101835c8163 0xc4c35381470362 0x2dc19283e50d06 0x169c2b584e5070e) (w 0x122429a80030ffe 0x85c05e80bb091a 0x172c05b83ee86bb 0xc3c26d80bb091a)) (q (w 0x2c41ba835d061a 0x2e41cc8367095a 0x182c2a485790c02 0x18242ca86030e4e) (w 0x24415b82670f2a 0xe406b80d5010a 0x74401840b18f06 0x35629b87e509da)))))) (q (q (q (q (q (w 0x14cc00181690061 0xc638481c30ffe 0x1ff206bc59709f1 0x14d407d435d87d2) (w 0xf2624684890a76 0xda401e82e505ce 0x1c9c01883ef061e 0x174c1c683450c06)) (q (w 0x21425682c301aa 0x152430087090122 0xe6413387950c16 0x1ccc0d8403186ce) (w 0x122427c821109de 0xf417282e70642 0xc5c18783b906d2 0x34c018826d07de))) (q (q (w 0xadc1c6834500fe 0x2c416180d50ba6 0x1c2401c8091010a 0x2e430585490c02) (w 0x1e543018727042e 0xe64256836704ce 0x1f2c0e881ac8063 0x12241d285350332)) (q (w 0xd7426d80308163 0x1b6a018c2b70072 0x7440d740398816 0x2f433f40d5835a) (w 0xc43aa85f304cf 0x5c17c868284db 0x5c17c857e856f 0xb0e1c680db068a)))) (q (q (q (w 0x2e413683b704ce 0x182c28c868d0d02 0xdec19586010e12 0xd9c1cc84ad06f2) (w 0x1d543ca86030e4e 0xedc16140318062 0xde41bd832b0f82 0xc3c1f740b986ce)) (q (w 0x1ff4018426d861a 0xd762a886928063 0xd92018c4db0061 0x131410c436586a2) (w 0xad21e9c26102fa 0xad6069803104ba 0x1a521f4c0110025 0xa240ee440389d2))) (q (q (w 0x9840be821908d2 0xdec15f860b09ee 0x1c9c1b38399095a 0x77620187950c06) (w 0x1c2434f83250585 0x37a130c2bf0fc6 0x1a0c3f9803d029e 0x14643f180b3070e)) (q (w 0xdec19582bf0c16 0x180c393836706f2 0x11b410784f88587 0x36c05c82b708de) (w 0x98416180db871a 0x1654300870903ba 0x182c28c87e30c12 0xdec19582bf076e))))) (q (q (q (q (w 0xd9c1cc84ad06f2 0x7763ca86030e4e 0x182c27b83d30805 0xd9c1cc84ad06f2) (w 0x180c39382b503ba 0x34c018825d0f2a 0x50401c831883bb 0xebc06f83590686)) (q (w 0x1a0c17a803d0d4e 0x34c05983870fae 0x36c15f87e307c6 0x1f8c384836d04c2) (w 0xcac15f83c1076e 0x7741b3837906f6 0x182c28c8399095a 0x165430086030e4e))) (q (q (w 0xc412e87950c12 0x1a8201cc2b501a6 0xc404980b389b2 0x14641d140398072) (w 0x2441bd801f0362 0xe64301872706ce 0x1e543058549095a 0xdc069803104ba)) (q (w 0x86201bc4db0072 0x19fa01cc2870302 0x14642b386090082 0x1a0430087090c16) (w 0x1e5430187270d1a 0x19f404980d304ba 0x2e206dc0370062 0x182c28c80db04ce)))) (q (q (q (w 0x1a3434086010e12 0x1c9c01b867d0126 0xc412e87950c06 0xc6256839901a6) (w 0x18c431487370c75 0x154437040378c56 0x9ec00383e881b7 0x5841a784130b7a)) (q (w 0x139c35286410756 0xf1401b81c70d36 0xf0401883b1078e 0x18b20eec6f30832) (w 0xba4319425d8182 0x1e0c12e84ed0632 0xd9c1cc8389004e 0xcac2f9803104c3))) (q (q (w 0x77416a86010e12 0x180c393837906f6 0xd9c1cc84ad0f2a 0x99e39b864283bb) (w 0x50c2eb83350e69 0x136436484cb0756 0x1e4a15ac2cf0832 0xad4374876b0756)) (q (w 0xdec0ee84190782 0x12b4301872706f2 0xd9c1cc87950be6 0xad626c86dc83bb) (w 0xe920eec4d503ba 0x1d4001816d0fa2 0xc5418b846d09f2 0xb5416781dd08de))))))) (q (q (q (q (q (q (w 0x179c30585670f06 0x1c9c1bc837b0656 0xe2401384ad0c06 0xe643ca86010e12) (w 0x3ea0b6c5f306ce 0x138c2cd852d0a7a 0x7c10181b083bb 0xf1c15b82610c6e)) (q (w 0x15243c1803704ba 0xe24013832b0c16 0xe643ca86010e12 0xdec26a85f306ce) (w 0x1e54301872706f2 0x9761b38399095a 0xade27c823501a9 0xc84296854301f5))) (q (q (w 0xa54321416f82de 0xba42bf83c7099e 0x185a14ac32b0782 0x5442608147038a) (w 0xfc27c82670402 0x85407d85070626 0x160c03a8367052a 0x30405f86b30d2a)) (q (w 0x15a43c180270d06 0x14dc2be857b0a72 0xcac0d0858509fe 0x1e0c34180c10d56) (w 0x77207dc0270656 0x1d40b784f9076a 0xed415b40758792 0x122418c83210a6a)))) (q (q (q (w 0xb9403a80c109da 0xd9c07d82e305f2 0x1d6013832b0f06 0x50c1d583630e69) (w 0x1b7410186c904c6 0x5c00f81b10406 0x17cc256807505a2 0xe2430585490af2)) (q (w 0xe643ca86010e12 0xb8c3df407586ce 0xeac02740fb85a2 0xdec26a8074809f) (w 0x12b4301872706f2 0x9741b383990f2a 0x1bc203ac03102da 0x1d603a814789b2))) (q (q (w 0x153a0b6c26f09f1 0x136c03a416f87ba 0xf343df40758dfe 0x6c20eec095078e) (w 0x1aaa12ec0150036 0x1694180426384ce 0x98c155426785c6 0x6bc033803e852b)) (q (w 0xa9414f81a309de 0xd2417182e9026a 0x14ec3ff81dd0682 0x1234244800309fa) (w 0x45c08d81130a1a 0x1e0c2568295012a 0x1414295854900e2 0x1c241c480270c16))))) (q (q (q (q (w 0xd9c1cc87950c02 0x1544326403f8be6 0x11bc23684f880cf 0x50c02786c88227) (w 0x99c36e80ad0c46 0x1bec1e583c50226 0x80c11a80670c6e 0x6c12e81ad0402)) (q (w 0x1e0c25681cd002a 0x17cc1b983c100fe 0x18242ca860b0a92 0xfc1b383990712) (w 0x6e3ca86010e12 0x187a08dc63504c1 0x18209ac15d02ca 0x50c39e83f9055e))) (q (q (w 0x80c09a86750c46 0xf0426780ad0402 0xba419040618de6 0x13e40ee854d02f2) (w 0x8dc2cb81130356 0xaf414e82a10466 0xf1c08e811706ce 0x122427284ed079e)) (q (w 0x45e0138071012a 0x1dbc08d80610569 0x45c04a83cd078e 0xd9c1cc87090712) (w 0x180430585790a92 0x12b43c185f30f2a 0xf3c08b82030df6 0x1e0c256803f0036)))) (q (q (q (w 0x15e42f980750062 0x1c241c4860b0a92 0xd9c1cc87950c02 0xfe1d586cc8037) (w 0x862030c1f50a99 0x68208dc177050e 0x171c271858105c6 0x47619583d10b86)) (q (w 0xb8c17284f50a0d 0x68c27a80d68347 0xeac20940d785c6 0x1b2431b86dd06c6) (w 0x7ec03041f58c46 0x1b5c1ed864880c3 0x1b041ed864483f7 0x6e00d86a084c3))) (q (q (w 0x99e14f82a50a99 0xa1625e8285098d 0x1fba14ac30d0fe9 0x5f419580fb0a0e) (w 0xe64238837906f6 0x12b41b3820b0226 0x6a4180429f85ca 0xf4414e83270e82)) (q (w 0x1f1427c83b50aaa 0x1724105836702fa 0x64c2a642a586e6 0xa1c13f82ab8356) (w 0xade105821b0572 0xa840c981df03c5 0x3ec25f813b09de 0x1f141ba84f9059a)))))) (q (q (q (q (q (w 0xb94178829f054a 0x1c9c2b3839905c6 0x44c30485950c06 0x122425683670c02) (w 0x13dc3c484ed0bea 0x82c12987950c16 0x1a0a0efc17702fa 0xa961bc837b0656)) (q (w 0x1fa2161c1990ab9 0xe94178c30d052a 0x5dc0ef82a50586 0x13643c482b702fa) (w 0x15242b3839909aa 0x180c393860b09ee 0x1e54300820b0226 0x1394256836704a6))) (q (q (w 0x15520efc4ed0b92 0x77a15bc3b504de 0x77e06380c10f06 0x5ee04c817b08e1) (w 0xa1c13f84ef0555 0x1d02155c20b0436 0x172417841a98352 0x5ec0ef42f189da)) (q (w 0x94c3ca860b09ee 0xbdc24b86ea83bf 0x75c17681dd06ea 0x5a40e881bf0386) (w 0x1c9c1cc8367095a 0x1e5430385f70c06 0x14d427685f504a6 0x31c060848905c6)))) (q (q (q (w 0x44c0ee41c385ca 0x6ac17c823506ea 0x9d427c41d18362 0x6b402d82350242) (w 0x6c1ba82f9059a 0x136415c82010576 0x146c2808523018a 0xb94244850709ca)) (q (w 0x73417181c303a2 0x1c241c481df00ea 0x182c2a486030e4e 0x1e5430080c1018e) (w 0x1e0c3fb82530be6 0x12b41b383990062 0x12b40e181d103f2 0x180c393860b0a92))) (q (q (w 0x31c0ef8075039a 0x17cc06080310f06 0x1804384838905c6 0xe643fb82530f2a) (w 0xca40ee405b86ce 0xb8c02d82cf0e8e 0x31c0608783095a 0x73430187050e4e)) (q (w 0xe240ef80750062 0xe643ca86010e12 0x1fdc12985f306ce 0x1a0c08b837480b7) (w 0x6ac0cc83a5061a 0x122429a836702d2 0x4820e1c0c70182 0x2c408284fb02a2))))) (q (q (q (q (w 0xdd4341830d061e 0xe641b384ad022e 0x15242bc80c50c02 0x180c393860b0a46) (w 0x139428d82530f2a 0x7543c180c70182 0x7340e181c103a6 0x1c9c1b387090712)) (q (w 0x182c2bc85490c06 0x94c2f987950c02 0x41625683990f06 0x141c189855509f1) (w 0x6ac0cc8235074a 0x12b40e181c1020a 0x1c9c30585490af2 0x180438483890c06))) (q (q (w 0x7341b383990f2a 0x1e0c060848909da 0x41612985f3018e 0xe240ef84d90035) (w 0xe643ca86010e12 0x1fdc12985f306ce 0x2c4186868306ea 0x12b4082820109f6)) (q (w 0x180c393860b0a92 0x1c241c481df00ea 0xd9c1cc87950c02 0x31c01887830182) (w 0x16c3fb82530be6 0x131c16c849e820b 0x6ac0b481d3037e 0xa140cc84fb00c2)))) (q (q (q (w 0xc4419683a50162 0xf3c1ba8683061a 0x1524256810509a6 0x180c2af87270c16) (w 0x77c03a81cd0bce 0x1e5430087090712 0x17d427283670732 0x304244853509da)) (q (w 0x17cc06380310f06 0x18602d87f704a6 0x8cc1de81110579 0xc6416181510942) (w 0xcbc27d817903ba 0x10543e5845708d6 0x12b41d281990b42 0x1e0c27685e704a6))) (q (q (w 0x8d40f1854c8163 0x189a082c2110466 0x1dac366863b009e 0xf6435f404f815a) (w 0x44619f81f507aa 0x5040a886dd009e 0x1554139826f057a 0x3043c180c709da)) (q (w 0xa0415e41218626 0x64c11b81510a9a 0x106c0d881ab09f6 0x1fc082812109f2) (w 0xd241a3831509ca 0x1c1402d80610162 0x136406080c70ace 0x15e42a4811706ea))))))))) (q (q (q (q (q (q (q (q (w 0x77c03a81cd0c16 0x17cc30087090712 0x180c39380310f06 0xd9c3fb82530f2a) (w 0xaf2058c399095a 0x6ac27d823702a2 0x2c40bc828b0fa6 0x15e406380c10f06)) (q (w 0xc40e6860b0a92 0x1c241c481df00ea 0xd9c1cc87950c02 0x16c3fb82530be6) (w 0xb642d040b180c2 0x41627685f5074a 0x13c08881350c6d 0x13640f981050dba))) (q (q (w 0x1d403f85e7018a 0x1804384838903be 0x16c1b383990f2a 0x31c058820100c2) (w 0x17cc06080310f06 0x13e2018c7f704a6 0xc2027c23904e6 0x80c00d403189aa)) (q (w 0xdd4305854904ba 0x77c03a8031003a 0x17cc30087090712 0x94c3ca86030e4e) (w 0xe6425683670fee 0x35c0b6821c8037 0xd9c0d180fb041e 0x6e26d801a8063)))) (q (q (q (w 0x3ea018c2e70061 0x18f202dc2cd05ce 0xf6c206406182ba 0x5dc146821880eb) (w 0xe3406084de8163 0xcac1e8811d0b86 0x1de060807681af 0x13e41a584370a0d)) (q (w 0x154c14f83190326 0x122415284ed0276 0xa0c08a80770006 0x5ec2f385670c12) (w 0xedc29886010226 0xdec195820b043a 0xd9c1cc84ad06f2 0x11c40bb86030e4e))) (q (q (w 0x97c3ca860b09ee 0xc4060838c8007 0xf9c1f2857f09ca 0xedc195800301ae) (w 0x180c393837906f6 0x182c27b817b0e12 0x14c425686010226 0xd9c1cc87950416)) (q (w 0x6a417f400384be 0xd141a182f1053a 0xee42e983ef0aaa 0x5dc161832109f2) (w 0x15242b385c10556 0x18242ca86030e4e 0x25c25686010226 0x22427284890f4e))))) (q (q (q (q (w 0xe6410585310006 0x13dc0bd878306ce 0x6c12f87950c16 0x1b62001c4db0fee) (w 0xc6267864b07b6 0x22424484e50555 0x14c4001817d08e2 0x1fdc105817b0226)) (q (w 0x1e0c1cc8367095a 0x182c27b85490c02 0xe26a825f0f2a 0x77206bc199086d) (w 0x3ec2c34105810e 0x17041c681990426 0xd9c06283ed090a 0x159c2428197028e))) (q (q (w 0xedc30087090c16 0x12b41bc837b0656 0x180c39383670732 0x1baa088c2530f2a) (w 0xd2c06b811789b2 0x1eba09ac3450243 0x184a09dc135028e 0x179c09d41518182)) (q (w 0x5c0d6413b8c02 0x5a63d984ed003e 0xdec19583b70275 0xd9c1cc84ad06f2) (w 0x94c3ca86030e4e 0x45a088c7830222 0x182c2b384850332 0x35209dc2530f2a)))) (q (q (q (w 0x5b60cb80d58046 0x31c0cb80d50719 0x2ca06ac52f091a 0x1ec408b41778006) (w 0x15ec0cc821482f3 0x14dc2be816d02d2 0xc3c18b83690342 0x1804384817882d3)) (q (w 0xd9c1cc82530f2a 0xe64256838702d2 0x182c2a485670f06 0x94c3ca86030e4e) (w 0x1a5c2684169803a 0x35c21a8481094a 0x179c12981170332 0x182c2b3801b07c6))) (q (q (w 0x5a412987950c02 0x85206bc0030036 0x44c0cc87af059a 0x30403987b3071a) (w 0x173406a858d0002 0x12b406b83ef0b96 0x6c3c1839906ce 0x182c2a485670006)) (q (w 0x94c3ca86010e12 0x136435f40d7803a 0x179c09a80d68227 0x44412987950c02) (w 0x35e00d87f70276 0x8fc25282a10fd9 0x13643758199047a 0xe1c1f785cd0b16)))))) (q (q (q (q (q (w 0x179c3058567068a 0xecc12987950c02 0x35404a8066826b 0x15241f784d90b96) (w 0x1c41d983c10c16 0x1c9c1ba8135071a 0x1e0c09d84ad0c06 0x1e5430087090732)) (q (w 0x484088836704a6 0x12b406b8375026a 0x180c393839906ce 0x94c3ca86010bce) (w 0x6c00187f70276 0x73a001c73f02ee 0x1bcc3a140678de6 0x356379873c80e3))) (q (q (w 0x32003c6f3000d 0x1bcc008400d8de6 0x35e37985d08023 0x13a088c6f304f5) (w 0x1c009404f8422 0x135426d80028027 0x4141bd4003834e 0x132c1b082de820b)) (q (w 0x167a090c7210812 0x1eba09ac0070022 0x136c15a413b879a 0x5b624487e082d3) (w 0x1d20bbc4d90c99 0x1f6437b40758756 0xf8c2d081990902 0x182c2b3801b022e)))) (q (q (q (w 0xc3fb86010bce 0xe0d386ff0f2a 0x103c00dc3350bad 0x45e33084cb02ba) (w 0x5e610582490a61 0x1c743d8417b8f4e 0x1c00884168347 0x62419d41118222)) (q (w 0x1e1411784cd099e 0x194086813c8353 0xd9c0bd4065819a 0x8c1c6410d8732) (w 0x21405b87bb09da 0x8e1cc836704ca 0x12140a887dd0719 0x1ebc18c82a3018a))) (q (q (w 0xbc2ef86cc82f7 0x2b40ae80f10ea2 0xd141f6838d0cce 0xc349839906ce) (w 0x3ce1d580f2835b 0xa840d8c42f02d5 0x6fe1c3823b047a 0x8e3d780230631)) (q (w 0x13342a781db01a9 0x71a0e0c47508ee 0xde404781c389b6 0x9943ca86030e4e) (w 0xe6425683670e72 0xa742cb84a8839b 0x1cc0a8838d037e 0x1e0c04d87b50002))))) (q (q (q (q (w 0x1ce173838c8003 0x57439a83f70221 0xfac0bd409b8756 0x26c32a811187da) (w 0x159c38483d507b2 0xeac30586010242 0x1a1c33f86850f2a 0xc1cc83670eaa)) (q (w 0x7343c1875f07c6 0x5743a841cf89b6 0x442a5865303a3 0xf541ec800d000e) (w 0x1c5415a8269022e 0xcfc1a2834b07da 0x1e5430085e7059e 0xf8c20c87f7049e))) (q (q (w 0x18f40e88644800f 0x45e0b8822a8023 0x9a40ae87510d91 0xfac26c86dd0cc6) (w 0x159c384800702f6 0x93c3ca860b0c02 0xe641b3807f0fee 0x73c26d87830ebe)) (q (w 0x106416782d305aa 0x93c3574007839a 0x1c9c26c86030f2a 0xd9c003837902e3) (w 0xdd2003c399095a 0x12b41b3800702e2 0x63411540078732 0x13441aa813c82e3)))) (q (q (q (w 0x1e020e7c067055a 0x11f426641d1855e 0x5740e880d5039e 0x75e134817083ab) (w 0x1b920eec7b10dc5 0x1fc26c868f03ae 0x1e54301872706f2 0xd9c00387f7049e)) (q (w 0x7340018399095a 0x18dc04986a0800f 0x1c9c1bc84d9039b 0x1c2ed87950c06) (w 0x77e1b38399095a 0x139c03ac16100e9 0x1d434241e38d36 0x3cc36e40758d0e))) (q (q (w 0xd140f9c38d015a 0x12a40df81f283f3 0x17040fc87af0772 0xd2c38a816a837f) (w 0x1ebc0e2804f068a 0x179c27c83b90b2e 0x984267416b8a82 0x86c13e84d9037e)) (q (w 0x1d1c03a816b0836 0x1d7c26183e30006 0x1fc300870909ee 0x4342e9826d021e) (w 0x740bc84890a82 0xde4044878306ea 0xe6425686030e4e 0x82c2e0865d06ce))))))) (q (q (q (q (q (q (w 0x1e5430585670fee 0x77c26d80070bb6 0x74405681dc82d7 0x197c0d084cf00e2) (w 0x19740b5867103f6 0x16142e985c104da 0x43c0f1810d0416 0x182c2b3878307c6)) (q (w 0xdd400e86010e12 0x1e54301872706f2 0xe6425680070bb6 0x136c3af81df06ce) (w 0x334009416b8fee 0x3cc2de83d50196 0x195c0ae83f7081a 0x1a741d582d30222))) (q (q (w 0xd9c33e869b09ce 0x25c0bb401387c6 0x1d7c001816b0026 0x1c2430585670f06) (w 0xdd400e807f0c02 0x1e54301872706f2 0xe6425680070bb6 0x1fdc26d81df06ce)) (q (w 0x7624084d08027 0x1ca0b5c1d1039d 0x1c0594073818e 0x197403086468343) (w 0xc26c868e80c3 0xd4408386be837f 0x19d423d8067055e 0x132c3318291052e)))) (q (q (q (w 0x19341ed84cf081e 0x170403084d90dba 0x4c0d0820b012e 0x1d7c1f184db0fee) (w 0x1c9c1bc860b0ace 0x1c2ed87950c06 0x77c1b38399095a 0x4e03a863e800f)) (q (w 0x19e132824f0c59 0x1d8203ac401000d 0xe641b3877b04aa 0x146438480228343) (w 0x1f9c30586010122 0xe6425680670f2a 0xfb43c180070766 0x2442f284ec8047))) (q (q (w 0xe6430c80dd015e 0x2e2033c255018a 0xa427280910082 0x19c0978151047e) (w 0x159c28c87270e12 0x182c30186010c12 0x12b40d082550f2a 0x10606280030732)) (q (w 0x19e00383c10aa1 0x24404287eb0c95 0x174c393870906f6 0xfbc30186010656) (w 0x9541a287950fe2 0x12b41b380370342 0x130c00383b30732 0xd140d08738806f))))) (q (q (q (q (w 0x19c01b83cd0f5e 0x1e0c00383b30fee 0x8a01bc0750ebe 0x1d7c3168263079a) (w 0x1d40e34023800e 0xc64020873880cf 0x8c03383cd0b36 0x1c1d9803707da)) (q (w 0x1d42011c78300ea 0x1a4c37086cd04d2 0x9a40088646806f 0xc0401b80130aa2) (w 0xdec03f8001002a 0x159c39387090b2a 0x182c30186010c12 0x142c29f824f0f2a))) (q (q (w 0xcac2e585cd0b32 0x1ebc1f783cb064e 0xc1cc84ad06ce 0x1c1d983c107c6) (w 0x1843fb80d30f06 0x1a1a000c02300ea 0x15440d640118f52 0x28c008835d04d2)) (q (w 0xe34056800306da 0x461b383450732 0x10340f082d105f5 0x30426f80110c8e) (w 0x1c242ca838d018e 0x170c3ca86010c12 0xd0c26a8295049e 0xd9c0308001068a)))) (q (q (q (w 0x1c1e083e30732 0x1fdc011878300ea 0x57426c86628003 0x1954390816a8023) (w 0x196a009c6690d26 0x45c2ef80d503a2 0x6b4078802f099e 0x2b400982690ea2)) (q (w 0xd9c1a28399071a 0x19d201bc00307c6 0x5cc0d981f1092e 0xefc006404188ea) (w 0x3540e886530212 0xa3c11380ed0082 0x133c207840d066a 0x274053873f0996))) (q (q (w 0x2b40098269006e 0x1c242ca85f7071a 0x1e5430086090c0e 0xd2c15a8011049e) (w 0x1ebc19f83450686 0x408783cf079a 0xc1cc83670fee 0x1c1d983c107c6)) (q (w 0x6011878300ea 0xf0432384d501b5 0x63423181b88023 0xb5436086d700a6) (w 0x64404a837b00b6 0x12140888151071a 0x18042b387270e12 0xa8c3ca860b0c06)))))) (q (q (q (q (q (w 0x31400883cd049e 0xd9c34386ab04d2 0xecc0018399095a 0x8c3c18075000e) (w 0x7f431140118002 0x88c14582bd09b2 0xdec02d8587033a 0xe340148211012a)) (q (w 0x12142e081510222 0x15e42b387270e12 0x1e5430586030c02 0x5dc1e6824f0546) (w 0xd9c0a0816102ca 0x1c1d98399095a 0xde3c180c507da 0x1d4418081d70d85))) (q (q (w 0x142403f8015065e 0xdec1c68029094a 0x165424285c102a2 0x159c39387050e12) (w 0x182c30186010c12 0xcac12782a30f2a 0x12b41b387f1064e 0x31406987830732)) (q (w 0x7f40fa401584d2 0x88c14582bd09b2 0xdec02d8587033a 0xe340148211012a) (w 0x12142e0811102a2 0x15e42b387270e12 0x1e5430586030c02 0xf3412782a3028a)))) (q (q (q (w 0x3140df8037002a 0xfb400884d50fee 0x1e0c01180d30002 0xf041cc84ad06ce) (w 0x603a80070766 0x4602983ab01ed 0x1aa000c0010165 0x4a409c8071040e)) (q (w 0x133a00ac05d024e 0x40c03b402380e2 0xdec00f84e502a2 0x5e4105810d043e) (w 0xe6425683670492 0x182c27b85670c12 0xa628e86030e4e 0xdea01bc0750569))) (q (q (w 0xfbc19585d30f4e 0x1712020c3b30f5e 0x10414a85c90052 0xe640bc83b3095a) (w 0xa6301872706ce 0x188a02ec3ab0fa9 0x6c427c406783ee 0x43424685550a76)) (q (w 0xcac1bd80990112 0x8f41c682a9054e 0xfb4062870f0fe2 0xecc00184d50052) (w 0x92401b83ff000e 0x1e0c105836702f2 0x180c393860b0ace 0x1fdc38686010e12))))) (q (q (q (q (w 0xa600084ad0732 0x14b427c841b0309 0x1dc27684df0aaa 0x7c1418115051a) (w 0xf3c238821d06f6 0x13dc3938029012e 0x182c30186010c12 0x9240bc820b0f06)) (q (w 0xd9c00087f70e1a 0xecc0018399095a 0x9542f94001800e 0xadc27c4007817a) (w 0x87430e84ed0836 0xb2014c37b043e 0xbca016c1a500c6 0x101c182802b8056))) (q (q (w 0x123c3bc403787ea 0x1c39c406b8862 0x3e2003c0010fee 0x93c3fb40758756) (w 0x75434440778be6 0xf6404d86850e8e 0xfe40ae801307aa 0x4e33486930caa)) (q (w 0x21636682e50ddd 0x5740d4829302d5 0x246134811707f2 0x24432d82e50ed9) (w 0x4c1348011010a 0x1c241bc838900fe 0x1e5430186010e4e 0x2b43fb824f018a)))) (q (q (q (w 0x12b41b382b500ee 0x1c26a80030732 0x4e059800109b6 0x1c841fc815d02d5) (w 0x1de33486930caa 0x1dc13480110109 0x21600183c1015a 0x11407d803f01f1)) (q (w 0x19442b6832b078e 0x28c04e80a706f6 0xd9c3b5808500fe 0x9a43c18399095a) (w 0xc1e080ad00ee 0xb8c07d8104807f 0x18f432d83cd078e 0x12b41b380110122))) (q (q (w 0x1cdc13487830732 0x354022802c810b 0x2b433a859d0286 0x21404e80a709b2) (w 0xb8403b803f099e 0x31c39387090712 0x180405680c50182 0x93c3ca85f30c06)) (q (w 0xe641b382b50fee 0x136c00384d50006 0x2cc00983c10002 0xf6c0e880228027) (w 0x1de0b08176807f 0x18fc042c3f9007d 0x26e33486930caa 0xfe40e8866f0045)))))))) (q (q (q (q (q (q (w 0x1982051c3db0cb6 0x13642ce40af810a 0x2bc00780050016 0x3cc3af80a305ca) (w 0x2b400184d50136 0x1fdc062806100fe 0x1e5430087090712 0x17cc0b483670732)) (q (w 0x4c04b800104b6 0x25c0bb800709b6 0x136403340058026 0xe42a78267057a) (w 0x7c24484e5054a 0x83410c80c900b6 0x1e2414483c7041e 0x1e0c0a0816500ee))) (q (q (w 0x182c27b857901a6 0xd9c1bd8379004e 0x96c3ca86030e4e 0x4d2005c4ad0732) (w 0x10342de83f1001a 0x1acc35483ab0f6e 0x361b383790782 0x2c00682e50d59)) (q (w 0x1804384838909aa 0x5a400380010be6 0x180c3938367000a 0xe64009825b0f2a) (w 0xa1c3de4007895a 0x11c410e8029003e 0xdec003820b0182 0x9c26a800506f2)))) (q (q (q (w 0x13dc39387090712 0x17cc30586030c02 0x4c3c1825b0f2a 0xc1cc84ad06ce) (w 0x33407840018002 0x79c0d94003808a 0x14c03a400581aa 0x1c9c20a832e800f)) (q (w 0x584079400b8e0a 0x8740e98184801b 0x51c000400f843e 0x193c04786388003) (w 0x9e19587f08027 0xdf2002c2270009 0xa61e682d300b2 0xe606580cd0d79))) (q (q (w 0x7c410285b50375 0x1cec30c405b834e 0x1dea030c36706f6 0x12c01c40678e46) (w 0xffc31c871902ba 0x12e36580070d96 0x175c2658335081d 0x17c435e407587f2)) (q (w 0x12e069804a80ef 0x27405380650d79 0x4c0a7874a80cb 0x16b204dc6390c9e) (w 0x1ccc21f409d87f6 0x103c38b86ed01d6 0x1ac433280c50812 0x14c01b40a38dbe))))) (q (q (q (q (w 0x1b2c38b80110ea2 0xf8c067852700fe 0x175c19c83350146 0x199406284190996) (w 0x1d1a057c6df0d62 0x2e2064c3670346 0x1594393851709e2 0x12435e40cb8ac2)) (q (w 0x1dd2001c00301e2 0x69406b81b3000a 0x133c26580d508f6 0xd4c09e40cd831a) (w 0x18c01680050592 0x16b2016c0d5034a 0xb4114406380ca 0xc05386bd008a))) (q (q (w 0x16e433c800702ba 0x1c92001c039031a 0x6e40de81e501aa 0x6340298463000f) (w 0x1960f7813e805b 0xc6c1a682c70615 0x1cc400340db860e 0x158411d4007831a)) (q (w 0x3b63e485be81d7 0x23c126814f00c1 0xbac0cf824081e3 0x120c0ce843281e7) (w 0x3e608385ac81ef 0x3ee28884f30f49 0x40e03982e70b21 0x1e3a082c59305fd)))) (q (q (q (w 0x4358410787b6 0x43600087668213 0x4088c4dd0df1 0x4a600084d6822f) (w 0xf1c1e682d502f5 0xd9c259809b01e2 0x56c1a280bd0f06 0x144438484f30e16)) (q (w 0x53c12680130c32 0x1bb2097c6390c9e 0x1d4064c3c10192 0x28a09ac6e702ba) (w 0x1b9c26585d7066a 0x149c1f180c90147 0x4d433282a3028a 0x1b9c36f87370c9e))) (q (q (w 0xf541ec80628193 0x5741fc809100ea 0x32405680c50cca 0x1342031c6df0e6e) (w 0x1e841148481000a 0x16ec0c884990bd2 0x1ec4120876301ae 0x1bb41e083d905ca)) (q (w 0x11406282a3019a 0x29c00186bd0cca 0x6342dc817100fe 0x1b7c33c836700c6) (w 0x17c1b540038002 0xdec118801f01fe 0x9043bc8133026e 0x1c1415e841501e6)))))) (q (q (q (q (q (w 0x1bb42bc852b0e4e 0x16fc2db807f040a 0x1c0c008862505c2 0xf8c01b8165060a) (w 0x11d41b085bd0672 0x132c2eb80a304fa 0xd9c1e083cd099e 0x14c38b86f90f06)) (q (w 0x19940a282a3018a 0x1b7c39b864f0096 0x1b2c01686e70966 0x437e86790006) (w 0x11625980ae800b 0x16ec38285e900d5 0x5d4170838d0b6e 0x7ac0f681b306ae))) (q (q (w 0x1bb426884150412 0x19e414980d50916 0xb7a031c3f50df2 0x1ae26682290312) (w 0xd7c208816500c6 0xf541ec85ad07ea 0x5142598005008a 0x199437380c50546)) (q (w 0x1c5c0258053005a 0x19e41b380030d96 0x1bf436f87370c9e 0xb9437640038002) (w 0x1992022c6cb000b 0xa6c15184d100ca 0x81403c807b057a 0x3542da804d008e)))) (q (q (q (w 0x118c392800704fa 0x1b9c0c6822b008a 0xf8c28b8577025e 0x53c38587490c32) (w 0xc31c8013049a 0x1cdc3278679034e 0x437e86df0df2 0x17c1b780568007)) (q (w 0x148c3828137083a 0x10542df85b70a56 0xb8403f86ed0722 0x59418280110c4a) (w 0xce41f1803703b6 0x11d419183610b7a 0x175c051827d01aa 0x1e0c1b384cf0996))) (q (q (w 0x14c1c987370c9e 0x12cc36f804b0cca 0xe5c365802d0dce 0x41cd86390cf2) (w 0xc6402c8330800f 0x1244247819f09da 0x17842f38715086a 0x10543c184210bba)) (q (w 0x13b42f3874c806f 0xb4c02b83190a3e 0x12cc3c1803706e2 0x1e1c3c64037882a) (w 0xdc1f581010722 0xb84177831f00de 0x6cc1ab81750316 0x134410481eb03da))))) (q (q (q (q (w 0x1540ed848b0dda 0xd9c13e829301aa 0x19e401686e700a6 0x12c3328145018a) (w 0x189419f87370c9e 0x1b2c1af841102ca 0x1be41fa8393072e 0x1ac000839b0c72)) (q (w 0xf041ea83d90b5a 0x3141518145000e 0x1b2c025802d0cca 0xc1cd83970c72) (w 0x1b7c33c87370c9e 0x42408680010dfa 0xfc41fa85ac8007 0x53c0028748800f))) (q (q (w 0x1b2c39b864f0026 0x1637e86390dbe 0x4c30682cb0851 0xde31c864f029e) (w 0x76c15e82110f99 0x9f406a82a30612 0xf1c1e684cf0f5e 0x15dc37c80370782)) (q (w 0x145c0c6846309e6 0x186437383450a22 0x4bc0a786590e92 0x1439b864f0026) (w 0xe6c05e810d0dfa 0xc12183bb0c72 0x4243c181a70dbe 0x272001c0010cf2)))) (w 0x444001400587fa 0x435140038002 0x378006 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(1,54710128814497624928985140),(2,122609238007928),(3,123710025072760),(4,10604445847),(5,8458052038247732569181269674049613),(6,68009493705635181274251412),(7,51181200588555841720533008450328887300),(8,68009493773195772754575508),(9,702645112807268373),(10,2821343744180241810753128682455294829202047109),(13,1139541013155250385),(14,14899724399),(17,1139531663682060445),(19,2515281263158786803703399991230492),(20,19275854672725841474703588600423022609),(21,13826056343),(22,626466878297995236099029745817),(24,1139514066663637020),(27,6235476935654773530676),(28,716156463525953656),(31,626465670146839781828310835350),(32,254428802095504408784544031207805955006434535551516678),(39,8377402724194961520850954172686374),(45,574464933540015101398882328625),(46,68010268698594047796912273),(48,19275591006353660522434914276937506836),(51,17282053276055929747872016554103455769),(56,1139514621251829917),(57,103366404595866019775832071),(58,9335079445721896976543),(59,3732399174862476158170611315671160),(62,959366236768223379),(66,76472859855129575834230934),(77,25923029141206286247386040944032153622),(82,1139529467276009625),(84,689132664120836148),(88,93089354384378223936118804),(89,12080586804),(90,767553956484439344097144332313),(92,255945842735245942702987815526939476941764786531778580),(101,3467923787004062616970095867279814289302667284),(102,344403809039455978297974571732169470836871),(103,287230502265566441726428758036),(104,103366958029716727928602697),(106,1139514621721690274),(109,574473094970082798192624205956),(117,15347970323293260890134),(118,103668635911126749116792840),(120,287228688692356057799315398681),(121,2109625641027444646747068654862343),(123,108203030288100962167349295),(124,8117495246116298662008),(125,10367597124669789364246),(129,2109588502523850122465329180377095),(130,128452205653182433972502536),(131,9335065933273478979741),(132,57180443811894),(136,983137),(137,119860593524857),(139,57181114916949),(141,11363446580124294914068),(142,1382790498649770401601173323471359296974061572),(143,125352446599209),(144,626466576952155206209265803445),(145,17282053251296826546201529867038933014),(148,138545445134421),(154,344403642885805467127271672739574774833174),(157,17614218290708804186661216965412241437),(161,86868935499799),(168,11437373172956122243091),(173,215427259092119380839597580313),(180,1835129),(181,8191129076934129213590),(182,17614319630945720442027993338986151940),(183,549955457943075926825608593813626308378665),(191,881448370657337264749968433157),(195,11363577188362450542617),(209,103064726547790922779271190),(224,8194719932245023845302328917532730),(225,12147695644),(228,1769972931565568044),(229,103915929854108),(230,810731503327289365),(232,999895335282401430),(234,5132016674272133844356780159869078),(291,84628017489329076144701465),(293,1376313),(299,11274756149),(312,419247152002633912475250924964772682301446),(330,12839492374438441771036),(354,108203325431501441642864647),(363,25390246441303524251942918),(365,1139529467276402889),(366,1031448024491663561),(387,574473094970082794893887996036),(396,15053020595190753755202),(409,3416373),(423,1013430876934627488),(424,14027448510),(434,941364485729796240),(443,12544200349672429617172),(447,1842030525603495980),(455,2089320948503085798942478038278166),(466,252563344724350999821138575364),(475,102762974739760578751537172),(477,833250051756556328),(479,123709823869082),(481,123314344747336099095494722),(495,139102516584605),(507,8302007724501753921695),(527,19275996696640531701629421660118761508),(533,1062977070777794597),(543,31133566489239492302766102),(548,8121032777),(551,1026913082138239016),(554,125357748330601),(557,1022566885453503855081363529753),(560,109959283810345),(569,16040706222),(575,13208332683068834390054),(578,11437373169657520111647),(579,217903138875537731510903971862),(580,1823994134176776196),(596,15385134060406556999730),(600,3468235611326772363289),(619,2064504),(624,3481897),(626,1787965337157812228),(629,14794766178158820032578),(630,1842008532686258180),(632,3514711),(633,3383607),(635,3547445),(641,3481873),(647,8302034751047723458720),(651,3514649),(652,3547417),(656,3209981195945246973981),(658,3383583),(660,139103590645933),(661,3547423),(674,3449129),(675,18777130473263230519975806581998821396),(676,3547433),(681,1801508028924248122),(684,2531609),(691,3547447),(700,3547457),(703,2150183033198643116711202311913476),(707,2150187984958800258232302042628102),(713,3481929),(721,3434472669205577010997255577311419464090288134),(725,2810167),(726,119860593524856),(728,3514709),(734,9335065929974206242976),(736,11437373169657520209951),(743,12654745688531666354198),(746,139104127516845),(747,139103523537100),(748,1139534415280119956),(749,12080586809),(753,3481957),(754,6937351633872806237982882082660359),(755,3383655),(756,3481959),(757,886468435123296014099766763527),(758,2941239),(764,8121032805),(765,833265447134494760),(766,125356406153333),(767,1139536065151566037),(770,35062058772539289297477652),(775,1032468592268291441402105470996),(776,3991977687542609296293890848450006720660520964),(778,125351909728297),(781,933433389199257004003780124697),(812,1906764406487444022121956890583060),(821,2454458795566284518677898422566932),(825,252559716987521837668862312452),(827,10551960978765486694414),(844,2695449),(858,732891939054749633958316810245),(860,97),(862,80273342496888),(863,119860593524848),(896,8121032758),(897,12617996333166656921622),(898,3416421),(899,42041622302593114893358513941060550676),(900,3383639),(904,102762974726247580644745236),(905,103366367693365725098336287),(907,977365239832772680),(908,977347096280104984),(909,1013430876733087897),(911,2629941),(915,3416405),(916,93091568025198314727579668),(917,2793781),(918,19275591001400993670928681107156402196),(919,19275915559573569796066474858350149652),(923,139103321890973),(924,10201538584),(930,1785067471473744751977227037753366),(931,102762421323925919114084425),(932,215427259092119380839597547540),(933,19275672138467955724196192034754838548),(935,84629862177247794328444950),(936,68009493773195773224362132),(937,17282053251296826546188019068156821535),(939,107598678076773038303895588),(940,1013431976445870173),(941,1022571721747150195846537592854),(942,1031425481885515909),(943,2064505),(946,109958679814215),(948,900785902145167385),(952,255046176864326375480163336233),(953,756671264898752552),(955,5801001907481576369783034735730710),(957,103366404595866019574505497),(958,84628386437721347338715156),(959,19275591001400993670946697155134767124),(961,67),(964,11363577186163293044765),(965,139103321948317),(968,693273021061321329719944331281),(971,84628054252198538839769108),(972,8302034753247350743241),(973,139104060448981),(975,8302025743848065728657),(976,108202919607636519910301769),(978,11437508280944943357974),(979,15089819494550180372486),(981,14462706763836066160646),(982,93393799624234754296659988),(983,262472306053458110236139733022),(984,103366958002694580072947734),(985,11437373169657520111635),(988,139102986535085),(992,12617996332616766398486),(993,3434472668208656014158568672651578567322386438),(995,990909029164687493),(999,93091014622876103306788905),(1005,68010268698600095110856849),(1007,14610298722576773791788),(1019,991286)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2353793,get4 s2353793 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2353793 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1c2428b85b10171 0x2f40c385570ab6 0x25c006864e808b 0x843a2400d80fe) (w 0x1dfa023c2e70206 0xfc42d6404b896e 0x1560a480d8809b 0x15e38985ab0b81)) (q (w 0x11604984b70089 0x1660a482a3090d 0x872010c02105fd 0xa7413f80f30f4e) (w 0x12a418c84eb0aa6 0x12dc1b383330016 0x91410581290986 0x1c0a005c415006e))) (q (q (w 0x3aa02fc5c10b56 0xdc122820b0016 0x1d142c980208017 0x8603982e70b76) (w 0xde41c6801f0239 0x13c43c4821f06f6 0x15842b283330e4e 0x82c25b83670476)) (q (w 0x18e2e78702803f 0xa5402082a30015 0x12dc1b387470766 0x68c09484c3006e) (w 0x435d83670dda 0x1cbc25282208017 0x1ec40184041896e 0x12c2d4827d0e12)))) (q (q (q (w 0x103438c82cf06f6 0xd9c08783db02c2 0xde2018c20b096e 0x1962d887190eb2) (w 0x19942ad82cf02ba 0x1724005406b8096 0x82c12280210f4e 0x103435883590e32)) (q (w 0x193c1ed8161081e 0x4a401b8367012e 0x1b7c1f186390d76 0xf642d6400b8002) (w 0x1814035402187aa 0xc432782890f12 0x2c358820b048a 0x4a401b84b706ce))) (q (q (w 0x436f83e30c72 0x31404286648017 0x193c0b0806b8d62 0x2b40008679012e) (w 0xdec395804080df 0xc6427682d50306 0xfac1f680c3017e 0x189433282890052)) (q (w 0x5840b2815d0c9e 0x1aec25b83670282 0xd6417d40298002 0xf6c083840f0e32) (w 0x16bc14485930c9e 0x1b7c25b837b0096 0xfdc1ea85ac8083 0x1b2c38c85bd081a))))) (q (q (q (q (w 0x199402082cf00e7 0x1ac41058245018a 0x2c1c3806f0052 0x4a401b83670dbe) (w 0x2e1f180010c72 0x2a014c2b30475 0x6043ef400b822e 0x11c21f806309ca)) (q (w 0x76c376820b048a 0x1c6416780230d62 0x19e435d8367081a 0xf6c04c80890016) (w 0x25c32781610252 0x431c86df006e 0x82c122805e808f 0x11c1fc86650d62))) (q (q (w 0x436f800b006e 0x1b2c38c85bc808f 0xc4327405f8dbe 0x19943c483f90063) (w 0x18c2df82a309ee 0x1ac410582450e06 0x18e40948037008e 0x2e00086df0016)) (q (w 0x584056867900d5 0x4a401b80970c9e 0x2c00086df0c72 0xfdc1f985ac808f) (w 0x1be1ed802280d7 0x2b41fc81d10cf2 0xb3c032407982ba 0xa243c4804b0ab6)))) (q (q (q (w 0x5741fc80790c9e 0x82c06282450cca 0xdc25b83670d62 0x436f86390252) (w 0x2e08b80470016 0xe4157801506c9 0x11ec17280570cca 0x38c01184cb0dda)) (q (w 0x10341d5840f0cf2 0x82c0b083e307b6 0x15a023c6b1048a 0x214376866505ca) (w 0x1c641058245008e 0xf6c0b0840d0d62 0xdc03f80970c9e 0x1b9c31c86790252))) (q (q (w 0xf8c00086df0016 0x11ec1578364808f 0x132c01180150756 0xf6c0508107081e) (w 0xd1409d40158092 0x16c41c683b706f2 0x1e242ab855b0e12 0xe400a80498c9e)) (q (w 0x1aec25b83670256 0x82c1f186df0cf2 0x7a025c6b1048a 0x7e12283eb0546) (w 0x7c332815d0095 0x1b9c35d84c30d62 0x1bc024404b8dbe 0x7c332815d03a2)))))) (q (q (q (q (q (w 0x12c084820b048a 0xdc25b8367008e 0x18e433c86bb0986 0x436f81290016) (w 0x574039404987c6 0x5aa025c6df0c72 0x16c41bc83c10a52 0x122429a800f0ab6)) (q (w 0x11c020804b05a2 0x31c060866502ba 0x42410580c5048a 0xf8c02480ad070e) (w 0xdc25b81a706ce 0x1b9c31c86790d76 0x436f81290016 0xe400a864e801f))) (q (q (w 0x19943c4815d07f2 0x18c2df82a309ee 0x82c33c80ad0e06 0xfc3274015848a) (w 0x19943c4815d07f2 0x18c2df82a309ee 0x91410586790e06 0x12c02f806a807f)) (q (w 0x18e40ae86cb0e32 0x1eb43c440418dbe 0xf041ed864f012e 0x7640b54047896e) (w 0x11c1fc84cf0996 0xfc062866502ba 0x4241058245002a 0x19e401b8367001e)))) (q (q (q (w 0x4a400586e70c72 0x1dda005c0010dbe 0x122c07c400f8232 0x11ec03882af09a2) (w 0x5633c84cb099e 0x12005c1170015 0x1600a84cb08f6 0x9a00ac47b0995)) (q (w 0x1d243a583b1068a 0xd7c0a985ad00c2 0x103c1d7862506c2 0xdb41f181070fb6) (w 0x34c35d84c306ce 0x1b7c0ac810f017a 0x16fc27b8186804f 0x19643e080630562))) (q (q (w 0x2f410582590126 0x1e242ac8246807f 0x1261058259029e 0xd9c36f8047004d) (w 0x82c12c8093096e 0xfc05e80590cca 0x61a013c0490c9e 0xa84199837f050e)) (q (w 0x1d2c28983c3053a 0x5543be83e7090e 0x2f401f80270093 0x12dc1b382590212) (w 0x24c00086bb0252 0x152005c0370016 0xd9c0244037816e 0x24c3c18245096e))))) (q (q (q (q (w 0x1cb201fc0bd007e 0x12625b817d059e 0x1cba025c4f3009d 0x5f41678049094a) (w 0x3b43d84049896e 0x15605885a2809f 0x1a1202cc11f089d 0x1174375406588c2)) (q (w 0x104332406b8d16 0x1b9422186e280e3 0x12622c804880e7 0x184203cc2490e51) (w 0x1ee252820f041a 0x11ec19b842b0e0d 0x132a00ac4b7002a 0x152044c47b07c2))) (q (q (w 0x2ec0ca85130666 0x53c027854701be 0x1561448203007a 0x168c01a819b035d) (w 0x8c26781db04fa 0x1c9c08d87110782 0x16fc2db854909ee 0xb4403d4023896e)) (q (w 0x183c2f4811b0f12 0x16fc2db85bb09ee 0x9dc14c40358512 0x24626787b900f7) (w 0x1ac200dc01b0995 0x26637a8041004e 0x1e7a04ec04d0819 0x1c64327862507b6)))) (q (q (q (w 0x5040a481450296 0x1ac2050c6df0d96 0x133c13e80a38c0a 0x26433284b707b6) (w 0x148435840af8dbe 0x1994057864f0163 0x80c35181110132 0x132057c6910df2)) (q (w 0xf6c206834f00be 0x1b7c38c804d82c2 0x25c31c864f0222 0x1a8c05780b78126) (w 0x4443c586de815f 0x2e613e82890c9e 0x4b415e871f04e1 0x34433281310186))) (q (q (w 0x8c00281db0f62 0x1aec37a83db00de 0x12437384b70cf2 0x11f40b5402386ce) (w 0x11c33284cb02ba 0xf8c358820b0a42 0x18e43d880d1015a 0x8c3278055006a)) (q (w 0xb9405c81110dbe 0x19e435d86f50dda 0x1be422f8203096e 0x95c34880490dce) (w 0x8e1b380af0d46 0x55c04283ad01e9 0x15c3a28665015a 0x1ac4135820b0332))))))) (q (q (q (q (q (q (w 0xd9c1b686ed05ca 0xbd412b86910cf2 0x24c31c807f015e 0x1a8c01180970c9e) (w 0x11e0b2805c806b 0x2d2024c4af00f1 0xb041d2405584a2 0x176259817e80af)) (q (w 0x1962016c2690059 0xafc2bf406f8736 0x216160858680f3 0x13a030c39b00c1) (w 0xfe40ea404f873e 0x2d61678770815f 0x13a02ec05d02d9 0x17201ec03d017a))) (q (q (w 0x1ecc0d585eb01ee 0x1c242f3804b0bc6 0x16a42d785670a92 0x12cc0cc83670b66) (w 0xa8c3a9404b882a 0x1761958084809f 0x37a042c15d07ed 0x1b7a05cc1530076)) (q (w 0xfc01340bb8222 0x18e4358839b0dea 0x111437640278d46 0xffc37c8099007f) (w 0x8c00586a30176 0x91403140238dea 0x18e10582a3018a 0xa241f18031003d)))) (q (q (q (w 0x1814062824500c6 0x199405d83ff0d62 0x9c01184b701a6 0x1aec37a84c30d46) (w 0x9e2f684348047 0xc606280bd00e1 0x1be4038c6b109ba 0x2fe0cc86ec8133)) (q (w 0xaf43d2800f019d 0x10433282a30142 0x159c28c852b0f2e 0xd9c1c585bf0af2) (w 0x26437c86910406 0x1b7c39b864f0d62 0x1eba007c0230222 0x18404d83b70656))) (q (q (w 0x34c35d86f506ce 0x1c9c0a7815b068a 0x30632787970a26 0x30424e80bf0479) (w 0x1043cb851109e6 0x1ac404c86910256 0x44436f87370c9e 0x26a061c00f0046)) (q (w 0x1540cb806100ba 0x144427984850f4a 0xd9c31c803702b6 0x156151864f0dea) (w 0xf041bc804b0dd9 0xd9c20c84530242 0x80c01186bb0dea 0x7243d5404b8df2))))) (q (q (q (q (w 0xa2c0cb81990326 0xaf4242838d0502 0x16a42bc85670e12 0x15d202ec2a30b66) (w 0x5c15e80690a06 0x9f41ac86250032 0x133c204804700f2 0xde41bd83c1079a)) (q (w 0xa8c1f186cb0096 0x1741f580550e2e 0x199400783ed0142 0x1b7c39b864f0186) (w 0x26435880230222 0x1bd434886f90406 0x39c115401786ce 0xc14208842501de))) (q (q (w 0x16b4165835f0606 0xf041ea83d906ee 0xb8413e84cf099a 0x13c42b7838d057a) (w 0x1e94373856509e6 0x1c5c02e80170966 0xfac1f680a100aa 0xf8c06186650546)) (q (w 0x1b7c39b864f001e 0x80c04c86b10222 0x8c37a83670d22 0xaf2007c6cb0df2) (w 0x644067811500b6 0x28424284b30266 0xb433286e70546 0x1e5c31c80410bf6)))) (q (q (q (w 0x15e42b385190a56 0x19e41b3838b0b7e 0x1ac421c81a70d96 0x3c03886f50016) (w 0x1b7c39b864f0df2 0x1bb200bc0230222 0x1274279823d085a 0x1e5c06087490a22)) (q (w 0x1ac40958041029e 0x3c03886f50016 0x1b7c39b864f0df2 0x5e00b80230222) (w 0x15dc13e84950579 0xdc1e08517099e 0x1c41b386390136 0x2c35882a30e6e))) (q (q (w 0x8c37c800f0dea 0x1b7c00b86650142 0x10ec37640198222 0x19e4023c02d0dce) (w 0x6407d80368097 0x1994151804b0c72 0x2c3588071002e 0x8c37a86cb001e)) (q (w 0x2d4376400f8df2 0x1d437380178782 0x137436f815d015e 0x31405e86650c72) (w 0x8c33c80ad0d62 0x1bb200cc00f0df2 0x1a4400c800f071e 0xf437640558d62)))))) (q (q (q (q (q (w 0x1ac4348800f06ce 0x109c264840c807b 0x1d740c780e5045a 0x2bc01c8467014e) (w 0xbd433c815d026a 0xb940cc804e8073 0x18e401c86650dda 0x1b7c02a83e3007a)) (q (w 0x117c00c86b10222 0x1be401183670d22 0xfc0054019801e 0x1bd437c800f0032) (w 0x18e200cc24b001f 0x1be4358824d0096 0x2c00780230d96 0x1be2007c6f50032))) (q (q (w 0x2c0078023807e 0x272007c6f50032 0xfd42874019869e 0x1b2c02f80190042) (w 0x2c435140218dbe 0x58432780410cca 0x840b286250402 0xe6c31c8393072e)) (q (w 0x1a4400783950dbe 0x8a4074822c807b 0x110420f804f82ea 0x11d43768199082a) (w 0x5943128201099a 0x13cc05f848480ab 0x9f402dc2bd0ade 0x138402781aa80bb)))) (q (q (q (w 0x66422384850ac6 0x80433286f90dda 0x13e35881650c4a 0xf435882a300ba) (w 0x5040b286250402 0x92c02086650042 0xe6c31c83930d22 0x3c1cb83950dbe)) (q (w 0x12dc14480a2807b 0x193c02086650d46 0xe4c1cb802102c2 0xe5436f839b0c72) (w 0x12c37c405d801e 0xf402e82170006 0xe6c1cb86390d96 0x1d12007c6f5001e))) (q (q (w 0xf605e8067094a 0x12e0cc844d0245 0xe5c1ff804d0c71 0x24c32780350726) (w 0x2ec00786a3012e 0x17639b80ba809b 0xfb402b405f809a 0xe2c1c681970332)) (q (w 0x15bc2798709090a 0xa8c02bc27d057a 0x84332814100aa 0x57400b807480c3) (w 0x4c37386910176 0x1bb200bc00f00be 0x314151804b8096 0x1ac41b380170cca))))) (q (q (q (q (w 0xc403040178d22 0x80c00b87170082 0xffc1b386b10df2 0x12cc34880bb0496) (w 0x23c009804d0dce 0x17c3278087012a 0x70420e4017801e 0x65c25282110912)) (q (w 0x13cc38284850b82 0x9f415e856f0ae2 0x8435880550546 0x19e435d86f50496) (w 0xffc02086650dce 0x1be434882030c2a 0xdc40208665028a 0xffc00b8393072e))) (q (q (w 0x13437384b30176 0x21c04a808f0026 0x5e007805f0c9e 0x4c04987370d45) (w 0xc605d800f0c72 0xffc02083970069 0xd601880d30176 0xfe405780ad0071)) (q (w 0xe5c00b86790176 0x2ec1ff8041006a 0x13a00bc03101a6 0xffc38b802100ae) (w 0x199415180c501a6 0x25404381450096 0x1ac432780c50546 0x92c00783670e6e)))) (q (q (q (w 0x5c33280310176 0x1a4437c8203009a 0x804151805a806b 0x594027862504fa) (w 0xffc01086b10282 0xe4c1cb866501a6 0xc400b804d006a 0x5e34880bb0496)) (q (w 0x2c01180b7001d 0x8e35186f5002e 0x11c365403180ba 0xc400986f9007e) (w 0x5c007800b0046 0x82005c6790dea 0x3c1dd800d01c2 0xe5436f8393034e))) (q (q (w 0xe6c31c83970d96 0xc1a006c0170016 0x10e40c580db0056 0x1a8c001802d0456) (w 0x440b0864f012e 0x1b2c029800d0ea2 0xe541cb86390dbe 0x19e400583930736)) (q (w 0x3c03f80170dea 0x112c347400386da 0x1dcc032400b8886 0xfcc206400d88c2) (w 0x2c035400f87aa 0xa2008c0030002 0x17e403940138196 0xa00bc0030002)))))))) (q (q (q (q (q (q (w 0x2f4009402182d2 0x1afa009c20b008a 0xeac0ae8085001e 0x198c00f8062801f) (w 0x4c31b800f0286 0x12b41b384c3002a 0xffc00b84190872 0x1bc42ed87830042)) (q (w 0x112436486af0d42 0xc1cc84d90002 0xd3c1f886be801f 0xf6c0b08089081a) (w 0x25c0e6864d0756 0x1a8422486c9001e 0xc000802109b2 0x110c362400f802e))) (q (q (w 0x12143d740138d92 0x10b4174832b0766 0x1bc3a480cb0e96 0x53c38080bd01e2) (w 0x1b240168637011e 0x1bc433a84490dd6 0x136c0e184b90d6e 0x5c20c800f09b2)) (q (w 0xe6400084ad0022 0x132a000c3670006 0xe9c3cf40038baa 0xd6c0828514801f) (w 0x1da2008c0b90076 0x9e414c40158742 0x5f43ab87ce802f 0x8600e875a803f)))) (q (q (q (w 0x8e11382250369 0x1d1411e84a3004d 0x11fa013c03d094e 0x5343c840298332) (w 0xe841ce862e8057 0x1054339823c805b 0xe14165841d094a 0x1fc04580810bca)) (q (w 0x159c05e866b01ba 0x180c382860b0a32 0x12ac25d86010e12 0x2f4013403184aa) (w 0x1ae40b486de804f 0x1a3c00f86e4806b 0x180c27b870509b2 0x16425784bb0c16))) (q (q (w 0xea40548382803f 0x1ecc16b403987ae 0x2f40cc80290cd6 0x179c162860b0ace) (w 0x1abc25584bb0c02 0x1c140008415083a 0x1bac25584bb0c06 0x70c01c8637029e)) (q (w 0x4350868f0dca 0x7c2eb832300b2 0x11d41eb84cf04fa 0x7e01a824b0f36) (w 0x7a014c3d70e35 0xe4c1c0401f89b2 0x1e6c2eb8339003e 0x9a00fc03507ae))))) (q (q (q (q (w 0x29400b40398332 0xf5c26783bf0e36 0xb9401340178752 0x1b24375803b8332) (w 0x92c34786af0c6e 0xb74016800d09b2 0x7c23d8113002e 0xd41eb879b0006)) (q (w 0xd4438d807a801b 0xea41a7840902c2 0xb743b2403d87ea 0xe840058199004e) (w 0x1a3c31b86af0dd6 0x133c001803d0496 0x3401a84d907ae 0x1124009400b803e))) (q (q (w 0x4e1d485fe801b 0x13dc024807f0709 0x17f425d80b30c16 0x175c19c84cf04fa) (w 0x9541d0879b07ae 0x7e01a80130e72 0x1b94326814f0061 0xe843cd847507ae)) (q (w 0x19d406a81db0f06 0x69c00f83df09b2 0x4c39c83d7099e 0x136435780350016) (w 0x7614d801c8017 0x2f4300861b0eb6 0x1e9400e87a0803f 0x16fc2dd85670bd2)))) (q (q (q (w 0x12ec24c849b0ef6 0x1b243758765003e 0x7626c8255017a 0xb74016873907e2) (w 0x2c23d8113002e 0xd41eb80030f36 0xe9c3cc400b8fee 0x1ce41d0801c803f)) (q (w 0x7c00184cf007a 0xd41eb800b07ea 0xe9c2ff400b8fee 0xb74006401d88aa) (w 0xd41eb800b003a 0x193c20281268017 0x1fc04680fd0bb2 0xfe433286050962))) (q (q (w 0xcf4267827d07c6 0x12d43cd83d70bae 0x1342006c20b0dce 0x760e5807b08e6) (w 0xf5c26781250709 0x18e4006840f003a 0x133c00186a30026 0xce418d800b0036)) (q (w 0xd43cd83d70bae 0x1294244816e801b 0x54435a802501fe 0x4cc3d2823b090a) (w 0x13cc38285450cee 0x15bc2b885730a4a 0x9340a78203057a 0x1da009c2a3017a)))))) (q (q (q (q (q (w 0x8941138051040e 0x16f41c181670156 0xa41ef85d7074e 0x19e41eb84cf01aa) (w 0x1764202806c803b 0x7c403f8625005e 0xaf43cb802b01ba 0x5422d856f0a22)) (q (w 0x4c348801d0d96 0x2408582a300fa 0x1aec1f183f90cca 0x9f423a86f90dea) (w 0xcf418e86e70036 0x76c147879b0bae 0x19e41eb84cf01aa 0x9341ef864f029e))) (q (q (w 0x260148639017a 0x59c10380230709 0x1fc008401387be 0x4c0af8625070a) (w 0xe401386910322 0x1bb423286cb05ca 0x103c2048393074e 0x35431c824d0012)) (q (w 0x1be433c800d0052 0xce400d800b099e 0xd43cd83d70bae 0x16b2004c00b0d62) (w 0xc2678017007a 0x84288400d87ae 0x16b4172879707ea 0x1bb41df86cb002a)))) (q (q (q (w 0xa64046827905ba 0xc267864f0122 0x18e405e824d07ae 0x1a8c3cd847b001a) (w 0x12643d086ec8007 0x37404180330f86 0x3c1c986cb006e 0x80c31281630032)) (q (w 0xaf4249820503fe 0xccc2f485170ade 0x15842b1856509e6 0x199415181490b82) (w 0x1a8c1058003000a 0x133c13e86f90d76 0x2f4126841907ae 0x2423d800d0c72))) (q (q (w 0xe00580350f36 0x1636580150075 0x1d6c0db85110e9d 0xbf2007c48103d2) (w 0x6dc01780dd0d32 0x108c00784d103ce 0x332007c2e50596 0x4435e86250086)) (q (w 0x1f1c03f809f044a 0xf5c2678679070a 0x9c0c68191001e 0x1bb400282e50d22) (w 0xf7c06a864f029e 0x19e412680bd0006 0x5436584cf0df2 0x18e41eb800705ba))))) (q (q (w 0x1e6c004847b001a 0x2c358800b006a 0x1b2c1d382da8007 0xf5c2eb86e708a2) (w 0xfc36540058df2 0xf5c001800505ba 0xe00586f9006a 0x436884d90d9d)) (q (w 0x136436940018006 0x1b5400084d68007 0x1d7c0008002800b 0xa) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h64 h120 h122 h123 h127
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u127 (R u123 (R u121 Z3026 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3036 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3037 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3038 121) 123) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2353793 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u32 Z1199 32),(R u64 Z2438 64),Z3858⟩,⟨Z460,(R u32 Z1503 32),Z2806,Z4020⟩,⟨Z622,Z1844,Z3375,Z622⟩,⟨Z901,(R (R Z2164 u105 105) u122 122),Z3637,Z901⟩⟩,⟨⟨(R u1 Z91 1),Z1313,Z2565,Z3912⟩,⟨Z496,(R u32 Z1558 32),(R u57 Z2925 57),(R Z4046 u120 120)⟩,⟨Z695,(R u101 (R Z1904 u69 69) 101),Z3454,Z695⟩,⟨Z959,Z2233,Z3670,Z959⟩⟩,⟨⟨Z164,(R Z1367 u59 59),Z2651,Z3944⟩,⟨Z528,(R u37 (R u1 Z1672 1) 37),(R Z3129 u63 63),Z4105⟩,⟨Z777,(R u37 Z1959 37),Z3505,Z777⟩,⟨(R u21 Z1046 21),Z2329,Z3733,(R u21 Z1046 21)⟩⟩,⟨⟨Z334,Z1410,Z2667,(R Z3974 u115 115)⟩,⟨Z597,Z1765,Z3318,Z4139⟩,⟨Z816,Z2048,Z3574,Z816⟩,⟨(R u21 Z1143 21),Z2375,Z3778,(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1232 u96 96) u120 120),(R Z2482 u128 128),Z3863⟩,⟨Z469,(R u32 Z1512 32),(R Z2832 u63 63),Z4026⟩,⟨(R Z665 u69 69),Z1869,Z3412,(R Z665 u69 69)⟩,⟨Z920,(R Z2191 u59 59),Z3644,Z920⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1336 u89 89) u122 122),(R (R Z2591 u113 113) u122 122),Z3918⟩,⟨Z501,Z1570,(R (R u57 Z2929 57) u59 59),(R Z4053 u91 91)⟩,⟨Z723,(R u37 Z1908 37),Z3465,Z723⟩,⟨Z992,Z2262,Z3707,Z992⟩⟩,⟨⟨Z181,Z1398,Z2655,Z3953⟩,⟨Z533,(R u101 (R u65 Z1698 65) 101),Z3204,(R Z4110 u120 120)⟩,⟨(R u32 Z783 32),(R u37 Z1971 37),Z3515,(R u32 Z783 32)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2340,Z3749,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z379,Z1434,(R u37 (R u21 Z2710 21) 37),Z3982⟩,⟨Z603,Z1782,Z3323,Z4146⟩,⟨(R u21 (R u1 Z836 1) 21),(R u57 Z2070 57),Z3606,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1159 85),Z2389,Z3789,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z1248 57),(R Z2486 u128 128),Z3868⟩,⟨Z474,Z1536,(R u64 Z2867 64),(R Z4031 u124 124)⟩,⟨Z677,(R u37 Z1876 37),Z3432,Z677⟩,⟨Z936,(R Z2196 u59 59),Z3652,Z936⟩⟩,⟨⟨Z149,Z1343,(R Z2615 u59 59),Z3931⟩,⟨Z515,(R u32 Z1609 32),(R u57 Z2952 57),(R (R Z4062 u91 91) u124 124)⟩,⟨Z743,Z1931,Z3491,Z743⟩,⟨Z1015,Z2276,Z3713,Z1015⟩⟩,⟨⟨Z186,Z1402,Z2659,Z3959⟩,⟨(R (R Z563 u91 91) u107 107),Z1727,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z4121 u124 124)⟩,⟨(R u32 Z791 32),(R u101 Z1987 101),Z3525,(R u32 Z791 32)⟩,⟨(R u21 Z1077 21),Z2353,Z3756,(R u21 Z1077 21)⟩⟩,⟨⟨(R u1 Z408 1),(R u21 Z1461 21),(R u101 (R u85 Z2736 85) 101),Z4002⟩,⟨Z612,(R (R Z1812 u107 107) u115 115),Z3331,(R Z4154 u120 120)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2132,Z3615,(R u85 (R u65 Z862 65) 85)⟩,⟨Z1182,(R u127 Z2411 127),Z3822,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1309,Z2541,Z3874⟩,⟨Z479,(R Z1547 u96 96),(R u57 Z2916 57),Z4038⟩,⟨Z687,(R u37 (R Z1888 u5 5) 37),Z3439,Z687⟩,⟨Z945,Z2226,Z3663,Z945⟩⟩,⟨⟨Z158,(R Z1363 u59 59),Z2647,(R Z3937 u124 124)⟩,⟨Z520,(R u64 (R u32 Z1621 32) 64),(R u64 Z3070 64),(R Z4096 u120 120)⟩,⟨Z761,(R u101 Z1937 101),Z3498,Z761⟩,⟨Z1039,(R u37 Z2290 37),Z3719,Z1039⟩⟩,⟨⟨Z262,(R u32 Z1406 32),Z2663,Z3968⟩,⟨Z588,Z1735,(R u64 (R u32 Z3282 32) 64),(R Z4134 u115 115)⟩,⟨Z807,Z2011,Z3564,Z807⟩,⟨(R u85 Z1111 85),Z2369,Z3773,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z434 65),(R u85 Z1481 85),Z2770,(R Z4012 u124 124)⟩,⟨Z616,Z1822,Z3341,(R (R Z4162 u120 120) u124 124)⟩,⟨Z896,Z2140,Z3619,Z896⟩,⟨(R u32 Z1193 32),(R u127 Z2418 127),Z3830,(R u32 Z1193 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u32 Z1200 32),Z2439,Z3859⟩,⟨Z462,Z1506,Z2813,Z4021⟩,⟨(R Z642 u5 5),Z1865,Z3395,(R Z642 u5 5)⟩,⟨Z903,(R (R Z2166 u105 105) u122 122),Z3639,Z903⟩⟩,⟨⟨(R u1 Z92 1),Z1314,Z2579,(R Z3914 u120 120)⟩,⟨Z497,(R u32 Z1559 32),(R u57 Z2926 57),(R Z4047 u124 124)⟩,⟨Z697,Z1905,Z3458,Z697⟩,⟨Z962,Z2238,Z3674,Z962⟩⟩,⟨⟨Z173,Z1394,Z2652,(R Z3945 u91 91)⟩,⟨Z530,(R u37 (R u1 Z1677 1) 37),Z3158,Z4106⟩,⟨Z779,(R u37 Z1960 37),Z3506,Z779⟩,⟨(R u21 Z1048 21),Z2330,Z3742,(R u21 Z1048 21)⟩⟩,⟨⟨Z343,(R u32 Z1412 32),Z2689,(R Z3977 u120 120)⟩,⟨Z600,Z1770,Z3319,(R Z4141 u115 115)⟩,⟨Z818,Z2055,Z3577,Z818⟩,⟨Z1154,Z2382,Z3780,Z1154⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u57 Z1239 57),Z2483,Z3864⟩,⟨Z470,(R u32 Z1514 32),(R u127 Z2852 127),(R Z4027 u115 115)⟩,⟨(R Z668 u69 69),Z1870,Z3413,(R Z668 u69 69)⟩,⟨Z923,(R Z2193 u59 59),Z3645,Z923⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1338 u89 89) u122 122),(R Z2593 u122 122),Z3923⟩,⟨Z505,(R Z1579 u63 63),(R u57 Z2948 57),(R Z4056 u91 91)⟩,⟨Z724,(R u37 Z1910 37),Z3467,Z724⟩,⟨Z1011,Z2267,Z3708,Z1011⟩⟩,⟨⟨Z182,(R u32 Z1399 32),Z2656,(R Z3954 u115 115)⟩,⟨Z539,Z1712,(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z4111 u124 124)⟩,⟨(R u32 Z785 32),(R u37 Z1972 37),Z3519,(R u32 Z785 32)⟩,⟨(R u85 Z1060 85),Z2346,Z3752,(R u85 Z1060 85)⟩⟩,⟨⟨Z400,(R (R (R Z1442 u91 91) u96 96) u124 124),(R u37 (R u21 Z2716 21) 37),Z3984⟩,⟨Z604,Z1785,Z3325,(R (R Z4150 u115 115) u120 120)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u57 Z2074 57),Z3608,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1166 85),Z2395,Z3791,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z1251 57),(R Z2487 u128 128),Z3870⟩,⟨Z475,Z1544,(R u64 Z2868 64),Z4032⟩,⟨Z678,(R u37 Z1879 37),Z3433,Z678⟩,⟨Z941,Z2223,Z3656,Z941⟩⟩,⟨⟨Z150,Z1353,(R Z2616 u59 59),(R Z3933 u115 115)⟩,⟨Z516,(R u64 (R u32 Z1610 32) 64),(R u57 Z2954 57),(R Z4063 u91 91)⟩,⟨Z747,(R u101 Z1932 101),Z3493,Z747⟩,⟨Z1036,(R u37 Z2278 37),Z3715,Z1036⟩⟩,⟨⟨Z187,Z1403,Z2660,Z3962⟩,⟨Z565,Z1729,(R u64 Z3275 64),(R (R Z4129 u107 107) u120 120)⟩,⟨(R u32 Z794 32),(R u101 Z1995 101),Z3543,(R u32 Z794 32)⟩,⟨(R u21 Z1081 21),Z2354,Z3757,(R u21 Z1081 21)⟩⟩,⟨⟨(R u1 Z414 1),(R u21 Z1462 21),(R u101 (R u85 Z2742 85) 101),(R Z4009 u120 120)⟩,⟨Z613,(R (R Z1817 u107 107) u115 115),Z3335,(R Z4155 u120 120)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2135,Z3616,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u32 Z1187 32),Z2412,Z3823,(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1310,Z2551,Z3875⟩,⟨Z480,Z1553,(R u57 Z2917 57),Z4041⟩,⟨Z689,(R u101 Z1889 101),Z3445,Z689⟩,⟨Z946,Z2227,Z3665,Z946⟩⟩,⟨⟨Z159,(R Z1364 u59 59),Z2648,Z3938⟩,⟨Z521,(R u64 (R u32 Z1626 32) 64),(R Z3076 u59 59),(R Z4097 u124 124)⟩,⟨Z772,(R u101 Z1939 101),Z3500,Z772⟩,⟨Z1040,(R u37 Z2296 37),Z3721,Z1040⟩⟩,⟨⟨(R Z270 u5 5),(R u32 Z1407 32),Z2664,Z3969⟩,⟨Z589,Z1749,(R u64 (R u32 Z3283 32) 64),Z4135⟩,⟨Z808,Z2030,Z3569,Z808⟩,⟨Z1129,Z2371,Z3774,Z1129⟩⟩,⟨⟨(R u65 Z437 65),(R u85 Z1487 85),Z2796,Z4014⟩,⟨Z617,Z1839,Z3351,(R Z4163 u120 120)⟩,⟨Z897,Z2141,Z3620,Z897⟩,⟨Z1194,(R u127 Z2424 127),Z3833,Z1194⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u32 Z1202 32),Z2468,Z3861⟩,⟨Z463,Z1510,(R Z2827 u63 63),Z4022⟩,⟨(R Z644 u5 5),Z1866,Z3399,(R Z644 u5 5)⟩,⟨Z906,(R (R Z2168 u105 105) u122 122),Z3641,Z906⟩⟩,⟨⟨(R u1 Z100 1),Z1326,Z2580,(R Z3915 u124 124)⟩,⟨Z498,(R u32 Z1561 32),(R u57 Z2927 57),Z4048⟩,⟨Z709,(R u37 Z1906 37),Z3460,Z709⟩,⟨Z968,Z2239,Z3689,Z968⟩⟩,⟨⟨Z175,(R u32 Z1395 32),Z2653,Z3949⟩,⟨Z531,(R u37 (R u1 Z1678 1) 37),Z3178,(R Z4107 u115 115)⟩,⟨(R u32 Z780 32),(R u37 Z1969 37),Z3510,(R u32 Z780 32)⟩,⟨(R u21 Z1050 21),Z2335,Z3745,(R u21 Z1050 21)⟩⟩,⟨⟨Z344,(R u32 Z1413 32),(R (R (R Z2694 u115 115) u120 120) u124 124),(R Z3978 u124 124)⟩,⟨Z601,Z1773,Z3321,(R Z4144 u120 120)⟩,⟨Z821,(R Z2060 u120 120),Z3578,Z821⟩,⟨(R u85 Z1156 85),Z2383,Z3783,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u57 Z1242 57),(R Z2484 u128 128),Z3865⟩,⟨Z471,Z1517,(R (R Z2855 u115 115) u120 120),Z4028⟩,⟨(R Z669 u69 69),(R u37 Z1873 37),Z3424,(R Z669 u69 69)⟩,⟨Z924,(R Z2194 u59 59),Z3647,Z924⟩⟩,⟨⟨Z139,(R (R Z1339 u89 89) u122 122),Z2604,(R Z3924 u91 91)⟩,⟨Z512,(R u127 Z1595 127),(R u57 Z2949 57),(R (R Z4058 u91 91) u115 115)⟩,⟨Z731,(R u37 Z1911 37),Z3488,Z731⟩,⟨Z1013,(R (R Z2270 u107 107) u124 124),Z3710,Z1013⟩⟩,⟨⟨Z183,(R u32 Z1400 32),Z2657,(R Z3957 u120 120)⟩,⟨Z543,Z1723,(R (R (R Z3206 u122 122) u125 125) u128 128),Z4112⟩,⟨Z788,(R u101 Z1985 101),Z3521,Z788⟩,⟨(R u85 Z1066 85),Z2347,Z3754,(R u85 Z1066 85)⟩⟩,⟨⟨Z405,(R (R (R Z1445 u91 91) u96 96) u124 124),(R u37 (R u21 Z2719 21) 37),(R Z3986 u91 91)⟩,⟨Z606,Z1788,Z3327,(R (R Z4151 u115 115) u124 124)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2117,Z3613,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1169 85),Z2400,Z3792,(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1256,(R u57 Z2490 57),Z3871⟩,⟨Z477,Z1545,(R u64 Z2877 64),(R Z4034 u91 91)⟩,⟨Z681,(R u37 Z1880 37),Z3436,Z681⟩,⟨Z943,Z2224,Z3658,Z943⟩⟩,⟨⟨Z151,Z1355,(R Z2618 u59 59),Z3934⟩,⟨Z518,(R u32 Z1614 32),(R u57 Z2955 57),Z4080⟩,⟨Z748,(R u101 Z1934 101),Z3495,Z748⟩,⟨Z1037,(R u37 Z2284 37),Z3716,Z1037⟩⟩,⟨⟨Z258,Z1404,Z2661,Z3963⟩,⟨Z566,Z1732,(R u64 (R u32 Z3277 32) 64),(R (R Z4130 u107 107) u124 124)⟩,⟨(R u32 Z796 32),(R u101 Z2000 101),Z3559,(R u32 Z796 32)⟩,⟨(R u21 Z1082 21),Z2358,Z3763,(R u21 Z1082 21)⟩⟩,⟨⟨(R u1 Z420 1),(R u21 Z1467 21),Z2753,(R Z4010 u120 120)⟩,⟨Z614,Z1818,Z3337,(R Z4156 u124 124)⟩,⟨Z883,Z2138,Z3617,Z883⟩,⟨Z1188,(R u127 Z2416 127),Z3825,Z1188⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1311,Z2562,Z3881⟩,⟨Z488,(R u32 Z1554 32),(R u57 Z2918 57),Z4042⟩,⟨Z690,(R u101 Z1891 101),Z3449,Z690⟩,⟨Z954,Z2231,Z3666,Z954⟩⟩,⟨⟨Z161,(R Z1365 u59 59),Z2649,Z3940⟩,⟨Z522,(R u32 Z1627 32),(R u57 Z3112 57),(R Z4098 u124 124)⟩,⟨Z775,(R u101 Z1941 101),Z3501,Z775⟩,⟨Z1041,Z2299,Z3722,Z1041⟩⟩,⟨⟨Z284,Z1408,Z2665,Z3972⟩,⟨Z590,Z1752,(R u64 (R u32 Z3284 32) 64),(R Z4137 u120 120)⟩,⟨Z810,Z2035,Z3570,Z810⟩,⟨(R u21 Z1130 21),Z2372,Z3775,(R u21 Z1130 21)⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z1500,Z2797,Z4017⟩,⟨Z618,Z1842,Z3352,(R Z4165 u124 124)⟩,⟨Z898,Z2142,Z3632,Z898⟩,⟨(R u32 Z1196 32),(R u127 Z2428 127),Z3835,(R u32 Z1196 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1214,Z2470,Z3862⟩,⟨Z466,(R u32 Z1511 32),(R Z2830 u63 63),Z4025⟩,⟨Z648,Z1868,Z3408,Z648⟩,⟨Z908,Z2188,Z3642,Z908⟩⟩,⟨⟨(R u1 Z103 1),Z1331,(R (R Z2589 u113 113) u122 122),Z3916⟩,⟨Z499,Z1565,(R u57 Z2928 57),(R Z4052 u91 91)⟩,⟨Z719,(R u37 Z1907 37),Z3463,Z719⟩,⟨Z989,Z2260,Z3690,Z989⟩⟩,⟨⟨Z177,Z1397,Z2654,Z3952⟩,⟨Z532,(R u101 (R u65 Z1692 65) 101),Z3183,Z4108⟩,⟨Z782,(R u37 Z1970 37),Z3512,Z782⟩,⟨(R u21 Z1057 21),Z2336,Z3746,(R u21 Z1057 21)⟩⟩,⟨⟨Z377,Z1414,(R (R (R Z2698 u115 115) u120 120) u124 124),Z3979⟩,⟨Z602,Z1774,Z3322,(R Z4145 u124 124)⟩,⟨(R Z824 u96 96),(R u57 Z2067 57),Z3579,(R Z824 u96 96)⟩,⟨(R u85 Z1157 85),Z2387,Z3784,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z1245 57),(R Z2485 u128 128),Z3866⟩,⟨Z472,Z1533,(R u64 Z2861 64),(R Z4030 u120 120)⟩,⟨Z671,(R u37 Z1875 37),Z3427,Z671⟩,⟨Z929,(R Z2195 u59 59),Z3651,Z929⟩⟩,⟨⟨Z141,(R Z1340 u122 122),Z2610,Z3928⟩,⟨Z513,(R u127 Z1599 127),(R u57 Z2950 57),(R (R Z4061 u91 91) u120 120)⟩,⟨Z734,(R u37 Z1913 37),Z3489,Z734⟩,⟨Z1014,(R (R Z2273 u107 107) u124 124),Z3712,Z1014⟩⟩,⟨⟨Z185,(R u32 Z1401 32),Z2658,(R Z3958 u124 124)⟩,⟨(R (R Z561 u91 91) u107 107),Z1726,(R (R (R Z3207 u122 122) u125 125) u128 128),(R Z4120 u120 120)⟩,⟨(R u32 Z789 32),(R u101 Z1986 101),Z3524,(R u32 Z789 32)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2348,Z3755,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z406,(R u21 Z1456 21),(R u37 (R u21 Z2720 21) 37),Z3994⟩,⟨Z608,Z1798,Z3328,(R Z4152 u115 115)⟩,⟨(R u21 (R u1 Z849 1) 21),Z2128,Z3614,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1171 85),(R Z2406 u63 63),Z3821,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1288,Z2511,Z3872⟩,⟨Z478,Z1546,Z2882,Z4037⟩,⟨Z684,(R u37 Z1885 37),Z3437,Z684⟩,⟨Z944,Z2225,Z3661,Z944⟩⟩,⟨⟨Z155,Z1358,(R Z2619 u59 59),(R Z3936 u120 120)⟩,⟨Z519,(R u64 (R u32 Z1616 32) 64),(R u57 Z2956 57),(R Z4095 u120 120)⟩,⟨Z749,(R u101 Z1936 101),Z3496,Z749⟩,⟨Z1038,(R u37 Z2287 37),Z3718,Z1038⟩⟩,⟨⟨Z261,(R u32 Z1405 32),Z2662,Z3964⟩,⟨Z567,Z1734,(R u64 (R u32 Z3279 32) 64),Z4133⟩,⟨Z804,Z2009,Z3563,Z804⟩,⟨(R u21 Z1083 21),Z2367,Z3765,(R u21 Z1083 21)⟩⟩,⟨⟨Z429,(R u85 Z1475 85),Z2766,(R Z4011 u124 124)⟩,⟨Z615,Z1819,Z3339,(R Z4157 u124 124)⟩,⟨Z894,Z2139,Z3618,Z894⟩,⟨(R u32 Z1190 32),Z2417,Z3829,(R u32 Z1190 32)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1312,Z2563,Z3897⟩,⟨Z495,(R u32 Z1556 32),(R u57 Z2923 57),Z4044⟩,⟨Z694,(R u101 Z1894 101),Z3451,Z694⟩,⟨Z956,Z2232,Z3668,Z956⟩⟩,⟨⟨Z163,(R Z1366 u59 59),Z2650,Z3943⟩,⟨Z525,(R u37 (R u1 Z1666 1) 37),(R u57 Z3124 57),Z4100⟩,⟨Z776,Z1958,Z3503,Z776⟩,⟨(R u21 Z1044 21),(R (R Z2325 u105 105) u125 125),Z3724,(R u21 Z1044 21)⟩⟩,⟨⟨Z309,Z1409,Z2666,Z3973⟩,⟨Z591,Z1763,Z3317,(R Z4138 u124 124)⟩,⟨Z812,Z2042,Z3572,Z812⟩,⟨(R u21 Z1141 21),Z2374,Z3776,(R u21 Z1141 21)⟩⟩,⟨⟨Z459,(R u32 Z1501 32),(R Z2802 u120 120),(R Z4018 u91 91)⟩,⟨Z621,Z1843,Z3359,Z621⟩,⟨Z899,Z2143,Z3635,Z899⟩,⟨(R u32 Z1197 32),Z2435,Z3854,(R u32 Z1197 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
