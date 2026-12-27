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
private def s2753261 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 16643981379) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1044928033423917192) (lf 103367511432038939215151126) (lf 7852564533)) (node (lf 43432789811215) (lf 855784546461073558) (lf 51133398294557) (lf 3358983)) (node (lf 100615985504407) (lf 112713432342661) (lf 1859683) (lf 3252619)) (node (lf 88521357631641) (lf 14832771277) (lf 876643) (lf 15301640227))) (node (node (node (lf 11074084997) (lf 15772319828) (lf 11074084997) (lf 11074084997)) (lf 11879686309) (lf 48934106603545) (lf 16577781943)) (node (lf 10403094675) (lf 8120606745) (lf 123709890863261) (lf 3309867)) (node (lf 1677910025) (lf 47833655336967) (lf 1062975421309026468) (lf 98966247473176)) (node (lf 1859747) (lf 16040714439) (lf 139104127393965) (lf 116559507521576))) (node (node (node (lf 13356032135) (lf 138553766936676) (lf 13356032135) (lf 13356032135)) (lf 12819226767) (lf 119311441764505) (lf 2072701)) (node (lf 99516071190675) (lf 139100905971885) (lf 123710025195735) (lf 3178833)) (node (lf 50029859676187) (lf 1646665) (lf 66527500755045) (lf 10469531676)) (node (lf 6641602578041397330052) (lf 14027399313) (lf 15906513073) (lf 125356405981236))) (node (node (lf 110512261111941) (lf 29140480991253) (lf 136903761928345) (lf 137454927200446)) (node (lf 7822122132367603810436) (lf 680003) (lf 1843297) (lf 3408225)) (node (lf 103914654638235) (lf 8560262142083443753096) (lf 15638257833) (lf 11275624488)) (node (lf 8486322024707362447522) (lf 102762089264516544363790356) (lf 2056439) (lf 136351656640566)))) (node (node (node (node (lf 1597573) (lf 116561655005256) (lf 1597573) (lf 1597573)) (lf 1433773) (lf 122610110881991) (lf 8121147447)) (node (lf 96217938911367) (lf 1107989974220062870) (lf 51132995575837) (lf 3408153)) (node (lf 118209782161559) (lf 125908377247941) (lf 1876069) (lf 3416479)) (node (lf 123705863938201) (lf 15906611405) (lf 2056427) (lf 1925155))) (node (node (node (lf 13221798021) (lf 15772336214) (lf 13221798021) (lf 13221798021)) (lf 15906218149) (lf 66526426882121) (lf 136905708339416)) (node (lf 14161207443) (lf 8120508441) (lf 139103053717661) (lf 3359035)) (node (lf 119307280507029) (lf 127007486189767) (lf 108203214782563847118798886) (lf 109961363914776)) (node (lf 55528088969221) (lf 1712209) (lf 16040911055) (lf 126455112319016))) (node (node (node (lf 40133852209157) (lf 138553901154406) (lf 40133852209157) (lf 40133852209157)) (lf 11879702697) (lf 136903762043081) (lf 14020088513050675347548)) (node (lf 117110136283283) (lf 1135011022429847708) (lf 15101321431) (lf 3473749)) (node (lf 120407194820755) (lf 99135754527527676485861384) (lf 66527500754985) (lf 136349911810076)) (node (lf 56628540153895) (lf 5839167571) (lf 130857723101360) (lf 136351522422836))) (node (node (lf 7379382255801213173892) (lf 103915996881045) (lf 9150593986187843141784) (lf 1024121)) (node (lf 17044108140551) (lf 1728707) (lf 12986944728738600517712) (lf 3391845)) (node (lf 8117414157133615890572) (lf 1794253) (lf 15638241481) (lf 12215148598)) (node (lf 2751782949) (lf 102762974726248130400518164) (lf 2056419) (lf 14227767363)))) (node (node (node (node (lf 1335443) (lf 126457259802696) (lf 1335443) (lf 1335443)) (lf 1433763) (lf 9076798002144061571222) (lf 2040055)) (node (lf 97317584773257) (lf 8120623157) (lf 123709890977949) (lf 3440927)) (node (lf 100615985488007) (lf 7822338331541218279556) (lf 107598678058756990325784612) (lf 92368640737296)) (node (lf 1008894837821505680) (lf 6376005711) (lf 16980484325) (lf 16644333688))) (node (node (node (lf 2617368583) (lf 126458870415456) (lf 2617368583) (lf 2617368583)) (lf 7449468967) (lf 66526426865737) (lf 16712007896)) (node (lf 46732801122323) (lf 12685107355) (lf 9298154428528259072156) (lf 3424585)) (node (lf 119307817394325) (lf 127007083520135) (lf 128108608413863) (lf 125354526933016)) (node (lf 95119098552453) (lf 123709085573321) (lf 16040714415) (lf 138549740404776))) (node (node (node (lf 79791760605864921497911300) (lf 16913358972) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1466419) (lf 136904298930389) (lf 139104999932092)) (node (lf 99516071190661) (lf 105015642808479) (lf 14967070935) (lf 3408215)) (node (lf 981886983952629915) (lf 114912455614601) (lf 57731139051561) (lf 98966650126366)) (node (lf 96218610196615) (lf 14698586323) (lf 958547) (lf 109963377180726))) (node (node (lf 15944059559941) (lf 846776247694688404) (lf 6376087579) (lf 3187075)) (node (lf 47832446984211) (lf 55530505183301) (lf 123710025179297) (lf 3359079)) (node (lf 1288081172555022350) (lf 1925327) (lf 128108474212521) (lf 13422362659)) (node (lf 92919941079177) (lf 990910679573217428) (lf 1859763) (lf 15033172035)))) (node (node (node (node (lf 1409359877) (lf 138551887888456) (lf 1409359877) (lf 1409359877)) (lf 1925307) (lf 1777753) (lf 2023655)) (node (lf 1543675923) (lf 3691323417) (lf 123709890928845) (lf 3309861)) (node (lf 7895918115861830975622) (lf 1630279) (lf 128108474179749) (lf 86871619387416)) (node (lf 811043) (lf 14027448519) (lf 16980484269) (lf 100066832859176))) (node (node (node (lf 13355786375) (lf 126459138850916) (lf 13355786375) (lf 13355786375)) (lf 16040468655) (lf 66526426767385) (lf 16980598971)) (node (lf 46732801187861) (lf 103916399665309) (lf 53332690001951) (lf 3195211)) (node (lf 972865490711134344) (lf 7896134315035445444742) (lf 9076843046387410583718) (lf 138548666662936)) (node (lf 125905424130181) (lf 14027432137) (lf 16040960209) (lf 109963242962996))) (node (node (lf 110512261111943) (lf 12148170899) (lf 136903762026649) (lf 16040845503)) (node (lf 117108525670533) (lf 860289795624386718) (lf 122609976598687) (lf 3539287)) (node (lf 51129237069845) (lf 7969930299079227113608) (lf 128108608659657) (lf 123155906297886)) (node (lf 127004935774343) (lf 14698569875) (lf 1007699) (lf 125356540198966))) (node (node (lf 112711552966797) (lf 30239992635415) (lf 14967070931) (lf 3326211)) (node (lf 87421443301523) (lf 55531042086981) (lf 1013431976714764448) (lf 3178861)) (node (lf 105014166282383) (lf 1679437) (lf 136904835670185) (lf 14362001443)) (node (lf 128104984289445) (lf 1761367) (lf 8389566565) (lf 15435874371))))) (node (node (node (node (node (lf 1106053) (lf 16644595832) (lf 1106053) (lf 1106053)) (lf 1044931881915957384) (lf 103367511405016791359471638) (lf 7852433461)) (node (lf 43433863667727) (lf 1107989974220161190) (lf 53332555767885) (lf 3178761)) (node (lf 118208171548823) (lf 125908377215173) (lf 6913040483) (lf 3449251)) (node (lf 123705863954589) (lf 15906513101) (lf 1941739) (lf 15302156388))) (node (node (node (lf 13221568645) (lf 136353669906516) (lf 13221568645) (lf 13221568645)) (lf 12685025453) (lf 53332287348809) (lf 16577650871)) (node (lf 12013707411) (lf 335897) (lf 139103322218653) (lf 3375413)) (node (lf 10330573011789929414664) (lf 56630687948871) (lf 1062977070777794724) (lf 100065759117336)) (node (lf 1351717) (lf 16040845519) (lf 9298226494919463764140) (lf 117659019165736))) (node (node (node (lf 7305658333200028598407) (lf 15435915366) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16040583343) (lf 123709622509769) (lf 8389615725)) (node (lf 117108257235091) (lf 139100905971869) (lf 15101321435) (lf 3375445)) (node (lf 102815008792731) (lf 99135754527527676485877828) (lf 57731273498697) (lf 116558702215196)) (node (lf 8412490009117514285188) (lf 15101206673) (lf 130857723298000) (lf 126455917625396))) (node (node (lf 92919001391241) (lf 3557072917) (lf 9150593986187843240136) (lf 135255903944894)) (node (lf 7822230220957683957892) (lf 811075) (lf 53332690051153) (lf 3440993)) (node (lf 103914386186389) (lf 12175328519692063703106) (lf 136904835915945) (lf 12080021539)) (node (lf 8486285992611741450374) (lf 102762974726248130400632852) (lf 2023651) (lf 138550679928886)))) (node (node (node (node (lf 1204359) (lf 117661166649416) (lf 1204359) (lf 1204359)) (lf 1417379) (lf 122609976533143) (lf 7986798679)) (node (lf 113810124955783) (lf 9076653868811560468630) (lf 68725718556701) (lf 3440925)) (node (lf 100615985488019) (lf 117111747289221) (lf 107598678076773038304280644) (lf 3441021)) (node (lf 123705863938193) (lf 8707854109071898083468) (lf 1941613) (lf 1335403))) (node (node (node (lf 7231862348606289805445) (lf 136353804124246) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12684992653) (lf 48934106505241) (lf 16712122600)) (node (lf 7748434236364146507923) (lf 1414197357163462682) (lf 139103053652125) (lf 3547567)) (node (lf 88520954929289) (lf 113812943986823) (lf 108203214755541699262988326) (lf 116558433779736)) (node (lf 55528894275589) (lf 53331750412361) (lf 16040911023) (lf 11275165736))) (node (node (node (lf 40133852274697) (lf 16643981419) (lf 40133852274697) (lf 40133852274697)) (lf 11879686313) (lf 119311441666201) (lf 139104127525053)) (node (lf 86321931657349) (lf 105015911309471) (lf 15101321423) (lf 3490133)) (node (lf 120409073901723) (lf 128106595147973) (lf 57731273269289) (lf 138548935098396)) (node (lf 56628540137479) (lf 6107603027) (lf 130857454665904) (lf 138550545711156))) (node (node (lf 7379454313395251101828) (lf 103366241173668) (lf 9150593986187708924056) (lf 1024097)) (node (lf 47830836387863) (lf 1859779) (lf 123710025212121) (lf 3424613)) (node (lf 1302559) (lf 1925325) (lf 15638241449) (lf 1597475)) (node (lf 22542605918217) (lf 119311307415701) (lf 2056403) (lf 14228676692)))) (node (node (node (node (lf 1597587) (lf 13422649416) (lf 1597587) (lf 1597587)) (lf 1532079) (lf 9076770979996205891734) (lf 16712130791)) (node (lf 7674638247921714299016) (lf 450601) (lf 139103053766869) (lf 3522847)) (node (lf 118208171532423) (lf 8412634141899923931268) (lf 107598678076773038304034852) (lf 100065222246416)) (node (lf 1335331) (lf 7449747535) (lf 15906676941) (lf 16912449571))) (node (node (node (lf 79187223900077411688054791) (lf 15772418144) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 11879702695) (lf 48933972287513) (lf 8389615675)) (node (lf 46731190542357) (lf 16845873339) (lf 1826911) (lf 3457353)) (node (lf 720660063086346376) (lf 127008023109831) (lf 131407143297191) (lf 126454038577176)) (node (lf 125905692598437) (lf 14027448521) (lf 16040911055) (lf 100067638165556))) (node (node (node (lf 84122371432583) (lf 138555109113976) (lf 84122371432583) (lf 84122371432583)) (lf 3557187603) (lf 123709622493337) (lf 139104060407996)) (node (lf 117108257235077) (lf 12819292335) (lf 122610245099679) (lf 3424599)) (node (lf 981886983818403986) (lf 119311039013061) (lf 66527500509225) (lf 100066161770526)) (node (lf 127005338443943) (lf 14295916691) (lf 974947) (lf 116560447045686))) (node (node (lf 42333143965709) (lf 103366241058964) (lf 14967087323) (lf 3227907)) (node (lf 47830836371463) (lf 55531042054213) (lf 123710025113761) (lf 3408231)) (node (lf 88521357615255) (lf 1794243) (lf 16712016073) (lf 13423108168)) (node (lf 128104984289447) (lf 972894631594852500) (lf 1728691) (lf 15033983072)))) (node (node (node (node (lf 2483101701) (lf 117661971955796) (lf 2483101701) (lf 2483101701)) (lf 1053944579064430754) (lf 53332287348821) (lf 2023639)) (node (lf 1812111379) (lf 434217) (lf 139103322218709) (lf 3227943)) (node (lf 7896026205551422750854) (lf 47834058006599) (lf 1062977070778040516) (lf 10200834072)) (node (lf 1351843) (lf 14966989007) (lf 15906480301) (lf 11274838056))) (node (node (node (lf 11208351879) (lf 15301697636) (lf 11208351879) (lf 11208351879)) (lf 12819226791) (lf 123709622509781) (lf 2056411)) (node (lf 46732801122309) (lf 139100906021045) (lf 52232909938719) (lf 3244363)) (node (lf 972865490711117960) (lf 8486430125394151096454) (lf 9076870068535266164902) (lf 10940022812)) (node (lf 99517413499013) (lf 15101206733) (lf 16040960177) (lf 116560312827956))) (node (node (lf 84122371432581) (lf 12550856883) (lf 136904298930377) (lf 137455464202462)) (node (lf 117110136348821) (lf 1597507) (lf 14967038111) (lf 3211615)) (node (lf 1279072873654468628) (lf 8560226109437932765320) (lf 128108608659625) (lf 136350046027806)) (node (lf 127005875364007) (lf 8043744303020015894674) (lf 811091) (lf 126456051843126))) (node (node (lf 918828892453707908) (lf 105015642841239) (lf 9224371956933029675162) (lf 3350935)) (node (lf 100615582834835) (lf 55531042021381) (lf 1013431976714698912) (lf 3482023)) (node (lf 8191075032088930599054) (lf 7315628109) (lf 9150634525732254580904) (lf 14362632278)) (node (lf 128104447385737) (lf 52232641372183) (lf 8389566549) (lf 15436636262))))) (node (node (node (node (node (lf 1204357) (lf 16912449603) (lf 1204357) (lf 1204357)) (lf 1044931881915941000) (lf 103367511432038939215052822) (lf 8121147495)) (node (lf 113809185431687) (lf 1107989974220161174) (lf 68725987057749) (lf 3522835)) (node (lf 100615582834823) (lf 117111478853765) (lf 15504023779) (lf 3187075)) (node (lf 123705863954585) (lf 14832738501) (lf 1958123) (lf 15435874339))) (node (node (node (lf 11074183301) (lf 138552693194836) (lf 11074183301) (lf 11074183301)) (lf 15906250925) (lf 66526963769431) (lf 2039929)) (node (lf 14161191059) (lf 991273) (lf 139103053717709) (lf 3506485)) (node (lf 88520954929301) (lf 56630687883271) (lf 1892455) (lf 10201096216)) (node (lf 55528357437477) (lf 16040714383) (lf 1957999) (lf 123156577386536))) (node (node (node (lf 1122313) (lf 15772467302) (lf 1122313) (lf 1122313)) (lf 16040452239) (lf 136904298930391) (lf 68727732019293)) (node (lf 99516339626131) (lf 139100905906333) (lf 123710025195679) (lf 3391829)) (node (lf 120407194837147) (lf 99135164195684672269221896) (lf 57731273498665) (lf 117658213859356)) (node (lf 8412526040113556504708) (lf 8265082710607389065360) (lf 130857723297968) (lf 12080472116))) (node (node (lf 110512261243017) (lf 11363716796102272647188) (lf 8265118743802991411352) (lf 1126035162746568894)) (node (lf 1237015) (lf 1614019) (lf 6510338141) (lf 3514795)) (node (lf 103914654638229) (lf 1695949) (lf 128108608430249) (lf 12080930868)) (node (lf 8486322024707295297670) (lf 102762974708232082422267924) (lf 2023635) (lf 13422362691)))) (node (node (node (node (lf 1335431) (lf 123158724870216) (lf 1335431) (lf 1335431)) (lf 1532077) (lf 9076798002144061571270) (lf 7986798647)) (node (lf 927837190414786694) (lf 450613) (lf 123709890978005) (lf 3522845)) (node (lf 118208171532435) (lf 125907840311429) (lf 107598678076773038304280612) (lf 3506557)) (node (lf 123705863905425) (lf 1695823) (lf 68726792429645) (lf 1925283))) (node (node (node (lf 1105927) (lf 138552827412566) (lf 1105927) (lf 1105927)) (lf 15906349229) (lf 53332287332425) (lf 16712122584)) (node (lf 1220629) (lf 12819341499) (lf 8265136760400524181660) (lf 3375433)) (node (lf 119307817394327) (lf 127008023060679) (lf 108203214782563847118569510) (lf 117657945423896)) (node (lf 88253503491431971867082756) (lf 53331750363153) (lf 1958095) (lf 15771959336))) (node (node (node (lf 40134926016521) (lf 16644923512) (lf 40134926016521) (lf 40134926016521)) (lf 11879653521) (lf 136903762043033) (lf 139105000063196)) (node (lf 99516339658901) (lf 12819325111) (lf 123710025097375) (lf 3539285)) (node (lf 837756402579759250) (lf 110514274869385) (lf 66527500738633) (lf 10940039198)) (node (lf 88858040197222780681601030) (lf 5839151123) (lf 129757943038128) (lf 12214362166))) (node (node (lf 7379454317793297612932) (lf 103366241173652) (lf 1794139) (lf 991329)) (node (lf 47832447000599) (lf 1613893) (lf 123710025212065) (lf 3457381)) (node (lf 52228882915351) (lf 1695939) (lf 136904835899593) (lf 1335363)) (node (lf 2751766537) (lf 121510330671253) (lf 2056371) (lf 14362001475)))) (node (node (node (node (lf 873787397950718084) (lf 15772221512) (lf 873787397950718084) (lf 873787397950718084)) (lf 1925295) (lf 9076798002144061472918) (lf 16712130775)) (node (lf 7674638256168252850312) (lf 450585) (lf 121510733455517) (lf 3178789)) (node (lf 118209782210711) (lf 8412670170696942895236) (lf 130307766132933) (lf 9664225296)) (node (lf 303139) (lf 5436465167) (lf 15906676909) (lf 16912769148))) (node (node (node (lf 10134560903) (lf 136354475212896) (lf 10134560903) (lf 10134560903)) (lf 12819243183) (lf 66526963769417) (lf 2072827)) (node (lf 46732801155093) (lf 12819325083) (lf 53332690034775) (lf 3490121)) (node (lf 972865490711134356) (lf 118211393151111) (lf 9076870068535266394310) (lf 15771828248)) (node (lf 99517145063557) (lf 15101206735) (lf 16040911023) (lf 12080144436))) (node (node (lf 92919001325703) (lf 12282405043) (lf 136903762026697) (lf 16846282943)) (node (lf 117110136316053) (lf 12819292319) (lf 14967070879) (lf 3473751)) (node (lf 981886983952621714) (lf 128107668971721) (lf 15638257893) (lf 10603749406)) (node (lf 100616656707719) (lf 14698602707) (lf 974931) (lf 117659958689846))) (node (node (lf 112711552868493) (lf 1499191) (lf 16846135515) (lf 3252619)) (node (lf 47832447049751) (lf 46734143692805) (lf 123709890896033) (lf 3457383)) (node (lf 88521357615247) (lf 1925339) (lf 16712016041) (lf 14227767331)) (node (lf 128104447402121) (lf 990909030104334484) (lf 1126035161941164210) (lf 15301640259)))) (node (node (node (node (lf 2483200005) (lf 123159530176596) (lf 2483200005) (lf 2483200005)) (lf 1417261) (lf 48934106603593) (lf 2023607)) (node (lf 82814444134824463330082835) (lf 434201) (lf 123709890928797) (lf 3309863)) (node (lf 1253401) (lf 56630151028807) (lf 1062977070778040484) (lf 10939990040)) (node (lf 1368227) (lf 16040730831) (lf 139104127590605) (lf 13087604776))) (node (node (node (lf 11208417415) (lf 15772450916) (lf 11208417415) (lf 11208417415)) (lf 11745419407) (lf 119311441764553) (lf 2056379)) (node (lf 83417800140907063963435012) (lf 139100906021021) (lf 52232641437727) (lf 3293515)) (node (lf 17044376608787) (lf 8486466154191170060422) (lf 9076870067985174806694) (lf 92369446043676)) (node (lf 125906229502117) (lf 14027432081) (lf 15906709713) (lf 117659824472116))) (node (node (lf 92919001325701) (lf 12282388627) (lf 123709622395033) (lf 137455464202430)) (node (lf 117110136283269) (lf 565315) (lf 14966972575) (lf 3318163)) (node (lf 1279072873654419468) (lf 8560262138234951729288) (lf 16712016103) (lf 138549069316126)) (node (lf 127005875298439) (lf 1744981) (lf 811059) (lf 12214689846))) (node (node (lf 17043571204103) (lf 105015642742935) (lf 1810525) (lf 3416479)) (node (lf 118207768879251) (lf 117111747322053) (lf 1013431976446263456) (lf 3391859)) (node (lf 8191210140627843104918) (lf 7315496973) (lf 893035) (lf 15033172003)) (node (lf 792726454291169416) (lf 103367511432038939215151174) (lf 8389566517) (lf 1925187))))) (node (node (node (node (node (lf 1335429) (lf 16913031292) (lf 1335429) (lf 1335429)) (lf 10994736881380318609442) (lf 103367511432038389123694614) (lf 8121147479)) (node (lf 96217938927759) (lf 1107986125593821334) (lf 53332555767837) (lf 3178773)) (node (lf 118207768879239) (lf 125907571875973) (lf 8634112179769926238370) (lf 3219847)) (node (lf 88521223381137) (lf 15906480325) (lf 1925347) (lf 15436374118))) (node (node (node (lf 13221666949) (lf 123159664394326) (lf 13221666949) (lf 13221666949)) (lf 12684992677) (lf 53332287348761) (lf 991337)) (node (lf 10403111059) (lf 991257) (lf 121510330736797) (lf 3522869)) (node (lf 84122774184073) (lf 118211393167559) (lf 108203214782563847118798918) (lf 13087473688)) (node (lf 55528894308389) (lf 8781650092566125265038) (lf 1958119) (lf 125355600674856))) (node (node (node (lf 40133852209159) (lf 136354877866086) (lf 40133852209159) (lf 40133852209159)) (lf 8781505959783715618958) (lf 123709622509721) (lf 8389501021)) (node (lf 117108525670547) (lf 851282596235411612) (lf 123710025162959) (lf 3424597)) (node (lf 120407060603027) (lf 99135754527523827993837576) (lf 66527500755017) (lf 123155772080156)) (node (lf 1368103) (lf 1728595) (lf 1071986469257216176) (lf 15772057652))) (node (node (lf 6198790635083801870468) (lf 103915996995749) (lf 9150593986187843240088) (lf 8389599329)) (node (lf 47830433718291) (lf 1630403) (lf 6510338129) (lf 3375461)) (node (lf 8117288054694580748428) (lf 1679555) (lf 16712016101) (lf 12214255651)) (node (lf 1384489) (lf 102762974726246480931749908) (lf 2023603) (lf 13423370312)))) (node (node (node (node (lf 1597575) (lf 125357748158536) (lf 1597575) (lf 1597575)) (lf 1925293) (lf 8191327264458147414166) (lf 7986667575)) (node (lf 927837191354310790) (lf 3691421721) (lf 139103322218715) (lf 3408159)) (node (lf 118209782145171) (lf 125908377182341) (lf 107598382910851810972958756) (lf 3383707)) (node (lf 725166411895472272) (lf 5436465223) (lf 13429788191944845393964) (lf 16643981347))) (node (node (node (lf 4764803079) (lf 125359358771296) (lf 4764803079) (lf 4764803079)) (lf 15906218125) (lf 66526963769429) (lf 136905708339416)) (node (lf 46731190509587) (lf 12685107379) (lf 9298167940976811278492) (lf 3408201)) (node (lf 88520954912905) (lf 118210990497927) (lf 131407277777063) (lf 123155503644696)) (node (lf 99517413531813) (lf 12396576851988690042896) (lf 1958063) (lf 136350717116456))) (node (node (node (lf 40134926082057) (lf 16912449643) (lf 40134926082057) (lf 40134926082057)) (lf 797232803100295312) (lf 123709622493385) (lf 139105000063164)) (node (lf 117108525703317) (lf 12819325087) (lf 15101321375) (lf 3359063)) (node (lf 981871590655615122) (lf 119311039013063) (lf 66527500738601) (lf 92369580261406)) (node (lf 100617059377319) (lf 14430150867) (lf 958563) (lf 13087719478))) (node (node (lf 1155085) (lf 99517749035156) (lf 6376104027) (lf 3162371)) (node (lf 47830836371475) (lf 46734412161093) (lf 123710025179345) (lf 3506533)) (node (lf 1288081172555055126) (lf 1794255) (lf 136904835899561) (lf 1597603)) (node (lf 97318121824421) (lf 990910679573217476) (lf 1859795) (lf 14362894422)))) (node (node (node (node (lf 1089541) (lf 136352864600136) (lf 1089541) (lf 1089541)) (lf 1532067) (lf 9076798001593970114710) (lf 16712130743)) (node (lf 7674638256168252833928) (lf 991287) (lf 139103053766813) (lf 3227941)) (node (lf 118209782145159) (lf 8412670172895966150788) (lf 130307766132901) (lf 136349106503696)) (node (lf 319523) (lf 6375989319) (lf 16980484301) (lf 98967321215016))) (node (node (node (lf 11208302727) (lf 138553498501216) (lf 11208302727) (lf 11208302727)) (lf 11879702671) (lf 53332287234073) (lf 16980599003)) (node (lf 46731190509573) (lf 9224227824150620029082) (lf 53332690001999) (lf 3162443)) (node (lf 972861642219094152) (lf 127008023044231) (lf 9076870068535266394278) (lf 136349643374616)) (node (lf 125906229469349) (lf 123709085556937) (lf 16040960233) (lf 13087703092))) (node (node (lf 110511187370119) (lf 12550840499) (lf 119311307448473) (lf 16577847519)) (node (lf 99516339626117) (lf 12819226783) (lf 14967038159) (lf 3490135)) (node (lf 1286173) (lf 8560262142083443769540) (lf 136904835916005) (lf 13087522846)) (node (lf 127005875314855) (lf 14430134419) (lf 1007715) (lf 123157516910646))) (node (node (lf 112710479093893) (lf 3691307031) (lf 14832853147) (lf 3293443)) (node (lf 47832446984199) (lf 55530236715013) (lf 1013431976714764496) (lf 3506535)) (node (lf 105014166282395) (lf 1053962173398220994) (lf 15638012073) (lf 14228414548)) (node (lf 97318121808009) (lf 990910679573102740) (lf 8121131093) (lf 15302418532)))) (node (node (node (node (lf 10000343173) (lf 126458065109076) (lf 10000343173) (lf 10000343173)) (lf 7315234853) (lf 66526426882133) (lf 16577781975)) (node (lf 10134659219) (lf 991285) (lf 139103322218701) (lf 3244331)) (node (lf 1677910037) (lf 56630687899719) (lf 1044961022799544484) (lf 92369177608216)) (node (lf 1466531) (lf 14966972615) (lf 139104127590573) (lf 109962437656616))) (node (node (node (lf 13355901063) (lf 136354743648356) (lf 13355901063) (lf 13355901063)) (lf 16040452263) (lf 136903762043093) (lf 16846119099)) (node (lf 86321931657363) (lf 103915996946589) (lf 12913153249393756454942) (lf 3342667)) (node (lf 32437673631771) (lf 8486466157489704943750) (lf 1908841) (lf 100066027552796)) (node (lf 125906229436549) (lf 15101206729) (lf 15906709681) (lf 123157382692916))) (node (node (lf 110511187370117) (lf 1482805) (lf 136904298930329) (lf 137455464071358)) (node (lf 6641530511650192507012) (lf 581699) (lf 8265145767599913156766) (lf 3375457)) (node (lf 88521223397525) (lf 8560262142083443769480) (lf 15638257865) (lf 11274616867)) (node (lf 6715398561535624495238) (lf 102762974726248130400632900) (lf 111830139851395718072385586) (lf 15772074038))) (node (node (lf 25840603766799) (lf 135801968320663) (lf 53332555817045) (lf 3547567)) (node (lf 87421443301511) (lf 125907840344261) (lf 1013430876934635680) (lf 3506547)) (node (lf 8191210140627843072142) (lf 14027432133) (lf 909419) (lf 15033720928)) (node (lf 1044931881915957412) (lf 103366625961301253300994070) (lf 7852564565) (lf 1925315))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x215615282970f31 0x215e18f842307f9 0x216619184b707f9 0x14e029805b0029) (w 0x16e14085e70511 0x9ca140c2550509 0x1002144c0d7036a 0x17c00a485b8792)) (q (w 0x1c24374485d80ae 0x10142ea83fe90bf 0x186c26b840c87ff 0x175638786ce880b) (w 0x17c429b48618d5a 0x21404948638bce 0xb6203dc37700f6 0x21632d86610c3a))) (q (q (w 0x21962f285eb0cb5 0xfc42c880270625 0xf4431b864d07de 0x57c050814c90cf) (w 0x5a415881548143 0x17ac1f8415582ce 0x18d4326415f8c9a 0xf2420e83e282cf)) (q (w 0x21ae30d841090d3 0x21b606080d10029 0x103e20785e50829 0xfca437c4c7064e) (w 0x1f2a438c0dd060a 0x1784326487382ce 0x21de0c2813890eb 0x202243cc5030a4d)))) (q (q (q (w 0x208a43dc45908c2 0x21ee43d881708ae 0x1cdc39484550e55 0x117c406487d90f6) (w 0x117440b487f88c2 0x1cba43fc87f106a 0x21fc39b872908b6 0x220e06a83f09103)) (q (w 0x1b0a442c5790c61 0x18b2443c6cf0e1e 0x16440b348898c22 0x22361df84f69117) (w 0x1b7a447c6350ca1 0x221c1f248918e1e 0x107c44ac3fd1127 0x194244bc3c90bee))) (q (q (w 0x86a44cc6350582 0x115c40e489b85ae 0x114c404489d901a 0x1b5244ec89d08ba) (w 0x16a44fc6f50df6 0x22143e848a185aa 0xa12451c7990fc2 0x1b12452c61d05aa)) (q (w 0x15c428d48a78e12 0x224644886ce9153 0x1b1a455c32d0825 0x22be34588ad8e06) (w 0xfba458c15d07ce 0x18d432748b385fa 0x136c1978414916b 0x20f410d44158c36))))) (q (q (q (q (w 0x22de0cd81af036e 0x225a45cc32f081d 0x126c27b48978c0e 0x132445c48bb877e) (w 0x22fe2a0882e917b 0x18c2460c3bf06bd 0x6bc10d48c38ae6 0x231e308862a918b)) (q (w 0x13fa464c2fd07ed 0x185c31748cb877e 0x1f2406a8822919b 0x2346114821a919f) (w 0xd8c35086dd0d79 0x185431646a1840e 0x23560ea828691a7 0x9b246bc6170c59))) (q (q (w 0x236e06488d984b2 0x9ca46ec32f0029 0x16bc2e248df835e 0xf842e883e891c3) (w 0xfa61e783f087c3 0x8022e8c61d0509 0x75402d48e38082 0x239e161865091cb)) (q (w 0x23a61ae837f06bd 0x52475c2210435 0x194a476c7911006 0x23c625588ef8b2e) (w 0x1a9636586e50d49 0x23ce22584611055 0x23cc40b844d1015 0x1bb437d86c89017)))) (q (q (q (w 0x23d628883e511e7 0x18a247bc2cd0435 0x1b9436548f98c22 0x237617388dc8d97) (w 0x23ee0cd819d0401 0x1bc245cc4c11171 0x23fe37388fd8e1e 0x24062f285f3050d)) (q (w 0x13da481c63708f5 0x18741434905893e 0x61426784fc920f 0x15940ec82029213) (w 0x243625188e69217 0xdda487c3870b85 0x13fc1cf8473070a 0x92c102491189fa))) (q (q (w 0x166412585cc9227 0x1d343ab8014922b 0x1d5e31182868e9b 0x245e0ce819f0ed2) (w 0x15dc10282290b89 0x41407d80149233 0x2476381870a9237 0x4ea48fc4a71191)) (q (w 0xc0c28f49218196 0x18fe31f85f49247 0x1ac2492c4550c51 0x18d432d46b18e06) (w 0xaec160821a924f 0x2316462826e9253 0x9ba495c1bb04dd 0x1c24357492d84aa)))))) (q (q (q (q (q (w 0x125c23d492f8d8a 0xb1410d4145828a 0x19ec33c4931857a 0x19ee12c80aa8cf3) (w 0x1ba41ef85db0a15 0x86a33ec67d0d8a 0x9bc13682cb044e 0x1b5a374c2550502)) (q (w 0x31446c46d78dca 0x24ce12d821a91b3 0xf8a49ac6370be9 0x24de30184870172) (w 0x18aa49cc66b0e71 0x14c6298893b8c26 0x24f61e4860f07f9 0x17141cc859b06ed))) (q (q (w 0x170a49fc2e70b96 0x18a24a0c5cb044a 0x25042d14943887e 0x18f410d49458b86) (w 0x252637286b4928f 0x252e14e82950f65 0x1c2a4a6c2f307bd 0x19cc000470b915a)) (q (w 0xea42e146738cea 0x172c1c185a28ceb 0x15441a348ad8b8a 0x25460a1817c929f) (w 0x253a4a9c3d50c7d 0xbcc3e0494f809e 0xbcc3e849558f72 0x95413549578fb2)))) (q (q (q (w 0x256e0e9821a92b3 0x256233fc67f0d4d 0x1a7c10346a7837a 0x1a7e0278346840f) (w 0x86a35dc6bb06c5 0x23124aec2bf0572 0x23162c485ed0566 0x9b24afc85f0d5d)) (q (w 0x89c1364961804a 0x259637d86b292c7 0x1a224b3c59f0a39 0x19bc0004689914e) (w 0x16244a3466f8ce2 0x251e34483e28ce3 0x25a614a82a30f31 0x1cfa4b5c6350cb9))) (q (q (w 0x19ac3d8496d890e 0x25c6187851e92df 0x17d24b9c30f07ed 0x19924bac3d304ba) (w 0x1c3c3564977859e 0x25ee14d87a092f3 0x18c24bec4590c5d 0x18c04a497f88c2)) (q (w 0x260e23086289303 0x25da4c2c3cf0821 0x19409d49778c7a 0x262611382c8930f) (w 0xf6a4c0c24d1301 0x1114314498b8152 0x147c1c3851c931b 0x26461eb85f4931f))))) (q (q (q (q (w 0x17124c9c70f0dcd 0x23a4cac5cb0706 0x262c2fa4997847a 0x16241ba85870ffe) (w 0x4400681189317 0x234e22288d29333 0x1b541f2811f0805 0xd1c35986fb0d92)) (q (w 0x266e24583e28d67 0x1a8609f81410d41 0x18b2344c6890245 0x1574315499d88a2) (w 0x4624d0c613133f 0xd224d1c0050006 0x2474375492f925e 0x9544b089588dd7))) (q (q (w 0xf54260840c923b 0x43c1eb841292c3 0x43c47649a58c46 0x172429785cc934f) (w 0x105c27884128a5f 0x26a644383e289e3 0x1b9437b49ab90b6 0x26b6267865e8dcb)) (q (w 0xf92091c9470245 0x15b431749478bfe 0x26c644f8402935f 0x1bca35ac6e50d69) (w 0x10414346e58e12 0x9447649b3807e 0x9541368959013e 0x26de4308346936b)))) (q (q (q (w 0x4e24dcc5050a6d 0x221c20149bb806e 0xc7c20e8869137b 0x9ba4dfc3c90c16) (w 0x2706068813b0042 0x1b9c1a381ed0a21 0x7b6378870f0d5a 0x1ab624f83b709fd)) (q (w 0x1c2e1f3870b0c91 0x56a4e1c8f30a15 0x162c32749c58282 0x1bd637d86f4938f) (w 0xf92372c6e50d89 0xd041e48955083a 0x272e1da84fc9393 0x13f248bc109122d))) (q (q (w 0x1a824e6c3b5098e 0x394143407f80fe 0x1aa4e7c1c70d43 0x4d41438037003e) (w 0x1bec37649d18272 0x4e400f81348ddb 0x9b415689888df7 0x304029498984de)) (q (w 0x14e0c68139026a 0x19444e9c5ed04d9 0xf7c1f2847d015a 0x17b44e3851293ab) (w 0x144e139826d0346 0x26120a1c143056d 0x152440849858876 0x164432749c78aa6))))))) (q (q (q (q (q (q (w 0x14444c986ce93af 0x140c18f82f30806 0x23ae11a88ea9327 0x2b4066899b0e91) (w 0x3541f949d98bf6 0x27762f8826a93b7 0x276a4efc5f104dd 0xefc2e549e1879e)) (q (w 0x19e400049e38ad2 0x279630c85368cf3 0x24ba4f3c4c1081d 0x279c4158869083a) (w 0xea41da83bb06ee 0x1324207492f9006 0x16bc2d381e293cf 0x27a630e865d0506))) (q (q (w 0xb224f5c2cd0566 0x246c495c9eb1256 0x200c0f38125020a 0x1f840c4864104aa) (w 0xe1418b49ed8526 0x173432c856909ee 0x27be1df83590b92 0x1a2c1fe816d02b5)) (q (w 0x1b1c38487030da2 0x21a418f89f18d8a 0x27bc40b841d137e 0x8b4415860b0792) (w 0x122c16489e7108e 0xab44d981dd0bf6 0x34406a886d119e 0x4dc1408287015a)))) (q (q (q (w 0x954401825f13da 0x1d2430e875b0c82 0xa4c3f081850312 0xb24113826e90d3) (w 0x4ac0978281055a 0x1f8412a861d10d2 0x21a60c486410526 0x26d247bc2d311ed)) (q (w 0xefc29749ed820a 0x8a401b806b03c6 0x1ae13981370376 0x134179892f0b99) (w 0x20fc4f788170af6 0x122c13581bd0452 0x233c4d981dd0bf6 0x34406a812f10da))) (q (q (w 0xb3410d806b015a 0x1874140828705a6 0x97c0f3886913da 0x1f8412a8803109a) (w 0x1c5c0c487490526 0x24ac4f6404d831a 0x200c09281051236 0x6ee0c4864104aa)) (q (w 0xefc423854b102d 0x8b42e285cd0b4e 0x187414082ad0592 0x14be29f81890c82) (w 0x211c2a588c1102d 0x4bc43689b303ba 0xb4c166821b00d6 0x14bc30e8281050e))))) (q (q (q (q (w 0x79c026853f0376 0x1f8412a8803109a 0xb22026c18d0526 0x88c127806b8426) (w 0xb3447589588377 0x6ec4f6861d0502 0x1f8442681e7009a 0x6240c686410526)) (q (w 0x6ee0df826e809b 0x246a297c5a50cb9 0x21a612a88031382 0x30442e861d13a1) (w 0x14e09a813900a6 0x95440181e710d2 0x13614987e1009a 0xf941ef815902dd))) (q (q (w 0x1c3c38186c30d22 0xbcc20086cf0da6 0x1a462ff83c9083a 0x1974367c23f0505) (w 0x1b4e30e863505a6 0x954140823b050d 0x21a61da85ca90bb 0xb0415d86d30435)) (q (w 0x1f8412a884d1183 0x24ae02688530526 0x178431c885d0435 0x193c16688d0925f) (w 0x187431a86d30502 0x2346136826b024a 0x1f8412a884d1256 0x13602688530526)))) (q (q (q (w 0x1344e0891b00a5 0x1f8412a880303ce 0x140c294404d8526 0x24ae310828080a7) (w 0xff24b1c96304dd 0x274618f89bf02da 0x1324f6c4c910d5 0xc08d404d854a)) (q (w 0x222402649ef800a 0x27ce15985f4809b 0x27d615282930fc1 0x8a44fbc8f70501) (w 0x9b413588b50252 0x187412a86d31252 0x27ee281852a93f3 0x27e442949fd863e))) (q (q (w 0x22b24ffc45f109a 0x16bc0ed82330af6 0x23dc14189eb0436 0x79c4da89630c3a) (w 0x414320884d08ba 0x4a4401891b0376 0x117c4fa89ff04aa 0x27da48dc2a5009a)) (q (w 0x9544b189b58c3a 0x182c4fe49eb909a 0x27ae22f89ea93ef 0x211c0ad860b13a1) (w 0x2294143875b03ba 0x1c0c368868b0c3a 0x1b14363848b0e12 0x33443689d90e92)))))) (q (q (q (q (q (w 0x17ec48d89eb015a 0x208c41583c913fe 0x95415288031102 0x117c229844713ea) (w 0x138408e804d0832 0x1a2e12a88c0809b 0x1b161df855f06bd 0xd1a344c68907c1)) (q (w 0x7b2363c6f112f2 0x140c4fb82f30bfe 0x159c3998731063e 0xa0a0f6c53f1342) (w 0x1a844c946f1807a 0x71c0f4860b0bfe 0x159c0f687330e62 0xf2429f86171342))) (q (q (w 0x138444084510e56 0x185c315862d0832 0x1cdc149872304aa 0x7a602682a50546) (w 0x1cdc0f488d30e59 0x13602682a50546 0x235a0f4c275122d 0x1c743b481ed88be)) (q (w 0xa9415182930f22 0x126c1f8404d809a 0x180c05c899a8d43 0x200e1e489aa8e07) (w 0xff2436c02307e5 0xa6c3e448c1863e 0x7b4152804d122f 0x1a4e35586929237)))) (q (q (q (w 0x13448d82930f65 0x116c461491b8536 0x246c151872092f3 0x1b12026c29b009a) (w 0x16bc33846c58662 0x229248dc6630cbe 0x246a4d5c2550202 0x18642d389771136)) (q (w 0x19342f485209137 0x86c167865e8a43 0x178433149d18ce2 0xbcc42046618cc2) (w 0x96408d46639032 0xec4cb411b84aa 0x7860ce81e08077 0xcea19fc2e7067d))) (q (q (w 0xbac283433b85ce 0xce617383388a0f 0xc5a1edc2e907b5 0xb94188431785ca) (w 0xc4e17283128623 0x21ba18ac2e50629 0x6740ef486f8886 0x7960ce81e483bf)) (q (w 0xcf20f1c19d03c5 0x160c2d1433d85ce 0x70e0cd81c28b47 0x7120e0c19b0381) (w 0x185c14041c58336 0x250e30a8942932f 0x27824f5c6170c55 0x66c47549e18882))))) (q (q (q (q (w 0x163e2be858e91d7 0x6b20e6c1970399 0x110c45e41ad832a 0x44e0898414917b) (w 0x27da20ac0591215 0x182c42b490b8a86 0x2166305885890af 0x24624cdc5fb1335)) (q (w 0xb9448849198496 0x24fe107893e9223 0x1ba2433c37310cd 0x3c03d46e990ba) (w 0x264e305899280f7 0xca000c6770001 0x1a1404e40338d02 0xaae35482aa813b))) (q (q (w 0xd8a33bc6b706c5 0x1af41b146818d72 0xd8e35f83628d0b 0x177a354c6fd0bbd) (w 0x1c3c01945df8dfe 0xaae38782aa8067 0x1a32354c7090d51 0x1aac04e468d8d56)) (q (w 0x19de3828676813b 0x1a5a340c7070d01 0x1c0434d46978e02 0x636e80008d37) (w 0x52342c6dd0d09 0xdb400a46ab8ffe 0xba6174801486db 0x52172c2e50029)))) (q (q (q (w 0xb6c00a46b78ed6 0xb9e173801485b7 0x52175c2eb0029 0xdcc00a436786ce) (w 0x1ae63ce801486e7 0x5235ec7f70029 0x1fac00a46bf8fce 0x1bf640380148dbb)) (q (w 0x5237fc7ef0029 0x1fec00a47018f9e 0x1c1e39380148e0b 0x52384c7f30029) (w 0x4c1bb40158f6e 0x1c3e3b783768027 0xdda004c00906ed 0x1e34387400f801e))) (q (q (w 0x1aae3c686aa86ef 0x1ada283c1a10a0d 0x1db416d46b78326 0xbae0d082ea85b7) (w 0x1af235cc7610d71 0x1dcc35f46bd8f06 0x1b763bb86dc8d7f 0x1bfa37ec7950df9)) (q (w 0x1da438046ff8ef6 0x1c163c387048e03 0x1c22383c71d0e0d 0x1d9400a47098efe) (w 0x1c3e1b48866802b 0x264a03dc00300f5 0x2417447278a86 0x21942d6876b801e)))))))) (q (q (q (q (q (q (q (w 0x132c3b5476f87a6 0xf442c185970ede 0x126c1f8815f07a6 0x1b1602b86c48ed7) (w 0xfdc1e9830505d1 0x203a3b7c49b07e2 0xd823c6c5530a9e 0xefc3cec5690606)) (q (w 0x258c01081c28f6f 0x4c47647cf84de 0x1f9e4268009001e 0x15a41df830706c1) (w 0x41407d82e48fd7 0x41407d88ec8fdf 0x75c31085388fe7 0x18e412582c68fef))) (q (q (w 0x1644329864d0b9a 0x165416447fb8ad6 0x9cc137851d04ae 0x1ffe2b581b713be) (w 0x2e438189f1137d 0x1c0e245831f0792 0x201e2c983bb0b85 0x219e26184cb001d)) (q (w 0x105410082210389 0x9b220ac1d90aca 0x17b431e89630592 0x27c612c826e9327) (w 0x23dc2e849f7836e 0xefc2bb835e8ba3 0xa5c14f87b293fb 0x1ee418f87c293ff)))) (q (q (q (w 0x280e2d385c49403 0x90c16c4a058ac2 0x281e31a89270cbe 0x2826334829f0f95) (w 0x1a1625e84bb0d09 0x954505c1b504dd 0x181c20f885a941b 0x132c1da84f6941f)) (q (w 0x284e1e982e49423 0x17fc17d80711161 0xa0c16688ea942b 0x158443182030402) (w 0x285e0eb861d0b4e 0x1c0e20e860b0e05 0x28662d3856110c5 0x2040b7807f02e1))) (q (q (w 0x3ec35c407f82e2 0x3ec00a4081820a 0x75c29b4a1b820a 0x141450fc5a7143b) (w 0x9aa510c61d0ad6 0x2cc1f04a23804a 0x185421f862c944b 0x28a631a865e944f)) (q (w 0x12b20a1c2570285 0xf540a24a2b8712 0xf7a0a2c63709a6 0x186c51444d388fe) (w 0x28be26887e6945b 0x14aa518c6390ca1 0xc9c2024a338392 0xe2424987e6946b))))) (q (q (q (q (w 0x28de31a88b50ca2 0x103a459c4a51165 0x45c4d344d989b2 0xb8416e83de934f) (w 0x163e37c858e9473 0x1b0237cc57d0cee 0x28a21d7c3af0cee 0x8fc49446c185aa)) (q (w 0x197a11fc19d0b0a 0x18d416a861b09b6 0x28f62d385ca9477 0x142a51fc5030a15) (w 0x18144fd4a4186f6 0x290e2c5864c93f7 0x1af2522c02905c9 0x291e0048013001e))) (q (q (w 0x249a522c19b1489 0x166445a4a498b5a 0xb9a526c2c11497 0x76c29b4a4f8026) (w 0x3c37f4a518b56 0x294e41480130012 0x188c19781170825 0x293447b865e94ab)) (q (w 0x125c3f34a578c6a 0xea42744a598956 0x2976196835e94b7 0x297e1d983b90fcd) (w 0xc4a08ac1151149 0x29861f883f3070a 0x2742531c6390c9d 0x293451689270486)))) (q (q (q (w 0x45612a811494cb 0x299e4ac891d0385 0x193a534c5ab0a75 0x29ae10d89290b32) (w 0xc4a536c00f1489 0xfcc1c28a6f8012 0x17a429a4a7187e2 0xf2c2694a738cb6)) (q (w 0x162c23e867c8797 0x134e31a88b50ca2 0x9aa53ac5890cb5 0x29d253bc19f0336) (w 0x217c2854a758b0a 0x134e2ff84d294f3 0x293e193832f149d 0xd7253dc30106c1))) (q (q (w 0x1bf2474c8e9062e 0x161c2834a7d8cd6 0xd7c01183568a0f 0x2a0606483f294ff) (w 0x18a2511ca2304d9 0x112430a8a838ae6 0x121c473873e950b 0x16b44a24a8788fa)) (q (w 0x165c25281669513 0x16bc16b865c9517 0x299e3458a66951b 0x2a3e06d895d04d9) (w 0x2562548c85d1251 0x1a2c533864f0452 0x10643164a678c6a 0x266e059899a9527)))))) (q (q (q (q (q (w 0x149a54ac3870625 0xd0a1c7c393071e 0xd0c3f243938632 0xa0a54bc2df05ba) (w 0x13442064a99839e 0x2a7610f81ac9537 0x200a50fc561143d 0x14c429b4a9f8bee)) (q (w 0xcea550c6110a6a 0x102c19c4aa38742 0x18b2205c03f073e 0x2a9e30a8aa5889a) (w 0x9b2554c4551185 0xec427e4aab819a 0x9040464aad899a 0xdbc262817d02f6))) (q (q (w 0x2abe1468798811b 0x4ea558c39f067d 0x25aa559c05f01a2 0x22243d74ab58c3a) (w 0x2ae633487ae956f 0x9542e882291169 0x1eb44684abb92b2 0x1eb434582550ec2)) (q (w 0xf6c2fa48d18ec2 0x1eb43458aba957b 0x27e44e04abb8ec2 0x9544688abb0102) (w 0xfda040c7610f5a 0x164432648d18936 0x7b414f87ae93f3 0x2222040c0810f2e)))) (q (q (q (w 0x21543d78abb88be 0x2aec55c40818102 0x1c2a040c0810f62 0xf9a2ebc5d70bb6) (w 0x142c2ec86ef0d96 0x175e2fc85d70c92 0x17322ecc3990671 0xdc09b45db8b26)) (q (w 0x4242084649850e 0x2ae602b82e88e17 0x2ada55fc0ff0271 0x2ade04087a50cda) (w 0x2b063cf85470f51 0x70a561c66d0f5d 0x4ea562c0290a32 0x147a563c135006a))) (q (q (w 0x258c0e14ac993be 0x26ac3a741c384de 0x2b0a565c7a30972 0x2043d28ab708c2) (w 0x16540de851c959b 0x1ea43688856959f 0x15742ff82f30cfa 0x164431587a70a7e)) (q (w 0x19442c5847d0c22 0x1e841e486350c9e 0x1e9422684590f46 0x1e7c55b84190102) (w 0x2043d28ac3159a 0x2b4612a826c8cfb 0x2b4e14f88550f2e 0x22d431585b70cb5))))) (q (q (q (q (w 0x2b5625986350c22 0xf543278a2b0ca1 0x188c4d984170bd6 0x34412a8acb0d72) (w 0x4a406680c101aa 0xa7c42a8ad30f2e 0x19f42598ad50f5e 0x19f655b80810f4a)) (q (w 0x217c1f282630a21 0x2532131c5ff114e 0xb5c32f494d8bfe 0x12e431a86110e9e) (w 0xb545574a2b8966 0x1d3c494865f0f2e 0x12e451586350c22 0x1e943b087ad0966))) (q (q (w 0x1b42515c67d0102 0xbcc2818aaf84c6 0x159c3d487a710ae 0x185c315853f0aba) (w 0x10643d2828d0f32 0x2b341ee84630f3e 0x2b2e1fc8ab70102 0x1e9c42b88871299)) (q (w 0x231c2ae85670f52 0x1e5c161873d090e 0xf742318a2b1596 0x2adc20c80810f4a) (w 0xfe433e8acd0f3e 0x1e8422c8ac29457 0x2043d28a2b1587 0xf245614a2b956e)))) (q (q (q (w 0x2adc04087a51456 0x188c0848a909457 0x1ebc14f88550f2e 0x19f451587a3089a) (w 0x19f655b87610f5a 0x18aa42ac5050a39 0x19f44b74a2b8ace 0x1b3a040c0810f4a)) (q (w 0x71c485467d8486 0x185c37889968d9f 0x1a2c32846f184aa 0x159c533496f8c6a) (w 0x185c335862b0f62 0xa9c4b487970f5e 0x1c7c3b087ad053a 0xea42e44a918102))) (q (q (w 0x28961798a24956f 0x78a561c31f07fd 0x87c37c4acb807a 0x164443a8a2a959b) (w 0x2b4e3088a2890eb 0x198432f867d0ce1 0x258c5624ad591ee 0x2b5e17988f4958b)) (q (w 0x2b662ff85030a86 0x1cf639e899b0f61 0x2b6e227830307dd 0xf9256ec3bf0b99) (w 0x4842014adf9386 0x1b242ea8965068e 0x4861e483e50d86 0x1eba570c5ed0cbd))))))) (q (q (q (q (q (q (w 0x20438f82a71342 0x17fc17986b295c7 0x182c18f85670f4e 0x14fc0258ae30f52) (w 0x1e8c1e4841913d6 0x1e7c4ce87a111a6 0x25a430b862d08b6 0xa9c3d78a910f4a)) (q (w 0x1c9a359c0810e3e 0x2b408f892d0346 0xf242ff82f30242 0x249a08fc31f0c16) (w 0x1ec42d2896f09d6 0x1eb42e785fb0a4e 0x1e7c18f860b0ec2 0x18b44ce87a108b6))) (q (q (w 0x1e9446987a30c2e 0x25a44f5853f1522 0xa9c3d7829d0f2e 0x258a090c0810e3e) (w 0x13ac4df8ad5015a 0x1a9a2e7c25508fa 0x1b404a46a7857e 0x78c01d89a30466)) (q (w 0xa0c26784cb09de 0x23dc56a89b50de2 0x1d843d6818b0d4e 0x1494359871104aa) (w 0x116c3cf811f0f4e 0x18b420c899d0f42 0x1e9446987a30c2e 0x1ebc4f5853f1522)))) (q (q (q (w 0x25a414e8797054e 0x1cf2036c0810e3e 0x1eb42e7806d12de 0x48436888a70ec2) (w 0x106420186d50dea 0x18b422d879f063e 0x185c4ce87a10792 0x234c3d1860b12d2)) (q (w 0xa9c3d7829d0f2e 0x2a443d280810e3e 0x86c35380e080db 0xb2c374800b0006) (w 0x2174143874f03c6 0x1b407280eb132e 0x1eb4292811f0f4e 0x27ac29f82550ec2))) (q (q (w 0x1e8420c88d30f46 0x18b422d879f133a 0xa743cb89690c2e 0xa9c3d78a910f4a) (w 0x1ea2036c0810e3e 0xa9c3d7806d1342 0x2892036c0810e3e 0x35c0dd40818866)) (q (w 0x10b417983e0812b 0x4861df84fc823f 0x1c520c5c0ed0805 0xea41e183450096) (w 0x17d2025c2dd05be 0x9c1f843458a0a 0x17449043e187de 0x12142fd8a3889df))))) (q (q (q (q (w 0x1a9e14787b48b9f 0x9cc13682591489 0x1fe4519879a8d67 0xb7c29f855d0aea) (w 0x62a374c6f505c6 0x183c17082df0842 0x1cf62d786608e23 0x916330824502fd)) (q (w 0x13da3a7c4531105 0x13ea3d1c3bf0886 0xefc3f249218786 0x268e14b87cc92df) (w 0x19a44004a259002 0x16cc19485349523 0x9ca572c61915c7 0x169c32d4ae7836e))) (q (q (w 0x19b43f84ae98c32 0x2bb6334880495d7 0x198203bc07702a9 0xad40aac5ad0996) (w 0x127c0a781510026 0x2416d4aef8946 0x2bce1da8af18026 0x22aa57ac2290381)) (q (w 0xb7c51948ab8c3e 0xeec5794a3385c6 0x2bde18183f295e7 0x2be62d684dd0cc1) (w 0x1c92025c04b12dd 0x18d4546496f852a 0xfc41c283f295f7 0x2bfe22c862c95fb)))) (q (q (q (w 0x28ca04bc24d012d 0x2bca519c60d0a96 0x15743144af38ffa 0x1a7c3cd4b018c26) (w 0x2c1624c83f69607 0x1fa438880b51125 0x106422284510fda 0xd1a583c2dd05c2)) (q (w 0xfc2084b099292 0xa643924b0b881a 0xcd619a840e961b 0x14d2587c6150c51) (w 0x18544c64b118b4e 0x2c4e2c8851c931b 0x275258ac3110a3d 0xf9405987410586))) (q (q (w 0xb741708b070f6a 0x1b4445388050832 0x1fc422f87250e22 0x180c05a83e4960f) (w 0x2c0a58bc2dd05c2 0x1f94315853f0ac6 0x259430982dd08b6 0xb7c170818b0daa)) (q (w 0x1fd2581c4190c1e 0x9bc0d181b70e4e 0x2b42ba862b0bce 0xb7417085fb07ca) (w 0x1bd4519879b01da 0x229c58b87b50daa 0x11443f487110da2 0x1f9420c845f0e4a)))))) (q (q (q (q (q (w 0x159c318471188b6 0x2c6e25984f69633 0x62a58ec47d0752 0x183c17082df084e) (w 0x2c8614c879a963f 0x169438a824d0b95 0xd0c29383a9075a 0x1c5617182dd05be)) (q (w 0x2c8e1e7843d1165 0x2002592c3b306c1 0x186c5324b278cda 0x17842f58b0a94cb) (w 0x2cae0b086509653 0x2cb61db82ff06b1 0xed4579c00f15e5 0x193427f86370776))) (q (q (w 0xfda597c7fd0b22 0xba2598c0d50606 0x22e40074b3387a6 0x132427b48b990de) (w 0x2cde1e983f0966b 0x298a578c00f15e1 0x1ff45794a638b22 0x170a579c381076a)) (q (w 0x1ff45784b398b4e 0x2cee11a85c895e3 0xcd259ec5ad15e1 0x17c3f54335820e) (w 0xcbc59688b88fd7 0x2bda45cc057020e 0x13044814b2d87a6 0x13042638af09207)))) (q (q (q (w 0x130c31d847a967f 0xe6c1ce86609683 0x2d162ba86309687 0x15743f28a330ff1) (w 0x22244004a338ae6 0xf545854b479346 0x2d2e06182da9693 0x20143888b030ff1)) (q (w 0x1c943e684450fda 0x268c4008b4708be 0x17a411089668e23 0x24a4531864f0436) (w 0x159c2e185cd0472 0x1ff43b6804b0b22 0x190458385ff0fea 0x259458b87b50e22))) (q (q (w 0x62c36886d5114e 0x1fb43f487250c1e 0x1064222845108be 0x13844d18801168e) (w 0x12e3e682e105be 0x2d2a0c5c3d71155 0x1943e7471181a6 0x22ae31a89d68f9f)) (q (w 0x1f34461846112dd 0x25242718a9692df 0x1b5437b8857129a 0x28cc3fc87f50d92) (w 0x14fc2ae85670dd2 0x12c3f882e10c56 0x1fa420c896f0fca 0x11343f6860f08b2))))) (q (q (q (q (w 0x18aa271c7cd1112 0x138c3cd89a38aea 0x119431844e38c22 0xfac1374a3387ba) (w 0x150c3fa81b70a3e 0x184c31887f90e2a 0x1a9c31585e30bce 0x25941fc8a330fd2)) (q (w 0x2c7c36a86e90dea 0x138c39284370c1e 0x12c3f8896f0fca 0x1c943e68b210f9a) (w 0xb0c4eb404b89c6 0x138c58643eb8c6a 0x18544d144378f9a 0x1e6c02587ed09c7))) (q (q (w 0x172a025ca25086e 0xe742e244378766 0xc0c1ab46138b9a 0x1a9e19383b30ad2) (w 0x15ea374c5b10b89 0x16b42e1457b83ce 0x1f3619d840c8e2b 0x2cc24b7cb430b91)) (q (w 0x11041f44a2588ae 0x134420843e981aa 0xf542084a3387aa 0x2c0e5788b3f152f) (w 0xa1a583c5ef0a35 0x2bd428d4b0d84ba 0x2c5e2f78af58a3e 0x80258fc3bf06c1)))) (q (q (q (w 0x1c545784b2183ae 0x2cbc24f848f15e6 0x1c5633488050b22 0x89c2f884ed15a9) (w 0x275c291851b0c9a 0x201430e86350b22 0x1ff43b687150cd2 0x30c59647158096)) (q (w 0x1c5638a8aea95e3 0x12c38a88cd1001 0x192608286488e2b 0x12a466c1890269) (w 0x1343f84af391ae 0x1c542b5879b0cda 0x28aa38acaf31002 0x111c5754b2d8c2e))) (q (q (w 0x123c59e865a965f 0x164432684eb093e 0x1fc433488050c6a 0x2cc6025861d0cda) (w 0x2292575c45315d5 0x1c52570c2d515c2 0x2cb402547159662 0x1d5238ac7151002)) (q (w 0x12e407281c71142 0x142c23e8a428eab 0x201431a85ff1472 0xb7457f87e90b9e) (w 0x1b0c025861705c6 0x98435445cf8dce 0x100c3aa852a84c3 0x173c2ea88fd07fa))))))))) (q (q (q (q (q (q (q (q (w 0x12c17182e105be 0x15cc4be42e38c16 0x106c21187e90fca 0x22122e7c04b0c2e) (w 0x1f943cd86a988c2 0x173c17185430a8a 0xb8c4cf87f885c7 0x12c33688010c2e)) (q (w 0x18b22e7c7150fea 0x2004226804b0c46 0x173e2e787ed0cda 0x1fc238ac45f0c61) (w 0x1d5602585cf03da 0xa7c400499f9522 0xfba3aac7551473 0x126c0b34a438936))) (q (q (w 0x130c57782b69523 0x295c53588f7111e 0x26ac3698a4d0d16 0x267c402861d0c6a) (w 0x173c3f887fd0eda 0x12c3aa87b504aa 0x1d560eb82868b9f 0x22f24cfc0d504dd)) (q (w 0x9c09b48bd8212 0xf5c4f64aef8046 0x2bb259ec2db1663 0x27b23b7c7110ede) (w 0x1fa40848aed879e 0x106421484310fda 0x188c5814b3f8096 0xc0459e4b038096)))) (q (q (q (w 0x12c084886f1606 0x1dbc3f4486f8b9e 0x1db443787ed083e 0x1dbe59f87e50832) (w 0x22ea437c8bd0095 0xbf4334880510ce 0x21bc3f6841f0fd2 0x1dbc20c85cf0ffa)) (q (w 0x1fb457687e890df 0x21bc3f284290862 0x1064025876f020a 0xd3438881368863) (w 0x4241e7841314aa 0x1fb43f487e50c46 0x1fc4212842f086a 0x10642e7804b0862))) (q (q (w 0x200430b8a928827 0x2bfa209c04b0826 0x10d640084318c2e 0x246a3b7c04b0cd2) (w 0xe1c2cc886711ee 0x126c3b5864d0e22 0x19b43f8861d0c6a 0x173c02587fd0eda)) (q (w 0x10d43b7880515d6 0xb8c3fc44358096 0x28ac31587f50aba 0x185c579845f0fe2) (w 0x2a943f642e38096 0xb8e025861705c6 0xa944004711964e 0x304137476f85c6))))) (q (q (q (q (w 0x19409c47f5836e 0xb8c51c480588ba 0xa7c3da486f8f6a 0xb6c12e87f51177) (w 0x1e6c17188010096 0x24b445d4a398ede 0x173c02580270052 0x23da45dc2e31002)) (q (w 0x15402d82010366 0x22ec3f78a3903aa 0x1ff43b6876f0f36 0x22ee2b585cf0096) (w 0x1dbe45d876f0f35 0xd0418a8b2f15dd 0x4243b784350b9e 0xb8c40086070fda))) (q (q (w 0x279c3f848bb8096 0x1f94225832d0cda 0x1fb43fc81091176 0x200402586070c0a) (w 0x24b43da47e585c6 0x229c3a083e50172 0x100c09d86d10312 0x1fb45228023004e)) (q (w 0x42408280fb0fde 0xb843b682df01ca 0x104c2e7804b05ba 0x1fa417188010bee) (w 0x1fc422e87e5086a 0x1f3c09b42e18e22 0xb7c58d88968827 0x22f43f642dd85ba)))) (q (q (q (w 0x2b406082db05ba 0xb8c40087e90826 0x2bbc18b837f070a 0x1c443f8845d05c2) (w 0x9542e7876f086a 0x1ed216dc86f0096 0xa9414f879b141a 0x9c17188010096)) (q (w 0x10d43b782db062a 0x132432d42db8b9e 0xb862658a4885bb 0x51e1ec81470155) (w 0x2a22171c1b71259 0x1b72209c365076a 0x208400780090026 0x50e1678142886b))) (q (q (w 0x173e06080d10db9 0x1c460db825704d5 0x24c42d582490b89 0x92410147418ca6) (w 0x1884141476d83a6 0xe8401c833e8edf 0xc5a3cdc35706c2 0x14d21f6c02707da)) (q (w 0x7ac1a347cf8c32 0x14ea0f5c90b063e 0x1f962d3853b8c32 0x7023f4c4510c51) (w 0x146c11387ed8052 0x8c40e647ef8a3a 0x25623fcc5270a56 0x18d4345864f0a2e)))))) (q (q (q (q (q (w 0x2ec33c451793d6 0x4c383486f8162 0x225e39a8009001e 0x22ee24783d51205) (w 0x26b20a9c2b502a5 0x2ad215ac5eb0bca 0xab410d48bd91ee 0x240e328864d045a)) (q (w 0x28e6012801f03f9 0x292630d83d51535 0x4ea0a9c15302f5 0x258a0bdc06508ae) (w 0x111c2074a5581a2 0xf243934a898212 0x242c44f83fe8e4f 0x27c35b4a93863e))) (q (q (w 0x73c494891d04da 0x64c4cb86f10506 0x1bc630b82550f12 0x9ac47b81af14cd) (w 0x64c3c482d31252 0x6f447b491d84aa 0xb4c494826b123a 0x247612a87890326)) (q (w 0x299c3c481930a2d 0x247437887890326 0x1bc611181fc8a2f 0x268a48ec66b0ef9) (w 0xa8c3af49978c2e 0x26c64d8852a9537 0x24724cbc9971535 0x1e4c30b862d08be)))) (q (q (q (w 0x145e4cb871b0a2e 0x235248ec0dd1415 0x132454448d5822e 0x2a6e1798510932f) (w 0x28320cac199032a 0x19a43c9419981a2 0x1e3c3c481931252 0x76c4dc4aa58a2e)) (q (w 0x1e4c2d788bc9373 0x1e3c3c481930cd2 0x4d255ac2090a2e 0x2ad455244ed89da) (w 0x4c00486b6954b 0x127c24784cb10ce 0x1e4c30e888f14ae 0x64c33686690efa))) (q (q (w 0x2a9428b878f0f12 0x145e2cb88b48327 0x1ade0c982970ecd 0x1e3a3bec5f304dd) (w 0x15d446346b78d6e 0x64c14987668f13 0x2bda0c9c7890ebe 0x25aa3c9c3cf087a)) (q (w 0x2ad62d38aa58c32 0xc4a0c9c1930d6d 0xe1c18846b78006 0x29a60e98a6895d7) (w 0x1e3a576c4591111 0xe8419c4af3853e 0x1540994b038a6e 0x16b421b4b1b820a))))) (q (q (q (q (w 0x24261df8908886f 0x2c9e0c9829f0ec5 0x652597c5a71541 0x1e043c2890b11fe) (w 0x15cc2b3855d0ee2 0x24220cac53f032e 0xa343b1419788ba 0x65431547718326)) (q (w 0x1e0622d8630832b 0x2c7a3c2c45d1195 0x11744c348cb88ba 0x4cc03284629213) (w 0x2c9c3c74987826a 0x2c9e20c88888f1f 0x1d8c30186110329 0x1fa20cac78f0326))) (q (q (w 0x2bfc3ba47e98c22 0x1c6a0cac617032a 0x64c3b18195053a 0x6543b88766832b) (w 0x1d9e1cd84fe832b 0x1dc61df844f09fd 0x2bca3bac6211371 0x6560c98763032a)) (q (w 0x1c6a4dcc55d165d 0x1d8c14e8631089a 0x15d40ca87790326 0x65414d875e832b) (w 0x13e20c9c1930ec6 0x64c3c741958992 0x62e07e818a8327 0x194a38dc0290621)))) (q (q (q (w 0xeec2e6475f8b32 0xf0c27e47638b2e 0xb6c3924779831a 0xfb61c283ec85b7) (w 0x2bc22e7c0d50b9d 0x112c0c5472588ae 0x1e3e22787b68317 0x27ea362c45d0d89)) (q (w 0x186450f47b78a82 0x1fae22e87ea93f7 0x1db246ac62311a9 0x10f4353476d8ac2) (w 0x287e2b08a688d4f 0x264a387c4930e1d 0x112c45c49938c6a 0x104e1b884129173))) (q (q (w 0x1052393c41d0e4d 0x187452b44158006 0x29a63038a9e94af 0x1c0a50ac0b71429) (w 0x187456a47038c06 0x1d062b08740953f 0x28aa56ac2a500d9 0x9643fa4af18c22)) (q (w 0x1c9e2ff87268feb 0x29a220ac0590829 0x9c4744a69883e 0x153c41c4af386ba) (w 0x1644764b2f8a92 0x120c1b14b3d8f5e 0x1804288447f88fe 0x29b20d3c503034e))))))) (q (q (q (q (q (q (w 0x274c47346018026 0x29b625480db0586 0xf924e3c9c71581 0x125c473426184c2) (w 0x141c2fa4ac18c6e 0x2d1e372890a967f 0x259437681eb0a21 0x253436186c911fa)) (q (w 0x17fc281841d0792 0x2d2e1c3865283d7 0x179c4ed8ac5133d 0x116406a862d0bca) (w 0x14741c2871a958b 0x21d62c888750a36 0x10ac1e680e70805 0x1b02073c60b063e))) (q (q (w 0x146418943cd8c3a 0x211a28ccafd0052 0x149a360c6070c16 0x2d362818527863e) (w 0x17d2523c83d148d 0x291a5a7c6350c3a 0x246a5a8c48f093e 0x249c2d7822d1206)) (q (w 0x19342cb8a470986 0x20f41708b51111e 0x13da5a8c6350f06 0x1d725a9c3bf089e) (w 0x1f2c39c87e31356 0x1540ea820096ab 0x2c00180e296af 0x1a0436d84be81c7)))) (q (q (q (w 0x182c18f8402897f 0x186c1ea84168d03 0x19bc34380bc8db7 0x30409a40bd8326) (w 0xc4c1fa468781fa 0x181c30487d496b3 0x1f84307882a8c13 0x22441ff46098c12)) (q (w 0x7440fe489189d2 0x1d9e3b384f896b7 0x3b407880f70179 0x186c264841696bb) (w 0x10ee21d8a4296bf 0x19e2337c1930cdd 0x64c33946798326 0x60c980008ce7))) (q (q (w 0x81a03fc19300fd 0x64c43742078326 0x1cdc220882a8327 0x10fc22c872c90df) (w 0x754101443f90de 0x1134395486f80aa 0x32c4764b619036 0x1fcc1434b63817e)) (q (w 0x75c590886300ba 0xa6c0364b658c42 0x26404d816e96cf 0x189421f8b608133) (w 0x2d8643182868137 0x14140eb855b0a6d 0xa1c0e7821a96d3 0x2dae2f085ed0c72))))) (q (q (q (q (w 0x171e11482210b8d 0x146028866f0d05 0x736103869b0399 0x1bca341c611124d) (w 0x140c5a682f304c6 0x15409c42638c16 0x1a6e27787f311da 0x1c2256bc50315ad)) (q (w 0x20cc0098009001e 0x165c1dc85c296db 0x2dc633c836296df 0xc6e1d5831b0685) (w 0xf5c311810f0821 0x2d2e1c28b4a96e7 0x2dd6101802103fd 0x1932214c42907f9))) (q (q (w 0x10cc4114b778bda 0x8b40b444338872 0x6744ad4169845e 0xb1a21cc53b045f) (w 0x1aea4adc2090426 0x24ca25bc4b7096a 0x24ce02d85d1039e 0x19925bcc0d10375)) (q (w 0xbbc5b8466591ee 0x1d56310875485df 0xc14069845707ed 0x16141df85c296f7) (w 0x1c6c28e4b7d8b06 0x161c2c1836b0a36 0x1c6e30c8a7486d7 0xce253ac62116d1)))) (q (q (q (w 0x188450e4b698072 0x2dfe2aa8536943b 0x4ea5c0c109050d 0x1aaa5c1c139013e) (w 0x1e025c2c0fb020a 0x2b2c14247818ada 0xbcc0f542858506 0x2e1e069813a9597)) (q (w 0x19325c4c6190cb9 0x146a5c5c5830b12 0x4ca3f6c51d0fda 0x3443554b8d8196) (w 0x13403646ab8182 0x2e4606182e6971f 0x21424ddc03d1375 0xf0c2e14b938cd2))) (q (q (w 0x161c2c28aa0972b 0x2e5e08481389543 0x2e562c185851729 0x2e6610a820f049e) (w 0x2e645cdc66d1065 0x2132550caa1109a 0x2a86550855d15aa 0x2f424084890d75)) (q (w 0x133c4194b998ce6 0x19b44264b9d85b2 0x20f445b851c973f 0x161c2c18219042a) (w 0x161c2c28a1c916f 0x10ee1e7843a943b 0x2a82480c9010821 0x1044f28ba18ac2)))))) (q (q (q (q (q (w 0x2e6a5d1c5870b0a 0x21325d2c71b0992 0x10245d08ba50c62 0xdc45d183390e36) (w 0x16145d0853a8813 0x2e840f987ce9743 0x2e8655085870b0a 0x21343368b9d1711)) (q (w 0x8542c285890a62 0x157c50e871b0432 0x27945508ba10812 0x16145d084090abe) (w 0x40443b44098b0e 0x16a298c06508ba 0x186c16e471b8202 0xa1a16ec5850b12))) (q (q (w 0x9540cc861d170a 0xa9c3ef87c70e6a 0x213250ec297053e 0xa1a550ca1d118e) (w 0x2e7630b82551316 0xb22428cb8b10a1 0x2e86135826f019a 0x2a841278b951735)) (q (w 0x21425cdc215041e 0x20a2428c47d090a 0xdac226883d1596 0x25f4410885111f2) (w 0x211440a854b0c22 0xa8c39a436b8812 0x170c1e0836b10a3 0x2e544198b9b109a)))) (q (q (q (w 0x83c55087ad049e 0xdae2c182150b0a 0xdc416a8aa709bd 0x184432d865d06ea) (w 0x1f7a550c5850b12 0x13845508acb8526 0x2a865cf82a30e6a 0x1eb433685751099)) (q (w 0x26b2550c36b1542 0x2e4a5cac61d05aa 0x2e3a5cdc5831522 0x28765508833143a) (w 0xc7c1798aaf07f9 0x10741e487c70a06 0x20845ce883d102a 0x2e3c4ce856f0af2))) (q (q (w 0xb64414860b0a7e 0x197432d84b3099e 0xb7450e884d0c22 0x16142c48aa11066) (w 0x10244228219042a 0x2a9c39a436b86d6 0xb74419483d8546 0x10be20f842f1052)) (q (w 0x28763368b9b1065 0x196a217c42f1042 0x10419d4aa18c3a 0x20a418f8814955f) (w 0x279a5cdc44708ba 0x2c742144b9d8212 0x252436b894d0686 0xc7c37986f7114e))))) (q (q (q (q (w 0x2e74414890b0792 0xdc440a8aaf05e6 0x20842178605038e 0x150414b87df143a) (w 0x7cc14f87c7116e 0x10244228ad506d6 0x2b541b581f316fa 0xe4433486f8963b)) (q (w 0x10a4237837b043e 0x2534288850b0686 0x229c42f89490dae 0xf2417986f30dee) (w 0x2e6c41488150f6e 0x140c58e844708ba 0x7cc3e388b70a82 0x71c3fe8ad5053e))) (q (q (w 0x1024422860506d6 0x287441085f7085e 0x87c1538734843f 0x231a10fc66d1066) (w 0x87c426836b03e6 0x7aa1bdcb6703e7 0x2a9c55e442f8a96 0x2bfc1bd87c704aa)) (q (w 0x2c2c383750b12 0x7cc0f0861703c6 0x2134204836b042a 0x7cc3d68851043e) (w 0x7862c185850b8a 0x63fc80010d39 0xd0a0f0c57503c1 0x1eb20f9c50b12be)))) (q (q (q (w 0xb5456541e183c2 0x184432e865b09be 0xdd41b885850b12 0x20ca10ac4e103c2) (w 0x7840f38215171e 0x85441e81e0842b 0x856275864c83c3 0x87e2888a9d0a15)) (q (w 0xdae0d482fb0a21 0x1cd40f082a71099 0xdd624d8b8a86e3 0xdee2c285891541) (w 0x1aaa06cc0d912e5 0xdc409a813900aa 0x162410a89268813 0x8565c985830b0a))) (q (q (w 0x18741bd898b09d9 0x160c326837104aa 0x21321bac3750b12 0x85630e81e1042a) (w 0x4dc16481f104e5 0x6240ea86ab06ea 0x8641078409050e 0x83e30e825506e2)) (q (w 0x85410781991709 0x21345c782970fbe 0xfe4419837103c2 0x83c14f87c6841f) (w 0x27f2107c1e1109a 0xb74414421580ca 0x2e32107c833041e 0x19b4107421980ba)))))))) (q (q (q (q (q (q (q (w 0x7f20f0c1e1109a 0x68c0fe420f80ba 0x133c1e642dd838e 0xbe452083de86e3) (w 0x210430e8b5086eb 0x1b21bdc7d9105e 0xdc43df42a98552 0x10263d987510f96)) (q (w 0x2400780130029 0x13ae334873888df 0x13b62c885690b99 0x160e3e5888b0f81) (w 0x14e22c2c1e1125d 0x12245b8458783ba 0x1cfa2c4c0b70902 0x181631a87d7121a))) (q (q (w 0x1f8c34ec255120d 0x255a39ac6690d57 0x15a4291473f9116 0x128c44547ad8b22) (w 0x48622e81208f8f 0x2e223efc66d106d 0x169c5bf47f98b4e 0x1c223fec6190a0a)) (q (w 0x41437e4815820a 0x66c4da80fb1043 0x95449681bb12c6 0x1f2c39c88410fc6) (w 0xb84237482983c2 0x1efc2c1848f093e 0x295c3ee446f83c2 0x146a419c1e10f16)))) (q (q (q (w 0x2bc2c4483d8bd2 0x21162aa851a8b13 0x2112426c59f0381 0x78410d48458a0a) (w 0x1ee0f0807a8437 0x22b2428c1e11221 0x78449848ad83c2 0x24460f0895c916f)) (q (w 0x226a497c1e11289 0x784475489b83c2 0x23de0f088f691d7 0x2742494c1e11251) (w 0x784345493183c2 0x25160f089b48d17 0x285a2e8c1e10ba1 0x784004495d83c2))) (q (q (w 0x3e0f0800e8013 0x219a009c1e10025 0x78452b486783c2 0x25ce0f08a6492bf) (w 0x29c24c5c1e114d5 0x78453749b583c2 0x285e0f08a8e93a3 0x293a50ec1e114cd)) (q (w 0x78454f4a4183c2 0x22e60f088b8949f 0x22f2481c1e11205 0x7843a048bd83c2) (w 0x18060f086008e83 0x10e2332c1e10cc9 0x784117443983c2 0x24ce0f08932845f))))) (q (q (q (q (w 0x20520f0c1e116d5 0x1ff43c34a5781f6 0x1bf2532c19d0f06 0x2400a4a6781f2) (w 0x29be0f38ad494d7 0x9ba538c67d0cc9 0x1f5c3a38255019a 0x1c02547c72f0f7e)) (q (w 0x24a254ec0090026 0x258c13686650cfa 0x1dfc12a861d0c6a 0x23dc32f46658fae) (w 0x1c8c31a88990c3a 0x19f638e87210e72 0x223254fc77f12bd 0x4a427c4aa188ba))) (q (q (w 0x6741378907024a 0x95444c8a4f0336 0x2b2e00986fc957b 0x24009800f0e09) (w 0x29bc154871e963b 0x27609e809c96d7 0x75c5bec5610fc9 0xe5c1c8834296ff)) (q (w 0xe5e44386808723 0x2e160328577163d 0xefc58f83ed09ed 0x15ac5644b898aee) (w 0x16bc4f14b8b836e 0x4c0078a6a93c7 0x6cc2ca852294d7 0xb544994b8d8ad6)))) (q (q (q (w 0x4045704b938202 0x1741024ae18c3a 0x4c35c4b9b8622 0x2a344984b9d8012) (w 0x1cf616b873c973f 0x179c1368ba39252 0x2e9631a8a4d173e 0x281a5d3c68b15a1)) (q (w 0x24c25d4c5e704ae 0x179c5d481af15f6 0x2eae5d3826d04e6 0x3fc045815302fd) (w 0x6dc2b88ac88117 0x293c0d7891282a7 0x3c5654ac98aee 0xa5c3f14acb8012))) (q (q (w 0x24225d7c669175b 0x24441444bb18312 0x293a5d9c1cf0dfa 0x6d401582730456) (w 0x4dc07d86fd000e 0x117412a861d0c92 0x11740328b8900ca 0x29bc3d882ed0cc6)) (q (w 0xc7c5bf88488057 0x1edc4244a4f8632 0x39439a8755038e 0x95413a86070806) (w 0x85622e82148f6f 0x1edc18c8a4f1032 0xf7c36185d511fa 0x142415387390056)))))) (q (q (q (q (q (w 0x12cc20f85f70792 0x19a441b8a6f0f62 0x1bf23dbcbaf0cda 0x1ce43fa8b7916ae) (w 0x21040db856b054e 0x1ec45d782550f6e 0x1ede5048a6f0cd2 0x1c8a504c5af1251)) (q (w 0x257a5bfc2a7052e 0x12cc5bf82a70e3a 0xc842014baf8f6e 0x13d42bb83608643) (w 0x11740328909111a 0x13d6176866512ae 0x19960cf819b04dd 0x255c5c2c45d1709))) (q (q (w 0xbb456a82970fae 0x2ed6284866d175e 0x1f6c5dbc5030a21 0x281c13786190346) (w 0x144c5d282bb1752 0x11745c44bb98cca 0x12fc09e86729777 0x25a238c4710d76)) (q (w 0x11c204bc18d0786 0x25c3898a1500e6 0x1545dd87d10722 0x574380806f005a) (w 0x2b406080d102b6 0xa5c3eb86051772 0x1a344b286ed15aa 0x2ed41ef86cd0d92)))) (q (q (q (w 0x107c2fb83c90a12 0x47416d87b70966 0x28a2037c66d175e 0x24a42f38ba905ae) (w 0x6dc3328ae704de 0x24a40e88200812f 0x3402a89d70ad6 0x1fd404b80d10e02)) (q (w 0x1e643ec8635036e 0xb5c12244bf94de 0x1bc14b84be848b 0x1be5d787b70966) (w 0x12fe31a861d14e1 0x257a35dc665174d 0x123c1ed8b4f0342 0x1aec0608a9f157a))) (q (q (w 0x1c4e12a83f907ba 0x12cc5d7806f0cda 0x3dc190406f8f6e 0x285603789fe8643) (w 0x1c82538c8b70ca5 0x1b945a64a9f854e 0xf244aa87b907be 0x142420f86070bee)) (q (w 0x2b9c2bb8adc95cf 0x169c2cc824b0f86 0x1efc3b2846f11ee 0x18743208a6f0f2e) (w 0x249c514829f0b4a 0x1bc50a866d0c3a 0x223a037c4b30f6e 0x139403747b79746))))) (q (q (q (q (w 0x12fe25f892889cb 0x474302866916a9 0x1f8a50ac4e516fe 0x1da450a848b0f6e) (w 0x1bc23e84b30ea6 0x20dc4848818942b 0xa5c50a4ae78f62 0x2e8e3348836942b)) (q (w 0x13945d7c2970fad 0x1c9c55087d0976b 0x25c13787d90346 0x3c11a8b429543) (w 0x2d040e8838303fa 0x28438084f71687 0x344097813104d2 0x162447a412f8182))) (q (q (w 0x13d40d180f30a06 0x25c1378aa10fb2 0x12c20f85f70792 0x18145378799097a) (w 0x281c30c87db1752 0x1bc23e888f0576 0x2d0a04bc4b302d6 0x1c040a684fb00aa)) (q (w 0x3040688269025e 0x24a450385e5012e 0x223c0ab864d0576 0x1da43f186350c0a) (w 0x11f42598a6f0f32 0x5ac5bf84e500de 0xa5c3348bb5142a 0x4be153872e812f)))) (q (q (q (w 0x295c4a2415789ca 0x16263bf81af036a 0x20dc4ac82c1097d 0x4742c48a8f0916) (w 0x29bc3d2877f02ae 0x9d4272806f0966 0x2a620abc09704aa 0x2b4415f891111ee)) (q (w 0xa1a15fc61d04aa 0x237a25fc19d1332 0x237e16988f71222 0x6bc378c6f104e5) (w 0x241c141812b11ee 0x241a4ccc61d04aa 0x1743784a1583aa 0x41450a46f1835e))) (q (q (w 0x1ec455e8b6a94af 0x1a2c4474a8f94de 0x1cee3a5873b1533 0x19f613a82a70cf9) (w 0x2a8630e827d0cbd 0x2d0e032845d026d 0xf9428880b70359 0x242c37988a710be)) (q (w 0x8745a188190cc6 0x21242818aa1128a 0xf244cc81c703ae 0xb8c537841f0bee) (w 0x9d441481891326 0x1bf20d6c795023a 0x3040688125142a 0x12243428699035a))))))) (q (q (q (q (q (q (w 0x2a3c12a81890e76 0x47455e8b5505b6 0x11f40ab86690cfa 0x25c13a84b300de) (w 0xa0c07d8bb2835b 0x33446f8b1b0502 0x1a163ca861d04aa 0x3ec47b86f10df9)) (q (w 0x187412a89070506 0x11458446998f2a 0x242c18f81330dee 0x71c0eb88491542) (w 0x264c57382f30d32 0x29bc20f88291636 0x1a16342811d04ea 0x3040688a570df9))) (q (q (w 0x19f455e81ad0d0a 0x9540ab8669151e 0x11f425984e5012e 0x11744fe409780de) (w 0x6b645b888e82af 0x18d432f82d31205 0x1f2a33ec61d09cb 0x1ecc30e866909ca)) (q (w 0x12cc04b8765052e 0x2392037c06f08fa 0x92c10d4097820a 0xa8439744e58492) (w 0x1be14f806e8543 0x86a342c1b712b1 0x2d0a168c2d10596 0x196a34cc0651776)))) (q (q (q (w 0xcfc1cf86f18742 0x25ac1d184de8e77 0x23dc49948e59452 0x26662cc81669267) (w 0x295e2dc85af14e1 0x193c2e682391251 0x29c62cb83b916de 0x24a427285af0b91)) (q (w 0x193432783810576 0xada547c6350b2e 0x237c1404aa1859e 0x1d2c3e5861d019a) (w 0x237e3d887950fc6 0x10a573c1af12b1 0x194a021c1d10112 0x92c2cc8205044e))) (q (q (w 0x159419f40898aee 0x13cc1ac8361007e 0x2e9c39c42278996 0x674483876889e7) (w 0x1c742794907833e 0x29a41538b7f015a 0x2c262678ba489e7 0x2dfc39c8a4d1265)) (q (w 0x13cc0728907054e 0x13ce0378b6b0cd2 0x2dfc38e8a990e71 0x13cc23e8669054e) (w 0x2852279c297153e 0x117443b4a9f84aa 0x2b45d387d690ef 0x2dae3bf8a69052e))))) (q (q (q (q (w 0x25142c482c104d5 0x2ebc5d9c77f04aa 0x1e9441b8b6b01ca 0x89c27a4b6b94de) (w 0xfe43f18b8b12ae 0x13d6095812d05da 0xfe433182270055 0x1aec095812d05da)) (q (w 0x255a015c4f505c6 0x198a096c2ed1716 0xb8e09682e30d76 0xb8c484802b1685) (w 0x1b4405688a707be 0x216c5348ad5052e 0x107c30385f70792 0x30400786b88057))) (q (q (w 0x295426584c3093e 0x2514389889912c6 0x29bc3cc87b104aa 0x219c54e44f5920e) (w 0x2ba417086638986 0xc7c54787db0c32 0x1ae63f187d10c6a 0x1ae45d38a4f1031)) (q (w 0xf7c36185d507fa 0x181c2fb83c905c6 0x3944838b43083e 0xc6410a86b88d77) (w 0x75452686fc8d73 0x187412a8945050e 0x1b0c2ea83fd0d72 0x2b406080d107c6)))) (q (q (q (w 0xf2448384f50d76 0x39420f86070bee 0x19a45b582970056 0xae037866d09e6) (w 0xf7c4aa82ed1709 0x1b4423788a70a12 0x181c2fb83c910b6 0x1efc5378797083e)) (q (w 0x253423744f58f96 0x1ee43e5841f0792 0x1d540eb8a1888df 0x17541fe8a010d77) (w 0x181c1e4846f0d86 0x29bc3cb861d083e 0xff418c89fc88df 0x2b41f186c30baa))) (q (q (w 0x11bc0328b4308ba 0x1ecc30e84f501ca 0x107c30385f70792 0xa5c3df8a6f0f2e) (w 0x19b427986690056 0x27c40a402b80de 0x16245d9819904de 0x20dc237cbaf04aa)) (q (w 0x1bf227aca6f0f4a 0x95407d81051416 0x15dc2e545898fc6 0x133c3a94713877e) (w 0x4b434887539772 0x27e43ec87130fa2 0x24a430284e50b5e 0x19944478ba70576)))))) (q (q (q (q (q (w 0x2b542fb85890c6a 0x181c42d86d110be 0x20843f1412d883e 0x13942de82048f33) (w 0xe0c15d826906ee 0x1e6431a864d111e 0x1d9c27c84ff0986 0x3040688129024e)) (q (w 0x49e56a812d024a 0x237c41486911031 0x1f62096c11d16aa 0x5644fc816f0ea6) (w 0x4b431a8ba70c0a 0xf245a182e307ca 0x1b643498ad50bee 0x216c368885f114e))) (q (q (w 0x49c483841f0c0e 0x1bf2096ca6f08fa 0x1f8c39a815983aa 0x1cd62d787128c0b) (w 0xaec494873f09ca 0x181444c888f1266 0x2b406080d107ca 0x229c0938907025a)) (q (w 0x17dc1e4885b0da2 0x11f456a841f0c0e 0x1bdc36b8428824f 0x2124485831f025b) (w 0x1aac40c81c703ae 0x47430387e31052 0x2ee426586628c0b 0x27e436887d910be)))) (q (q (q (w 0xb8c35c8429151e 0x18d430385f70792 0x181456a8ba70fa2 0x11f456a83c91686) (w 0x13d409380e5120e 0x1bc33686690056 0x56435542e389e6 0x9240fe41598fc6)) (q (w 0x24a4380805503a2 0x564447868b04d2 0x241c17180c101a2 0x11f456a812701ca) (w 0x13cc334802b09ea 0x1eda093c06f0cda 0x19945844159899e 0x49e14b812685c7))) (q (q (w 0x2a4c04c80310179 0x55c3dc86911392 0x1744ae87c30e76 0xfe450d8105002e) (w 0x187408e82db0bee 0x1a4c0b886d1114e 0x107c303885b0db2 0x26603280888063)) (q (w 0x27e401889991265 0xa5c4ff84090b06 0x18d43b28a6f0f2e 0x242a018c7bf0f96) (w 0x181c3dc8a01025a 0xa1c0e380990f86 0x92c2c18b77140a 0x1ecc30e89330b32))))) (q (q (q (q (w 0x1d9453787970792 0x49c01880e50f96 0x13cc334802b08fa 0xae14b806f0cda) (w 0xaa018c2530139 0x9140d6402b853e 0x5a40b3406f8946 0x133c03740998946)) (q (w 0x169c12585c480df 0x3c5ce409d8ac2 0x4b60078a9c824f 0x1fda0abc2550ea9) (w 0x14320b4c7550be2 0xbd417741ad8b16 0x94e168871a848b 0xbbe0ec855b0401))) (q (q (w 0xdd217ac06510ed 0xdd642f88a70a06 0xff2214c3b509f5 0x5a2279c31f136e) (w 0x164441e41698ac2 0x23aa27ac9f90ad6 0x25c5ab886f0596 0x75c29488428597)) (q (w 0x14362c0857f038e 0x12cc3348833109d 0x213a294c02b0f8a 0x23dc2bfc669149a) (w 0x95430e878b0506 0x3942bf89448b07 0x143437b86d7141e 0x181c3ee85290b06)))) (q (q (q (w 0x1f1453787ab0f16 0x3345d8402b8056 0xae14b802a8a1b 0xaa294c4a30cf9) (w 0x264499402b853e 0x4040c281348133 0x66c49687648aff 0x1a0444f890a8b07)) (q (w 0x14e658185388c0b 0x198e3a480b30e6d 0x23da355c2ed06b5 0x187414181fd0446) (w 0xedc18083588d73 0x1cfe3f989448e37 0x22c23a9c91115cd 0x1e6624482f900e6))) (q (q (w 0x1e440d781b50e7d 0x1fcc50a88ec8f57 0x80a3eec0d10182 0x2d1c4e447f796d2) (w 0x9543ee48158f82 0x158e2b1893a8fbb 0x23b2410c1b312cd 0x14da414c0f901fe)) (q (w 0x12443f348338b56 0x25940228346907b 0x68c0e386d503fa 0xc7c39386050d02) (w 0x9244568561108e 0x142401583c90b5e 0x924456484385e6 0x19c40a1484f8b5e)))))))))) (q (w 0x74410141438436 0x2acc41448778492 0x138439b8881030a 0xa5439b489f902e) (w 0x1f9c49488ee915b 0x260426684c5010e 0x21e3c889210786 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3991994021096221501340137090413146846458331140),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,810728206269186100),(21,66527433515093),(24,1072080858955935917306779172883),(25,124824173590529663033212935),(29,113260906135695),(33,59848285192545700758487175),(37,1491011),(38,1843241),(40,178283314408939000453610389508),(41,108203214782563847118823462),(45,104465886920854),(53,1135011021691650204),(54,1376296),(55,76472859855129575834230934),(59,4462669916623847844076646281920645),(61,4422080338314117699579800034803847),(63,47522051017484428944768603606655090705),(64,102762421323924269040902169),(66,9224444015624364343454),(67,344406965955945966566035591171151081119864),(68,9335043403727584436360),(69,4503234736435614099234905578946695),(70,557139212270719285252192338054),(74,1031423832416821381),(75,855784545856987271),(76,5132006758056143014919668854079636),(77,1121515609998917656),(78,129757875642537),(80,837758051981418645),(94,163423802254450952530827460612),(108,8449599696438547423365),(113,954862087519248519),(115,12618036865012607426579),(137,972895730502197383),(138,118209782390943),(141,7896021713497137275014),(143,102762421346446116274118676),(144,1013431975439237273),(145,2352987321590326626471749871632392),(147,981897982156013608),(150,981897982156128310),(151,123155503849568),(161,56826192026963158104268957),(162,1139531116677685405),(163,8080475631340185878675),(169,8449514117048363720852),(170,15101190334),(171,1040432131384615062),(172,9335065932171618566303),(175,9335115471769868869780),(179,16980476124),(180,1040440377856041110),(189,7859218291844841676948),(197,1040449724912705683),(201,15089819494550180372486),(202,1013430876934693024),(203,123708548309145),(204,824258248953766021),(211,107598235332395619655786537),(214,107603142224867673034735652),(221,1031423832416747653),(224,810742502202318980),(225,8412530547011919970436),(226,1026919682631049348),(230,262460819745340580137078677510),(239,819750800968704134),(240,76473819180403598646591638),(241,1035923583082487942),(242,1035927981531652230),(244,118209782243481),(245,2109625644956638050465994297081897),(246,136904298651801),(249,19275996696640531701773554442528407620),(259,1783483730447679532),(263,6494015113553259995269),(266,1013420430365892761),(268,6235720159176139391109),(269,102266259734690),(271,59156568563266547544185103954687098884),(275,37389060893647155167031691302432596104),(279,1040433780048076967),(287,1139542110049312935),(290,2150158272886700121074969509773318),(297,6752283041383941660825),(304,4650168178185767948605416452004964240816775205),(305,18278994567687549742903860484079427637),(320,1107989974220185750),(322,74357424264358147099312296),(324,846776247090651269),(336,1008889887535661109),(340,11275280409),(341,1860053720273141786),(346,123709219651743),(351,6752323575429855420564),(357,8560113501852444860551),(360,860288145685758111),(365,548888),(366,792726452276879397),(368,139104731537615),(369,1139534412930867348),(370,887298196832829572),(371,896305396087570564),(372,950348591616016516),(373,124804368744580),(375,8523427179288220205191),(378,8301940149613803806870),(392,954875284611965060),(393,1026932878649892996),(394,1026937276696404100),(395,1026937276964839556),(397,812120101421584155593287475268),(400,846786653429897554816993255431),(410,8191327264457945718919),(412,963883583378350214),(413,1035941177416278150),(414,1035945575462789254),(415,1035945575865442438),(418,9224480049372071608498),(433,15053020595190753755202),(435,923326993851793540),(437,881448370657337264749968433157),(438,932334193106534532),(440,139103321907359),(441,986377388634980484),(442,8458052038247732569181269674049613),(443,119860593524899),(445,1026888891473068086),(455,108203214755541699263078479),(456,99135754559057272326660164),(457,99139259480963673854910532),(459,103064726547790922779271190),(471,262470492148165809933201719312),(485,102762974748767778006278212),(486,139103120580767),(493,981902380739747986),(496,990910679573217413),(500,990910129817165977),(501,139103590326429),(502,125359158239381),(511,12617996333166656798742),(514,972895731106570438),(516,6641386365669414961182),(517,122608969900183),(519,999917878962077846),(521,1135034664748851407),(522,8523422693281852891271),(532,1013431976714690720),(535,255046176864326375480163336233),(536,136903493345433),(537,1117009261793714201),(538,981901280825409620),(539,127557242003632),(540,71939646596761015184359593),(541,1139534415213011140),(543,977398225181523992),(567,76472823047214768734543968),(568,17614218290704270198243232708567285764),(575,123314344747336099095494722),(603,119687567288493311217205314),(607,74356833937019841216233624),(617,1032518464258541976168451186756),(620,7969961827575153287318),(625,16711868585),(626,102266461036706),(629,138548666638360),(630,1139536613766406320),(631,7969754636151019479173),(632,74357239909522245437104278),(633,19608222563470349995623340293432573960),(634,1139536614571671721),(643,15436906723),(646,8301940156211544694937),(649,7221164273386064983183097988948036),(651,16980222140),(652,576945348160505239364827390100),(656,9335115476717939490980),(659,886400735498763035597200875593),(660,9335065933271264411805),(663,137455463809135),(664,8301940157311056339097),(668,609136625549358436973267959942),(669,1071984270166769830),(689,16711999657),(701,9150634525732254580777),(703,8302007711304795758740),(705,100616253898804),(706,76473819180408546650243222),(707,74357498236005667501957255),(708,623976489928857851199191220278),(711,1747464832456163372),(721,1135037413527748780),(739,1071984268623061157),(743,815235655193903188),(744,824256599887724694),(746,3383639),(747,7707625167042290613445145177653268),(748,963885232645791878),(749,1044961021591658672),(751,129359564235807841105625138),(768,981897982156251301),(770,255046176716752421241219235862),(772,136353804632183),(777,129757943029936),(799,9076816018191502762162),(804,74356907723996135383269511),(816,15973728446),(817,9150287705672744869909),(818,12148039828),(823,1751936540138848260),(824,138000387637410),(825,1787965337157812228),(826,130857723297873),(827,14352044320389790793794),(828,1842008532686258180),(829,7748447747163028619411),(830,1139532766280868002),(831,3547445),(832,103366958002694580072947734),(833,139104932970718),(834,1031427681043259561),(835,7969961813278951940243),(836,227807566732794243473939267592),(837,1139514621855965346),(838,3547421),(840,2393574425531799634100018923937814),(841,3547423),(843,3252517),(844,68917073752776661793972374),(845,5030572427117177516946135622762616),(846,100617462005910),(847,812120101089475198925517692953),(848,9335065929974743187604),(850,2793781),(851,1031442526463713481),(852,136902687924377),(853,8560226109437932273733),(854,9335065929974206242976),(856,3449161),(857,887312492832915590),(858,2941257),(859,1026932878649892999),(860,467996649773923203044710039688),(861,127005875314838),(862,1026900988382969956),(863,900800198816596040),(864,136354877857879),(866,1040455222470844551),(867,108504929629537204097810440),(869,3514709),(871,13208620914545437368393),(873,139100503294127),(875,3514711),(877,999919528229519510),(878,954843394345042004),(882,2941269),(884,1062977069301235887),(885,3121509),(886,3481957),(888,1126035161672704199),(890,3481959),(892,37480722203628425615786028),(893,972865490711134341),(894,1134987379439861884),(895,963850593599782998),(896,819735405523927094),(897,309516142871316460355549650973),(898,1035908187637710950),(899,684627416702812184),(900,1008886589873487968),(901,74357129233564152391721113),(903,1139531116745236680),(904,1031427681311695017),(905,1071980419862626473),(906,136904768757913),(909,68010047270111171421732997),(914,1031441426146336915),(915,31133566489239492302766102),(922,1013420428889546921),(925,9224480048821309071494),(926,14899601567),(927,614073574520292048524184420472),(928,76473265994280557752893597),(934,711649014467035166),(935,8302025742199402438809),(937,55315034752445421861486749),(938,1040432131183288470),(939,968374537145335958),(943,139102986404013),(945,1139538264174731440),(947,1013430876934627488),(949,9335065929974742794388),(950,127005338443912),(951,1040435979809603750),(952,1013430876733251744),(954,8781695141208258961583),(956,1013431976445812881),(958,116010624778388),(960,136904567431369),(962,1013430875927609497),(964,2039977),(966,1026930674324283433),(967,1031448024021803144),(969,1031442526463664276),(972,287232617627469323196470296593),(973,591805464962424588981524570308),(974,8449581680390435315848),(977,1013431976714756297),(981,74960153139682438888497272),(982,1139536613296603300),(987,9335052421372736454815),(995,139103590686877),(998,4990042282019735149658621567631494),(999,1071984270166999238),(1006,74960153139682438083158136),(1007,138553498501241),(1010,127558852591782),(1011,1117012568181407864),(1012,136904768757973),(1013,1031448023216103557),(1014,71335183677961894102401192),(1015,71335183677961894706446504),(1017,9150409303414520447096),(1018,1031423831812808851),(1019,574468863360725217921069293734),(1020,16779108542),(1021,76473007690317333586583708),(1022,15504023718),(1023,9298190436981426847892),(1025,2393611563733162676467502080507924),(1026,8301940149613870915734),(1027,1071984270032773325),(1029,977365239832690760),(1034,37886649000831981842614427130519666708),(1040,9335097462319832473769),(1044,9150301217023463555192),(1049,9076843046387410395302),(1054,74961702846348959168045176),(1057,2810231484203195487491288053455145000118067222),(1058,129757876101316),(1062,76473302878739515617616004),(1063,9298203973619234996393),(1064,8302007725051375820960),(1066,1062977070912282788),(1067,103366958043230825345597513),(1068,103366958043227526810714191),(1069,103367511432038939215175702),(1070,1107986125795221654),(1071,3416421),(1072,2810185),(1073,1071984270166614182),(1074,15973728467),(1075,123710025072775),(1076,1071984269764190384),(1077,999917878962176150),(1078,7969952822021810364549),(1079,8560113505701406646407),(1080,7969952822025367494789),(1081,1062970470419103796),(1082,76473745614135025456545992),(1083,1044931332159897735),(1084,108203214782563847118823494),(1085,977365239832674376),(1086,977347095474798616),(1087,977365239832772680),(1088,977347096280104984),(1089,8117540287063797440665),(1090,136903694819497),(1091,2810197),(1092,2040024),(1093,16980418780),(1094,1013431976714764489),(1095,16980345020),(1096,240188780772721991279926886422),(1097,103669669072943054303297556),(1098,19608465930100859682899665421626540052),(1099,981897982155882520),(1100,139102986346669),(1101,1040453571257319583),(1102,977365238222061640),(1103,614086268241339449285833981976),(1104,100616455315606),(1105,7969813160950237675560),(1106,100617260621974),(1107,3416405),(1108,8707894651363880632489),(1109,16980418748),(1110,136349643374647),(1111,2793757),(1112,287229897544375185333024882700),(1113,9335025395928628043977),(1114,16980476092),(1115,1139514621251829917),(1116,8449622213886123122823),(1117,1139534415481462938),(1118,1139541559890772130),(1119,8412724170455587283040),(1120,846786653983331405525146026057),(1121,16711876809),(1122,75867068865325044331724948),(1123,2040040),(1124,8117540287063462060180),(1125,8560302670631463493768),(1126,8302007697010741919892),(1127,9150274193224595308596),(1128,9335065929974743072916),(1129,16711950551),(1130,968374537145360519),(1131,16711876791),(1132,103366241001619),(1133,117110606307475),(1134,7933005284632488460420),(1136,129757942775983),(1137,8560185559446818193543),(1138,76473634897635738060832926),(1139,1139548159443640477),(1140,574473094970082794893887996036),(1141,105015844151461),(1142,1116972980930379896),(1144,139101979771037),(1145,2924885),(1146,19275915559573569796066474858350149652),(1147,105015642783906),(1148,16712007896),(1149,127554691555464),(1150,3383655),(1151,2941285),(1152,74357129233564150579642518),(1153,9335178522162974015650),(1154,9335065933273479381197),(1155,10939973686),(1156,8301940149613870915732),(1157,13208332683068834390054),(1158,1139548159779184797),(1159,1071984268623323333),(1160,851279847053607069),(1161,1044930232648499336),(1162,1139538263033618601),(1163,136351522422825),(1164,1071967223843987592),(1165,1108007566875918498),(1166,959366238378991749),(1167,7969952819276588228756),(1169,8560320698775009566884),(1170,1121531562716471497),(1171,139104731644126),(1172,1139514621721690274),(1173,1040435979809628310),(1174,100617461989524),(1175,9298230997419579539660),(1176,9076797979051431313567),(1177,824253301151514774),(1178,9335160511064878760114),(1179,102762273731957281459183645),(1180,138548666441752),(1182,103366625961301253502320695),(1183,8781695134059420057773),(1184,130857454665901),(1185,136904768676053),(1187,102762421305909871135719444),(1188,3514697),(1189,12215287833),(1190,102762421323925919114084425),(1191,812119194395110487953636663321),(1192,67102393593621030745907350),(1193,9076816018191838306482),(1194,8412616116498780954676),(1195,8412616117598292582454),(1196,103366375415972),(1197,103915929854108),(1198,127005875314824),(1199,1139532763797823650),(1200,9076811514592278274246),(1201,99517749108884),(1202,3481929),(1203,9335097462319832473764),(1204,12215189529),(1205,139104731644094),(1206,6715317457704702353462),(1207,1071986467579347120),(1208,8560320698775009263749),(1209,9335052418623957385375),(1210,9224480046622218576019),(1211,1108016365116547231),(1212,16711950537),(1213,116559507521589),(1214,1121531562716471449),(1215,136904768561305),(1217,1121531562716373145),(1218,9076811516241478590614),(1219,5030592243528567645568295047970964),(1220,9298019300196190748820),(1221,9335178503470605254818),(1222,136904768757975),(1223,1044961022799618212),(1224,9224480046622352752787),(1225,138000857268372),(1226,130857454641328),(1227,1013428126947401881),(1228,16980345005),(1229,102763306749625409193877529),(1230,136905708282069),(1231,959366238378950809),(1232,2040039),(1233,16712122537),(1234,972895730301067411),(1235,9150553435095270719608),(1236,103669669090959102281662484),(1237,100617461948569),(1238,1126035161873891487),(1239,1121531562515169481),(1240,19608222563471558921442954922405707798),(1241,1107994922022486151),(1242,564566552341255224669725327508),(1243,103669226351078687398985736),(1244,16711999714),(1245,972869339471618183),(1246,103065279950113134065795094),(1247,287233222348656069942127542292),(1248,7969808689242353901701),(1249,103065206253218178899132484),(1250,10478165015062603079700),(1251,1035937876733272169),(1253,1013431976446255264),(1254,1013428677844263072),(1255,1107986125592780823),(1256,8412697195593711812805),(1257,138001327235220),(1258,6896645719727638112269359454502980),(1259,139105000005820),(1260,56497220306621171344277607955120693330),(1261,7969952822025031950489),(1262,124807187701924),(1263,124806717800596),(1264,968391031027835033),(1265,1031448023216292015),(1266,1071984270166999206),(1267,1013428677844189334),(1268,75564874312918932668039302),(1269,16712007863),(1270,1013428677844287638),(1271,963870386419851397),(1272,99516809379987),(1273,9076816013242291151026),(1274,16644489257),(1275,1031423831812767891),(1276,139105000005852),(1277,127008761110697),(1280,8486403092793753395252),(1281,129757943226544),(1282,129757875667113),(1283,9335160508863640682654),(1284,1139542110049312930),(1286,824258248953725061),(1288,123709823844559),(1289,7859263343234412232836),(1291,7859128224801036189853),(1292,127005606879398),(1294,9335079422629535613090),(1295,1108012515215138985),(1296,127008962437289),(1297,103366241173637),(1298,8449599694788474871961),(1299,16711868629),(1300,139104731513022),(1301,16712122597),(1302,139103120842942),(1303,9150589481488167305336),(1304,139102986404027),(1305,1108005919353659542),(1306,972895731106570441),(1307,9335169511116435325048),(1308,792726454291046533),(1309,139102650818719),(1310,127558852673712),(1311,107598678076773038438522948),(1312,65894390187793823386845316),(1313,9335065929974743187652),(1314,108312969494662),(1315,1026940575633997924),(1316,120411020517574),(1317,16980082861),(1318,16980025517),(1320,9076843046387410460847),(1321,981902380337037398),(1323,9335128982568280801437),(1324,9335169515514481582200),(1325,12987449133546267705432),(1326,70126220906306276918108296),(1327,1117012568382709880),(1328,68916741670855888258367620),(1329,139103590383803),(1330,10939580516),(1331,76168193389470842753155196),(1333,981897982156111924),(1334,139102516584605),(1336,76473782507609977058140322),(1337,9076870068535266361542),(1338,1071983720276615337),(1339,12617949347),(1340,126034796825896133218549828),(1341,70125667467949770584162437),(1342,1134987379439861857),(1343,8560262142083443769477),(1344,7969952822025031950483),(1345,136905708208329),(1346,16711868617),(1347,626473224457558381117762609206),(1348,8302034750497363517593),(1349,16980287693),(1350,137455463686303),(1351,1139523417814671522),(1352,139104060448981),(1353,255046176938117856474140295190),(1354,1067478469435760772),(1355,9076798003793396162710),(1356,1139531664286195874),(1357,881448370657337264749968695332),(1359,824258248953741447),(1360,9224218816401005338778),(1361,1076486768202145926),(1362,139104194715838),(1363,16711868569),(1364,16711852233),(1365,846776247694631065),(1366,8302007724501753921695),(1367,1035941177416278183),(1368,1035950524204638342),(1369,7969898762884168753285),(1370,16980435134),(1371,130857722839121),(1372,63778253305456582278062212),(1373,16711950489),(1374,76472860125378540436103321),(1375,7969714103204348756103),(1376,139102919237789),(1377,103366958029716727928528918),(1378,9187528004530670469273),(1379,972865490711117959),(1380,549706132717468057549367689352),(1381,1135026966690889852),(1382,37480722203628425615786021),(1383,1044961022799421613),(1384,103366375415956),(1385,139104932839614),(1386,1376377),(1387,19275915564526236647572706930163220500),(1388,255046176716743414041964478484),(1389,8449622216635707965641),(1390,1062977070509400240),(1391,19275996696640531701773557191911440404),(1392,122058072907929),(1393,9076843046387410657481),(1394,1044962122311262409),(1396,16779108574),(1397,1067469673342738564),(1398,16711852185),(1399,972885831676248197),(1400,2040037),(1401,574473094970082794893888102536),(1402,70126147164355531113824388),(1403,8449581680390569533588),(1404,13893091487),(1405,139104731127967),(1406,972894631594926228),(1407,136905708183705),(1408,16711999704),(1410,8302007727800557535380),(1411,1062977070777917636),(1413,9076798002144061571207),(1414,1107986124788383891),(1415,136904768684247),(1416,1108013067185963206),(1417,1139538264443338916),(1418,574473397570472581674774593668),(1419,70126147096801536703266948),(1420,16711983320),(1421,6752269527285920596103),(1422,1035947774888738918),(1423,8560302678878136598664),(1424,8560329682331811217544),(1425,1139528917520589001),(1426,8560262141533687939208),(1427,2039897),(1428,1130525566757953671),(1429,9335178522160960610459),(1430,16711983287),(1431,1035953266741813289),(1432,1013428677843796115),(1433,959382729979379844),(1434,1013430876934693072),(1435,990910679572709523),(1436,129757943226576),(1437,1071986467646464175),(1438,74960817064825511073480744),(1439,9224480048822248685746),(1440,1013430877135978650),(1441,8301940149613401129108),(1442,16711876777),(1444,9076798003793396162695),(1445,139101979844796),(1446,886400735498763035597402202185),(1447,1139534964633034930),(1448,1139545960957616228),(1449,1013431976714739913),(1451,8560113501852780404871),(1452,564567156693471053444235296900),(1453,6494042136800291520647),(1454,215421516141055859897210675204),(1455,1013428127752831126),(1456,74357719601440899416244374),(1457,9150292209824074612856),(1458,5030626911290534863811967796322424),(1459,1376309),(1460,963883583378350217),(1462,1008926177124515936),(1463,1139541563179376841),(1464,262470492037476332790507159556),(1465,999917878961954963),(1466,1044931881915957381),(1467,139104060407987),(1468,1031423832416788613),(1469,990909029500002437),(1470,127006881947814),(1471,12215058553),(1472,9076766458802244731033),(1473,972865490711109768),(1474,1013420430231675033),(1475,7969952794534355206277),(1476,564568668182813985003892023432),(1477,1031432078955454612),(1478,125907236135081),(1479,1843368),(1480,64382642428287602228510852),(1481,6752283043033209102489),(1482,137454054465695),(1483,7969961814378463568008),(1484,144295177574126863061208438789530416365572),(1485,4706043976286440924873786215661721),(1487,9224480044420443685023),(1488,76169189639766458592690329),(1489,138553498476640),(1490,9335052399930984620180),(1491,1139511323186708628),(1492,9335052400482015666334),(1493,76472749291770269431775380),(1494,138550679928953),(1499,107598678058758090038738980)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753261,get4 s2753261 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753261 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbd640b889f05e9 0x181244fc4cd0fcd 0x1db4423872705ba 0x172a16ec2490792) (w 0x211c2d584390bb2 0x9bc0d181fb0e4e 0x15447682590182 0xaec12482dd00ba)) (q (w 0x205c3c883f91252 0x1766266842885bb 0x194c31b85970fce 0x1e1444c82dd0ca2) (w 0x2d6c47648df830a 0x4cc06080d104d2 0x2360a4808c91df 0x9bc3f381fb0ec5))) (q (q (w 0x23b412c80c1011a 0x924477805d00aa 0x214c0c287911252 0x18dc2cb87e6811b) (w 0x176404686510ca6 0x9aa046c18510a6 0x14ec16e825703de 0x16a448a84390b96)) (q (w 0x1a0418c88470ac2 0x253436185d50806 0x13341da8121102e 0x237c247849f0fce) (w 0xbd2090c1850792 0x21c0464149823a 0x1722043c18510a6 0x24a432582490b62)))) (q (q (q (w 0x34404588ec811b 0x13543f3408b8182 0x121c473874883f7 0x8fc10142f588fa) (w 0x92403285770e26 0x8fe3c8892905ba 0xb761e483971299 0x14741c382491735)) (q (w 0x9cc4ef8b8b1222 0x15ac0db850d019a 0xc7c10a8816872f 0xbbc2018041108e) (w 0x1b0c02a85d50402 0x1ffc06889d911da 0xf241ee856b072e 0x1fd432081b70f22))) (q (q (w 0x16442b5851c85df 0x1d8e2b8835e8bb3 0x1f9a473c59f0435 0x259c10d408b8116) (w 0xe1c29985c291df 0xc5c01f8201067e 0x8541df85770826 0x1945a189ef170a)) (q (w 0x238a299c5090c82 0x23b403282150aee 0x14cc06080d111c7 0x205c0a483f907ba) (w 0x1cdc20d8835083a 0xe1c59c45338842 0x104c18b803f067e 0x2e1410a83bf0aee))))) (q (q (q (q (w 0x248628486411686 0x12cc1f38887080d 0x8545c482ed0632 0x2b403283c9170a) (w 0x8d411c896a9277 0x179c08d803d03fa 0x9cc5a1826f1252 0x2516032879107f2)) (q (w 0x259e5c28a8f062d 0x24a438889dd11dd 0x1c4610082050466 0x23be0db80650ae2) (w 0x1bf2122c0f10489 0x2d724c0c05d00aa 0x95c55549c9803a 0x9ca4ecc9110436))) (q (q (w 0xd824fec0cd1222 0x23a41b28399062e 0xd0c25a824493ff 0xc7c42b88590d02) (w 0x9161e4860f0642 0x17fc28988f313a9 0xe4400c8b98896b 0x1b2c49e8347129a)) (q (w 0x1b9c37785d51292 0x1c9c28880f101ee 0xf24281831f15ae 0x1c4200cc2f30bfe) (w 0x2b7a1c8c1b711f6 0x169433a45118bfe 0x144e18f8b4d0686 0x274a33ac2c30969)))) (q (q (q (w 0x2baa373c90d0586 0x1bbe28f851d004e 0x1c462f185e704de 0x9cc12b81af0435) (w 0x23ce488885984da 0x1f0c50089b70d01 0x270c1ef493d8f72 0x253418d847e9293)) (q (w 0x1b5433c88a712ca 0x215c279801b0da2 0x6e30783c90032 0x86c3f385b10e25) (w 0x18e431b859709ca 0x24543c886510ca6 0xc82279c577077e 0xc861e4894d110e))) (q (q (w 0x221e3c887dd174d 0x1eac13749b790a6 0x1cdc12a802b0fba 0x270e3c4802b0fc2) (w 0xa0c169875311ed 0x23b40ea861d0ea7 0x1d2415f80c501ae 0x95401587910916)) (q (w 0x3ac452875a93a7 0x7543a949d581ca 0xafc06280d711da 0xac30e82550f22) (w 0x12cc5648816857f 0x1b044238803137e 0x198c091804512ba 0x17ec4e989d5057e)))))) (q (q (q (q (q (w 0xac3c8811d0792 0x1e4454c42bf84aa 0x6b23a9c02b10a6 0x211c32786ed0a06) (w 0xf8c0ab85850d92 0x6bc07085ff013e 0x2564511883f0346 0x1e441ee868515a2)) (q (w 0x232070c66304aa 0x1a2c0704157876a 0x214c3a9847d0946 0x1f843c88835057e) (w 0x1e2408e802b0792 0xafe47e8878835b 0x1cea0d6c1ad1385 0x1f743d58b571326))) (q (q (w 0x15dc10a895d0c3a 0x20d440b850d00ca 0x228a3a9c7e10e6e 0x10743a9862d0c2e) (w 0xfe40d684190842 0x26da0d6c1e70056 0x50c47247538cd6 0x1944070847311ee)) (q (w 0x1a2c4af8a4d05ea 0xf2430e86d30c6a 0x9543c8841b09c2 0xfe433588530ea6) (w 0x1e2401587e10056 0x191c53c40e1835a 0x3d44de83de8287 0xbb418c875b0916)))) (q (q (q (w 0x2e1410a81490e92 0x17ec30783c90a1a 0x2a343ad41ad8682 0x210c2f385ed01ea) (w 0x3344fe826f0412 0x242a323c02b0f22 0x190c47e85df04f2 0xb744a486c30d96)) (q (w 0x191c3a4848b129a 0xbcc28180190346 0x15ac2b0883f108e 0x9d4025860f0792) (w 0x38401586410bf6 0x6bc4274279823a 0x1e44066864711e6 0x25222efc02b107e))) (q (q (w 0xbcc28185130b16 0x1b244b286c311fa 0xb62289c3c9129a 0x133c12b8a1903a6) (w 0x264c32e8ae91312 0xe4a0e9c5a70c32 0x7642e187e50752 0x3042eb88ed0b16)) (q (w 0x169c0e980ad01a2 0x25943868513108e 0x122c4a686c90d96 0x20fc17985df0e92) (w 0x183c13a802b0792 0x8120e9c5fb0c82 0x1544d682cf09ca 0x3442f482eb0eb6))))) (q (q (q (q (w 0x1ffc38886ef01ea 0x6dc3fa839705de 0x183c1ee827903a6 0x205c07086410f22) (w 0x20d407088ad0056 0x6b445641d38056 0xac41a80e103a6 0x14cc0da8920835b)) (q (w 0xfe41ee883f1276 0x1d2424584190bf6 0x205c21087370a1a 0x1fac47141d3883a) (w 0x3d40e981b70fea 0x1cdc40b81490eb6 0x9d40d68421083a 0xac41a80e10c1e))) (q (q (w 0x237c23e8120835b 0x74e160823e8243 0x176402e805505d5 0x6dc3fa856b0722) (w 0x12cc574884683b3 0x11f434882dd047f 0x4840e9875b111e 0x1d240ec883f0c1e)) (q (w 0x22a090c635121a 0x133c04382e3091e 0x39407a875b030a 0x18d4547890d0242) (w 0x22b401588530f22 0x12d2043c02b102e 0x3d40e984f307da 0x524176883f0eb6)))) (q (q (q (w 0xac1e48b8503b2 0x20d404388ad0682 0x2bba043c02b10a6 0x5244b3808b93de) (w 0x1cdc40b8b8503b2 0x21c20c8421083a 0x1e4413a83f907ba 0x6b40158853106a)) (q (w 0x128441e408781c2 0x164c17f8522835b 0x130c26587e683a7 0xb8e066867484f3) (w 0x175416e823f10b5 0x8fe1e4894d0d86 0x9120fdc4dd03f5 0x226c423801b09ce))) (q (q (w 0x3d4078875b03f6 0x1b242ea8965047e 0xbcc4a683210d86 0x9d4025860f0792) (w 0x6e20d802b0f22 0x297c2d782490b95 0x29343c88ac113b2 0x8ec33042458aee)) (q (w 0x24a427285af0406 0x19e2177cbab0576 0xbe41d7836300fa 0xf7c2748141072a) (w 0x229c36f816f02e2 0x1b6436885d50d26 0x12cc0fd885b0eb6 0x2b405780b705de))))))) (q (q (q (q (q (q (w 0x9d4025860f0792 0xbd43c88a8f0836 0x15dc03285ff0c6a 0xb3c0be407d902e) (w 0x2bcc02181311316 0x23b4256831908ee 0x3043db84031052 0xbbc3ad85d501a2)) (q (w 0xf8c25984b90d86 0xf241ee807d1006 0x2a3c20d84e10c1e 0x17fc31a82f50f22) (w 0x205c2bb8065107e 0xb3c27240438e92 0x71c330820300fb 0x140c43c852b0b4a))) (q (q (w 0xfec52d835a815f 0x23f437080af0632 0xfb41f186c3114e 0x226c3db80ad108e) (w 0x3d43ad81fb174a 0x1942bb82450086 0x20fc2ff801b102e 0x183c1e4811d03b2)) (q (w 0x29343c88a8f0836 0x19ac429863505ea 0x22b401580e1010e 0xd8200dc02b01c2) (w 0xa2446c8a5f167a 0x21e2bb81e71582 0x6a057c1430da1 0x1e243e440b78f12)))) (q (q (q (w 0x19ac3df40e18056 0x2de05b80e08263 0x140c16e80af0d01 0x86c1178832815f) (w 0x12e45cf875081c3 0x29aa0a1c7650966 0x9820b8c48f093e 0x1a0439386d1114e)) (q (w 0xbcc20e86030792 0x2dd4476417d8a06 0x1d54125825d10de 0x75c3c8810104a6) (w 0xe8427287f684a7 0x1d540b4825b10c6 0xa343f0416983ae 0x13bc09c87f304c3))) (q (q (w 0x138443f80650312 0x3fc53342f9902e 0xd841cc833e8643 0xc1c590839386ba) (w 0x15c43f981050372 0x178c28f439580ca 0x75c4858846872f 0x26cc17343af838e)) (q (w 0xc6c430885a87db 0x64c339847f096e 0x64e24180b10176 0xf24179889310ad) (w 0x11fe11981e48637 0x2c82241c1b903f9 0x15bc31744b58ab6 0x139e12e88ec896f))))) (q (q (q (q (w 0x5f416e86450a15 0x217c301850305e6 0x5f61e486810da2 0x92c29686710a5d) (w 0x8140e381cf04fa 0x20fc2b581b90402 0x1a0436a86f502fa 0x25743608847063e)) (q (w 0x187401587910792 0x104c19f417d81ca 0x205c1ca8577042a 0x1744ae817d1102) (w 0x2dc1fc81050fe6 0xac39b883510a6 0xb762678ae082fb 0x15ac0d18ad7107d))) (q (q (w 0x23b40ea886f03fa 0x86409980ad017e 0x211c38187490312 0x92c30183c912ba) (w 0xe5601587911266 0xac17986c7075d 0x17341dd831089df 0x13bc41f8595171a)) (q (w 0xa1c42381f5063e 0x154476825d0eaa 0x92c1ca804500ba 0x1e44499861d07ba) (w 0xd0401582dd0eb6 0xac41a8853016e 0x13be21b833e872b 0x92c2bb821512ba)))) (q (q (q (w 0x14365a180e300ca 0x24cc1ca881705f2 0x97c1fc83dd02fa 0x1cdc41a80b70f22) (w 0xa3405b417d8056 0x2e1217cc02b0fc2 0xe561df821510a2 0x25420bec17d05f1)) (q (w 0x19ac0be42f9859e 0x2da0bec02b10a6 0x13fa0bec17d053a 0x130c3f345138776) (w 0x10640c283948a5b 0x106c41a84210e6e 0xcfa297c41d102e 0xe1401684b106de))) (q (q (w 0x12cc25e84f708e2 0x1434499447187f2 0x56c238840701ca 0x257434685d50d82) (w 0x1cc03886cd0d86 0xa3445883e70fc2 0x1d2438b80b90916 0x6240c6831905da)) (q (w 0xe5410a8b85077e 0x97c1e483f907ba 0x20d43c888010c06 0x14bc3ad885300ca) (w 0x205c20d8419016e 0x5f42108737083a 0x26e20bec7890056 0x15bc46344718a02)))))) (q (q (q (q (q (w 0x14be16688ea8a1b 0x1cba299c28d0fad 0xc8c5b8455b8cd6 0x139c3aa4323864a) (w 0xb2c47644e78432 0x6044c38219017e 0xbb444a42cb8202 0x297c35545df8632)) (q (w 0xf7e23e849707be 0x19f2317c59d0fcd 0x190e25184b30f22 0x19163f9805d12b9) (w 0x211c323c56102d2 0xf9436185d50d02 0xf241fc881705e6 0x9f448d46738f22))) (q (q (w 0x2454014820104fe 0x1a641df8b850fe6 0x1e4433980650aee 0x240a13fc4b30a12) (w 0xb4c31a83e308fa 0x19ce3c8861d1452 0x180c47a85dd04c9 0x1d2432182608bbb)) (q (w 0x20d40be80b70172 0x127c3f346758056 0x211c2d9867d091e 0xac3c883c904c6) (w 0x98e30e89270b4a 0x13f4247839d0fcd 0x205c44086ad09f2 0x180c13f4681906a)))) (q (q (q (w 0x20d439b817d016e 0x2dc13086750056 0x1bc3ad427f8056 0x62432187e101ea) (w 0xac3c880b90e92 0x1a942ee467581ca 0x19e417d81ab07ca 0x12f407980ef06c6)) (q (w 0x1c5c3ad87990976 0x6240c681850e92 0xac40086030792 0x784156864e85f7) (w 0x80412584e50b7e 0x1142ee81a303fa 0x25941d7834700b6 0x1b0c364867f11fa))) (q (q (w 0x205c17983e50d9a 0x1e4430183c9100a 0x20d433a83fb01ca 0x1f9a1fdc02b0e6e) (w 0x1ab427c8aad091e 0x98225ec8171102 0x9fc33a82fb07f6 0x1cdc0be80b7106a)) (q (w 0xf34130427f8056 0x12cc25c875b02fa 0x9fc17dc02b016e 0x1e44294826084ff) (w 0x2dc05c874902fa 0x14ea1fdc02b106a 0x1fcc2058b750b76 0x1e4427385610e82))))) (q (q (q (q (w 0x3ec03b87f28b7f 0x62425187910132 0x132c26187e704c2 0x2e43a483fb099e) (w 0x1cdc0be80b7015a 0x1a021fdc02b106a 0x187405b892704c6 0x98e015883502fa)) (q (w 0x1fc34788a70ce5 0x98c0c687170f32 0x28a43a488f7043a 0x2dc30183c90a52) (w 0x1d6c30e87911002 0x9fc1fd817d06e2 0x1fe01588350e6e 0x20d440b88810d59))) (q (q (w 0x1ae402e87f284c7 0x162c3298b770eaa 0x1b0447a85110346 0x23f442d83af0ba6) (w 0xbcc1f286c30baa 0x174e01587910792 0x68c36085651641 0x19fc2ea85dd10b6)) (q (w 0xf241f286cd0d86 0x38c19f464f8c06 0xd841ac8b430aca 0x62432782ed044e) (w 0x22041318065076e 0x1f9c24f85d3102e 0xf7403f84cb0986 0x2dc301825f07f2)))) (q (q (q (w 0x9fc41a83fb02fa 0x2dc130802b0e6e 0x2643f0407f8056 0x1e44037875b01ea) (w 0x2e43a4818901ca 0x1cdc0be80b7015a 0x1be03f802b106a 0x26655684c50fcd)) (q (w 0x132c26185a10fcd 0x24cc251867d02ce 0xb843f340e38f22 0x240c113c48f093e) (w 0x1b0c47e83af00b6 0x201440b82f307ca 0x18d403786030792 0x1e4449982090c3a))) (q (q (w 0x1cdc03f80e5016e 0xd66015883502fa 0x1f9c0a0838d06c5 0x11f4247849f02b6) (w 0x240c02d43639002 0x504240815a875f 0x1b0442383fd0646 0x19e41b183af03ae)) (q (w 0x1a342ea85dd0356 0xf9436686c30cfe 0x5f405b86030792 0x6ae01587911002) (w 0xbb41798b85102d 0x63438b87990356 0x3bc071874906b2 0x24cc3ad820901e6)))))))) (q (q (q (q (q (q (q (w 0x2dc30183c906e2 0x20d413f87370f22 0x1bc03f80e50056 0x2dc130817d0c6a) (w 0xc8c43c406f8056 0x257445e88470b4a 0x1fe3c888010112 0x1fc47b846d11c9)) (q (w 0x1bd41ba83df0112 0x216c36886d5114e 0x5f430183c907f2 0x2ec058861d0f22) (w 0x15dc05b80b90e92 0x1fe015895d108e 0x118c4ae873b0d82 0x4043f9869b00ba))) (q (q (w 0xf744c38b1b01f6 0x5f431a84e107f2 0x2e43a480ad0c3a 0xd0a058c02b016e) (w 0xeb40c98349005e 0xbe1e482f3129a 0x205c4ae873b00fd 0x1b544538965005e)) (q (w 0x20041fc885b0da2 0x18740be863509c2 0x1d240c387170302 0x4ac01580b70172) (w 0x1b0205dc1050162 0x2c409580bb12ba 0x1fc1a789148177 0x19409b817d0aee)))) (q (q (q (w 0x229c4b2802f102e 0x200442d86d10daa 0x61c38b80ad09c2 0x2e43a480b10302) (w 0x1e4405d8933016e 0x28643aa402f8056 0xbc35d86c080ff 0x295c1ad402f8176)) (q (w 0x2574044873b117a 0x1e441fc81050aee 0x2c6032861d0c6a 0x23b410481d5075d) (w 0x261c10c8933017e 0xf9440b82ed0162 0x1b4423e88a70ba6 0xfe41ee885b1006))) (q (q (w 0xac3c886030792 0x1a6a05dc63509c2 0x139c05f841508c6 0x2ec3608645130e) (w 0x97c01583f907ba 0x24ca05dc4e10a12 0xbb403280b10112 0x229c2e983e5102e)) (q (w 0x216c40186d108fa 0xac3c886030792 0x1fc095895c8163 0x2ec05886c103ae) (w 0x1fe017817d016e 0xffc0eb831916f9 0x1b0c40185d50d82 0x1fc3a48937090e))))) (q (q (q (q (w 0x180c01583c9005e 0x2dc0158261016e 0x1bc13f802b0e6e 0x1fe5b781fa805f) (w 0x18642da82d712d5 0xfe41ee89868163 0x2ee05680e509c2 0x1f8449982c51495)) (q (w 0x2ec0c0875b01ea 0x5f405b80b90e92 0x2ee072802b0f22 0x71c1f186e500a5) (w 0x2464101847d0b4a 0x205c03285770112 0x27436088470636 0x1f8449985990496))) (q (q (w 0xa3401587910792 0x3940be80b70c06 0x9fc037802f0176 0x1d22017c02b0e6e) (w 0x5f405b80b90f8e 0xac41a802f107e 0x167c35c88b480a7 0x28a447b827b04fa)) (q (w 0x1fcc02e81b90c3a 0xa3425987910fc2 0x16cc423406f907e 0x123c24f89bf0fce) (w 0x28a4104890308fa 0x18d430e8933124e 0x12cc3c88805102e 0xc8a044c02b0fc2)))) (q (q (q (w 0x574201807100e6 0xc42ea86c1108e 0x1b3436185b30d1a 0x123c24f83e30fce) (w 0x28a4104890308fa 0x18d430e8933124e 0x1d2438b875b0976 0x2240c4818d030a)) (q (w 0x2dc30183c90fc2 0xac39b87911002 0x1bc14684b302fa 0xbc39b80b700a6) (w 0xc6015883502fa 0x14e05c86430e91 0x170c16883a502fd 0x15ac2c883b5122a))) (q (q (w 0x56c45783e280df 0x1d6c481816d08fa 0xb7451482090e92 0x18d430e89330a52) (w 0x39425987910c06 0xac1e487e100a6 0x1cdc0c284bc80a7 0xa340294071906a)) (q (w 0x5f439b80b70062 0x1762018c02b106a 0x18ba029c9f90bd2 0x14a432684cb0986) (w 0x2e43a484a30c6a 0xac3f088350f22 0x23dc13c8a288113 0x14842ce859f0c3a)))))) (q (q (q (q (q (w 0x200c1f2847d05da 0x1b4445387910792 0x12d4360808910b6 0x180c3f9805d0372) (w 0xac39b87e1106a 0x1b042d98a748113 0x123c24f88030fce 0x1d2432680b908fa)) (q (w 0x18d449980e30b3e 0x20d43c886030112 0x782044c02b0fc2 0x164432680530366) (w 0x220403287628177 0x211c1fe831f102e 0xe742d983a10d82 0x1b0c26585d5124e))) (q (q (w 0x123c24f83e30fce 0x1d2432680b908fa 0x187449980e30b3e 0x1f8404480e50c6a) (w 0x1cdc3c886030792 0x262044c02b106a 0x205c440807104c6 0x1c641a8737030a)) (q (w 0x2dc018828d0111 0xac0be802f107e 0x2262cf88b48063 0x176204cc2fb0061) (w 0x2e4c45281b30be2 0x17424140bf8202 0x22f40e787f30472 0x1e4416288b71266)))) (q (q (q (w 0x125c47b88e481c7 0x38c45a86510b3e 0x1e4405f861d0c6a 0x216c0728932817f) (w 0x28841d486c1122a 0x175437084e90ad6 0x24dc24386c3114e 0xfe43f080bf0e92)) (q (w 0x1e440be80b70792 0xac017883f0e6e 0xbe04c803109c2 0xaf445b84e50dd1) (w 0x298c27286128063 0x1f9c2b585910062 0xba018c4ab092e 0x1802017c0b7051a))) (q (q (w 0x13d431b83b50776 0x2664fc80530ff6 0xbe05b829d005d 0x22dc32840bf8f12) (w 0x3be0cd85d881c7 0x7aa079c5670fb1 0x4ae1a087c112aa 0x5f63e085ff1029)) (q (w 0x1ee40e480ed0c09 0x14420bfc7c30f66 0x149a0c3c83b05e6 0x11843cf41938c16) (w 0x25e43dc41ab8e3e 0x11cc3f341eb8f7e 0x146c426851e8433 0x9ee07a875a84c7))))) (q (q (q (q (w 0x9fe18381bf0a3d 0x20ba168c3a91229 0x1e0a17dc7a50a9e 0x6843b0854f1626) (w 0x23ea18dc53f0336 0x13b21a4c77300ca 0x3c35f434f877e 0x2721acc0130012)) (q (w 0x1864070409d8b32 0x17a441081e081c3 0xd8e167821a83c3 0xdc62cc82230b89) (w 0x231a1bac62116c1 0xe9614d87b90ae6 0xb141d7c5af1179 0x86432f42c5916e))) (q (q (w 0x165c45e88f70b5a 0x1e4445a86510b32 0xf3210cc61d0c6a 0x16dc45e43b783f6) (w 0xe961d28916879b 0x17842f187ef13ad 0xf7e51585670b22 0x89e445861d044d)) (q (w 0xf8e3f682210a39 0xf321d2c3a500d9 0x11e41ed43cd8b32 0x249c008819f0bea) (w 0x18d430b85b7079a 0x1f0c095847d10e6 0x14fc2ae85070536 0x19041fc83dd13d6)))) (q (q (q (w 0x11c43e143e5874a 0x11f40a188571292 0x19442c585990da2 0x18d430888b509a6) (w 0x25543e085ff0792 0xc640f941438682 0x17143f283a90b16 0x86c11a823b0b96)) (q (w 0x2ad42808371055a 0xdc62ae89b90b4e 0x121c0be89c90c09 0x5fc09581c90032) (w 0x12c1a083c90f86 0x1f042a887b30f8a 0x17fc2a8814306e2 0xa6c3b287c112aa))) (q (q (w 0x12e1d2834107ca 0x223a0a1c3cd1169 0x3ac0b8893d06e2 0xd04320840905c2) (w 0x1c8402787bf0eca 0xf2413a861703da 0x17fc3df834112aa 0x142a1b8c7c10aa2)) (q (w 0x122442f866f0b1e 0x2d7437980f701e2 0x6a40be890b0c0a 0x6428181c9034a) (w 0x26843e1817f0256 0x17fc2a883710f66 0x1f143da87c112aa 0x19041e4804b0536))))))) (q (q (q (q (q (q (w 0x1b41ef83a50682 0x12e2aa88548033 0x643e4829b0f5d 0xec426684f68033) (w 0x5f631c88e68257 0x194a0bfc56d11f1 0x5f645b865102fa 0xb1a0d2c60b1181)) (q (w 0x168432941a9855a 0x5f21b8c8b70436 0x16d43ba417d8946 0xec626886da874b) (w 0x2de21e6c2551239 0x15a40e943df84aa 0x69e2a281a683a7 0x2b8a077c1a101dd))) (q (q (w 0x136c4b943e58abe 0x2f616d80bc87f7 0xdaa16dc6231201 0x67c25f436b8bfe) (w 0xe5622e839487fb 0x2ea2204ca7710b1 0xb7c191441584aa 0xc8e2b3887485bf)) (q (w 0xc4a0b4c56102d1 0x18c428a83e11552 0x11442f283ef070e 0x26742f0849b0c9a) (w 0x10be179842e87c3 0x251a231c55713d5 0x15cc315446d85e6 0x241c09483fc88e3)))) (q (q (q (w 0x23da094c2750b06 0x4a450e868b0112 0x2224369828505aa 0x22612a861704be) (w 0x4a64d0801907f2 0xa1651585e30645 0x1b414982a30e45 0xb3c4c543238252)) (q (w 0x6ac14987d087fb 0xc8c08e888908c2 0x10bc07941ab8252 0x2aec46387d7150e) (w 0x18d43ed82a30e46 0x4a40d5806d0526 0x25fa094c0191342 0x204c05f41ab8ae6))) (q (q (w 0x4a4463853f0af2 0xecc2d885ca8647 0x120e18885228903 0x2fc2be8581030d) (w 0xf24463850d0a7e 0x1ca2094c1290646 0x2c9c09441879186 0xc8e14e87368253)) (q (w 0x122609487c90252 0x244a25ac4c5113d 0x99447681a300ba 0x19fc04b825104ba) (w 0x1b3416a8b93114a 0x20d41658749126e 0x1e441e483f907ba 0xbc29f87c90c06))))) (q (q (q (q (w 0x40400c81291096 0x94c42340978912 0x1f9a129c53f0a86 0x123c24f84b500de) (w 0x94c41f81e113f2 0x25c0c28531102e 0x14fc24487910202 0x4a44258019005e)) (q (w 0x10dc03e866080df 0xc4445407d8b5a 0x1bc13040318f22 0x2e12037c1290f92) (w 0x25e1e482150bbe 0x7863c882c50431 0x1b8449982d109d1 0x24dc40188a701ca))) (q (q (w 0x1b040f08749090e 0x1e441e4806512ba 0xbc29f87c90c06 0x1d6c41a84b91096) (w 0x122409487e100de 0x102c3f242538032 0x211c0b481d715d2 0xfe412988170a86)) (q (w 0x212c017853f0f22 0x6409487e10c6a 0x205c4d488568597 0x222c129884708fa) (w 0x180c00c83c91442 0xa34165883f0fc2 0x1bc3ad88350972 0x24ca037c1290f92)))) (q (q (q (w 0x257448a833f007e 0xb8403283bf042a 0x14bc5b242538c3a 0x169c55a87f316ea) (w 0x150c423816903ae 0x89c41f8253102e 0x89e3f0853f0f22 0x1224017806f051a)) (q (w 0x212c1fc87c90032 0x16ac494406f8252 0xc441dd8b4b0b86 0x1414025851b037e) (w 0x22f2025c5910aaa 0x29343c882191412 0x24a4550898a8597 0x2c41fe8ab485a3))) (q (q (w 0x21dc16840b18c6a 0x1f9c2f388ed08ee 0x1edc5cf80c101a2 0x7ec03282ef00fa) (w 0x3d4076875b0e6e 0xb2c3f08a4d0c6a 0xb463c887af151e 0x7644238543107d)) (q (w 0x3b43ad87370162 0xb2c3f0879101ea 0xbbe16589f485ab 0x1bc09483fd8f5e) (w 0xbc29f82d08817 0x1bc425840b03ce 0x2e12244c129102e 0x220425ac9670116)))))) (q (q (q (q (q (w 0x764021883500e2 0x1f8414a8737048a 0x212c1ee83f90596 0x1bc24488170f22) (w 0x8fa244c1290816 0x48441f883505ea 0x182414a873703b2 0x122416582d50fc2)) (q (w 0x1bc31a840b005e 0x1be094884b07f2 0x1bc20d8b8f1069 0x15dc129440b8252) (w 0xfe43e4828d0fc2 0x107440b840b0f22 0x106c41a84210e6e 0x12d2129c12900de))) (q (q (w 0x94c443848991de 0x20d440b840b00e2 0x108420d841d0e6e 0x4a43c8806f0832) (w 0x2032037c3dd07f2 0x25b2038c41b083a 0x255c2a5842f05c6 0xf243e887db0fb2)) (q (w 0x2a1c21787da8253 0x235c58080f30fa2 0xf741fc846511f2 0x3ce30884710c6a) (w 0x4c00789310e99 0x16b42d783770012 0x3ca129c611124e 0x3ce20d80190526)))) (q (q (q (w 0x106c4d082930251 0x199450e888908c2 0x1bc0798af1015a 0x3ce036841b0032) (w 0x4a655a823b0ff9 0x12b411a84730cc1 0x16442b48a710b8a 0x24a42d783eb13f2)) (q (w 0x1cfa171c63513ae 0x1e4412a83df12c6 0x106c1fe801887d7 0xa4c3eb40f381e6) (w 0x3cc3bf8a1d0f4a 0x118c04440198032 0x20d457880188817 0x2a0c038401981e6))) (q (q (w 0x20d430880190832 0x1e2400ccb8f01e6 0xc1c02c82e480e3 0x3ce0a989f70722) (w 0x198203ec1fb00f9 0x1fe2d782d700fe 0x2e43a481e104c1 0x1c43e4807100de)) (q (w 0x21c144831682a7 0xf7433184670586 0x10a043c791151e 0x2e9c3f08087048a) (w 0x20d40f383f905a2 0x212c017853f01e6 0x54c03888170f22 0x10e03780ad0032))))) (q (q (q (q (w 0x24a427281cf0405 0x1022043cad10576 0xfe432340f39252 0x2d439b83410f22) (w 0xc441f8543108e 0xbc03780b90e92 0x1c4021884b0032 0x198a0a9c07104c2)) (q (w 0x8fc41f81d90062 0x2e9c16a82f50c12 0xfe40a987c90c6a 0xbc3c8806f015a) (w 0x1c441a884b0032 0x170427d40318086 0x75c3f985bf16ea 0x6243c8874102d2))) (q (q (w 0xa43f940438946 0x20fc05d84f500a6 0x2c6c02188470a86 0x205c251853f0f22) (w 0xfe413081891212 0x2e43a4884b005e 0x1cdc05680190062 0x1f24038806f016a)) (q (w 0x2b4373404380e2 0x2d6021803100de 0x220403280870911 0x13843c888170292) (w 0xb540908226810f 0x2b41ee83f9010e 0x212c00c802f0a7e 0x2cc33180430062)))) (q (q (q (w 0x1bc03880b50e92 0x23ac11c8aa4805f 0xaec494822f0406 0xfc19f811b04da) (w 0x6d40d789ff11d2 0x6c47789450a7e 0x6143a480b90f92 0x1944848b430312)) (q (w 0x107439b8835102e 0xbc20c84210836 0x64038884b0f22 0xf741fc806f015a) (w 0x6e3c6879e8033 0x2cbc3d385410f51 0x1e942a48830805f 0x15342a987a68063))) (q (q (w 0x24a42d785c28087 0x18d417189d7077e 0x19b400c406f8b22 0x291c2a7812680e3) (w 0x1c417d82e10986 0x169c574861916de 0x6c017853f0c6a 0x6e00c802b0086)) (q (w 0xac29f83e31405 0x6c28285910032 0xb8c2a9880c805f 0xbc336831b0f4a) (w 0x6c00c802b07ba 0x10c33680308087 0x49a018c0190056 0x127c2d68b1d0a92))))))))) (q (q (q (q (q (q (q (q (w 0xefc44585c3091e 0x10e2c8853f138e 0x10c017806f0095 0xac18d853f07ba) (w 0x6e018801b0032 0xbe55a809d11ed 0x19b43df877f0a66 0x27ea018c0190036)) (q (w 0x52017c02f0342 0x219c00480130522 0x170a021c4c3025a 0xbc02183bb0b2e) (w 0x169c574861905c2 0xac29f80310c6a 0x1f0a018c01b0032 0x20c2021c7c10a82))) (q (q (w 0xe52025c66d117e 0xa7c0214071830a 0x10e00c802b0062 0x1efa043c29f0031) (w 0x64043809d8cda 0x2642d681708167 0xd3c2e1824902fa 0x1f0c2a387b9077e)) (q (w 0x3bc01880b3010e 0xac29f80430b22 0x2c72018c01b0032 0x2a3c45e83a308f2) (w 0x10e526878712be 0x22f41d18479148d 0x15043c1895f151e 0x141c5a78a4d0086)))) (q (q (q (w 0x62043c255005e 0x1db4481409996fe 0x2034401806508fa 0x1f5c3ac854d01ea) (w 0x181c058866d105e 0x6420f85f70056 0x18d457484b3156a 0x2c6018801b0132)) (q (w 0x2ce0ce81a10a6d 0x14fc2d386190162 0xac00d8031010e 0xe7c5b440b18032) (w 0x3cc3b68a1f00ca 0xc400d83f90132 0x186431a8ae9015a 0x2c42d386190166))) (q (q (w 0x6c01880870a7e 0xac02580190056 0x14fc470404b8032 0x139449485910056) (w 0x17642f489d70576 0x3bc0188019036e 0x2d3a025c01b0096 0xbc12a85070086)) (q (w 0xac320837b0a82 0x1384018801b0032 0x86a017c2750096 0x2042021c9291462) (w 0x20e2043c54d0a82 0x21e043880f0a8e 0x6740d085a713c9 0x640178b7e8133))))) (q (q (q (q (w 0x25c2a683588163 0x186425984cb16a2 0x123c24f863515d2 0x17dc0158607083e) (w 0x2c4025801b0032 0x1541da8338812f 0x1db421c87130b96 0x10c10982490b56)) (q (w 0xfe404c80971132 0x12c00c802b0a7e 0x25e018801b0162 0x16ac3b68b690871) (w 0x15341a440998426 0x1222059c53f0f06 0x262038c45d00e2 0x82412485ab10d2))) (q (q (w 0x21c04b80ad01e6 0xbc05880b300e2 0xac29f83dd07f2 0x12c018801b0032) (w 0x4c00482ea8033 0x275c0ab802f801e 0x1764247849f0bd2 0x640db80ef00a6)) (q (w 0x6600d80310096 0xfda00dc9eb1045 0xc61878971004a 0x12e247849f0869) (w 0x14e28285591245 0x7fc5ba82290389 0x124c25287e680e3 0x25e11a821a810f)))) (q (q (q (w 0x17ac31b88b30fcd 0x2c625480e28133 0xddc007801305c9 0xfd2059c30f0612) (w 0x244e8801305d2 0x23c205ac377001e 0x137434140bb858a 0xba41728a4281c7)) (q (w 0x3c004801306ee 0x13fc3b3870f0776 0x46e229849b0f0a 0x1f6252807d010d) (w 0x2dec4cc81c50409 0x15dc21b80871116 0x7ec330412180ca 0x59a093c5970b76))) (q (q (w 0x644167812700fa 0x93412484e50162 0x15dc31a87910242 0x5ec06987f280fb) (w 0x2d9c03e80650272 0x97c20c84e104c2 0x108c40b84270e6e 0xf4599407d884a)) (q (w 0x21a090c13707e2 0xf409081e50902 0x4863c8813713de 0x49e03e84191185) (w 0x49c46b828d0fa1 0x1f6211841900fa 0x9243b681210405 0x3cc2bb806500fe)))))) (q (q (q (q (q (w 0x1f2416587910f5e 0x15a45838af680ff 0x1fa090c5910606 0x1f2440b88cf05de) (w 0x106400c83f90e6e 0x1f42118425084e 0x49e562863080ff 0x61c46187b9168a)) (q (w 0x109c211807d00fe 0xf441f7407d8832 0x11ec3f3407f8926 0x19842f285ad010e) (w 0x52654586351452 0x16b4493839b0b91 0x240c2cc8223010e 0x18743c8863511ee))) (q (q (w 0x1f8416981538432 0x13a20abcab5051a 0x5a623e864b156e 0x124c325896f09bd) (w 0xabc5a7417b8cc2 0x222c4cc85070436 0x54c472849307a2 0x1f8430e82c512b6)) (q (w 0x1e4412f83f9051a 0x864130415382ae 0x5220a9c4e102a6 0x2664481821b0562) (w 0x9820a4c7910c6a 0x19b40a98a8b076e 0x55e1a985ca82a7 0x1f220bec2cf15f1)))) (q (q (q (w 0x115c54a418787fa 0x354441891d07ea 0x11a42bb8156838b 0x22b20abc3f507e2) (w 0x179c4458167038a 0xfe44b5817b0bca 0xaec27282cb0fc2 0x1e443e489290b5e)) (q (w 0xc7c43d888282f7 0x78620083ff078e 0x115c133820f1529 0x35444183f5038a) (w 0xbc417b8b7083cb 0x14fc2bb850f102e 0xb402a8877071a 0x247447687e70346))) (q (q (w 0x17cc1e983d1133e 0x5bc09e814103ca 0x1b64368869310be 0x640b3858b03c2) (w 0x29b43a4884b1002 0x3d41fc86091516 0x139449482cb0fc2 0x20fc28187910576)) (q (w 0x205a0b7c7c903b2 0x1b7c1d985d51586 0x12e40438169011a 0x2363c882bb09ca) (w 0x3d4046816f1159 0x8ec2d782cb0fc2 0x1d6c25c818702f6 0x1e443e4892909c2))))) (q (q (q (q (w 0x55c13481fe811b 0x286432585ef038a 0x4a42b08a0501c2 0x5ec11d808d108e) (w 0xaec49484e50b5e 0x29343c884e107f2 0x2242046c1870f92 0x205c38b831f075a)) (q (w 0x172c02a857700f6 0x6d41cd825911da 0x9cc5d5826d0492 0x12e43c880d50812) (w 0x3d45268a8b14da 0x16b41b782cb0fc2 0x1f24447847d146e 0x1f2416587e1115a))) (q (q (w 0x14ec0f789dc81c3 0xe7c1cd85cb0f9e 0x3844238ae90ac2 0x61c0468a370b5a) (w 0x54c3e4875b00fa 0x1ea03ec6350cda 0x5f410d407b8072 0x7ec3db873d010e)) (q (w 0x1f243c88a8b149a 0x1f603e81530cda 0x6841bb83d10be9 0xabc2fa408d833e) (w 0x266428382c701c3 0x239424983d11116 0x1722094c635156a 0x2d9a0a9c5990446)))) (q (q (q (w 0x5a603e81578f12 0x16bc32880b10251 0x18d4472896b0926 0x1a0c1cd81528253) (w 0x240c2498a6b0b5a 0x2a2c31a895b058e 0x2c445a82ad0eca 0x18d447b82d30b32)) (q (w 0x1c84094894b0eca 0xfe457681690eca 0x2c603e861109c2 0x4a6104820d05b1) (w 0x3c10d82e901c1 0x141c1bb80130012 0x2b4c55a8af909aa 0x3863088afb0c6a))) (q (q (w 0x2341b784dd04a5 0x266432880e11206 0x2a2c0b586351116 0x38a070c61115f6) (w 0x55c53540e38b5a 0x2a2c070849301c6 0x240a058c0b100fa 0x2492070c63505ae)) (q (w 0x18dc05940e38ae6 0x22120a9c9f909ea 0x2bfc38f416988aa 0x28720b7c6110526) (w 0x1c740b787230816 0x5be1fc861115fe 0x1e1a093c459024d 0x25a20bdc1a11372))))))) (q (q (q (q (q (q (w 0x5f61fc85250112 0x5f40bd8a1d12d1 0x1f4058816f15e2 0x5be1c383f68163) (w 0x1f603e87890161 0x242a058c4c315d1 0xa943d2417d8392 0x1cf20c3c07d106a)) (q (w 0xebc02141c589ba 0x226430e82e1011a 0x76654586350936 0x1efa0c3cb8f030d) (w 0x20d20f0c46f053e 0x20d40c381e1025e 0x1ba410d412f80fa 0x17a431c882109ca))) (q (q (w 0x2d20f0c56b0b22 0x57e387815f0b2e 0xbf43b588671721 0x79610a8b8516f6) (w 0xb1c1e882b11681 0x2a2c447899914d6 0x126c390811b0312 0x24cc09641ef8522)) (q (w 0x57c0928a8b1332 0x126c229811b0e1e 0x225c2618a288237 0x2a2c4cc861d11ee) (w 0x2d4a096c49b0e46 0x4b4229811b03ca 0x46e153849b03de 0x2d040b18b5316b1)))) (q (q (q (w 0xddc16385e50986 0x18d4545888f011a 0x46c1058007042e 0x3245ac408d8936) (w 0xf445a0814d000a 0x35415387068237 0x2405a800f0026 0x29b454581590236)) (q (w 0x126c44c80430426 0x226402182490e6a 0xa5c3b440b58936 0x23604680b503b2) (w 0x59419e86b707e9 0x240c12081a9074e 0x179430c86610852 0xb842d689990996))) (q (q (w 0xd9424d8635111e 0x10a205ac3f9076a 0x132c16380850306 0x85c31a888f0b5a) (w 0x126c05a820b0422 0x17cc48e8312825b 0x114c3a780d511a2 0x1ec19e415f8936)) (q (w 0x10a40c78241074e 0xd9426581590cc2 0x10c2d883b506de 0x16c42e585611132) (w 0xfe4021c0430492 0xe9a03dc899076a 0x2142148179067a 0x16b426586610c32))))) (q (q (q (q (w 0x84410b863505c2 0x29b40af807b001a 0xd9424d83f9025a 0x22dc0c7407b876a) (w 0x1ec2278a10810b 0x13ea03dc08d0936 0xb1c0b080710b7a 0x29b408d40718562)) (q (w 0x1cf4330823b00e2 0x52415882490b5e 0x1f9c1e884c31682 0x2a2c548888f1332) (w 0x61c097807b0936 0x19342cb852c80e3 0x1c42278b530132 0x61c097807b0936))) (q (q (w 0x1c43c880b480e3 0x2360c3812f00f6 0x29b444c815f0085 0x1e4424d83f9011a) (w 0xed41b2818700f6 0x212021c12f00e2 0x1c4c10a8249049a 0x2d4c09583a3073e)) (q (w 0x10c227877109e6 0x61c03d879100e2 0x54a021c12f0936 0x10c07789f903c2) (w 0x10e0c3812f0936 0x1cba038c09f01bd 0xa8c397407b852a 0x1f5c3c487a50862)))) (q (q (q (w 0x1ec5768042810b 0x1f4021808500fa 0xba2021c04307c2 0xa4c3d0407b86ee) (w 0x1eea03ec0190086 0x1f43e9808912f6 0x2074336882307f2 0x208c4d080430032)) (q (w 0x64021881d0cda 0x19b43c4882280fb 0x1f400c8043103a 0x23dc261891a80fb) (w 0x19342cb822d086a 0x12c31a87770ca2 0xa5c3e9861d05c2 0x10c41180430032))) (q (q (w 0x240a042c07d0032 0x1a0c51480898b5e 0x19342cb84350986 0x18d430882e10096) (w 0x21400c80430eee 0x7141b1404380fa 0x115c1f7404b95f2 0x29dc3b2407d8606)) (q (w 0x23622b8af6810b 0x2662b8830306b5 0x2c5a05ac31f0d3d 0x38415a40ef81a6) (w 0xd8401c835681c3 0xecc1dc80088073 0xc7c07380008237 0x14dc02083388003)))))) (q (q (q (q (q (w 0x23f400040e78a6a 0x110c20640018baa 0x113446b412b8992 0x4be06e81ba825b) (w 0x50e4f5868b0285 0x3be1fb80ef07dd 0x2094420878f1031 0x5840a64149906e)) (q (w 0x54e0b980a70562 0xefc38741598ca2 0x586247888c82bf 0x7ca0afc15f1045) (w 0xbcc2a185030b16 0x20fc32688470bfe 0x10cc4fc861f0632 0x5cc40b8a97081e))) (q (q (w 0x6441588bb02c2 0x18dc39b815f07ba 0x13e40c284f70752 0x16f4318415f891e) (w 0x58e31b848f0c9a 0x57e24784f702be 0x86a0b2c2a70e59 0x2abc19d8247001a)) (q (w 0xdbc54b840f0c3e 0x5842e085b902ca 0x52c0b9817702ea 0x13e40c2815f0086) (w 0x1934328822d09ee 0x3820a5c637091e 0x52c45d847b0ef6 0x38624780430c6e)))) (q (q (q (w 0x534207800b0675 0x52e32882b102a6 0x62407088bb15d2 0x123c31b836f09f2) (w 0xa5c3ea414d82c2 0x53414f87bd157a 0x22ea0a6c019091e 0x123c31b84f91656)) (q (w 0x54c00c816482a7 0x53407084f9031e 0x53624784f70786 0x52c30f8159152d) (w 0x123c27c863706de 0x52e0a988bb01c2 0x13dc0a581631055 0xefc0a68019091e))) (q (q (w 0x20aa0a6c48f09ee 0x10c40d41539576 0x11ec15880a082b3 0x123c31b83d10d42) (w 0x18dc0a5865102b2 0x534070848f09f2 0x28624784f7077e 0x17d2044c089124d)) (q (w 0x1ef2070c19f0342 0x1dea0a5c7bb0032 0xbcc51f414d8086 0x57e1d085c882b3) (w 0x58652980190869 0x187c20685ef0a79 0x59630d892682c7 0x148a095c61b0255))))) (q (q (q (q (w 0x1f3a0b9c3030ae2 0x2bf20bac5b30666 0x10c04d41778be6 0x19ac41288d7023a) (w 0x2e3a04dc1ed103a 0x27c08c41798f12 0x60e4d0881e8233 0x2bd20c3c0430f79)) (q (w 0x12441bb418f8ace 0x67c1058ba08353 0x173a0ddc2170336 0x67c13781bb0032) (w 0x2a9c3bd819b001a 0x107405f8b668377 0x2bfc35f87770a86 0x3400a878b0356))) (q (q (w 0x1dec3088011000e 0x1e440bd81bb154e 0x2fe2b38982802b 0x1c05f897d0621) (w 0x159c28f851d070e 0x1e0c30881a10336 0x5638e8791002a 0x1c0205fc3cf01c1)) (q (w 0x12840d440e183d2 0x4414b80e082f7 0x14e2070c00d000e 0x6a60d0819d001a) (w 0x6ee02186690f29 0x59205fc635017d 0x6ec00a41c58992 0x76618e83428377)))) (q (q (q (w 0x186c05f41e1871e 0x79633480bf8f2a 0x3400380e10dfd 0x1c7400a81bb0022) (w 0x66c2b48922802b 0xcec20b40e18342 0x6840cd898e8377 0x7b624e83f683d3)) (q (w 0xb220f7c4c91309 0x82c042826f01b6 0x1d9410b819b033e 0x12642468376810b) (w 0x1854222840c833f 0x114444441f38992 0x7b622981ec83f7 0xfca105c4c11615))) (q (q (w 0x19a4416420f81a6 0xa7c0cc87bc8423 0xa9c39682970faa 0x41454f419995aa) (w 0x3ec08286fe842b 0x86606a826c842f 0x30442e80f30421 0x8540cc86ff042e)) (q (w 0x1cb43ea87bd0c3a 0xa9c56a8297053e 0x182c00040f38ef6 0xfca000c049008e) (w 0xc0c58b40498a32 0x1264289419995ee 0x85e1e98a808423 0xfc2107c305041d)))))))) (q (q (q (q (q (w 0x159c4a14227892a 0x7b606781ec845f 0x8e601280a305cd 0x4ec1f880231425) (w 0x62424e81ed158e 0x2d621580b48047 0x61c0f6c6690f95 0xdbc257423b8f92)) (q (w 0xc9c004423f86ca 0xc2458242419482 0x91e2b38714848b 0x1de1b484a100ed) (w 0x9363e58a27030d 0x86a0bfc44902fd 0x2a9c39042438486 0x1f2c126814b0546))) (q (q (w 0x37a0a5c7890f2e 0x1ad44a7424d8006 0x94e281854b0a56 0x17342e5822d0485) (w 0xee42ed4243855a 0xa262c9884484cf 0xa465248b490675 0xabe1e784410819)) (q (w 0xad622586230e15 0xe6415dc8650809 0x90420742c3873a 0xb1e02f8ab88483) (w 0xb2e2d684d702c9 0x188c12e810f050d 0x1641958098859f 0xb46069886c8133)))) (q (q (q (w 0x197a126c00b0499 0x1f22044c6350112 0x32c03b409d813a 0x1392002c189000a) (w 0x1de2e5865b0c7a 0x25e1568223012d 0x32e31083310b0d 0x9b216ac3d90c7d)) (q (w 0x24aa16bc255055a 0x2a605282d70152 0x95405486710be9 0x84c00886210a0a) (w 0x18ec00940a9841a 0x29437785f515ca 0xe1c11682710192 0x86c0de851f0a3a))) (q (q (w 0x954282862103b6 0x17d20edc0a90022 0x27c052828b0caa 0x14140ed853704aa) (w 0x8b413840a58c42 0x86a0edc1bd0a3a 0x2a405281db074a 0x29612a85050022)) (q (w 0x9c410d83db13e5 0xce4377859506de 0xc0df827f0a3a 0x1dd40ce81dd05ce) (w 0x141431085370a6a 0x2a62d380a504aa 0x9c37780cb05c9 0x14140de81db0a3e))))) (q (q (q (q (w 0x6a2013c0a504aa 0x25c417240cb81c2 0xb9c0df81a98a3e 0x141429b853503ba) (w 0x188405480cb014a 0xb9c58840a98b4e 0x141405281a9037e 0x14942848a650c42)) (q (w 0x188419b85868197 0x14143108b108353 0x254c528821a837b 0x6fc28f830d0012) (w 0x954310802705ce 0x14140d480cb014a 0x9e05481bd0666 0x1c0cd81e91629))) (q (q (w 0x32c0de832d004e 0x9e28280a90352 0x1cda052c3d51269 0x155401340a995aa) (w 0x9544b185d0804f 0x1cac00c872c8197 0x2ce059851a8353 0x6f641180191055)) (q (w 0x9320dfc0930321 0xf441f983ef092a 0x77612d88ea83b7 0xaea0f4c66b1069) (w 0x13dc0bd85ad064e 0x5ee1df84c90886 0x66c2c885690a39 0xa9c00a41a18342)))) (q (q (q (w 0x7be30d81ee8427 0xa2e24684990fcd 0x82a0cdc19b0471 0x15a4133420b87aa) (w 0x99e26b82c28473 0x56215dc4ab06e1 0x17fc54d41598bfe 0x2d62a580b48587)) (q (w 0x1ba121c0970485 0x1994065406f8ad2 0x602780008197 0xaa027c45d06bd) (w 0xbfc14442d78c4e 0x2c631d80b08513 0x246a0a3c25d028d 0x24ba16cc61d11ee))) (q (q (w 0x8cc29b42e3921e 0x8ce30c85e90ce2 0x1aa177c3b5074d 0x166c1c5406b8412) (w 0x2c08781ba8413 0x132458541bb8c46 0x31c59b42f18c36 0xbde2b3898c85eb)) (q (w 0x99e263826709ed 0x111c41282d71059 0x107423642fb88a6 0x1e243d842fd8792) (w 0x305809a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,68623504908040331697814292930874253321),(2,8301958157964865118341),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,1335320),(12,16979255381),(13,1044951674064404564),(17,68010047306118525212631188),(19,127008962437301),(21,66527433515093),(23,124809201172684),(24,70126147164368727669645445),(25,124824173590529663033212935),(28,8560262142083443753095),(29,113260906135695),(33,2072663),(36,70427898945374174726889620),(37,113810997526687),(38,1843241),(39,70125999509340898131648648),(40,178283314408939000453610389508),(41,1040457422299799716),(45,104465886920854),(53,138551150108828),(54,1376296),(55,9335083942173423870114),(56,6641530511650326749316),(59,74357719601435953291665570),(61,65894242622850078675615876),(62,8449599694789079015577),(63,1139531116745236676),(64,102762421323924269040902169),(66,138552760623156),(67,9335169515514951745656),(68,1139545960554922146),(69,65289890352962715876794501),(70,8449568167941815607444),(74,1031423832416821381),(75,105016045478050),(76,69218862422775455957721223),(77,1121512867729973332),(78,136354475704372),(80,1139534415682822360),(82,9335160511064878801074),(84,136350717378584),(87,1393954483208468545276599381456186535232176150),(88,15503991003),(89,71335183677961896652873934),(90,99135717629532080812924953),(91,6235476935654773530676),(93,1139523417948831901),(94,15717068780756244143063044),(95,118211795509372),(101,100617461874836),(108,8449599696438547423365),(112,125908377215139),(113,136905708183753),(115,609138438975003871660595593416),(119,4706086071084070274140598082797721),(121,14362288214),(137,972895730502197383),(138,118209782390943),(140,7895918115861831000198),(141,119860794826885),(143,102762421346446116274118676),(144,9335083944373252595860),(145,2352987321590326626471749871632392),(147,1121513417351692441),(148,105015575683230),(149,1013428127752855750),(150,136903627563161),(151,1031441424804364421),(152,123157382930484),(161,1139547607204798626),(162,1139531116677685405),(163,8080498149338322731155),(164,76167344708611022822998088),(165,136901278269492),(166,16980295843),(169,1013427574171172950),(170,15101190334),(171,2039861),(172,107598382910852910686052425),(175,1062963875161890992),(176,9335034403677772824780),(177,71939609662750368669941926),(178,139104194642135),(179,16980476124),(180,136903493492905),(183,8744747601617900642452),(184,9335065932723052249140),(185,8707894644217054830756),(186,1044962122311327951),(187,972894631259168916),(188,2040033),(189,1013428127148564637),(190,108202661339699891323461673),(191,136904567349449),(193,136903425572948),(195,139102583685172),(197,1040449724912705683),(199,75264081897717705106325636),(201,108202919607636519910301769),(202,1013430876934693024),(203,123708548309145),(204,4706086069875033720009534223843460),(205,896314743211597958),(207,1013431426489106595),(208,139103590490275),(210,103366958029716727928602697),(211,13134545706772720951337),(212,1139528367697231896),(213,16711753881),(214,9150598491985956544632),(221,569519521387309359252769267859),(222,1139547059529613432),(223,4543774787472993519448473048547464),(224,810742502202318980),(225,8412530547011919970436),(226,139104194666711),(230,262460819745340580137078677510),(233,125907840344228),(236,812120101642945080629511397444),(237,66196658576715274691739783),(238,860288146155643045),(239,819750800968704134),(240,59489605733910268203474826212166672452),(241,1035923583082487942),(242,118211795509369),(244,136354475253880),(245,1121495269704794164),(246,138550545686580),(247,123709488275606),(249,1121520016703504582),(253,16711950549),(259,1783483730447679532),(260,8117504253867792375948),(261,9076811514592278274183),(263,7969952822025367265413),(264,1013428677710028960),(265,1335417),(266,824258248953766023),(267,972894630655205523),(268,959370086871089305),(269,102266259734690),(271,59156568563266547544185103954687098884),(275,8080646798916378140820),(279,136904567349461),(281,75868876875959185482023074),(284,125907840344240),(285,136353804615732),(287,1135030266232430748),(288,549711271869839665271319838870),(289,1044949475578585250),(290,8449622214436684669076),(291,136904567431321),(294,810733705035423879),(297,19608202276107172244603082199141761049),(304,136351656640565),(305,626467786025566774630070681732),(307,1013430876934693071),(316,1117016417612955768),(317,9150296695277598728215),(319,8560320698774204096645),(320,1107989974220185750),(322,1139547610292060360),(324,127008962617545),(325,9150598491986426708088),(328,609136020754375712235035672776),(336,1008889887535661109),(340,11275280409),(341,1860053720273141786),(343,9076798001594171441305),(346,8191322758109136871577),(349,9334975841486903722141),(351,124825944802264998271033414),(353,107598235323386772274618404),(354,1139514621855809693),(355,7785431311701242953865),(357,16980304079),(359,118209782268051),(360,7969952822022145908869),(362,9076816018189959184531),(363,8120885333),(364,122058073014434),(365,8191327264456335212694),(366,123707340349593),(367,262474421489161483201370275844),(368,139104731537615),(369,9298230997419579539653),(370,887298196832829572),(371,896305396087570564),(372,950348591616016516),(373,124804368744580),(375,8781663611061588770958),(376,1013428677844287623),(378,990910679572783251),(379,136904567431383),(380,8191196629828961018006),(381,9298172442373052661881),(382,12544240881519320178708),(386,138555177050236),(393,1026932878649892996),(394,1026937276696404100),(395,1026937276964839556),(400,9297875169613139968124),(401,136349643374645),(410,8191327264457945718919),(413,1035941177416278150),(415,1035945575865442438),(418,9224480049372071608498),(435,923326993851793540),(437,107598235323386772274356229),(438,932334193106534532),(441,986377388634980484),(442,8781695141205171814550),(443,119860593524899),(457,574473699433001609407595872390),(459,1112516666678870180),(472,120410953269398),(485,102762974748767778006278212),(486,959367338091946117),(493,981902380739747986),(495,1031424932129742981),(498,1108012517094449353),(500,990910129817165977),(501,74961850249151015686406264),(502,74356280534697629862477956),(509,1139528915372753055),(514,972895731106570438),(521,1135034664748851407),(522,1139532763663589534),(535,31133566511758590756855849),(536,136903493345433),(537,1117009261793714201),(541,1139534415213011140),(543,977398225181523992),(575,1035927981732978822),(577,584377824689800799288105926788),(603,1121531562515169449),(620,7969961827575153287318),(625,16711868585),(629,138548666638360),(631,70126184003803233058685062),(632,74357239909522245437104278),(643,15436906723),(646,16711983273),(651,16980222140),(665,123157516910645),(685,123155503882264),(689,16711999657),(701,9150634525732254580777),(703,8302007711304795758740),(706,76473819180408546650243222),(708,623976489928857851199191220278),(721,1135037413527748780),(739,1071984268623061157),(743,815235655193903188),(744,824256599887724694),(746,3383639),(747,7707625167042290613445145177653268),(804,74356907723996135383269511),(816,15973728446),(817,9150287705672744869909),(823,1751936540138848260),(824,138000387637410),(827,14352044320389790793794),(829,7748447747163028619411),(834,1031427681043259561),(835,7969961813278951940243),(836,227807566732794243473939267592),(837,1139514621855965346),(838,3547421),(840,2393574425531799634100018923937814),(843,3252517),(846,100617462005910),(851,1031442526463713481),(852,136902687924377),(856,3449161),(857,887312492832915590),(862,1026900988382969956),(863,900800198816596040),(864,136354877857879),(866,1040455222470844551),(871,13208620914545437368393),(875,3514711),(878,954843394345042004),(882,2941269),(885,3121509),(886,3481957),(887,70126147164364328548991125),(888,1126035161672704199),(892,37480722203628425615786028),(893,972865490711134341),(894,1134987379439861884),(895,963850593599782998),(896,819735405523927094),(897,309516142871316460355549650973),(898,1035908187637710950),(899,684627416702812184),(900,1008886589873487968),(904,74659729681894429093699748),(905,1071980419862626473),(906,136904768757913),(909,68010047270111171421732997),(914,1031441426146336915),(915,31133566489239492302766102),(935,8302025742199402438809),(938,1040432131183288470),(939,968374537145335958),(943,139102986404013),(949,9335065929974742794388),(951,1040435979809603750),(956,1013431976445812881),(958,116010624778388),(960,136904567431369),(964,2039977),(967,1031448024021803144),(969,1031442526463664276),(973,591805464962424588981524570308),(974,8449581680390435315848),(977,1013431976714756297),(982,1139536613296603300),(987,9335052421372736454815),(998,4990042282019735149658621567631494),(1007,138553498501241),(1011,1117012568181407864),(1012,136904768757973),(1017,9150409303414520447096),(1020,16779108542),(1025,2393611563733162676467502080507924),(1027,1071984270032773325),(1029,977365239832690760),(1070,1107986125795221654),(1071,3416421),(1073,1071984270166614182),(1074,15973728467),(1077,999917878962176150),(1080,7969952822025367494789),(1086,977347095474798616),(1087,977365239832772680),(1088,977347096280104984),(1092,2040024),(1093,16980418780),(1101,1040453571257319583),(1102,977365238222061640),(1104,100616455315606),(1106,100617260621974),(1107,3416405),(1108,8707894651363880632489),(1109,16980418748),(1115,1139514621251829917),(1116,8449622213886123122823),(1121,16711876809),(1122,75867068865325044331724948),(1123,2040040),(1124,8117540287063462060180),(1125,8560302670631463493768),(1126,8302007697010741919892),(1129,16711950551),(1130,968374537145360519),(1131,16711876791),(1133,117110606307475),(1134,7933005284632488460420),(1142,1116972980930379896),(1144,139101979771037),(1147,105015642783906),(1150,3383655),(1151,2941285),(1154,9335065933273479381197),(1155,10939973686),(1157,13208332683068834390054),(1160,851279847053607069),(1167,7969952819276588228756),(1169,8560320698775009566884),(1171,139104731644126),(1172,1139514621721690274),(1174,100617461989524),(1175,9298230997419579539660),(1180,138548666441752),(1183,8781695134059420057773),(1184,130857454665901),(1190,102762421323925919114084425),(1193,9076816018191838306482),(1196,103366375415972),(1199,1139532763797823650),(1200,9076811514592278274246),(1201,99517749108884),(1202,3481929),(1205,139104731644094),(1210,9224480046622218576019),(1211,1108016365116547231),(1212,16711950537),(1215,136904768561305),(1216,9297920205609078169724),(1220,9298019300196190748820),(1222,136904768757975),(1224,9224480046622352752787),(1225,138000857268372),(1226,130857454641328),(1227,1013428126947401881),(1229,102763306749625409193877529),(1230,136905708282069),(1231,959366238378950809),(1232,2040039),(1233,16712122537),(1234,972895730301067411),(1235,9150553435095270719608),(1237,100617461948569),(1238,1126035161873891487),(1239,1121531562515169481),(1240,19608222563471558921442954922405707798),(1242,564566552341255224669725327508),(1245,972869339471618183),(1247,287233222348656069942127542292),(1248,7969808689242353901701),(1250,10478165015062603079700),(1253,1013431976446255264),(1254,1013428677844263072),(1255,1107986125592780823),(1261,7969952822025031950489),(1263,124806717800596),(1264,968391031027835033),(1265,1031448023216292015),(1267,1013428677844189334),(1268,75564874312918932668039302),(1269,16712007863),(1270,1013428677844287638),(1272,99516809379987),(1274,16644489257),(1278,6678505071188846551193),(1283,9335160508863640682654),(1286,824258248953725061),(1288,123709823844559),(1291,7859128224801036189853),(1294,9335079422629535613090),(1297,103366241173637),(1298,8449599694788474871961),(1299,16711868629),(1301,16712122597),(1302,139103120842942),(1303,9150589481488167305336),(1305,1108005919353659542),(1306,972895731106570441),(1308,792726454291046533),(1309,139102650818719),(1310,127558852673712),(1311,107598678076773038438522948),(1314,108312969494662),(1316,120411020517574),(1318,16980025517),(1324,9335169515514481582200),(1326,70126220906306276918108296),(1328,68916741670855888258367620),(1329,139103590383803),(1337,9076870068535266361542),(1341,70125667467949770584162437),(1342,1134987379439861857),(1343,8560262142083443769477),(1346,16711868617),(1348,8302034750497363517593),(1349,16980287693),(1353,255046176938117856474140295190),(1361,1076486768202145926),(1363,16711868569),(1364,16711852233),(1367,1035941177416278183),(1368,1035950524204638342),(1369,7969898762884168753285),(1370,16980435134),(1373,16711950489),(1375,7969714103204348756103),(1381,1135026966690889852),(1382,37480722203628425615786021),(1383,1044961022799421613),(1388,255046176716743414041964478484),(1389,8449622216635707965641),(1390,1062977070509400240),(1396,16779108574),(1398,16711852185),(1400,2040037),(1401,574473094970082794893888102536),(1403,8449581680390569533588),(1405,139104731127967),(1406,972894631594926228),(1407,136905708183705),(1414,1107986124788383891),(1415,136904768684247),(1417,1139538264443338916),(1419,70126147096801536703266948),(1420,16711983320),(1423,8560302678878136598664),(1425,1139528917520589001),(1426,8560262141533687939208),(1428,1130525566757953671),(1430,16711983287),(1432,1013428677843796115),(1434,1013430876934693072),(1437,1071986467646464175),(1439,9224480048822248685746),(1442,16711876777),(1449,1013431976714739913),(1454,215421516141055859897210675204),(1455,1013428127752831126),(1457,9150292209824074612856),(1459,1376309),(1462,1008926177124515936),(1465,999917878961954963),(1471,12215058553),(1472,9076766458802244731033),(1473,972865490711109768),(1475,7969952794534355206277),(1479,1843368),(1482,137454054465695),(1483,7969961814378463568008),(1489,138553498476640),(1494,138550679928953),(1499,107598678058758090038738980)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753261 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc1e1e8848d15b5 0xb5c41681091759 0xbec0c2813a8613 0xc3e16b8852861b) (w 0x30437e4311860a 0x26c210ac21501a2 0x3de307832501ee 0x1c9a18dc2930f61)) (q (w 0x32c49680e50346 0x10bc243874b019a 0x15cc424881908ca 0x27ac46b89a11082) (w 0x20dc1ee83f91456 0x52c30b87b10622 0xa6c187831b0fc6 0x1e2418743118f62))) (q (q (w 0xa5c429430f8622 0x86a14bc5890f12 0x236c4b182b100d6 0xac61e982590cf6) (w 0x260409b82fb0fbd 0x1e2442987950562 0xa5e1878825052e 0x2702158c55f067d)) (q (w 0xb4619082d10be6 0x1bf217dc6190689 0x1d3a188c10701fa 0x70a18dc3d1091a) (w 0x20b41858023052e 0x5dc12283e907ee 0x114c06a87950932 0x2b2c2298a1082ef)))) (q (q (q (w 0x70e41b831b02ee 0x168a11ac235049d 0x8d42e485cb0a2a 0x1984432812907e6) (w 0x114c26585ad0ef2 0x2b2c06a8275076a 0x5ae0b5831b02ee 0x954082898913d1)) (q (w 0x1e540b587e30196 0x70c24e80d51326 0xb4409a416b906e 0x114c06a8185061a) (w 0x8d641b830510a6 0x5ae11a816b0eb9 0x231430d86f10809 0x20b4263879500d6))) (q (q (w 0x131c19a86b3052e 0xa5c41689e1079e 0x2b2c0e1849d02d6 0x20dc229831b02ee) (w 0x49c429416b81aa 0x5aa093c16b0cda 0x1e24429416b8cda 0xfb2093c12702d6)) (q (w 0x5ae12a80d10182 0xc2409b89f11301 0x1f7a0bbc127104a 0x20b40bb81c3888e) (w 0x5de0938825061e 0x19b441b844713d9 0x6d418886fd07ae 0x2094187882d02ee))))) (q (q (q (q (w 0x70c09b4177824e 0x20b40bb810700aa 0x5de0938825061e 0x5dc0e1caa710a5) (w 0x49c412830f105a 0xc3c553882c82ef 0x2eb211ac127104a 0x8d44298177042a)) (q (w 0x85612a875682ef 0x8d622380fd1661 0x70c0bb8b8f0fbd 0x49c412830f105a) (w 0x5de33487c8824f 0x1fa20e1c30b07ed 0x150c3e142458aea 0x14340f587c10ac6))) (q (q (w 0x1f1412287bb016e 0x24ba05bcb8f09c2 0x234c3de41eb8742 0x8449140b7816e) (w 0x4c2122c5ef162e 0x2a2205bc14b016e 0x5da098c333098e 0x2dc11d414b816e)) (q (w 0x5c60b8808882ef 0x61a04ec0b70139 0x1f2a0c3c09d038a 0x13242d6876502e2) (w 0x5dc0a5861b013a 0x2740c381ec813b 0x272a04ec0b70f92 0xacc10d40b78996)))) (q (q (q (w 0x5c626b8a2e8297 0x2720bbc4990385 0x15c55f41879326 0x20b418788248387) (w 0x8ee30d8a3283db 0x117406a84991191 0xb461958356852f 0x168a182c4c905b1)) (q (w 0xcb453f43098712 0xac438d430b8abe 0xc22e805f163e 0x1d0a02fc30106ca) (w 0x16a158c74505ae 0x1e8a186c037006a 0x49c39c43118982 0xcae02188268643))) (q (q (w 0x4a196c66b0fad 0x113431842d585aa 0xcde11685a28663 0x89a19cc10309b1) (w 0xa4c036422787a2 0x118422481a8867b 0x1ee004807a8687 0xd162d984d7124d)) (q (w 0xb5403dc00f00f5 0x13f40c484b085ab 0xd261b7836509ee 0x10421a7c0c913e1) (w 0x2582086c3d7021a 0x288c04e43538c2a 0xc9e193833886b3 0x3be22b830301dd)))))) (q (q (q (q (q (w 0xaaa06dc0db0139 0xeec48242ab827e 0x16bc59d865c8673 0x336066809c86b7) (w 0xa461b784d10521 0x5da12cc2590139 0x2720bbc45301a6 0x9ac04e41af835e)) (q (w 0x9be137809c84d7 0x272140c2810139 0x35404e426d84da 0x9c6138809c81ab) (w 0x37a139c2730139 0x35c04e40df84be 0x316062809c81af 0x272060c0c10139))) (q (q (w 0x34404e40c98192 0x37606e809c81a3 0x2720dac1b50139 0x95c04e425584aa) (w 0xae615c809c84af 0x7020dbc1b70139 0x9a404e41c184be 0xb06160809c84d3)) (q (w 0x2721b1c9590139 0x26ac04e43719222 0xe264ed809c86f7 0x2721c5c9630139) (w 0x24a404e438d9312 0xe46345809c871f 0x2721cac85d0139 0x283404e43a393be)))) (q (q (q (w 0xeb64af809c874b 0x2721d7ca4d0139 0x21c404e43b787f6 0xf8650b809c87b3) (w 0x2721f1ca1d0139 0x45404e43e99566 0xfb6512809c822b 0x27204ac0950139)) (q (w 0x267c04e43f58b9e 0xff633d809c87f7 0x2721ffc25f162d 0x1a1c04e4401925a) (w 0xf361e6809c880b 0x2721efc3df0139 0x1a7404e44098b0a 0x103e20a809c8817))) (q (q (w 0x272208c7b70139 0x27f404e44158d0a 0x106e388809c882f 0x272131c25f04c5) (w 0x9fc04e43eb87d6 0x1be037809c84ff 0x63a0a1c1430139 0x97c038418f84be)) (q (w 0x86610c809c80e3 0x27210bc2170139 0x2b3c04e40cb8196 0x76e12f81da883f) (w 0x272126c25f0499 0x9c04e412f825e 0xc6e18d809c804f 0x27210ac2150139))))) (q (q (q (q (w 0x97c1224127824e 0x10963be809c848b 0x2720b5c16b0139 0x97c0cc43218642) (w 0xa5e14b809c8333 0x3ba04ec34f0139 0x60c41140ef84be 0x97e22382908307)) (q (w 0x164c2e6837f0a45 0x18f412b85f4869f 0x109e2218a5c86ff 0x10a621083c91335) (w 0x9c612b82b904e1 0xae634a813d0cdd 0x8a215c47702a1 0x1bac2eb402388a6))) (q (q (w 0x28d221ac5f9147e 0x214a21bc3cf087a 0x112602184398cd6 0x4a231c4c916a5) (w 0x118c24c848d086e 0x24173812a88cb 0x119421b800f033e 0xf3c231848d0932)) (q (w 0x18ec268865a8257 0x12e4549419f8c36 0x64187443781ea 0xc3e08480ca8033) (w 0x1d22231c5e704dd 0x15a428d42b18562 0x702232c2ff0b26 0x146c1f980250452)))) (q (q (q (w 0xfce2f185e5072e 0x46c1b044678c52 0x118c316411b8ad2 0x118c2f2804888c7) (w 0x118e3c4882a8093 0x159c142843f0c61 0x25ac04b85c4887f 0x11b62318b6688d3)) (q (w 0x10fc1f1833d0fa9 0x4743bd882d0356 0x19ac415846d08c6 0x3cc0a9c153104e) (w 0xf8e066813a867b 0x1e72046c0cf0119 0x1c9407082c708ae 0x118e1c084ae887f))) (q (q (w 0x1ea077c56901dd 0x1c941e883810766 0x1ea077c0ef087e 0x22a41ae83830732) (w 0x17bc22b83030ae2 0x1c9407082c707a2 0x196a077c0ef087e 0xe0403d839d0736)) (q (w 0xf4421f80ef07da 0x3be39285e50bd6 0xd841ab805705cd 0xd74032818e858f) (w 0x38417388ed05d6 0x83c18183890e4a 0x63e2b4845701de 0x3bc1c486a908cd))))))) (q (q (q (q (q (q (w 0xe0e181856908ae 0xe0c1cdc1e910a5 0xe040c7800f0926 0xb1c1d983bf00fa) (w 0x115c077820f0ad2 0x63e07083030e4a 0x142433686690291 0x3c24983dd0682)) (q (w 0x83c16383b30702 0x3bc03e80e10e4a 0xc0c22b80570ad2 0x1941314057831e) (w 0xdcc175835d095e 0xe041df805705ce 0x1f41078569058e 0x115c0778389011a))) (q (q (w 0x15e18180e10e4a 0x12bc01785910165 0x1f633682a0805f 0x1cdc147861d0fc1) (w 0x15c2fa816900fa 0x16e432d407d877e 0x1cdc14787e0811b 0x5cc0f889af050e)) (q (w 0x2e8a046c057011a 0x178c04680b38cda 0x19c03880a300fa 0x11d457b801f01be) (w 0xbc1e884730926 0xe041df83c10766 0x15c181835d06ae 0x1fc017407d8ad2)))) (q (q (q (w 0x1a9c2b483031646 0x28e24d832a811b 0x11d457b819b05f5 0xa2425780ef87a2) (w 0x1f411f833f00a6 0x172a051c66d0146 0x70400981f70742 0x2bdc010822901be)) (q (w 0x178c2f283970a36 0xefc2b480570606 0x5263c78499060e 0xf94010801305cd) (w 0x86070850500a6 0x172a0b4c3bf00ed 0x19c048c4fd0122 0x2ac402b80e102d2))) (q (q (w 0xc0c2b483bf0f36 0xc1c24c81490042 0x8603e80a30f1e 0x18400f824515ed) (w 0x1e3c01081498606 0x21aa010c5690146 0x7dc0e040a3879e 0x12bc0e982390442)) (q (w 0x52403880a308e6 0x15c04687930ad2 0x28a038c0210256 0x67a04fc793013e) (w 0xdcc01285230b72 0xd842318473013e 0x1e4c095808d00e2 0x15a418180e10042))))) (q (q (q (q (w 0x234461839a8043 0xcfa012c0210256 0x1c4a038c3650512 0xe842e381c103ee) (w 0xcfc1a88149047e 0x1f42b483030726 0x3bc017408d804a 0x15a404683290516)) (q (w 0x94010807d00e2 0x94010882b0086 0x24403b80668043 0xd440a4823f0742) (w 0x1eb41c98ab1067e 0x384010839700a6 0x1f42b480570606 0xfcc0714021804a))) (q (q (w 0x842b483030f12 0x11943c784ae8043 0x4840cc85ef00b2 0xc12681db15ee) (w 0x15a402b83030042 0xf4c01880de8043 0x841f783f70bde 0x862b480570606)) (q (w 0x119402c8b25001d 0x17bc1e883ff05d2 0x3841f780d905ea 0x9601085690606) (w 0xffc17483b30131 0xc0c07083d300f6 0xecc16840318ad2 0x19b44764053801e)))) (q (q (q (w 0x31c3848aa900cf 0x14c24e803115ee 0x8401284a7092a 0x46a018c3030ad2) (w 0x9424a80310292 0x862b483030042 0x1ec029827f06d9 0x247c57b82270bde)) (q (w 0x85c2b480e101b6 0xba012c3030042 0xba41ab83ef077e 0x384173836706da) (w 0xc0c01082170ad2 0xee401c4025804a 0x17bc1ec402f80a6 0xbc012403184fe))) (q (q (w 0x15a401080310606 0x1cbc3338738804b 0x18a4059839a805f 0x9403f83070bc6) (w 0xba018c3030ad2 0x6dc554839b0552 0xc1c03f80311246 0x15c1818021004a)) (q (w 0xcac5d140218ad2 0x113c336843d004b 0xaa4054402f8042 0x113c22488348063) (w 0x1154017843d1056 0x10c41540218042 0xe63088088805f 0x11141a9820b0675)))))) (q (q (q (q (q (w 0x14e4d0836f0c2a 0x165c478835b116d 0x127c16a40578772 0x224283837f12a6) (w 0xedc20785a7140e 0x186c17081c5075a 0x3cc41540718992 0x1c1c204899080ef)) (q (w 0xd8c1ac8507035e 0x1d5438e838f082a 0x188c1ca825511aa 0x1894018829f09d6) (w 0x10c275407b96fe 0x1ee03d872d00fb 0x235408783590e0d 0x1894018807d01e6))) (q (q (w 0x1ec5bf829f04aa 0x73c1248a3880fb 0x19a439c838f074a 0x3cc46a810f0e0e) (w 0x1894018871d05ae 0x1ec5bf829f04aa 0x2354383407b80fa 0x10c0e780f3059e)) (q (w 0xf3412a871d071e 0x1f42758b7f053e 0x1ec39586250062 0x1ee20a806c8063) (w 0x1cda03ec54302b1 0x8403740318062 0x54c151872c8043 0x1e24036406f8c4a)))) (q (q (q (w 0x1b2037c06f00ff 0x814036408d968a 0x2662f8826c8123 0x9ba04fc1b700d9) (w 0x23b2051c0c104b2 0xada054c0fd020e 0x5c40b240b384ae 0x3662f6826c818f)) (q (w 0x1b206dc4b700d9 0x33c011405580aa 0x33e100806c8047 0x1e603c83bb0411) (w 0x32a012c0251069 0x131c1bb40cb819a 0xcec0f940df8982 0xc5418983cf06ca))) (q (q (w 0x2412070c9a105ee 0x19a437e40ef8992 0xc5c1df844301de 0x2a143c840ef8256) (w 0x802077c2e501de 0x12c452482a9069a 0x4ac0ce817b09ee 0x5406f83bf0886)) (q (w 0xbfc17b856911da 0xb9452280ef0342 0x3be10982e481bf 0x46e17b810791da) (w 0xb9407081e511d9 0x37e06f811b062a 0x1bf433481fb0f21 0xb9406f86ff0086))))) (q (q (q (q (w 0x46e2b387e881c3 0x1b7416b81790f21 0xb9406f86ff01c2 0x1c240b38a7c81bf) (w 0xc5c1c3838501be 0x486335870881c3 0xb9405f814981be 0xb9205fc6ff01c2)) (q (w 0x2aa43c84159802a 0x3be07082e501de 0x1abc42f81a70109 0xbb44d08705016a) (w 0x2fc07086bd05ca 0x199c476408582b2 0x1afc02186fd010a 0x2fc06f870901de))) (q (q (w 0x10c33386fc810b 0x2d605f80df0e12 0x1b405a87890f21 0x1bf2042c2e5010a) (w 0x2142b38b130292 0x21608382eb148a 0x5600a82a300d9 0x5410984e30f21)) (q (w 0x1bf200ac6fd029a 0x289c03340b58086 0x1bf4042843b0e12 0x1b2033c0b50dfe) (w 0x2a9c3f340b58aee 0xdcc0338161053e 0x541b683670dfa 0x37e14e8706817f)))) (q (q (q (w 0xa8c38340bf817e 0x268c0368aa701c3 0xdcc03381610c2a 0x1bf400a836d06ce) (w 0x56008801481df 0xc9a083c4550685 0x10a400c41498896 0x56630c8344829b)) (q (w 0x6ea0b2c61b0521 0x186c12f416987ae 0x5e6381801882e7 0x10da07bc1cb01ed) (w 0x241c2e8417b8846 0x3620c7c25504ea 0x3662f6838b0296 0x150c1e4841d015d))) (q (q (w 0x2be17980190bf6 0x1b20a5c57500d9 0x6c403641998496 0x6760d7806c8337) (w 0x1b20d0c56f00d9 0x15c403641a78ad6 0x6c62b0806c835f 0x1b20dbc24900d9)) (q (w 0x18c03641bb83f2 0x196032806c80c7 0x1b202ec05d00d9 0x6d4036405980b2) (w 0x7060fa806c836b 0x1b20e2c1cf00d9 0x75c03641cb83a2 0x6ce0d9806c839f)))))))) (q (q (q (q (q (q (q (w 0x1b20dcc1b900d9 0x7c4036406180c2 0x7560ea806c83a3 0x1b20ebc1ff00d9) (w 0x80c03641db83fa 0x77e0f381de80db 0x93a0f1c1e703c5 0x1c40b041e583ce)) (q (w 0x541b3836d06e6 0x19e37e80bf00ce 0xdcc033866d16d9 0x23b400a836706da) (w 0xa940d3406781de 0x164428d856711da 0x19c37e82eb010a 0x19a038c66b00cf))) (q (q (w 0x27c28f40bf8cd2 0x242c47f82c281df 0x95410c41618a06 0x3be0d380ee83cf) (w 0x4840f8c14b0e29 0x7ce05f88ed00ce 0x12142178af10d79 0x1bfc38486bf0dba)) (q (w 0x113422f846108b2 0x23b44d0870500ce 0x23b444481f3017e 0x263438441f3817e) (w 0x37a0fac14b00e2 0x1c438440df83e6 0x2bc4e7825280e3 0x185c51586bd05e6)))) (q (q (q (w 0x37c14c870104aa 0x7cc38384210c16 0x1c144bc86bf063e 0x3b405741f79342) (w 0x3bc4f586bd0e02 0x25e435f81f70296 0x7cc38382eb010a 0x4844d0870501be)) (q (w 0xa6403f406780ce 0x1c2042c1f30e0e 0x19c36e8617133a 0x19e47680850e02) (w 0x23b403381f50dfd 0x19c0f980e080cf 0x1c622189ec80cf 0x109a042c0bf00cd))) (q (q (w 0x188c5c040bf877e 0x1d2433189c481c3 0x6640db821a81db 0x205c405824081df) (w 0xdbc1b283f90f22 0x19405a835e8243 0x704586808483eb 0x10d20e0c05d00aa)) (q (w 0x99a0fbc48b05e6 0x41404241f9888a 0x2120fdcb830272 0x3e404241fd80aa) (w 0x68419840f981fe 0x184457f881c81ff 0x1ac0f1828283ff 0x9540f38649071a))))) (q (q (q (q (w 0x194a035c0d50c3a 0xef404941e38702 0x1b412d80ee8127 0x2e1c0fd40e181c2) (w 0x354024863083f7 0xe7c55740498c5a 0x3440da82728403 0x81602e813a8407)) (q (w 0x826048847f019d 0x1b2105c1a10c55 0x77602d828703ba 0x96c02d81c50435) (w 0x24202dc5d111ee 0x754033420f8332 0x19e45288a104ba 0x122c07280cb0e8d))) (q (q (w 0x20dc40e842f015e 0x20c43bf81430862 0x6ac406807f1342 0x122c5ae40cb82ae) (w 0x10bc05782fd06d6 0x229c281854b0032 0x7fc0be86f310be 0x1fc40ab80cb0fae)) (q (w 0x203403f89a11062 0x2bc441740cb8356 0x116402440cb8196 0x55e04f84008093) (w 0x1b60e781b100d9 0x961fc80cb0049 0x33a065c14b0c55 0x75402c817d83ba)))) (q (q (q (w 0xa0c04b81d683bb 0x170c23481e283ff 0x169c2688b6d0b2e 0x18d430c877f15d2) (w 0xe640af415982b2 0xe3c1c0835a82bf 0x18d42cb85170c9a 0xab4531850683c7)) (q (w 0x5660d881588427 0x186c26884970111 0x281c10985f4842f 0x134451683ad081e) (w 0xedc0f18b6d07aa 0x186c1528159053e 0x20dc19586350596 0x520acc77f0cd2))) (q (q (w 0x2b3200ac007001a 0x140c03e8bb703c2 0x42419d83b080fb 0x78626883d5056a) (w 0xdc10d819d0121 0x6740eb40378396 0x26941008b728397 0x56633681588403)) (q (w 0x2400780130109 0x3e24f848f0013 0x132430d82cb0112 0x190400a81590027) (w 0xc3a00ac04301e6 0x1d7c16c40f382d6 0x17242bd80ee82b3 0x6642e6416b8b86)))))) (q (q (q (q (q (w 0x1ce2109c1a70b2a 0xa7c0934221854e 0x19a411080150cd2 0xed41a44015802a) (w 0x132417887cc824f 0x78410442218c36 0x2c7c52283010962 0x7d4032832f11ba)) (q (w 0x8d41df8443016a 0x8dc0f241e18312 0x89e2aa880683cb 0x169c51e89410465) (w 0x7e00f80688467 0x13ea01bc03703ad 0x22034c48d0986 0x17406f4235876a))) (q (q (w 0x8a404840df80aa 0x97406f4225844a 0x8de0ce83628453 0x45e0ea81170429) (w 0x209a11bc2c1046d 0x2a8c2064025804a 0x197c33085eb1652 0xf2c03e42398c36)) (q (w 0x24402e808480fb 0x105c13881b7006e 0x27c05181a7019a 0x6de19c8008806f) (w 0x85c11fc5970011 0x1c00680848483 0x165424140078022 0x85c02b8008801b)))) (q (q (q (w 0x4630d86350596 0x524081823b0011 0x125c0ac40578896 0x2ec162800909a2) (w 0xb2c00740bb8596 0x13f41a481e0801f 0x1e8c0078443077e 0x674107400f8992)) (q (w 0x186c07989968293 0x6241f140f3800e 0x78622e806502b3 0x83e13e809703b5) (w 0x10606780410411 0x1cba122c4d10011 0x42416d4025804a 0x3bc0364249888e))) (q (q (w 0x1dbc07d82cd01be 0x6c40e7886306ea 0xeec004406d8b4e 0x2ba42f4823302ea) (w 0x220bac0b10992 0x67e16581e3033e 0x922125c61914e5 0x3bc49f42498992)) (q (w 0x133c4bb889b0496 0x2c40d885a70c32 0x23dc07781ca8497 0x9540e7876f059a) (w 0x78c12241cb8362 0x91630d8a2d0596 0x186c17080a1036d 0x16bc1c740a18992))))) (q (q (q (q (w 0x6de30d88ab033e 0x169c05882270011 0x9362498008844f 0x5d600381b102e9) (w 0x2bf2069c0d303e5 0x7ce1e7844101aa 0x73c07082cf01bd 0x9040b3424f8362)) (q (w 0x93a120c0070596 0x11f4120424f800e 0x11a42d588468483 0x165c4788543116e) (w 0xb2c10b883f0fce 0x1c29f861b1116 0x224545817084a7 0x208c044c0070c36))) (q (q (w 0x90423e8749090e 0xe4268823e82e3 0x11f400382cb02ce 0x59e21c803982e2) (w 0x52c14e83310e71 0xe601c81670cd6 0xe2008c0070021 0x159c58740398536)) (q (w 0x6240ca414b889a 0x14e188805282cf 0x14c00483bb1669 0x1cba029c44503f2) (w 0x14ca0b8c039053a 0x14c01c8171025a 0x4b6191805388fa 0x5920b3c44702cd)))) (q (q (q (w 0xefc1dd80090162 0x4b42238b351422 0x11f401c8053106a 0x14e02e80a88073) (w 0x21e16580870111 0x222096c66b10a6 0x4442940898952 0x1c10d40118cd6)) (q (w 0x5c6003867082cb 0xdc20cac007116d 0x1c47b41f9800e 0x8fe003838e8437) (w 0x1daa120c0070721 0x1c1db4259800e 0x97e00383e084b7 0x1042131c0070811))) (q (q (w 0x1c20b4267800e 0x9c600382ba84db 0x50a010c0070041 0x1c1214143800e) (w 0x25e00380968487 0xc1213fc00705b1 0x1c0114289800e 0xa3e00388dc8047)) (q (w 0x12a06cc00701b1 0x1c01b404b800e 0x3e003800e806f 0x78a036c00700d9) (w 0x1c05d41e3800e 0x4e00380128177 0x83a070c00701c1 0x1c077420f800e))))))) (q (q (q (q (q (q (w 0x8ce003823281df 0x85a0b5c00702d5 0x1c0ff4217800e 0x16e003805a83ff) (w 0x92a0cfc007033d 0x1c0e5424b800e 0x91600382448397 0x37a003c007036d)) (q (w 0x135c09041b78186 0x28622380a08243 0x6440cc80750125 0x1d60848b9700b6) (w 0xf12049c12d1069 0x6cc048838100c6 0x6640d3888b0426 0x1be41d581d880c7))) (q (q (w 0x57451f814106fa 0x1a344b286ed02b6 0xbcc2a186cd0d92 0x1d6c031883f023e) (w 0x200432082cb1476 0x87441a8817085a 0x211c21c810900b6 0x24c41180b90c06)) (q (w 0x1d2414687e1106a 0x18e14d80390646 0x7ba049c3230142 0x2aba050c3230212) (w 0x13244cb8249024e 0xa343f080930142 0x24e1918063088e 0xc8c146824f0fc1)))) (q (q (q (w 0x24a031c29b00c6 0x18e14d806302ea 0x4341dc8a7b11d9 0x112c26d811300ae) (w 0x15e03280b50c36 0x8ec01d80750fcd 0x1f8408480e10242 0x2d40328057051a)) (q (w 0xc8c031844b0682 0x134007403b8536 0x18c01d812b0646 0x1b1418588ec801f) (w 0xec1df800f0316 0x3e19180630896 0x51457d82710fcd 0xbe421c861b0596))) (q (q (w 0xee0c0810309b6 0x217c47e86b100f9 0x1b8436f86e3114e 0x281c1d484b309d2) (w 0xbcc0ca82bd06b6 0x20fc1bc88f10b2e 0x94c44587e70c1a 0x2ec52c82170fc2)) (q (w 0x200442986350596 0xc8a02bc66b0c36 0x10e201dc00f0076 0x18e00788230112) (w 0x18c301842d00ad 0x211c00780390076 0x3a01cc835102e 0x4601c88350022))))) (q (q (q (q (w 0x111c0b389cd0359 0xc8c00780110312 0x23c404b89948023 0x10e42d38ab5018e) (w 0x4441a81b1001e 0x5d400840398536 0x8f40ef403b8072 0x131c19a82ef02c6)) (q (w 0x6b409885a90666 0xe4223803b02ce 0x3e008800f0646 0x32a008c09b0fa5) (w 0x3e007829b0c2a 0xba01cc9390e5d 0x15e21c803b801e 0x2b72031c63b0fcd))) (q (q (w 0x9fc05a8199044a 0xa1c114817c80eb 0x1f631081b1039e 0x7ea044c0c301a5) (w 0x114c0c2857f036e 0x73431982aa8127 0x23f40c9852b0462 0x68c28182650d46)) (q (w 0x14fc0d381db107e 0x5f410e819904a2 0xc7c30e805b050e 0x211c360802d03aa) (w 0x4dc03e80ad0112 0x9d4007882b1096 0x6243a480930eb6 0x20d4130845303f6)))) (q (q (q (w 0xb62fe832300ae 0x9f40aa80630cbd 0x9fc0cc819b03b6 0x1fcc0bb861d04f2) (w 0x205c01d8853005a 0xc8c02b883504c2 0x83421583f0805b 0x2ac09a818900b6)) (q (w 0x30c1e980fb04ba 0x114c049802d01be 0xc8c1308057106a 0x68c56c883e805b) (w 0x7540be81db034e 0x62409980ad16c6 0x1d6c0cc81790e92 0x211c30e82dd00b6))) (q (q (w 0x98402b883500fa 0x208c20e83c90646 0x3c4158817005a 0x9e40cc827e8077) (w 0x69c0dc80050122 0x2bc0bc883f0e92 0x1fcc3ad806d108e 0x20d401d80e50202)) (q (w 0x208c191826100ae 0x3c4158817005a 0x361a7800c800b 0x104c0d680790fcd) (w 0x2d8c0a3800d062a 0x6640e881790e92 0x16c0e082870eb6 0x1f4423861d05ba)))))) (q (q (q (q (q (w 0x15402e80fb04ba 0x208c0de800501be 0x3c4158817005a 0xc8c1308057106a) (w 0x7740cc84ee800b 0x3c03e861d00b6 0xefc0fa80b504c2 0x20d4191800508ba)) (q (w 0x55419f400d80ae 0xa406781cf04fa 0x7d400687f3020a 0xefc03280b5163e) (w 0x3c130800508ba 0x13402b88350646 0x1cb2002c057106a 0x185c06d400d82a6))) (q (q (w 0xa630b820a801f 0x212016c66b0049 0x19c08880670216 0x46008872a8077) (w 0x12000c001068d 0x116c046400580fe 0x5414d800480af 0x18e0e28282800b)) (q (w 0x932033c3bb0469 0x8cc574406d894a 0x6c403280be80f3 0xed4265807880fb) (w 0x2dc0044079844e 0x1a400440898422 0x6341e180b70422 0x14003406988a6)))) (q (q (q (w 0x1260028048811b 0x1c00a822f10a5 0x54429802f000a 0x684463402f95e2) (w 0x26e14a87e08127 0xb22050c33d0e59 0x140d38037083e 0x19ac01740ab84ae)) (q (w 0x9cc1d180aa816f 0x3544fa809f04de 0x1413a802f0c82 0x1404e40ab8062) (w 0x2ae14a80aa813b 0x75c06780970619 0x3541f5409783aa 0x5405587e10e6e))) (q (q (w 0x69c04b40b9800a 0x1ec04e88ed0177 0x95409782a3013e 0x5405587e10172) (w 0x2ae117809d800a 0x209a05ccb190139 0x27405c8451016e 0x1fc04e40ab8156)) (q (w 0x2e4228802c816f 0x27405583f9005e 0xcb2055c0b70532 0x274055802f0236) (w 0xbc596809c805f 0x21402e8208805f 0x214c003882a813b 0xbc411866b0032))))) (q (q (q (q (w 0x1caa003c015000a 0x2c3c00640ab92fe 0x15b408380ab0032 0x141908625005e) (w 0xc8401782848157 0x19ac00380050156 0xbc01088248157 0x5fc0374021800a)) (q (w 0x8600380210032 0x8414a82850fc5 0x19ac00380ab005e 0x8600c806e800f) (w 0x1be01782470e55 0x1bc05bc0151045 0x1be003802f103a 0x9ba05cc00504d5))) (q (q (w 0x1414040bf800a 0x31e00282728187 0x322060c0050181 0x1406840c9800a) (w 0x34600280dc8197 0x95a069c00504a9 0x1413440dd800a 0x386002836281bf)) (q (w 0xdea07dc00503f1 0x141c44101800a 0x416002838c8207 0x902083c005047d) (w 0x140c34109800a 0x43600283ae8217 0x97a088c00504b5 0x141f44113800a)))) (q (q (q (w 0x47e00283588237 0x25208ac0050229 0x141fd4095800a 0x4b600283fc8243) (w 0x101205ec0050179 0x141ef412f800a 0x50600282628263 0x103a0a2c0050815)) (q (w 0x141334147800a 0x58e002826c82a7 0x50a0b3c0050835 0x1410c4143800a) (w 0x5e6002821e82ef 0x852013c005004d 0x14212417d800a 0x606002832082ff))) (q (q (w 0xc6a0c3c005052d 0x14062418b800a 0x63600283f4818b 0x352066c0050199) (w 0x1406b40d5800a 0x646002837e81af 0x36204fc005013d 0x1405940d9800a)) (q (w 0x26600280988167 0x63a0cac0050369 0x140ce418f800a 0x28e00280a28337) (w 0x78a01bc005006d 0x1403d419d800a 0x55e002815680f7 0x80a0d0c00503cd))))))))) (q (q (q (q (q (q (q (w 0x140f041a3800a 0x5660028158835b 0x5220d9c005046d 0x140354149800a) (w 0x45e002811680d7 0x67a0dac0050489 0x140f9419f800a 0x3ce00280f2836f)) (q (w 0x272002c0050395 0x27c05181af1172 0x6e600a8834835f 0x70600c808d0679) (w 0x70439780130351 0x1bc0c08007005e 0x9407f81b88027 0x1bbc2f784f08353))) (q (q (w 0x111c0d789bb02ce 0x33c01e8041005e 0x27c051809d00aa 0x13e1df804e807b) (w 0x205c4d6827b137d 0xb5c245804f02ce 0x7c401e80a10562 0xab415980ad0352)) (q (w 0x3bc06e80b9017e 0x27402a80910082 0x1c01780370146 0x69c04f85fb0a4a) (w 0x1cbc4c68030806f 0x4c01b81a7000e 0x1e040b3403d80de 0x1cb416b87370416)))) (q (q (q (w 0x69c01b872f007a 0x1bc003802f013e 0x52c41a40138026 0x1340038025002a) (w 0x13439740378026 0x4e0038013006e 0x3e404280c10269 0x6e201bc1c30236)) (q (w 0x4c00388311342 0x211c2aa8078807b 0x5401e82470026 0x1ccc4d08030807b) (w 0x4e14a8013007a 0x82a01ec0d70109 0x69c04f802f02ce 0x3bc4f18164809f))) (q (q (w 0x13a02ac3bf0426 0x111406d404f80ae 0x13402740578c2a 0x4c3eb80150fc2) (w 0x2aec40b4007800e 0x840de40138e52 0x14c09a404f83da 0x111c066818902b2)) (q (w 0x15c07f872e80a7 0x1cac05d818c80af 0x55c03d809f005e 0x7140ff406f800e) (w 0x2c4c08385e300f3 0x34c0178825034e 0x276003807b013e 0x214c0d38079020d))))) (q (q (q (q (w 0x1c03d809f01a6 0x1c31180150052 0xa400a804e8053 0x212014c02f013a) (w 0x1c04f81310146 0x45c03cc031009f 0x19ac02b409d800e 0x1e202bc029013a)) (q (w 0x1894015853f012e 0x284003807b013e 0x1cdc05d804e8057 0x2bc4003807b013e) (w 0xae03780570056 0xbc0d380150035 0x7a4014401b800e 0x1c0d389eb002a))) (q (q (w 0x1541e1801e809f 0xa2410682130292 0x55c08b804f034e 0x7e015811d000e) (w 0x1064210800f1055 0x314042400f800e 0x1c0ab80d3012a 0x9e431e865e80af)) (q (w 0xefc0e980550486 0x18740d3807b013e 0x2e543ad4055800e 0x26fc0d285e902da) (w 0x56c02a88170dde 0x1b34361868d0baa 0x15c158848b029a 0x211c1e481a7012e)))) (q (q (q (w 0x27c013802f1056 0x1c0ab80ad00f6 0x3c02780290bf6 0xac00d8015003e) (w 0x188c515400f8126 0x5404688528037 0x3c026801503d2 0x7c00d8006803f)) (q (w 0x1c0558024800f 0x3c151800f009a 0x3240688084800f 0x3440ca80be801f) (w 0x32c1478af28037 0x2d403281370182 0x21200fc0070896 0x31401e4025832a))) (q (q (w 0xa60f58008804f 0x2982015c0490e51 0x5441f402f8be6 0x10407e8024807b) (w 0x2d4032801f065e 0x111c09583bf03ea 0x4ec02e80f8803f 0x1bec0fe4025826a)) (q (w 0x1f400f40498272 0x13e06688cc803f 0xb3c0a081cf167d 0x47c04283d7021e) (w 0x34c31181170366 0xbcc3444055800e 0x208c21986630916 0x9202bc749023a)))))) (q (q (q (q (q (w 0x960c2845301aa 0x1cdc40b8881006d 0x61c01481f4806f 0xa9c04d40298316) (w 0xde0c2803680df 0x113c05a83bf0051 0x32c1024029800e 0x12609780490152)) (q (w 0x3201ec0070079 0x10c00a8079810e 0x68c017407b8302 0x292017c00702ee) (w 0x67432c8009028e 0x186c0cf81b50596 0x21e292850700fb 0x1b400484d502a5))) (q (q (w 0x12e545810d0096 0x1c415808710a5 0x5441588530222 0x1f6088807c80db) (w 0x54429804300d9 0x22043c66b00db 0x6dc157810b0de2 0x236264861b01aa)) (q (w 0x279c3618319057d 0x1694056812507ce 0x17cc1e38865020a 0x122c09382390442) (w 0x150c04680b705e6 0x12400f881702e6 0x14c26484470e92 0x20ac30680870372)))) (q (q (q (w 0x149400a87e10e6e 0xf403685f90c82 0x12633581b8803f 0x205a00fc06f003d) (w 0x6b405b80e5015e 0x13e39b8023009e 0xcdc116830902dd 0x12cc2034053800e)) (q (w 0x1bdc27b83c70dae 0x16b40c9828b136a 0x19c29286c10b4a 0x2360038817063e) (w 0x5ac0dd80dd017d 0x14c04685c30b92 0x19c40b802f0a86 0x943ad80f50052))) (q (q (w 0x190428180d50316 0x6e439b87e10a4a 0xf400f8419010e 0x24e003806d002a) (w 0x53c27b86590165 0xe140b8816501be 0xc5c2d7813706d2 0x22c171800b007e)) (q (w 0x5241b0833f0082 0xefc05a81f50826 0x107440b8065032e 0x6e40278093016e) (w 0xf42928419010e 0x7c1fc806d0c82 0xfe00380150e6e 0x190404380290371))))) (q (q (q (q (w 0x10600a873700da 0xf6c27b86570321 0x16bc1b4838502ca 0x22c17183170016) (w 0x104c0a48b1f067e 0x141c1df80b503ea 0x1cdc320800700ca 0x374090400b806e)) (q (w 0x170c2e4816b0376 0x62c2928067011a 0x14c07a80070e6e 0x96012802f0eb6) (w 0x21c0dc887f0015 0x1b429283410082 0x5439b801f07f2 0x6e422980248017))) (q (q (w 0x190428180d5010e 0x1cdc3f0801f00da 0x5400588170a86 0x122c05e4025807a) (w 0x229c17e894d003a 0x9dc48581610de6 0xf2405780f701e2 0x205c2a18025016e)) (q (w 0xf4281803f0016 0x543f0801f00da 0x42c4ba400b80de 0xb4c031401d810a) (w 0x7200fc61d01a6 0x382007c61d001e 0xd410d819b041e 0x3c0ea82870506)))) (q (q (q (w 0x1874069801b0226 0x41c02a400f803e 0x1cdc07980488037 0x2c00f801b10a6) (w 0x269c02d401d802a 0x31a012c19b032a 0x6e2013c02701f6 0x5a201ac66b00e2)) (q (w 0x13245af819902be 0x150c0fb846b0b16 0xf5c01a88170402 0x269c042817d031e) (w 0x7408e8663107e 0x45c01280270e92 0x7c03b801b10a6 0x2c00a800f016e))) (q (q (w 0xd600385250a0e 0x19ac0dc84c900e9 0x1dc00d885300c2 0x2c00a8035003e) (w 0x3a40238032806f 0x19dc3378083063a 0x4fc34a8697040e 0x3b40ad8179027a)) (q (w 0x1b242c6868d0dda 0x2040fb86cd0d86 0xdc40b854305e6 0x5f40c781c7043a) (w 0x17fc28188011096 0x198c08a875b107e 0x1d24245801d023a 0x214c08b8025004e))))))) (q (q (q (q (q (q (w 0x2dc00f80770036 0x141c0058015001e 0x1c01a80170a4a 0x56c15c81788067) (w 0x1b24023868d0dda 0xbcc04080570d9a 0x39401b88170a86 0x122c01a80170066)) (q (w 0x9401387490cc6 0x6c429801d023a 0x1dc08a81170eb6 0x17fc00f85031002) (w 0x141c005800f016e 0x1c00a883f0a4a 0x11741aa81be8037 0x19409b81330122))) (q (q (w 0x242c372894c803b 0x23c00e8817083a 0x88c115815106de 0x31c0bf812d0916) (w 0x2140b180c10e92 0xb340e381d50336 0x1fcc0618145031e 0x6400f861d107e)) (q (w 0x141c00780b70792 0x7600381010a4a 0x17403a805f04f1 0x741fc866b0372) (w 0x2dc00d80190e6e 0x141c0058015001e 0x1b3a012c0070a4a 0x394361814511fa)))) (q (q (q (w 0x205c20e80af129a 0x3ec3a4848b004a 0x20fc39b801d0346 0x6c1e48019003e) (w 0x2c00a800f016e 0x7600385250a0e 0xa1c0cd81d5004d 0x7c30e80d3031e)) (q (w 0x66c07781da804b 0x16414182cd0436 0x205c30e80d303aa 0x2dc41f801b015e) (w 0x1494283800b001e 0x592019c007002a 0x29c0cd821b0166 0x464042802701b2))) (q (q (w 0x7c07d80250066 0x1d6c075811d07f2 0x7400a800b0076 0x11403a40258036) (w 0x122c40181230966 0x205c01287490cc6 0x19ac0758835015e 0x20fc2ff803b0eb6)) (q (w 0x4741e480190d82 0x3c05b801d0842 0x1494283800b002a 0x142012c0070036) (w 0x100c16f832500e6 0x3ac076813d0246 0x20fc2ff88011096 0x10841e485250d82))))) (q (q (q (q (w 0x5740ad86c30baa 0x122c0a686cd0d1a 0x47433180190e92 0x1d441a4033800e) (w 0x39440184b30892 0x184019875b114a 0x20fc2ff80d30682 0x198c00b84210d82)) (q (w 0x1d2400c848b023a 0x940018195004e 0x5400780b7003e 0x6c29285070016) (w 0x200bc007003a 0x205c2a1831f05e6 0x1b0c3648965002e 0x6540138749029a))) (q (q (w 0x7421080250006 0x7c00780b70036 0x54400883f0a06 0x1494283800b04ea) (w 0x67c21c4001800e 0x18640ba85a70372 0x544158001108e 0x2e00a84490007)) (q (w 0xa432e8243005d 0x10c0d885a700ce 0x62c22980d50c32 0x1cdc01180d50216) (w 0x20d40018001108e 0x3e03780150016 0x1d2200bc0651195 0x39c3488099019a)))) (q (q (q (w 0x12cc1218017102e 0x8cc07a8ae90ff2 0x19c20982e30eb6 0x6c42d3824b0162) (w 0x183c4238619107e 0x60c00588350fc2 0xfe400781bd0002 0x1c00a87370006)) (q (w 0x14423400380de 0x1fc0008003002a 0x1844071802a8003 0x6ac404400380f6) (w 0xa002c0b70e56 0xe0dc80050cd6 0xc312887d1111 0x62c0c480888007))) (q (q (w 0x17240f283a68017 0x4a408185a30696 0x5542d6841310ca 0x132c1df8069032e) (w 0x40c581870012 0x3e06a8259000e 0x104c007855f00d5 0x4c0c3800904b2)) (q (w 0x22740c5800b002a 0x400184e101aa 0x230c0184009800e 0xc0048729089e) (w 0xa8c0004003800a 0x602001c003000b 0x19ac0c040098092 0x6e422480790017)))))) (q (q (q (w 0x1f4005400f95da 0x1ccc0e4817b001a 0x1c6439b89a10a0e 0x3c398872f0e46) (w 0x122006c0070002 0x156c025818115da 0x54006804b0302 0x42400440038006)) (q (w 0x2a004c1a115da 0x2439787370286 0xe0028003002a 0x42004c2930001) (w 0xc05b80090546 0xe000804d0002 0x1f40cf85a70a0d 0x1430d866b0302))) (q (q (w 0x1c00a88351056 0x13400a88350892 0xa8c01c40058002 0x2684283807d154e) (w 0x234c0008007000a 0xb40104007800a 0xa8c0018005000e 0x804d0002)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h32 h64 h120 h122 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u31 := (R u64 (R u32 (R u28 Z1613 28) 32) 64)
  have u30 := (R u64 (R u32 (R u28 Z1619 28) 32) 64)
  have u16 := (R u64 (R u32 (R u28 Z1625 28) 32) 64)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753261 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4097,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1039 u92 92),Z2193,(R u57 Z2955 57)⟩,⟨Z309,(R Z1388 u92 92),Z2336,Z3340⟩,⟨Z544,Z1751,Z2488,Z3854⟩,⟨Z804,(R u101 Z1933 101),(R u37 (R u21 Z2719 21) 37),Z4001⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4119,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1103 85),Z2227,(R u121 Z3040 121)⟩,⟨(R u65 Z437 65),(R u28 Z1410 28),Z2370,Z3524⟩,⟨(R u28 Z573 28),Z1774,(R Z2592 u122 122),Z3923⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1996 101),Z2799,Z4023⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4146,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1169 85),Z2253,Z3158⟩,⟨Z488,Z1544,Z2409,Z3689⟩,⟨Z622,Z1818,Z2649,Z3947⟩,⟨Z930,(R u120 Z2056 120),(R u120 Z2901 120),Z4042⟩⟩,⟨⟨Z183,Z1296,Z2269,(R (R u127 Z3261 127) u128 128)⟩,⟨Z507,(R u37 (R u1 Z1677 1) 37),Z2435,Z3759⟩,⟨Z700,Z1870,(R u120 Z2680 120),Z3982⟩,⟨Z984,Z2139,(R u121 Z2935 121),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4103,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1060 85),Z2201,(R u57 Z3003 57)⟩,⟨Z343,(R Z1392 u92 92),Z2347,Z3433⟩,⟨Z548,Z1755,Z2541,Z3875⟩,⟨Z816,(R u101 Z1939 101),(R u101 (R u85 Z2746 85) 101),Z4006⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4128,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1109 85),Z2231,(R (R Z3099 u122 122) u128 128)⟩,⟨(R u65 Z447 65),(R u28 Z1414 28),Z2374,Z3589⟩,⟨Z595,Z1797,Z2616,Z3928⟩,⟨Z899,Z2011,(R u120 Z2838 120),Z4027⟩⟩,⟨⟨⟨Z156,Z4152,Z156,Z156⟩,(R u120 Z1215 120),Z2257,(R Z3183 u30 30)⟩,⟨Z495,(R Z1550 u96 96),(R u127 Z2414 127),Z3712⟩,⟨Z657,Z1844,Z2656,Z3958⟩,⟨Z945,(R u57 Z2067 57),(R (R u120 Z2909 120) u128 128),Z4047⟩⟩,⟨⟨Z189,Z1331,Z2274,(R u64 (R u32 Z3277 32) 64)⟩,⟨Z517,(R u101 (R u65 Z1703 65) 101),(R Z2457 u16 16),Z3776⟩,⟨Z723,(R u101 Z1891 101),(R u120 Z2685 120),Z3986⟩,⟨(R u28 Z991 28),Z2143,(R u121 Z2939 121),Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4107,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1065 85),Z2219,(R u127 (R u121 Z3026 121) 127)⟩,⟨Z396,(R u28 Z1398 28),Z2359,Z3463⟩,⟨Z555,Z1760,Z2565,Z3900⟩,⟨(R Z827 u96 96),(R u37 Z1960 37),(R u120 Z2790 120),Z4012⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4134,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u21 Z1142 21),Z2237,(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨Z469,(R u85 Z1481 85),Z2380,Z3654⟩,⟨Z604,Z1801,Z2630,Z3932⟩,⟨Z921,Z2042,(R u120 Z2842 120),Z4032⟩⟩,⟨⟨⟨Z164,Z4159,Z164,Z164⟩,Z1235,Z2261,(R (R Z3207 u122 122) u128 128)⟩,⟨Z499,Z1596,(R u127 Z2420 127),Z3718⟩,⟨(R Z668 u69 69),Z1851,Z2663,Z3964⟩,⟨Z968,(R u121 Z2096 121),(R u57 Z2917 57),Z4053⟩⟩,⟨⟨Z258,(R Z1339 u122 122),(R u37 Z2291 37),Z3318⟩,⟨Z528,Z1724,Z2468,Z3784⟩,⟨(R (R Z749 u16 16) u31 31),(R u101 Z1896 101),Z2689,Z3993⟩,⟨Z1018,(R Z2166 u122 122),(R u121 Z2943 121),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4112,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1073 85),Z2223,(R u127 (R u121 Z3036 121) 127)⟩,⟨(R u1 Z408 1),(R u28 Z1402 28),Z2366,Z3495⟩,⟨Z560,Z1765,Z2583,Z3919⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1985 101),(R u120 Z2794 120),Z4018⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4141,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1159 85),Z2243,(R u121 Z3138 121)⟩,⟨Z478,Z1532,Z2389,Z3663⟩,⟨(R Z616 u92 92),Z1813,Z2644,Z3938⟩,⟨Z925,(R u120 Z2049 120),(R u120 Z2888 120),Z4038⟩⟩,⟨⟨Z177,(R u121 Z1271 121),Z2265,(R u127 Z3257 127)⟩,⟨Z503,(R Z1600 u96 96),Z2426,Z3724⟩,⟨Z678,Z1866,Z2676,Z3972⟩,⟨Z972,(R u121 Z2109 121),(R u57 Z2924 57),Z4057⟩⟩,⟨⟨Z293,Z1355,(R u101 Z2313 101),Z3327⟩,⟨Z539,Z1729,(R Z2484 u128 128),Z3810⟩,⟨Z758,Z1905,Z2693,Z3997⟩,⟨Z1028,Z2170,(R u57 Z2951 57),Z4089⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4098,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1040 u92 92),Z2194,(R u57 Z2956 57)⟩,⟨Z320,(R Z1389 u92 92),Z2340,Z3351⟩,⟨Z545,Z1752,(R u57 Z2490 57),Z3861⟩,⟨Z807,(R u101 Z1934 101),(R u101 (R u85 Z2736 85) 101),Z4002⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4121,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1104 85),Z2228,(R u121 Z3041 121)⟩,⟨(R u65 Z440 65),(R u32 (R u28 Z1411 28) 32),Z2371,Z3563⟩,⟨(R Z587 u16 16),Z1782,(R Z2593 u122 122),Z3924⟩,⟨Z883,(R u101 Z1998 101),Z2804,Z4024⟩⟩,⟨⟨⟨Z139,Z4148,Z139,Z139⟩,(R u85 Z1170 85),Z2254,(R u64 Z3160 64)⟩,⟨Z489,Z1545,(R u127 Z2411 127),Z3707⟩,⟨Z647,Z1839,Z2650,Z3950⟩,⟨Z932,(R u120 Z2057 120),(R (R u120 Z2906 120) u128 128),Z4043⟩⟩,⟨⟨Z184,(R u28 Z1302 28),Z2270,(R (R u127 Z3262 127) u128 128)⟩,⟨Z510,(R u37 (R u1 Z1678 1) 37),Z2437,Z3760⟩,⟨Z703,(R u37 (R Z1888 u5 5) 37),Z2682,Z3983⟩,⟨Z985,Z2140,(R u121 Z2936 121),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4104,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1061 85),Z2214,(R u57 Z3013 57)⟩,⟨Z344,Z1393,Z2348,Z3454⟩,⟨Z550,Z1756,Z2562,Z3876⟩,⟨Z818,Z1957,Z2753,Z4007⟩⟩,⟨⟨⟨Z87,Z4130,Z87,Z87⟩,(R u85 Z1110 85),Z2232,(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨Z455,(R (R Z1470 u30 30) u31 31),Z2375,Z3620⟩,⟨Z596,Z1798,Z2618,Z3929⟩,⟨Z903,Z2016,(R u120 Z2839 120),Z4028⟩⟩,⟨⟨⟨Z159,Z4156,Z159,Z159⟩,(R u120 Z1221 120),Z2258,Z3204⟩,⟨Z496,Z1591,(R u127 Z2416 127),Z3713⟩,⟨Z660,Z1847,Z2657,Z3959⟩,⟨Z956,(R u57 Z2070 57),(R (R u120 Z2910 120) u128 128),Z4048⟩⟩,⟨⟨Z190,(R (R Z1336 u92 92) u122 122),Z2275,(R u64 (R u32 Z3280 32) 64)⟩,⟨Z519,(R u101 (R u65 Z1704 65) 101),Z2462,Z3778⟩,⟨Z724,(R u101 Z1892 101),(R u120 Z2686 120),Z3990⟩,⟨Z992,Z2158,(R u121 Z2940 121),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4108,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1066 85),Z2220,(R u121 Z3027 121)⟩,⟨Z402,(R u32 (R u28 Z1399 28) 32),Z2361,Z3467⟩,⟨Z556,Z1761,Z2567,Z3902⟩,⟨Z830,(R u37 Z1961 37),(R u120 Z2791 120),Z4013⟩⟩,⟨⟨⟨Z113,Z4136,Z113,Z113⟩,(R u85 Z1156 85),Z2238,(R u57 Z3112 57)⟩,⟨Z472,(R u85 Z1482 85),Z2382,Z3656⟩,⟨(R Z612 u92 92),Z1808,Z2639,Z3933⟩,⟨Z922,(R u120 Z2043 120),(R u127 Z2849 127),Z4034⟩⟩,⟨⟨⟨Z172,Z4165,Z172,Z172⟩,(R u57 Z1245 57),Z2262,(R (R Z3210 u122 122) u128 128)⟩,⟨Z500,(R u127 Z1597 127),Z2421,Z3719⟩,⟨(R Z669 u69 69),Z1855,Z2667,Z3965⟩,⟨Z969,(R u121 Z2100 121),(R u57 Z2920 57),Z4054⟩⟩,⟨⟨Z262,(R (R Z1340 u92 92) u122 122),(R u101 Z2304 101),Z3321⟩,⟨Z530,Z1726,Z2470,Z3786⟩,⟨Z751,(R u101 Z1898 101),(R u120 Z2690 120),Z3994⟩,⟨Z1022,(R Z2167 u122 122),(R u121 Z2944 121),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4114,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 (R Z1075 u69 69) 85),Z2224,(R u127 (R u121 Z3037 121) 127)⟩,⟨(R u1 Z411 1),(R u32 (R u28 Z1405 28) 32),Z2367,Z3501⟩,⟨Z564,Z1770,(R Z2588 u122 122),Z3920⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1986 101),(R u120 Z2795 120),Z4020⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4142,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1166 85),Z2250,(R u127 (R u121 Z3143 121) 127)⟩,⟨Z479,Z1533,Z2395,Z3665⟩,⟨(R Z617 u92 92),Z1814,Z2645,Z3942⟩,⟨Z926,(R u120 Z2051 120),(R u120 Z2889 120),Z4039⟩⟩,⟨⟨Z178,(R u121 Z1274 121),Z2266,(R (R u127 Z3258 127) u128 128)⟩,⟨Z504,Z1659,(R u127 Z2427 127),Z3752⟩,⟨(R (R Z694 u16 16) u30 30),Z1867,Z2677,Z3978⟩,⟨Z980,Z2112,(R u57 Z2926 57),Z4058⟩⟩,⟨⟨(R Z298 u69 69),Z1379,Z2325,Z3328⟩,⟨Z541,Z1732,(R Z2485 u128 128),Z3830⟩,⟨Z772,(R u37 Z1913 37),Z2697,Z3998⟩,⟨Z1031,Z2188,(R u57 Z2952 57),Z4090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4099,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1041 u92 92),Z2195,(R u57 Z3001 57)⟩,⟨Z333,(R Z1390 u92 92),Z2341,Z3410⟩,⟨Z546,Z1753,(R u121 Z2516 121),Z3866⟩,⟨Z810,(R u101 Z1936 101),(R u101 (R u85 Z2742 85) 101),Z4003⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4122,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1106 85),Z2229,Z3052⟩,⟨(R u65 Z441 65),(R u32 (R u28 Z1412 28) 32),Z2372,Z3569⟩,⟨Z592,Z1785,Z2594,Z3926⟩,⟨Z896,(R u101 Z2000 101),Z2806,Z4025⟩⟩,⟨⟨⟨Z141,Z4149,Z141,Z141⟩,(R u85 Z1171 85),Z2255,Z3166⟩,⟨Z491,Z1546,Z2412,Z3708⟩,⟨Z648,Z1840,Z2651,Z3951⟩,⟨Z934,Z2059,(R (R u120 Z2907 120) u128 128),Z4044⟩⟩,⟨⟨Z187,(R Z1313 u30 30),Z2271,(R u127 Z3263 127)⟩,⟨Z512,(R u101 (R u65 Z1692 65) 101),(R u64 Z2438 64),Z3763⟩,⟨Z709,(R u101 Z1889 101),Z2683,Z3984⟩,⟨Z988,Z2141,(R u121 Z2937 121),Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4105,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1062 85),Z2217,(R u57 Z3014 57)⟩,⟨(R Z349 u69 69),(R u32 (R u28 Z1395 28) 32),Z2356,Z3458⟩,⟨Z551,Z1757,Z2563,Z3878⟩,⟨Z821,Z1958,Z2770,Z4008⟩⟩,⟨⟨⟨Z88,Z4131,Z88,Z88⟩,(R u85 Z1111 85),Z2234,(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨Z459,(R u85 Z1475 85),Z2377,Z3652⟩,⟨Z598,Z1799,Z2619,Z3930⟩,⟨Z904,Z2029,(R u127 (R u120 Z2840 120) 127),Z4029⟩⟩,⟨⟨⟨Z160,Z4157,Z160,Z160⟩,(R u120 Z1227 120),Z2259,(R (R Z3205 u122 122) u128 128)⟩,⟨Z497,(R u127 Z1592 127),Z2417,Z3715⟩,⟨(R Z665 u69 69),Z1848,Z2661,Z3962⟩,⟨Z957,(R u57 Z2080 57),(R (R u120 Z2911 120) u128 128),Z4051⟩⟩,⟨⟨Z191,(R (R Z1337 u92 92) u122 122),Z2276,(R u64 (R u32 Z3283 32) 64)⟩,⟨Z522,Z1712,Z2465,Z3780⟩,⟨Z737,(R u101 Z1894 101),Z2687,Z3991⟩,⟨(R u28 Z1003 28),Z2161,(R u121 Z2941 121),Z4083⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4109,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1068 85),Z2221,(R u121 Z3028 121)⟩,⟨Z404,(R u32 (R u28 Z1400 28) 32),Z2362,Z3488⟩,⟨Z557,Z1762,Z2579,Z3904⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1962 37),(R u120 Z2792 120),Z4014⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4138,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1157 85),Z2240,(R u127 (R u121 Z3132 121) 127)⟩,⟨Z475,(R u85 Z1487 85),Z2383,Z3658⟩,⟨(R Z614 u92 92),Z1809,Z2641,Z3935⟩,⟨Z923,(R u120 Z2045 120),(R u127 Z2850 127),Z4036⟩⟩,⟨⟨Z175,(R u121 Z1265 121),Z2263,(R u127 Z3252 127)⟩,⟨Z501,(R u127 Z1598 127),(R u127 Z2424 127),Z3721⟩,⟨(R Z670 u69 69),Z1861,(R u120 Z2674 120),Z3967⟩,⟨Z970,(R u121 Z2102 121),(R u57 Z2921 57),Z4055⟩⟩,⟨⟨Z289,Z1341,(R u101 Z2310 101),Z3322⟩,⟨Z531,Z1727,Z2476,Z3789⟩,⟨Z752,(R u101 Z1901 101),(R u120 Z2691 120),Z3995⟩,⟨Z1025,(R Z2168 u122 122),(R (R u121 Z2945 121) u122 122),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4115,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1076,Z2225,(R u127 (R u121 Z3038 121) 127)⟩,⟨Z429,(R u32 (R u28 Z1406 28) 32),Z2368,Z3505⟩,⟨Z565,Z1771,(R Z2589 u122 122),Z3921⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1987 101),Z2796,Z4021⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4143,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1167 85),Z2251,(R u127 (R u121 Z3144 121) 127)⟩,⟨Z480,Z1536,Z2400,Z3668⟩,⟨Z619,Z1815,Z2646,Z3943⟩,⟨Z927,(R u120 Z2053 120),(R u120 Z2897 120),Z4040⟩⟩,⟨⟨Z181,(R u121 Z1277 121),Z2267,(R (R u127 Z3259 127) u128 128)⟩,⟨Z505,(R u37 (R u1 Z1666 1) 37),(R u127 Z2428 127),Z3756⟩,⟨(R (R Z697 u16 16) u30 30),Z1868,(R u120 Z2678 120),Z3979⟩,⟨Z982,Z2117,(R u57 Z2927 57),Z4059⟩⟩,⟨⟨Z305,Z1384,Z2329,Z3331⟩,⟨Z542,Z1749,(R Z2486 u128 128),Z3835⟩,⟨Z773,(R u37 Z1915 37),(R u37 (R u21 Z2710 21) 37),Z3999⟩,⟨(R Z1036 u92 92),Z2191,(R u57 Z2953 57),Z4092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4100,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2196,(R u57 Z3002 57)⟩,⟨Z334,(R Z1391 u92 92),Z2342,Z3412⟩,⟨Z547,Z1754,Z2537,Z3868⟩,⟨Z814,(R u101 Z1937 101),(R u101 (R u85 Z2745 85) 101),Z4004⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4124,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1107 85),Z2230,(R u64 (R u28 Z3070 28) 64)⟩,⟨(R u65 Z443 65),(R u32 (R u28 Z1413 28) 32),Z2373,Z3570⟩,⟨Z593,Z1796,Z2615,Z3927⟩,⟨Z898,Z2009,(R u127 (R u120 Z2837 120) 127),Z4026⟩⟩,⟨⟨⟨Z150,Z4151,Z150,Z150⟩,Z1180,Z2256,(R u64 Z3172 64)⟩,⟨Z492,(R Z1547 u96 96),Z2413,Z3710⟩,⟨Z651,Z1842,Z2655,Z3952⟩,⟨Z936,Z2064,(R u120 Z2908 120),Z4045⟩⟩,⟨⟨Z188,Z1319,Z2272,(R u64 Z3276 64)⟩,⟨Z516,(R u101 (R u65 Z1698 65) 101),(R u64 Z2443 64),Z3775⟩,⟨Z719,(R u101 Z1890 101),(R u120 Z2684 120),Z3985⟩,⟨Z989,Z2142,(R u121 Z2938 121),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4106,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1064 85),Z2218,(R u57 Z3015 57)⟩,⟨(R Z352 u69 69),(R u28 Z1397 28),Z2358,Z3462⟩,⟨Z554,Z1758,Z2564,Z3881⟩,⟨(R Z824 u96 96),(R u37 Z1959 37),(R Z2777 u56 56),Z4011⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4133,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1112 85),Z2235,(R (R Z3102 u92 92) u122 122)⟩,⟨Z466,(R u85 Z1478 85),Z2379,Z3653⟩,⟨Z602,Z1800,Z2627,Z3931⟩,⟨Z920,(R Z2034 u56 56),(R u127 (R u120 Z2841 120) 127),Z4031⟩⟩,⟨⟨⟨Z161,Z4158,Z161,Z161⟩,(R Z1229 u96 96),Z2260,(R (R Z3206 u122 122) u128 128)⟩,⟨Z498,(R u127 Z1595 127),(R u127 Z2418 127),Z3716⟩,⟨(R Z666 u69 69),Z1849,Z2662,Z3963⟩,⟨Z967,(R u121 Z2093 121),(R u57 Z2916 57),Z4052⟩⟩,⟨⟨Z247,(R (R Z1338 u92 92) u122 122),(R u37 Z2278 37),Z3317⟩,⟨Z525,Z1723,Z2466,Z3782⟩,⟨(R (R Z747 u16 16) u31 31),(R u101 Z1895 101),Z2688,Z3992⟩,⟨Z1016,(R Z2164 u122 122),(R u121 Z2942 121),Z4084⟩⟩⟩,⟨⟨⟨⟨Z35,Z4111,Z35,Z35⟩,(R u85 Z1069 85),Z2222,(R u121 Z3029 121)⟩,⟨Z405,(R u32 (R u28 Z1401 28) 32),Z2365,Z3491⟩,⟨Z558,Z1763,Z2580,Z3915⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1969 37),(R u120 Z2793 120),Z4017⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4139,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1158 85),Z2241,(R u121 Z3137 121)⟩,⟨Z477,Z1496,Z2387,Z3661⟩,⟨(R Z615 u92 92),Z1811,Z2642,Z3937⟩,⟨Z924,Z2048,(R u120 Z2886 120),Z4037⟩⟩,⟨⟨Z176,(R u121 Z1268 121),Z2264,(R u127 Z3254 127)⟩,⟨Z502,(R u127 Z1599 127),(R u127 Z2425 127),Z3722⟩,⟨Z671,Z1865,Z2675,Z3968⟩,⟨Z971,(R u121 Z2106 121),(R u57 Z2923 57),Z4056⟩⟩,⟨⟨Z291,(R u28 Z1349 28),(R u101 Z2311 101),Z3325⟩,⟨Z532,Z1728,(R Z2482 u128 128),Z3791⟩,⟨Z753,(R u101 (R Z1904 u69 69) 101),(R u120 Z2692 120),Z3996⟩,⟨Z1027,(R Z2169 u122 122),(R u57 Z2949 57),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4117,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1083 21),Z2226,(R u121 Z3039 121)⟩,⟨(R u65 Z434 65),(R u32 (R u28 Z1407 28) 32),Z2369,Z3521⟩,⟨(R u28 Z568 28),Z1773,(R Z2591 u122 122),Z3922⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1995 101),Z2797,Z4022⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4145,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1168 85),Z2252,(R u121 Z3150 121)⟩,⟨Z486,Z1543,(R Z2406 u63 63),Z3670⟩,⟨Z621,Z1817,Z2647,Z3945⟩,⟨Z929,(R u120 Z2054 120),(R u120 Z2898 120),Z4041⟩⟩,⟨⟨Z182,Z1288,Z2268,(R (R u127 Z3260 127) u128 128)⟩,⟨Z506,(R u37 (R u1 Z1672 1) 37),Z2430,Z3758⟩,⟨Z698,Z1869,(R u120 Z2679 120),Z3981⟩,⟨Z983,Z2138,(R u57 Z2929 57),Z4060⟩⟩,⟨⟨Z308,Z1387,Z2330,Z3339⟩,⟨Z543,Z1750,(R Z2487 u128 128),Z3840⟩,⟨Z775,(R u101 Z1932 101),(R u37 (R u21 Z2716 21) 37),Z4000⟩,⟨(R Z1037 u92 92),Z2192,(R u57 Z2954 57),Z4094⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
