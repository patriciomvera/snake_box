import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s2712254 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116560447045686) (lf 57349) (lf 57349)) (lf 8560118005452542083208) (lf 123709085556937) (lf 140203706269886)) (node (node (lf 25840603766799) (lf 16644923512) (lf 25840603766799) (lf 25840603766799)) (lf 3557187603) (lf 8255152219) (lf 3506473)) (node (lf 7896026202252887867526) (lf 1564735) (lf 1013430876934635680) (lf 3244381)) (node (lf 18144022470673) (lf 99135754527523827993837576) (lf 69826572574823) (lf 98966515908636))) (node (node (node (lf 4630683653) (lf 1597552) (lf 4630683653) (lf 4630683653)) (lf 3288703013) (lf 12544200348022960848916) (lf 3195139)) (node (lf 1220629) (lf 11437260579116744491030) (lf 68725718556749) (lf 3506485)) (node (lf 6789122479188201341064) (lf 140200551833759) (lf 131407277777095) (lf 3408231)) (node (lf 123705863938201) (lf 876621) (lf 1007735) (lf 116558836432926))) (node (node (node (lf 11208417415) (lf 139651399532616) (lf 11208417415) (lf 11208417415)) (lf 15906218125) (lf 122060287959238) (lf 3522833)) (node (lf 99516071190675) (lf 136901614297257) (lf 69825498701911) (lf 3260741)) (node (lf 981886983952621714) (lf 1614019) (lf 62129454227497) (lf 3408249)) (node (lf 55528894275589) (lf 6241755205) (lf 2072789) (lf 15436374118))) (node (node (node (lf 79791760605864921497911300) (lf 15033303136) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 16040452239) (lf 66526426767385) (lf 3522845)) (node (lf 47830836371463) (lf 4094124085) (lf 123710025097375) (lf 3178833)) (node (lf 8117414157133615939724) (lf 56630687883271) (lf 893035) (lf 138548129792016)) (node (lf 88859811120682653817520134) (lf 7449862223) (lf 8389615675) (lf 136350717116456)))) (node (node (node (node (lf 1335429) (lf 126456051843126) (lf 1335429) (lf 1335429)) (lf 483373) (lf 5839167571) (lf 1040505)) (node (node (lf 1187857) (lf 16912449648) (lf 1187857) (lf 1187857)) (lf 1482805) (lf 8255135771) (lf 3244331)) (node (lf 18143619768329) (lf 4228309023) (lf 55531981545509) (lf 3211615)) (node (lf 2214846481) (lf 128107132035271) (lf 110621361574202983892762670) (lf 125354795368476))) (node (node (node (lf 13221666949) (lf 16913031292) (lf 13221666949) (lf 13221666949)) (lf 4094009381) (lf 52232775721031) (lf 3293443)) (node (lf 46731190509587) (lf 11437512784544503480342) (lf 105181121517887267174711324) (lf 3473719)) (node (lf 7969822190145161576584) (lf 516157) (lf 130857454854310) (lf 3309933)) (node (lf 303139) (lf 12175328519692063703106) (lf 1007715) (lf 126454441230366))) (node (node (node (lf 40133315338247) (lf 136353669906516) (lf 40133315338247) (lf 40133315338247)) (lf 7449485359) (lf 1777753) (lf 3211543)) (node (lf 7822230220957683957892) (lf 136901614182553) (lf 52232909938719) (lf 3342663)) (node (lf 51131384569883) (lf 55531042054213) (lf 66528037642313) (lf 3539321)) (node (lf 8412526040113556504708) (lf 7315496973) (lf 8121147479) (lf 16644333688))) (node (node (node (lf 92919001325701) (lf 126459138850916) (lf 92919001325701) (lf 92919001325701)) (lf 3288719377) (lf 123709622509721) (lf 3522847)) (node (lf 87421443301523) (lf 68723570860061) (lf 140202699579599) (lf 3473749)) (node (lf 52228882915351) (lf 127007486189767) (lf 1941739) (lf 98966247473176)) (node (lf 6715398561535624495238) (lf 14966989007) (lf 68727732019293) (lf 12080144436)))) (node (node (node (node (lf 1597575) (lf 138550679928886) (lf 1597575) (lf 1597575)) (lf 10994736881380318609442) (lf 6107586579) (lf 1024121)) (node (node (lf 114908697059465) (lf 139654889193596) (lf 114908697059465) (lf 114908697059465)) (lf 1387141674136125460) (lf 122060556427418) (lf 3359023)) (node (lf 10330573015638421454868) (lf 34638576148511) (lf 13134550210374361710628) (lf 3162467)) (node (lf 2214797329) (lf 128107132035209) (lf 1144045712696787118) (lf 138548935098396))) (node (node (node (lf 4764803079) (lf 117661166649416) (lf 4764803079) (lf 4764803079)) (lf 7315234829) (lf 103367511432038939215151174) (lf 3514795)) (node (lf 29138736029701) (lf 855785096552431766) (lf 139103322218701) (lf 3350935)) (node (lf 50029859676187) (lf 499761) (lf 62129454243941) (lf 3342703)) (node (lf 1351843) (lf 1695939) (lf 811059) (lf 139648580960286))) (node (node (node (lf 22541666164741) (lf 15772336214) (lf 22541666164741) (lf 22541666164741)) (lf 4228243471) (lf 48934106603545) (lf 3473689)) (node (lf 47830433718291) (lf 4228358203) (lf 105785658228184424664121374) (lf 3490121)) (node (lf 85837127663781805736280084) (lf 97926090784102505085681668) (lf 136904835915977) (lf 3309947)) (node (lf 30239321546759) (lf 14832738501) (lf 8523800631) (lf 98967321215016))) (node (node (node (lf 110512261243017) (lf 138553766936676) (lf 110512261243017) (lf 110512261243017)) (lf 3288670225) (lf 136904298930377) (lf 3162407)) (node (lf 100615985504407) (lf 4094009373) (lf 123710025212065) (lf 3408215)) (node (lf 86441664369572614550798350) (lf 127008023109831) (lf 62129722662957) (lf 125354526933016)) (node (lf 10920940892388331929636) (lf 16040714439) (lf 68726792364093) (lf 125356405981236)))) (node (node (node (node (lf 1089541) (lf 15033983072) (lf 1089541) (lf 1089541)) (lf 1532079) (lf 51132995510293) (lf 991329)) (node (lf 82814444134824463330082835) (lf 1499191) (lf 51133398294557) (lf 3375413)) (node (lf 119307280507029) (lf 140200551866551) (lf 108203214782563847118798918) (lf 3391845)) (node (lf 88521357598865) (lf 8560262142083443769480) (lf 7584194641) (lf 98966650126366))) (node (node (node (lf 9597689991) (lf 13422649416) (lf 9597689991) (lf 9597689991)) (lf 15906250925) (lf 103367511432038939215052822) (lf 3211529)) (node (lf 46732801187861) (lf 104465886920854) (lf 9298154428528259072156) (lf 3522881)) (node (lf 87421711769747) (lf 565315) (lf 66528037642343) (lf 3391859)) (node (lf 55528357437477) (lf 1679437) (lf 2040037) (lf 13423108168))) (node (node (node (lf 40134926016521) (lf 139652339056726) (lf 40134926016521) (lf 40134926016521)) (lf 16040468655) (lf 53332287332425) (lf 3277083)) (node (lf 47830433718279) (lf 8254873627) (lf 123710025162959) (lf 3260747)) (node (lf 103914654638235) (lf 47834058006599) (lf 136904835899561) (lf 3441021)) (node (lf 56628003266567) (lf 6376005711) (lf 2039929) (lf 123156577386536))) (node (node (node (lf 9887797121271134789636) (lf 138553901154406) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 97318390276241) (lf 9150593986187843240136) (lf 3326247)) (node (lf 118209782161559) (lf 95509714816837451367415836) (lf 8302034753247350751392) (lf 3539287)) (node (lf 8191210140627843104918) (lf 1646665) (lf 139104127590605) (lf 139648178307096)) (node (lf 101716168335497) (lf 62127843385361) (lf 2089087) (lf 138550545711156))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 117659958689846) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560118009301034123400) (lf 123709085556881) (lf 140203706269886)) (node (node (lf 43432789811215) (lf 16912449643) (lf 43432789811215) (lf 43432789811215)) (lf 3959873587) (lf 6241869851) (lf 3522857)) (node (lf 1253401) (lf 4228341815) (lf 6913040483) (lf 3277149)) (node (lf 2214846493) (lf 99135754527527676485877768) (lf 62129856897071) (lf 100066027552796))) (node (node (node (lf 4630814725) (lf 16643981379) (lf 4630814725) (lf 4630814725)) (lf 4094042157) (lf 12544200349672429617172) (lf 3227907)) (node (lf 15944596496403) (lf 11437512784544503578662) (lf 51132995575837) (lf 3522869)) (node (lf 7969714099905612644488) (lf 140200551768223) (lf 131407277777063) (lf 3506535)) (node (lf 123705863938193) (lf 745551) (lf 974947) (lf 117658348077086))) (node (node (node (lf 13355901063) (lf 117661971955796) (lf 13355901063) (lf 13355901063)) (lf 1433647) (lf 122060287959190) (lf 3358995)) (node (lf 86321931657349) (lf 136901614297241) (lf 53332690001951) (lf 3293509)) (node (lf 1286173) (lf 1630403) (lf 66527500738633) (lf 3449251)) (node (lf 88255274378863047984037892) (lf 7315497029) (lf 2072757) (lf 917539))) (node (node (node (lf 92919001325703) (lf 136354475212896) (lf 92919001325703) (lf 92919001325703)) (lf 3288719401) (lf 123709622509781) (lf 3359007)) (node (lf 47832447049751) (lf 4094124061) (lf 140202833862815) (lf 3375445)) (node (lf 8117414157133615890572) (lf 98531217785703672605851654) (lf 909419) (lf 85772107743256)) (node (lf 88859811120685952352403462) (lf 6375989263) (lf 8255135803) (lf 138549740404776)))) (node (node (node (node (lf 1597573) (lf 12214689846) (lf 1597573) (lf 1597573)) (lf 876589) (lf 6107603027) (lf 1040497)) (node (node (lf 26939175854089) (lf 17046683760) (lf 26939175854089) (lf 26939175854089)) (lf 33538661834773) (lf 104576584825608357357961242) (lf 3309867)) (node (lf 48929945346057) (lf 8523341879) (lf 57731139018789) (lf 3318163)) (node (lf 18143888220177) (lf 114912455614601) (lf 140203773452495) (lf 126454307012636))) (node (node (node (lf 13221798021) (lf 17046683715) (lf 13221798021) (lf 13221798021)) (lf 3020201997) (lf 48934106488855) (lf 3326211)) (node (lf 46732801122323) (lf 93696104730988573316399126) (lf 123709890978005) (lf 3506487)) (node (lf 7969822190145161560200) (lf 4228259873) (lf 127558852591782) (lf 3342701)) (node (lf 319523) (lf 1695949) (lf 1007699) (lf 10604118046))) (node (node (node (lf 22541666164743) (lf 138552693194836) (lf 22541666164743) (lf 22541666164743)) (lf 4228243495) (lf 53332287348821) (lf 3277079)) (node (lf 1237015) (lf 1116994424628740264) (lf 69825364418639) (lf 3375433)) (node (lf 51129505521685) (lf 46734143692805) (lf 66528037642281) (lf 3187075)) (node (lf 1368103) (lf 14027432133) (lf 8121147447) (lf 16912449571))) (node (node (node (lf 110511187370117) (lf 15301697636) (lf 110511187370117) (lf 110511187370117)) (lf 7583703087) (lf 136903762043081) (lf 3178789)) (node (lf 100615582834835) (lf 4094074925) (lf 140202699579551) (lf 3490133)) (node (lf 34636696838159) (lf 127008023060679) (lf 1958123) (lf 100065759117336)) (node (lf 1384489) (lf 16040730831) (lf 8389501021) (lf 13087703092)))) (node (node (node (node (lf 1335443) (lf 13422362691) (lf 1335443) (lf 1335443)) (lf 1433773) (lf 1744981) (lf 1024113)) (node (lf 1204243) (lf 1387137825643986964) (lf 1810525) (lf 3522863)) (node (lf 10330573011789929414664) (lf 34638307647519) (lf 13134568226422339960868) (lf 3309923)) (node (lf 6509830169) (lf 8560262142083443769540) (lf 7584211053) (lf 139648446742556))) (node (node (node (lf 2617434119) (lf 123158724870216) (lf 2617434119) (lf 2617434119)) (lf 90673421238059478307602444) (lf 103366625961301253300994070) (lf 3547567)) (node (lf 46730922074117) (lf 104465954168998) (lf 123709890863261) (lf 3375425)) (node (lf 10404369013426501156891) (lf 499745) (lf 66527500755045) (lf 3457393)) (node (lf 1368227) (lf 1794255) (lf 679987) (lf 11275624488))) (node (node (node (lf 40133852209157) (lf 14362214486) (lf 40133852209157) (lf 40133852209157)) (lf 7449600047) (lf 66526426882121) (lf 3490073)) (node (lf 30238650343447) (lf 8254890043) (lf 123710025195735) (lf 3162443)) (node (lf 85837127663781805736280076) (lf 97926681079912863791333380) (lf 136904835915945) (lf 3342715)) (node (lf 56628540153895) (lf 15906480269) (lf 7986798679) (lf 100066832859176))) (node (node (node (lf 24740957921293) (lf 139653278580836) (lf 24740957921293) (lf 24740957921293)) (lf 7583703081) (lf 123709622395033) (lf 3211559)) (node (lf 118208171548823) (lf 33538661785629) (lf 123710025113761) (lf 3424599)) (node (lf 86441664369572614550765582) (lf 7896134315035445444742) (lf 68726792429613) (lf 10201464856)) (node (lf 10920940888539839889416) (lf 16040845519) (lf 14020088513050138345532) (lf 12080472116)))) (node (node (node (node (lf 1409359877) (lf 15302418532) (lf 1409359877) (lf 1409359877)) (lf 1532067) (lf 12544200349672429731908) (lf 925793)) (node (lf 10134659219) (lf 34638307680279) (lf 53332555767885) (lf 3391797)) (node (lf 101715631349911) (lf 140200551866527) (lf 108203214782563847118798886) (lf 3457381)) (node (lf 123705863954585) (lf 8560262142083443753096) (lf 7584194609) (lf 100066161770526))) (node (node (node (lf 10134560903) (lf 13422690376) (lf 10134560903) (lf 10134560903)) (lf 15906218149) (lf 103367511432038389123694614) (lf 3227913)) (node (lf 46732801122309) (lf 101717107974313) (lf 1826911) (lf 3547567)) (node (lf 102815008792731) (lf 581699) (lf 62129454243881) (lf 3539315)) (node (lf 29139809902597) (lf 5436448837) (lf 2040021) (lf 14362632278))) (node (node (node (lf 40134926082057) (lf 125359358771296) (lf 40134926082057) (lf 40134926082057)) (lf 16040452263) (lf 66526426865737) (lf 3326235)) (node (lf 47832447000599) (lf 12819341499) (lf 140202833862871) (lf 3293515)) (node (lf 121506572230805) (lf 56630687899719) (lf 136904835670185) (lf 3383707)) (node (lf 56628540137479) (lf 6375989319) (lf 1693419988264484952) (lf 125355600674856))) (node (node (node (lf 112710479126669) (lf 917611) (lf 112710479126669) (lf 112710479126669)) (lf 97318457409680) (lf 9150562459341049888920) (lf 3375401)) (node (lf 100615985488019) (lf 139100906021021) (lf 1013431976714764448) (lf 3359067)) (node (lf 8191210140627843072142) (lf 44535120453701) (lf 139104127393965) (lf 86871887822876)) (node (lf 128104447402121) (lf 101553901350691461298487312) (lf 17114710238) (lf 139650057355316))))) (node (node (node (node (node (lf 1106053) (lf 123157516910646) (lf 1106053) (lf 1106053)) (lf 8560118009301034107016) (lf 123709085524113) (lf 8523849841)) (node (node (lf 783713206245908614) (lf 16913358972) (lf 783713206245908614) (lf 783713206245908614)) (lf 3691405331) (lf 6376087635) (lf 3162411)) (node (lf 18143619768341) (lf 4228341791) (lf 106993846205060452603936802) (lf 3293533)) (node (lf 18144022437905) (lf 99135754527527676485861384) (lf 110621361578709332567834702) (lf 109961632350236))) (node (node (node (lf 13221568645) (lf 16644595832) (lf 13221568645) (lf 13221568645)) (lf 3288702989) (lf 121510330671253) (lf 3252619)) (node (lf 46730922074131) (lf 11437512784544503578646) (lf 68725718556701) (lf 3359031)) (node (lf 7969822190145161576596) (lf 860289795624386718) (lf 131407143297191) (lf 3539303)) (node (lf 123705863905425) (lf 876623) (lf 974931) (lf 123155906297886))) (node (node (node (lf 1122313) (lf 123159530176596) (lf 1122313) (lf 1122313)) (lf 3288719399) (lf 118761685827734) (lf 3490067)) (node (lf 99516339658901) (lf 101716973658265) (lf 69825498701855) (lf 3342661)) (node (lf 33537051025429) (lf 1613893) (lf 66527500738601) (lf 3473785)) (node (lf 88255274414894044026257412) (lf 5167947789) (lf 1876149) (lf 1335408))) (node (node (node (lf 110511187370119) (lf 138553498501216) (lf 110511187370119) (lf 110511187370119)) (lf 26941189333009) (lf 123709622509769) (lf 3408159)) (node (lf 47832446984199) (lf 33539064504349) (lf 140202699612375) (lf 3391829)) (node (lf 1302559) (lf 98531217821735768159698950) (lf 876643) (lf 86871619387416)) (node (lf 100616656707719) (lf 100949364644900102929432590) (lf 114248139091603012690067514) (lf 139649252048936)))) (node (node (node (node (lf 1204359) (lf 12214730806) (lf 1204359) (lf 1204359)) (lf 483375) (lf 5704933395) (lf 1040481)) (node (node (lf 26939175837705) (lf 138555109113976) (lf 26939175837705) (lf 26939175837705)) (lf 29140480991253) (lf 14832853147) (lf 3326251)) (node (lf 10330320810210796666888) (lf 4228243487) (lf 13134568226422340206660) (lf 3342687)) (node (lf 2214830105) (lf 119310502125705) (lf 140203773452463) (lf 10469900316))) (node (node (node (lf 7231862348606289805445) (lf 17047249022) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7315234853) (lf 65427317907527) (lf 3350935)) (node (lf 29139004497941) (lf 105015777091735) (lf 139103322218715) (lf 3522871)) (node (lf 17044376608787) (lf 516129) (lf 130857387475110) (lf 3244399)) (node (lf 417827) (lf 1679555) (lf 1007667) (lf 136350046027806))) (node (node (node (lf 40133852209159) (lf 123159664394326) (lf 40133852209159) (lf 40133852209159)) (lf 3154436111) (lf 48934106603593) (lf 3375385)) (node (lf 17044108140563) (lf 1116994424494424216) (lf 52232641437727) (lf 3408201)) (node (lf 51129237020685) (lf 55531042086981) (lf 62129453998121) (lf 3219847)) (node (lf 30239724216359) (lf 14832771277) (lf 8523800679) (lf 16912769148))) (node (node (node (lf 92919001391241) (lf 15301738596) (lf 92919001391241) (lf 92919001391241)) (lf 3288703017) (lf 136903762043033) (lf 3227941)) (node (lf 118207768879251) (lf 4094074909) (lf 1843297) (lf 3539285)) (node (lf 86440483642843358226989070) (lf 118210990497927) (lf 1941613) (lf 109961363914776)) (node (lf 26940786663461) (lf 14027448463) (lf 8389500989) (lf 109963242962996)))) (node (node (node (node (lf 1597587) (lf 13423370312) (lf 1597587) (lf 1597587)) (lf 1417379) (lf 51133264076869) (lf 1024097)) (node (lf 1543675923) (lf 11363464594523139899412) (lf 53332555817045) (lf 3277107)) (node (lf 10330573015638421454856) (lf 69823216672815) (lf 1892455) (lf 3342691)) (node (lf 88521357631641) (lf 7969930299079227113608) (lf 62129856946257) (lf 10940039198))) (node (node (node (lf 4764917767) (lf 125357748158536) (lf 4764917767) (lf 4764917767)) (lf 11879686309) (lf 103367511432038939215151126) (lf 3383707)) (node (lf 46732801155093) (lf 104465954168982) (lf 139103322218653) (lf 3408193)) (node (lf 10404369013426366930962) (lf 401441) (lf 57731273498697) (lf 3482023)) (node (lf 1351717) (lf 1794243) (lf 13651140118577370775602) (lf 12080930868))) (node (node (node (lf 22541666230281) (lf 136353804124246) (lf 22541666230281) (lf 22541666230281)) (lf 91277957943850287122137102) (lf 48934106505241) (lf 3522841)) (node (lf 47830836387863) (lf 4228341787) (lf 140202833862875) (lf 3195211)) (node (lf 85837127663781805736230924) (lf 8412670172895966150788) (lf 128108608430249) (lf 3391869)) (node (lf 56627600613383) (lf 8707854109071898083468) (lf 7986798647) (lf 11274838056))) (node (node (node (lf 42333143965709) (lf 15435956326) (lf 42333143965709) (lf 42333143965709)) (lf 62125695639569) (lf 136904298930329) (lf 3227943)) (node (lf 100615582834823) (lf 68723570810925) (lf 123709890896033) (lf 3473751)) (node (lf 88521357615255) (lf 8486430125394151096454) (lf 110016824881924623630434348) (lf 136349643374616)) (node (lf 10920940892388331929608) (lf 8781650092566125265038) (lf 16980484285) (lf 12080513076)))) (node (node (node (node (lf 4630585349) (lf 15436636262) (lf 4630585349) (lf 4630585349)) (lf 1053944579064430754) (lf 12544200349672429731860) (lf 3162371)) (node (lf 10403094675) (lf 30239992635415) (lf 68725987057749) (lf 3424565)) (node (lf 119307280490633) (lf 105015642808479) (lf 108203214755541699262988326) (lf 3539301)) (node (lf 123705863954577) (lf 647245) (lf 7583965233) (lf 13087522846))) (node (node (node (lf 11208302727) (lf 136352864600136) (lf 11208302727) (lf 11208302727)) (lf 12684992653) (lf 119311441649815) (lf 3326217)) (node (lf 83417800140907063963435012) (lf 101717107974297) (lf 53332690034775) (lf 3178821)) (node (lf 120407194837147) (lf 680003) (lf 66528037642341) (lf 3252619)) (node (lf 55528894308389) (lf 6241787981) (lf 2039989) (lf 15033720928))) (node (node (node (lf 79790579942186610048679940) (lf 15033262176) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12819226767) (lf 48933972287513) (lf 3440925)) (node (lf 47830836371475) (lf 12685107355) (lf 123710025162911) (lf 3342667)) (node (lf 8117288054694580748428) (lf 47833655336967) (lf 1117020816129425608) (lf 9664593936)) (node (lf 88858040197222780681601030) (lf 7449731143) (lf 136904768684216) (lf 11275165736))) (node (node (node (lf 112710479093893) (lf 1925232) (lf 112710479093893) (lf 112710479093893)) (lf 3691421747) (lf 1794139) (lf 3408169)) (node (lf 100615985488007) (lf 139100905906333) (lf 1013431976714698912) (lf 3391835)) (node (lf 1318945) (lf 40136939708425) (lf 1067481769849749676) (lf 10940022812)) (node (lf 6789194545579406164104) (lf 123709085573321) (lf 17114710206) (lf 13087719478))))) (node (node (node (node (node (lf 1204357) (lf 125356540198966) (lf 1204357) (lf 1204357)) (lf 385069) (lf 941365585509941392) (lf 1040509)) (node (node (lf 927837190414786694) (lf 16643981424) (lf 927837190414786694) (lf 927837190414786694)) (lf 92484965266054652776169490) (lf 8255168603) (lf 3195179)) (node (lf 13745439023113) (lf 4228309039) (lf 1876069) (lf 3342685)) (node (lf 2214846489) (lf 114912455614661) (lf 110621361578709332567638062) (lf 123155772080156))) (node (node (node (lf 11074183301) (lf 16912449603) (lf 11074183301) (lf 11074183301)) (lf 7315267629) (lf 1761367) (lf 3260675)) (node (lf 29139004465171) (lf 11437512780695877238806) (lf 105181121531399715726917660) (lf 3408183)) (node (lf 7969822186296669536392) (lf 4228358177) (lf 130857454854342) (lf 3178861)) (node (lf 725166411895472272) (lf 876635) (lf 974899) (lf 125354929586206))) (node (node (node (lf 22541129293831) (lf 14227996756) (lf 22541129293831) (lf 22541129293831)) (lf 4228259887) (lf 122060220711062) (lf 3178773)) (node (lf 99516071190661) (lf 136901614280857) (lf 69825364451415) (lf 3211591)) (node (lf 51129237069845) (lf 46734412161093) (lf 57731139051561) (lf 3506553)) (node (lf 95119098552453) (lf 7315628109) (lf 8121147495) (lf 16643981347))) (node (node (node (lf 84122371432581) (lf 139653010145376) (lf 84122371432581) (lf 84122371432581)) (lf 62125695688745) (lf 136904298930391) (lf 3440927)) (node (lf 84022336846697872777953286) (lf 68723570860085) (lf 122610245099679) (lf 3424597)) (node (lf 34636696870935) (lf 118211393167559) (lf 1007723) (lf 92369177608216)) (node (lf 127005875314855) (lf 14027448519) (lf 2072701) (lf 100067638165556)))) (node (node (node (node (lf 1335431) (lf 136351656640566) (lf 1335431) (lf 1335431)) (lf 876603) (lf 5839151123) (lf 8389599345)) (node (node (lf 82209907429036952849072140) (lf 139654620758136) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1387141674136125476) (lf 14967070875) (lf 3440941)) (node (lf 84628054144109948558278664) (lf 8523341855) (lf 13134568226422340206628) (lf 3514795)) (node (lf 2214830097) (lf 128107132035269) (lf 1076488969238724782) (lf 136349911810076))) (node (node (node (lf 2617319431) (lf 116561655005256) (lf 2617319431) (lf 2617319431)) (lf 7315365933) (lf 52232641372183) (lf 3416479)) (node (lf 46731190542357) (lf 105015642742935) (lf 123709890977949) (lf 3244349)) (node (lf 32437673631771) (lf 4094042145) (lf 1908841) (lf 3285391)) (node (lf 811043) (lf 1794253) (lf 811091) (lf 138549069316126))) (node (node (node (lf 40133315338245) (lf 125358687682646) (lf 40133315338245) (lf 40133315338245)) (lf 7449468967) (lf 66526426882133) (lf 3408153)) (node (lf 30238247673875) (lf 1531963) (lf 69825364418591) (lf 3457353)) (node (lf 51131384569877) (lf 55531042021381) (lf 128108608659625) (lf 3277179)) (node (lf 56628003282983) (lf 15906513101) (lf 8523800663) (lf 17046986878))) (node (node (node (lf 110511187435657) (lf 136354743648356) (lf 110511187435657) (lf 110511187435657)) (lf 26941055115281) (lf 136903762026697) (lf 3309861)) (node (lf 87421443301511) (lf 8389107765) (lf 6510338141) (lf 3359063)) (node (lf 86441664369572614550798358) (lf 127007083520135) (lf 68727060930661) (lf 123155503644696)) (node (lf 22542605918217) (lf 14966972615) (lf 8389369917) (lf 123157382692916)))) (node (node (node (node (lf 873787397950718084) (lf 14362894422) (lf 873787397950718084) (lf 873787397950718084)) (lf 1532077) (lf 48933972254741) (lf 991345)) (node (lf 3422740499) (lf 1387141674136010772) (lf 68725718605909) (lf 3309875)) (node (lf 10330573015638421438472) (lf 105015911309471) (lf 56631493189671) (lf 3375461)) (node (lf 123705863954589) (lf 8560262138234951729288) (lf 62129856946225) (lf 92369580261406))) (node (node (node (lf 4765048839) (lf 126457259802696) (lf 4765048839) (lf 4765048839)) (lf 12685025453) (lf 103367511405016791359471638) (lf 3178761)) (node (lf 46731190509573) (lf 101167352037526) (lf 139103053652125) (lf 3440961)) (node (lf 10404369013426501148690) (lf 1441185969645944864) (lf 57731273498665) (lf 3359091)) (node (lf 29140078370853) (lf 1053962173398220994) (lf 2072825) (lf 12215148598))) (node (node (node (lf 40133852274697) (lf 138552827412566) (lf 40133852274697) (lf 40133852274697)) (lf 12819243183) (lf 66526426882073) (lf 3244315)) (node (lf 30238247673863) (lf 8254906427) (lf 123710025195679) (lf 3244363)) (node (lf 88521223397525) (lf 1630279) (lf 136904835899593) (lf 3416479)) (node (lf 56628540203047) (lf 5436465223) (lf 7986667575) (lf 109962437656616))) (node (node (node (lf 9887797121270329483268) (lf 136354877866086) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7583703057) (lf 136903761928345) (lf 3309863)) (node (lf 118207768879239) (lf 68723570810909) (lf 1013431976714764496) (lf 3490135)) (node (lf 8191075032088930599054) (lf 8486466157489704943750) (lf 110016824868412175078228012) (lf 138548666662936)) (node (lf 10920940892388331913224) (lf 1712209) (lf 139104060407996) (lf 136351522422836)))) (node (node (node (node (lf 2483200005) (lf 917571) (lf 2483200005) (lf 2483200005)) (lf 1417261) (lf 12544182333624451366932) (lf 3187075)) (node (lf 10403111059) (lf 34638307581975) (lf 53332555767837) (lf 3473717)) (node (lf 119309428007061) (lf 140200551833775) (lf 108203214782563847118569510) (lf 3359079)) (node (lf 88521223381137) (lf 745549) (lf 111225344864161882050265136) (lf 109961766567966))) (node (node (node (lf 13355786375) (lf 138551887888456) (lf 13355786375) (lf 13355786375)) (lf 15906349229) (lf 122609976533143) (lf 3244301)) (node (lf 86321931657363) (lf 101717107875993) (lf 53332690001999) (lf 3227973)) (node (lf 837756402579759250) (lf 811075) (lf 62129454227529) (lf 3375481)) (node (lf 55528894341157) (lf 7315529805) (lf 2072805) (lf 15302156388))) (node (node (node (lf 79791760533807327459983364) (lf 15772418144) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 16040583343) (lf 66526426865689) (lf 3490077)) (node (lf 47832446984211) (lf 1548349) (lf 140202833862863) (lf 3490127)) (node (lf 8117414157133615939732) (lf 56630687948871) (lf 1117020816129425576) (lf 136349106503696)) (node (lf 88859811084653856798556166) (lf 5302181903) (lf 8389615707) (lf 11275206696))) (node (node (node (lf 17043571204103) (lf 16643981419) (lf 17043571204103) (lf 17043571204103)) (lf 3959857203) (lf 6376104027) (lf 3457321)) (node (lf 7895918115861830975622) (lf 851282596235411612) (lf 1013431976446263456) (lf 3178845)) (node (lf 18144022470681) (lf 99135754527527676485877828) (lf 1957999) (lf 92369446043676)) (node (lf 8560081976655523119240) (lf 123709085573265) (lf 17114579134) (lf 109963377180726))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10d22f2c5670bc9 0x1d5c38c48938812 0x10e42d28432912b 0x9f405a82908867) (w 0x225e27484408873 0x1b2c44cc75b0ddd 0x226e3ad86a48d97 0x9f408882a50c9a)) (q (w 0x1d5c3aa489d816a 0x17f412d82b88eab 0xbec17e821d063e 0x734151489f8bee) (w 0x1a240e18211062a 0x188c30f86250cd6 0xc562e880030c3a 0x228606d84510221))) (q (q (w 0x55e0ab809d027d 0x5740b182dd0281 0x229644c864c9147 0x229e2d385b30869) (w 0x38c454c27d0549 0x1024226841c9157 0x22be0798442915b 0x175c22680e3086d)) (q (w 0x2bc08648b18812 0x2b414848b3831a 0x22de2d982ed116b 0x223245cc5b70ff1) (w 0x4a245dc5bd0b86 0x140c28c48bd8336 0x11dc23a8832917f 0x218c239883c9183)))) (q (q (q (w 0x11c43b748c19182 0x1dbe46087750eda 0x2306377875b0dc5 0x230e34e87430cb9) (w 0x16d2462c8c1083d 0x177239bc6350e6e 0xb1c3f048c78ab6 0x1d0c34e42c7858a)) (q (w 0x232644d86988d3b 0x1b92465c3210569 0x230c14a48cd8eae 0xb6409b48c382aa) (w 0x1d0c37342d98912 0x12260aa84210cba 0x1fda26ec4dd0885 0xb1e16387d10592))) (q (q (w 0x1aca324c64901cd 0x1a7414b46b39136 0xa8a35bc3370d6e 0x5da128c251049a) (w 0x1a9415148cf832a 0x1e14239878691a3 0x235613e829291a7 0x197a45cc5bd1171)) (q (w 0x1704424465f8c62 0x1c2c36d48d78b6e 0x236610883a90d16 0x236e2e185b70fed) (w 0x1a36108862d0d19 0x223a46ec5b10a21 0xafc3f348df8b9e 0xaf43e948e18fa2))))) (q (q (q (q (w 0x1e0a470c8e1058a 0xe62471c77f057e 0x1a6a1e5c3970796 0x209400b48e58eae) (w 0xb2440748258f92 0x1c3c35048e7857e 0x107c14988e98dd6 0x1c6c39a86e891d7)) (q (w 0x23be288841f11db 0x23c63b9853d0ee1 0x1082479c3190439 0x1baa47ac2950b66) (w 0x6543d248f78e1e 0x6cc10048f98342 0x15b42fb48fb8362 0x23fe466874091fb))) (q (q (w 0x1d6c38f4901883e 0x241630588869207 0x16cc20f4907911e 0x1a2e34582109213) (w 0x242e0cd84e309fd 0x9ea246c48d09f5 0x80c100831f046a 0x15540f382b18562)) (q (w 0x243e30b8772921b 0x1e563ca879d002d 0x1e760d982b70f6d 0x48a3acc69d0eb1) (w 0x11242ee491180de 0x24563ab867c9227 0x30c09549178d36 0x246e39e86229233)))) (q (q (q (w 0x1b5a48ec0030d12 0x246e1d480031236 0xa8a48fc73d0dad 0x248e2e8892184fa) (w 0xbee17d82fd0439 0x18aa492c1bd0a21 0x16bc286462b8c5a 0x1b9438c841b0c5b)) (q (w 0x1c3c37b462f8c5e 0x7c2493c6ab0e33 0x24ae2a08929837a 0x1442491c30b1245) (w 0x10e2496c1bd0a8e 0x18c4497c6a105de 0x175c45546318dd6 0x24c649382a69157))) (q (q (w 0x1a04368c70f0da1 0x195631986548d03 0x1e02499c3490835 0x188c0014935815e) (w 0x18d446846238c4a 0x18d648a86e48c4b 0x20ea09dc13b02f1 0x1fc2468c8350ade)) (q (w 0x1ffa3f6c7ed0692 0x1a0a48ac8070692 0x18cc35646838c66 0x24de05a88d48d5b) (w 0x842319c6330d45 0x1a2410846a3923a 0x24762a3886c8d13 0x1cca36bc6d70751)))))) (q (q (q (q (q (w 0x14fc1bf47338e6a 0x16dc44849398692 0x24f630d88889277 0x1d5c327493f8b6e) (w 0x185449f469b8d36 0x2506139892a927f 0x1b3a4a1c0b50525 0x251632886cf8e6a)) (q (w 0x193a49ac0b51269 0x18740014947919a 0x6f4438461d8c3e 0x1a6230fc5b91172) (w 0x1cd433f49499132 0x10da4a5c6510cff 0x175c06d88a1114a 0x24c421b494d8812))) (q (q (w 0x253e31989429263 0x254620e89470221 0xaa24a9c0d70229 0xa824aac5d70612) (w 0x24f2150c2a90b4e 0x2c408b42a98c2a 0x24f63ad867a8163 0x175c49846a58d4a)) (q (w 0x255e038812a9263 0x175c1558927086d 0x256630988608557 0xa424adc61310a5) (w 0x136c2fd495d9192 0x258634181f092bf 0xad24b1c75b0e2d 0x143a4b2c2c301e2)))) (q (q (q (w 0x25324b3c2930b62 0x16c0fa494d88a2 0x25ae252841c92d3 0x25b6097813111b1) (w 0x3fe003800501fd 0x17fa4b7c4d30881 0x12e427b497189c6 0x1b2e36583808973)) (q (w 0x113445688c1086d 0x25ce20485d306b6 0x16c438787230a39 0x129447a46f78dee) (w 0xaaa47ac0b905ee 0xaae2e984370dee 0x1bde25884010a01 0x13ea476c8ed0a19))) (q (q (w 0x1c7a4bac4d3095e 0x252414a471f927a 0x103c14080a70876 0x24f6040896c8877) (w 0x23d6374869f11e9 0x14aa4bbc7350e35 0xa524bcc1cb06ae 0x24b438785b10d42)) (q (w 0x1cd420d871b0dd6 0xd2447a84a50172 0x226439f46eb837a 0x1cd647f841c8e37) (w 0x23d6429835b1075 0x10dc28889630ddd 0x23fe281835b0692 0xe12496c03f0a55))))) (q (q (q (q (w 0xf3c280496387f2 0x18ae315800292f7 0x5440aa807312d9 0x1641c2497d8302) (w 0x152c2a2886c92ff 0x203407187aa9303 0x10c40b481509307 0x1d5c3a186f10cba)) (q (w 0x23ca0b4c6e50dce 0x51c0b7465d863e 0x1b8c333841f0836 0x1bbc379875b0e86) (w 0x10242268349086a 0x17f412d82b28ccf 0x140c28d46e5863e 0x1bbe26d84428dcf))) (q (q (w 0x1bce13982710eb9 0xad235cc6bb0d71 0x140c28e47438cba 0x26162e9835b11e7) (w 0x261e3b082751111 0x25aa4c4c44d1125 0x13ea4c5c44f0812 0x2e44b5498d8976)) (q (w 0x26461ad8430931f 0x19a24c9c6130fe9 0x14842fd46698d76 0x237e2e488de932b) (w 0x265e21b83570729 0xa944ccc3010bfd 0x1afa4cec5ad1337 0x247e1a983a9123e)))) (q (q (q (w 0x18244cfc6171115 0x184430b88889343 0x269607888ca9347 0x269e3d780e31021) (w 0x25ae3c6896b1111 0x26a641f834910e1 0x163a1bbc34306ed 0xd0c1ba458f8ad6)) (q (w 0xdce1a1837286eb 0x7a21aac34106a9 0x15ac2c841b38366 0x15a62b4857c83d3) (w 0x187a0e4c1b10391 0xaf44d2456b8b6e 0x15de2b085768afb 0x7822bac5610ae9))) (q (q (w 0x6ac0ee41e18356 0x78e0d581e283bb 0xa1a0d5c1ab03bd 0xce41a941ad835a) (w 0xa1e19d836483bf 0x161a1a9c33b06c5 0xce41a843638ac6 0xd962b1858886a3)) (q (w 0x14122c2c5630b09 0x6a40e145058aca 0x7160d481c48387 0x25522c3c5351309) (w 0x16844ce458981c6 0x16862e988fe8b23 0xa0d4c1a90629 0x188400143158c52))))))) (q (q (q (q (q (q (w 0xe31380028c3f 0x262310c6430131 0x1a1410840998c8a 0x84634382108c4f) (w 0x952119c68f0465 0x1a4c12a46298d22 0x190e34a81ac84ab 0xea20d6c6970359)) (q (w 0x1b541d446458da6 0x1a1e36c83a88d0b 0xea2347c6db0751 0x1b7c1f243a98dba) (w 0x1a4637d848a87cb 0x1412245c6fd0915 0x1c4c28246938e2a 0x141638885048d2b))) (q (q (w 0x16d234bc7390b69 0x1d3c2f245b58e76 0x1b563a985e48da7 0x198a2f2c7510bc9) (w 0x1d6c31046638eb6 0x18a63ad86288c43 0x122a348c75b0d21 0x1d5c34b448b8eae)) (q (w 0x194e38786528d2f 0xf9204cc70f0131 0x1aec33043e58e1e 0x190635d86408cc3) (w 0x19c212ac6bb04a9 0x1d2c31346718e96 0x19163a586448c4f 0x187a282c74b0a09)))) (q (q (q (w 0x1d34108461f8e9a 0x1a163a686848423 0x19b231dc73d0c75 0x1cf433a466d8e7a) (w 0x1aee39e86be8ceb 0xa35fc72f0d81 0x1cbc34340038e5e 0x1b0638586c28d0f)) (q (w 0xc52361c70b0e09 0x1c2c34743158e16 0x196e358865a8d1f 0x18f233cc6b10cf1) (w 0xec400b463d8d62 0xd061a080168763 0x5a1a1c343002d 0xed400b43ad875a))) (q (q (w 0x1ac640d8016876b 0x5a36cc815002d 0x20b400b46db9052 0x1b7e41080168dbb) (w 0x5a37dc817002d 0x207400b46fd8ffa 0x1c2e40c80168e0b 0xeda00bc7eb002d)) (q (w 0x2c1db4015802a 0x4600883b68017 0x1a521dbc1af0d25 0x6bc2824693835e) (w 0x14163df86b0835f 0x1b6a34ac7b90db1 0x1f3c36e46b18f9a 0x1b6e3e286de8db3))))) (q (q (q (q (w 0x1bf236ec7bb0df5 0x1f0438246df8f6e 0x1bf63de870a8df7 0x1baa00bc7b5002d) (w 0x14d42d046eb85ee 0x1c160de89668b43 0xc2445586b3066d 0x1c2e0de85128d67)) (q (w 0x1c3e0de88dd051d 0x1c4617682ef0f21 0x1c4e140827f0d45 0x1c3e47288950e1d) (w 0x2c00880151049 0x3ac41247159102 0x1640fb472f81ea 0x1ce62db856b107e))) (q (q (w 0x1cee18480e30549 0xa9239ec1e70a55 0x5a44b9474b8d5a 0x102405c82f7131e) (w 0x9ea0b4c4a506b6 0x24042ed425784ae 0xf0c46c427b8172 0x143c2888561044e)) (q (w 0x17fc12f83248e9b 0xd74311474f8bf6 0x1d4621a8433081e 0x1d4e43983491081) (w 0x1fd4406827d0e75 0x1fd429e87f08eaf 0x21cc29e888a8eb7 0x201c29e880c8f6b)))) (q (q (q (w 0x14f42a488348f77 0x172422788928a93 0x14cc29e88748f7b 0xa0409686208f83) (w 0x11342e981688c43 0x5bc49e817282d3 0x1aca3f5c1730106 0x257445546b385da)) (q (w 0xd423fec30904fa 0x102c48d48158d7a 0x2bc2114817881a 0x206e4a384229033) (w 0x2424148481d822e 0x1a8a410c8e5119a 0x7c20e7c1cf03aa 0x33c31148298396))) (q (q (w 0x23760e986e6905b 0x23fe2bf84bb0bf5 0x33c480c2850549 0x152c2a0886e819f) (w 0x13ae27585fe8a97 0x44248dc49311f9 0xa92066c0a5019a 0x226c20e85b30b4a)) (q (w 0x444327864d119a 0xd241c2493d81a6 0x744153495580b6 0x140c2c0851892cf) (w 0x20b606b882c8b03 0x15d20a0c14102c1 0x5862b086450e4e 0x15d2370c6450dc1)))))) (q (q (q (q (q (w 0xc842ff4973844e 0x26762b2850e930b 0x1b9a4d5c0350a39 0x45a124c249048a) (w 0x1d124d6c0510166 0x140c2ed850f12ee 0xcc4d549af8b8e 0x26c632a87489357)) (q (w 0x144a4d9c5030a19 0x12a24dac3c1078e 0x188c38180a50146 0x1432051c6d70d0e) (w 0x171c47943c7878e 0x23ce02d83828953 0xd024cec5611339 0x12c4a943418056))) (q (q (w 0x45c4a581f692a7 0x6c60d883409297 0x18ba1a0c07702a5 0x14321dfc3bb077e) (w 0xd0a317c5610aca 0x9b434549b7802a 0x4436e426384c6 0x1b7642880150016)) (q (w 0x2372428c40b0835 0xf7428e49b98baa 0x1754281853711ba 0x233420f48dd83a6) (w 0x1896312867a9377 0x111a48ec54d1239 0x14324dec0cb06ae 0xdb44db49bf912a)))) (q (q (q (w 0x4436d436d86ce 0xe5a4dbc87d002a 0x6ca4e0c3cb06aa 0x6ce295852704b6) (w 0x270e1cc80250725 0x163a4e2c3550725 0x17fc2fd89c784be 0xc1c0eb82a29393)) (q (w 0x139422041d78baa 0x14841f8837489cb 0xc32580e69397 0x273e1fe84fe939b) (w 0x97404349d189c2 0x135c4e9c17902ee 0x163c2fe49d58766 0x276630987de93af))) (q (q (w 0x10c24edc6090fc9 0x124c27d49dd8976 0x11a407984dc93bf 0x24b601e892c81e7) (w 0xf615b803d024d 0x1f7a07cc0f90885 0x163a3edc7db0a7a 0xec09549e18a42)) (q (w 0x1af40ef403b824a 0x174c44946bd8c3a 0x20661a4881893c7 0x1d4406880d90c55) (w 0x258a3a8c6d70752 0x23b420f49e580ae 0x206622e881891db 0x116622c83490845))))) (q (q (q (q (w 0x121623f84850839 0xa424f3c0db086d 0x206c08849e984fa 0x27ae0d084fa9037) (w 0x44248cc0691231 0x64c08849ed815a 0x27c61fb84fc93df 0x5ea4f9c8e90521)) (q (w 0x207a0bdc60104c2 0x11a422142618c2e 0x1f445149f58196 0x228e05c829080fb) (w 0x1be24e1c9c31389 0x16dc411474b8e96 0xffc27f426184c2 0x27de319871c938b))) (q (q (w 0x24424fcc8a50221 0x1a6414849118332 0x119c26e49fb8e6e 0x664036812089bb) (w 0x6661b8889680db 0xf2e1b585510795 0x9844138613103d 0x6760ce84fe84c3)) (q (w 0x27f622080430885 0x106020846b0889 0x16ec2dc892d1381 0x1116002855106de) (w 0xa924ffc19709f5 0x277427d4a018616 0x25ee4bd85f693bb 0x176a246c48f0919)))) (q (q (q (w 0x176a247c5cb0a8a 0x6340884545889e 0x138627084f89407 0x107a502c4d30921) (w 0x135424849f393e6 0xfa41f58600940f 0xfb404889d29413 0xe60bb81230072)) (q (w 0x14aa048c4e30339 0x15441b581b30082 0x19603281228083 0xada0cec3750881) (w 0x79c100437583ce 0xf607a803c87db 0xcec2ed871b086d 0x1a5a19ec5c9067a))) (q (q (w 0x11dc463428d851a 0x283623a85dc9417 0x960128029024d 0x1772507c2db0bed) (w 0x1c40944a118aa2 0x19d40f14a1388e6 0x215c226884a942b 0x174c4344a17907e)) (q (w 0x184c446484f909e 0x2d44504a19910e 0x287645382a69437 0x1a8a50fc65d0bf9) (w 0x75c1538303012a 0x9640f441d78546 0xa4212835484b3 0x147412781dc884b)))))))) (q (q (q (q (q (q (q (w 0xb0446341dd8a32 0x2ac05d862a9443 0x28162568a049447 0x28961fe84010021) (w 0x26da16dc2db0439 0x27b24dbc87d0016 0x1c4c148417f82fe 0xa0401189cc8e27)) (q (w 0x1064148829704fa 0x153e2a7873c939b 0x19b407289670385 0x19b63458689062a) (w 0x22641538037086d 0x3943a4873f0d5a 0x27b61eb835292cf 0x38c35587191311))) (q (q (w 0x176a4c4c5d71156 0x1682513c1111362 0x60c51345a18812 0x28ae1a485109453) (w 0x1f1a4d8c9b1022d 0x15408b47c78c2e 0x28be26d85fe945b 0xdca036c2c500d9)) (q (w 0x482518c52907e2 0x15a2519c0f500c6 0x16fc1e9c3d30482 0x255a51ac5f702c6) (w 0x1c423c495788e6 0x13ea51bc1250242 0x1c40914a3989c6 0xfa61f485009477)))) (q (q (q (w 0x1f0c2db86130f95 0x28f6474841c8f97 0x4aa3e3c7cb0f8d 0xb7c48d47cb80d2) (w 0x1f0e3e387c2947f 0x1a4a3e3c4b112f5 0xcfc1db4693867e 0x6be19f81ae876f)) (q (w 0x12a219fc3d10849 0x17242a243d18a66 0xf2e23583ca884b 0x1882254c2bf1465) (w 0x14c42c040a7814e 0x16062eb873a8a8b 0x26ba310c1830d65 0x175c4f345338a66))) (q (q (w 0x168622685a08d67 0x259a39dc54712a9 0x175c50e49558bae 0x25ee29b89b892cf) (w 0x1cea2a2c5cd0a89 0xef41df45cd88ba 0xe5c01489c0877f 0x125424d83a88053)) (q (w 0x126e2818924892b 0x10c2146c28d083d 0x1bc41ad851911fe 0xf4c0b1473b8e42) (w 0x137c2fd43d38bee 0x26ac35148ff8b16 0xa3c12382d1012a 0x248415381f10526))))) (q (q (q (q (w 0x9f435686830c66 0x91e3e181d30baa 0x91c0f88223051d 0x74c13e86830c66) (w 0x94c31281f08447 0x74c2ea85370492 0x25418a424792f6 0x144415380211356)) (q (w 0x239444a889b0526 0x98413e867d0cf6 0x14dc0de85d50a06 0xa4a129c7c303a6) (w 0x9f431982230036 0x10342da422384c2 0x25cc18a83510bbe 0x741be83c30b2e))) (q (q (w 0x1c74288850f0e9a 0x7cc0f880310446 0x189c360872704a6 0x147446e82610d16) (w 0x140c2ea81d30a6e 0x158c0de827d048e 0x16d2123c7c312f6 0x16d2129c5e30822)) (q (w 0x1aec2f08351102e 0x1f0c1e186d702c2 0x1874205881485a3 0xb442f182530b6a) (w 0xf0c2cb8227048e 0x1c74288850f06fa 0x158c46e82610446 0x7cc01881f112f6)))) (q (q (q (w 0x17540e985370a3a 0xd8a111c7c30a06 0x1cb42b186890ae2 0x70414942278f86) (w 0x94e3e186bc848f 0x259a168c8e9052d 0x14021a8c89b1132 0x34421b4411880a)) (q (w 0x174c1ad8455081e 0xa4c4fb8510881f 0x44445288928b2f 0x17242e988768b6b) (w 0x140c1ad85188c4b 0x1a8e06d81128cf7 0x2044448857d0f5d 0xa4a2bec7f90eee))) (q (q (w 0x1406446bb8b62 0x1c24268400d801a 0xd6c21b46bd8d0a 0xa1415346c18ba6) (w 0x191c05e470981be 0x71205ec7c30c3a 0xd4439f42218442 0x115e22b80db091e)) (q (w 0x191e3de871b0849 0x130e26284c310b1 0x130c3d184c10f61 0x21b42a1883a8987) (w 0x172c40144c58a92 0x163430145498b92 0x203c2eb88548c07 0xfa427d45498a92)))))) (q (q (q (q (q (w 0x1c6e26d844687d3 0x1c761fe84df09f9 0x18cc393c8950e09 0x2d42ed87490e82) (w 0x8f416d472d88be 0x233c0ae815f04ba 0x132421a415d82f2 0x1b241a9415f81aa)) (q (w 0x3540c3811482f3 0x8f63e1896c822b 0x73a12ec7c312f9 0x1f0c30e41cf8f86) (w 0xe3e1800285b7 0x18aa21ac7c30c3d 0x1f0c311461d8f86 0xc563e183148c3f))) (q (q (w 0x1faa311c7c30d15 0x1f0c346462b8f86 0x1a263e186888d17 0x842313c7c30c4d) (w 0x1f0c46c42118f86 0x98e3e182628d1b 0x20b2051c7c30145 0x1f0c3a8474d8f86)) (q (w 0x75e3e181d68ea3 0x1c4a3dec7c31399 0x1f0c51147138f86 0x19b63e1866c8fd7) (w 0x1f0e2a9855910d1 0x205605f80c31049 0x205e18a86770355 0x20b63bb82bf1021)))) (q (q (q (w 0x126c28783c30ae9 0x18da42cc1bd0a06 0xc5433748a585b6 0x16e443848cf8386) (w 0x175c06d85b491b3 0x2c00886fc91bb 0xea237ec85f002a 0x6f4149485f8c3a)) (q (w 0x259e2e585da924b 0x21224b6c4530861 0x58a230c46108ba 0x224a0b1c241047e) (w 0x1fac1db423f88a2 0x19224bec35b06ba 0x3542da4649886a 0x86417f49ab830e))) (q (q (w 0x25405e42198426 0x12fc25e86d6817b 0x12f617688a285ff 0x2dc054834710bd) (w 0x1024229898b0836 0xa92229c35d06b2 0x228e13e85d701b6 0x7da01fc03f06e5)) (q (w 0x25843a44373837a 0x26c095448f891e 0x74c22b409b8252 0x25860e981f488af) (w 0x5e21a8c0db06a1 0x16cc35941798c3a 0x2fc1a149af854e 0x48e0cf81230186))))) (q (q (q (q (w 0x21f20cfc5b71109 0x22f2440c8810c2e 0x2216038847301e2 0xa824dcc04306ed) (w 0x73a4e6c3d1085e 0x6724f3c27f0502 0xd2424d419d93fa 0x2296452805e943b)) (q (w 0x115a511c32112e1 0x1d2435681d3139a 0x1b9a22bc73f1206 0x67a38fc9290e3e) (w 0x19da0cfc87d0c26 0x20820eec1dd062a 0xa3a43ec45d016a 0xc044514929837a))) (q (q (w 0x2d41a48820939b 0xd2424b88509467 0x6e413681f690a3 0xfee37083fa9483) (w 0x7560ea836107a1 0x1b8634481d10c3d 0x18720cfc19f1101 0x26ba440c0d101b2)) (q (w 0x26be06d8031005e 0x13f427d840508f5 0x291601b861c9487 0x19ca099c2d50265) (w 0x146a108c1ab0422 0xc0c344451b8b52 0x291e0e883148b53 0x292602580d90225)))) (q (q (q (w 0xc4525c03703e9 0xd405e4a4d86a6 0x10242e486470862 0x109439f8899089e) (w 0x3545134a4f84c2 0x106a528c5c9030e 0xd8421b4a5384a6 0x106a52ac8810c3a)) (q (w 0x21921e3c34d078e 0x190c39b4a578b86 0x268a107c567041e 0xf741b146438b86) (w 0x14cc0f686e707a2 0x924395873112e6 0x926240873683db 0x158c4ce81ef0dcd))) (q (q (w 0x25ce0c8806087a3 0x29663438703094d 0x22042428707094d 0x1cfc44c84370862) (w 0x107420f83c10672 0x296e3a088cd0812 0x1eaa52ec3a3094d 0x2684430880d1446)) (q (w 0x298630c8a5f8c2e 0x1f8a531c44f14a2 0x12c5254a658b86 0x292e440861d086e) (w 0x83412582f9066d 0x41c52081f503c6 0xf6c1a94105820a 0x19cc082823f086e))))))) (q (q (q (q (q (q (w 0x2bc30f84350d5e 0x2cc0528a4b0d92 0xf6c52641058812 0x41e204823f086e) (w 0x41c06c86110209 0x10242e48a4b0d92 0x1d2434186b9089e 0x2cc212873f1132)) (q (w 0x15941074105814a 0x18bc23f80a2820f 0xd24499835d077e 0x225446684090b9a) (w 0x2cc3a386d10e82 0x21441a940a387b6 0xbe630e86c90752 0x25ec384856310bd))) (q (q (w 0x267434246af83a6 0xd4c38486c703de 0xd3c4d786af02f2 0x1a8c24283c10692) (w 0x1954356841d083e 0x1d0444a88cd0e92 0x1acc1ed82611206 0x36c11f844f0812)) (q (w 0x1724212873f1132 0x1a240dc853286a7 0xc1c1858563044e 0x115c4bd861f0606) (w 0x75639f890303aa 0x28c1df862f05f1 0x23340bc85cd0692 0x1d1c3688741112a)))) (q (q (q (w 0x89e05280b307b6 0x12c150832b03e9 0x754113895303a2 0x1ab41a980b3014a) (w 0x9843a486830caa 0x113c20486b307b6 0x1cfc44c80db047e 0x78a0e8c5c9084a)) (q (w 0x7560f981f7048a 0x296c37f83db0c89 0x107c1e08485094e 0x1d044668409083a) (w 0x18740258112844f 0xdc0f942459102 0x6140998098806f 0x18406782850316))) (q (q (w 0xea432d863d0c3a 0xf041a4834f135e 0x107c45086a3090a 0x102435983db083a) (w 0x172406d823f089e 0x71410481ac819f 0x19bc24081d50e6e 0x16c1ac87510ce6)) (q (w 0x94c21a8315076e 0x36406880db1102 0xf0444c84310676 0x26b419a81f68317) (w 0x62a0d6c01d0046 0x34406d8003020e 0x2264218833b01b2 0x7d410381e28317))))) (q (q (q (q (w 0xa160ea8221038a 0x3440c5835b04a5 0x2264218833b01b2 0xf641d4418b8782) (w 0xc129810711e6 0x34406d83391102 0xcd44d642f9885e 0x115e2f287368657)) (q (w 0xc54339866f0509 0x17144d44533886a 0x7ca384c5c30d0b 0x19bc0e989610442) (w 0x21723a8c31502f2 0x8840fa485189f2 0xdf4129495383e6 0xdf448f49ad803a))) (q (q (w 0x10dc08983db003a 0xf0411f8485135f 0x292e204841d083e 0x6f414b82eb10b1) (w 0x1e6446587fa949b 0xbac0e7894094b7 0x6f414b827f149a 0x293452d87e6949b)) (q (w 0x5e428187370c12 0x129c1d183a70902 0xa5a526c33b0b92 0x1cb639681bd0be2) (w 0x1a0c1a486111499 0x36c06588950c66 0x107c1e080d501b2 0x1c1c3a088cd083a)))) (q (q (q (w 0x10c419d82450e56 0x1cfc44c84090b92 0x1d2432a864701a2 0x296e0a1844f084a) (w 0xadc40385bf1021 0x9fc13189690396 0x129c1d384810e6e 0x50c12287070196)) (q (w 0xd6c18a86930caa 0xcec06c80d104a6 0x36c1e088990862 0x233420f841d0316) (w 0x1cfc3a486830e82 0x10242278647084a 0x62e52d86110b92 0x22540bc83d10751))) (q (q (w 0xcec39f89030e82 0x1fbc51187fa87a3 0xa5a4b4c7e70f32 0x25a452dc1bd05da) (w 0x18cc3418a4d0c12 0x35406d80cb112a 0x1c1c06c841d0782 0x10c419d82450e56)) (q (w 0x34439f88990b92 0xd243a486550c8e 0x1d044668409083e 0x1e02122c44f084a) (w 0x1724122898b0e5a 0x113c20e87490c66 0x10943a088cd0812 0x18243c942458316)))))) (q (q (q (q (q (w 0x1e0c3bd87871446 0x9144d68117031a 0x36c3a486550316 0x191c06a80d901a2) (w 0x22642e484310676 0x107420f83c10e7e 0x1d044668409089e 0x102420f81ad084a)) (q (w 0x1d243418655089e 0x3662128741119a 0x2d40c5c60912d1 0x35406d82cd01b2) (w 0x176408186430c8e 0x6b600a801681b3 0x22643f982f9135d 0x45a122c3391492))) (q (q (w 0xa0439b42f9831a 0x292c4d685670aca 0x298a396c4370226 0x21441d4435386a6) (w 0x45c1fb83d902fa 0xde402d88f308f6 0x344217888104a6 0x292425d8103084e)) (q (w 0x104c122872d0672 0x124c2428a491132 0x107420f83c10672 0x113c2e483530812) (w 0x1d0446687490caa 0x10943a386d10e7e 0x34606c85d90c86 0x74405a80d50315)))) (q (q (q (w 0x57c2638968848b 0x12c08a818a82bf 0x1fcc3f483a90c3a 0x1fd208ac5c902be) (w 0xf1c281810504e6 0x10dc1ed80a3022a 0x113c20485c9048a 0x225446687490caa)) (q (w 0x109439f88990e82 0x74405a87e9014a 0x16fc3fc40a38c22 0x2d405181058fe2) (w 0x34432180d90c22 0x7dc32a832a8147 0x1024059841f0046 0x1a0c2278741119a))) (q (q (w 0x28c02884250e92 0x6fc14b40518c32 0x232c4ed40a385d6 0x36c3e980cb059a) (w 0x190c32380d50f2e 0x34602885d90206 0x44c513803112e5 0x172431e8881086e)) (q (w 0x1f9406588ca81b3 0xea41ed84cb086e 0x33c1a487d301b2 0x1ab43a385c9069e) (w 0x1cfc44c87490caa 0x107c1e087dd0faa 0x3442428409083a 0xb342128741119a))))) (q (q (q (q (w 0x40c2278a510f2e 0x190c3e880b50bb2 0xbbc25340d980a2 0x8c0588297031a) (w 0x191444086ff003a 0x232c3f284cb0752 0x292c06580db0fa6 0xb34528879701b2)) (q (w 0x1d2431986550b92 0x1f743ea873f1132 0x102420e841f0782 0x1f4405a80d1090a) (w 0x10943a088cd00a2 0x113c2ec81030c86 0x170c3bb40518c32 0x2c0d640b18ed2))) (q (q (w 0xfa428086f7144a 0x1fe43c084730342 0x2c432187ef0fda 0x14423e8499092e) (w 0x2c60cf85070926 0x3463b58a230ec9 0x1da42e186110eed 0x210208ac05101b3)) (q (w 0x57e3ff879f1446 0x37c0c5c0dd14bd 0xf0413083a90c3a 0x107c1a78035083a) (w 0x10242128741119a 0x98c19b41ad889e 0x60c0b8812f0292 0xb6c18086ff094e)))) (q (q (q (w 0xaf406e82b5062a 0x9842e188110afa 0x19a435c80cb00a2 0x10c401a83c10e92) (w 0x113c212873f1132 0xd3c32384090b92 0x66c51c41d18162 0x26a444889a708e6)) (q (w 0x124c0e882990b86 0x4540d683df0a0e 0x233420e841f0162 0x10c432386090e82) (w 0x113c212873f1132 0x2c652b84090b92 0x2c408ac6170fe9 0x1abc0bc40b18c22))) (q (q (w 0x1cdc04b8003041e 0x159c1d283a70aca 0x9841a783490162 0xf0448187490d5a) (w 0x1d04466841d083e 0x1cfc44c8431006a 0x10242e4844f084a 0x19d414240b18c8e)) (q (w 0x6b632286d70cd6 0x74639b829d12a5 0xedc33586790509 0x170c4b441af835e) (w 0x94c06f80dd0afa 0x83e1e08261006a 0x6bc39b84810359 0x74204bc533012e))))))))) (q (q (q (q (q (q (q (q (w 0xea41db866f0902 0x25c06f861d062a 0x83c1ac837d06b6 0xd41e082610812) (w 0x6b615e82b6812f 0x6be13985c31111 0x7401181f7020a 0x1d243418647012e)) (q (w 0x109439f88990862 0x182420485c9089e 0xd2c1ac885e812f 0x83e239891083a3) (w 0x107420f8611012d 0x113c2128741119a 0x25e02880b10812 0x21ac2df86111105))) (q (q (w 0x25e0588097048b 0x25a058c2d30e6d 0x128c42f40978c32 0x7da142c0b70932) (w 0x2042166c01b003e 0xcae30881ad835a 0xd4e1ac83fb0709 0x72c2e1832b0ee5)) (q (w 0x7c16681f304e6 0x191c0658a4f0036 0xcae21287490d06 0x98c0fa808f00bd) (w 0x5c4186830503c6 0xf5c1ef835906be 0x18e43398107050a 0x192421a83150006)))) (q (q (q (w 0x2dc0a5814d028e 0x1a0c04a82610656 0xd43a486410cd2 0x109439f88990862) (w 0x191c20485c9089e 0x159c2b2873680bf 0x260c107883a828f 0xd4c43080cb0eba)) (q (w 0x22242508497028e 0x9cc14e85c30ee6 0x7c16681f304e2 0x2841308a4f0036) (w 0x1d2434186470832 0x113c21887470da2 0x17c14c84090b92 0x6e212873f1132))) (q (q (w 0x1a240dc835f076d 0x51c0f88737050a 0xc1c14d829f0bca 0x52c20483370606) (w 0x18742528499029e 0x25405b83150c3e 0x12940d7814b806a 0x984304805f0036)) (q (w 0x1ae4323809700a2 0x226421887490d06 0x172422784250e7e 0x11cc41f405f8812) (w 0x53e1328688829b 0x6be0db82eb052d 0xa5c117c22f0ae9 0x1c3a132c1bd0e0a))))) (q (q (q (q (w 0xcae20d870b147e 0xd4e1be835b03a9 0x6f413e81b70351 0xe9e2df89148353) (w 0x167a1ebc5bf10d9 0x93e13381f5049e 0x188c12783d71345 0x125c39b857704fe)) (q (w 0x7441bd86930902 0x6dc4d6825306b6 0x1cfc20485c9037a 0x1d1439987490d06) (w 0x1cac18a83c1084a 0x185c132424f8c3a 0xa5c1a985ef04a6 0x10d43958673049e))) (q (q (w 0x18cc34182610c3a 0x107c1e088950e92 0xd43a088cd083a 0x109439f88990862) (w 0x191c20485c9089e 0xa5c19881f6849f 0x62c12781bb003a 0x113c3a088cd083e)) (q (w 0x1d2434186330812 0x9120c5c647084a 0x18cc0c585610e0a 0x10943a088950e92) (w 0x1afc1ac81de8317 0x129c37f87030c8a 0x1a3c34942458782 0x115a127c35906b6)))) (q (q (q (w 0x9961ac824f0d1e 0xf5a0c5c18b012d 0x6f4133c9a30c2e 0x144c117870e87af) (w 0x22541eb8267136a 0x1fac39584250e82 0x184420c8261006a 0x125c36b422f8c2e)) (q (w 0x9bc0a743d78942 0x216c25a8788829f 0x20cc25a878484df 0xf440b3848a87f7) (w 0x78c0c4835f066e 0x7dc0f88207114a 0xa2c28782630aea 0x1ae42d685b104fe))) (q (q (w 0xc5432487490d06 0xd421a86730e56 0x22540de899d04c2 0x93404741e38e82) (w 0x1e434488a513da 0xb840fb81f110b2 0xa3c198833305d6 0xd241a6899d03c6)) (q (w 0x184430b8267037a 0x190431986830172 0x1cac36488950e92 0xd430f863f0fd6) (w 0x106c13080bb0156 0x1cfc44c8431045e 0x1d0446686470b92 0x1e62278409084a)))))) (q (q (q (q (q (w 0x1e20eac8a503a9 0x41203cc18b00a2 0x59c0a9410580be 0xbc411581e3866e) (w 0x8be0c181c50442 0xcdc17882e3039d 0x7c4452808f02d6 0x23e0c1826103ee)) (q (w 0xcc4131812f02a5 0xeec1e28179011e 0x8bc1a98253073a 0x60c339866f020e) (w 0x192421a83150006 0x41420d8021017a 0x184403c805104c2 0x1a0c35c818b012a))) (q (q (w 0x23343a486410cc2 0x226421880350e82 0x172422784250e7e 0x1fd2047c6470812) (w 0xc34344405f80be 0x22940fa416b860a 0x1a240b88081049a 0x60c19b82e3028a)) (q (w 0x206130861f02d6 0x98c138812f0681 0x24cc1a680810662 0x18fc083805f0836) (w 0x187c18a80030306 0x7c0dc80bd0c92 0x185c03c805104c2 0x1a0c35c818b012a)))) (q (q (q (w 0x23343a486610cd2 0x226421880350e82 0x172422784250e7e 0x7e04786470812) (w 0x17e30b807900bd 0x2294178807303c5 0x25413081f70102 0x7b40ea40818306)) (q (w 0x10d4339808104e2 0xd3405e86490c3a 0x17c20d89330042 0xd4047801f133a) (w 0x225444c89030862 0x1a0c3348661119a 0x1d0439f80950d72 0x185c21286470e92))) (q (q (w 0x113c20485c90c22 0x62c304805104c2 0xba42f9401f80f2 0xe7452e405f8bc2) (w 0x744349824880f3 0x107420f81bd0782 0x9f40a3844f11aa 0x2061ad85c90812)) (q (w 0xef449081ef0709 0x120436a84a70606 0x10240de897d0e6e 0x23e20c870704fa) (w 0x2560f881cd0d11 0xa3c19882eb05c2 0x94412a40bd84fa 0x19b41318307039a))))) (q (q (q (q (w 0x1cdc1a381d10bc6 0x204047897d0836 0x113c1ac835b0b0a 0x1b443a088cd0d5a) (w 0x102439f81470e8e 0x187439883150b92 0x10943a48633097a 0x23e0db81bd04fa)) (q (w 0x107420f83c104a5 0x4be0e981d6820f 0x5c61ce807914a5 0x23c083812f02f2) (w 0x12f405e81bd036e 0x1ab422786110c2e 0x23343a486330d06 0x1cfc13e81470e82))) (q (q (w 0x187c2e48409084a 0x1b52047c61d0e0e 0x1dea05ec48105a6 0x23a0c5c7af096a) (w 0x23e07280df04c2 0x6ee05d81bb11a9 0xbac17082630129 0x248204ac27d051e)) (q (w 0x1c1c0b841d583de 0x6ec04741718c3a 0x23e21287490c66 0x75e43685bf1111) (w 0xa1420d837b0b3e 0x81c105822d06ca 0x113c20481c50442 0x1d143998741119a)))) (q (q (q (w 0x19bc30e8731084a 0x39406f831506b2 0x51c14241e386b6 0x7c41be829d0836) (w 0xb6439b41ed83ee 0x7cc03b829d02a6 0x41420d837d068e 0x38c1988271066a)) (q (w 0x187c32b863f0cc2 0x7b41ad83150d26 0x25c527835903c6 0x22642188609011e) (w 0x1d243418741119a 0x109439f80df01ca 0x144130801f0c8e 0x9b42e48409089e))) (q (q (w 0x1d2434181e303da 0x25c5278741119a 0x9840728609011e 0xd6432380df00a2) (w 0x109439f88990862 0x10242e4844f003e 0x1cdc2ef845283c7 0xdf44a9829d028e)) (q (w 0x1a4c0f184a50836 0x1d0446687490d06 0x18240478097149e 0x98406f83150cde) (w 0xd6c32380e500a2 0x109439f88990862 0x10242e4844f003e 0x24cc317828483c7))))))) (q (q (q (q (q (q (w 0x9841ac81e30692 0x225446680e501be 0x25c0288a4f0e82 0x1cfc44c8431011e) (w 0x10242e4844f084a 0x78e00f86090c8e 0xe74129814b0835 0x7140f881d302f2)) (q (w 0x37c18a866f0812 0x63c0a941ed81ca 0xe7c3a88137114a 0x52c20d8253073a) (w 0x1cfc22784090b92 0x198434186b901c6 0x10943a088cd0e92 0x39406f861f0cae))) (q (q (w 0x824114822b04c2 0x22642188a4f03da 0x1a0c3a088cd0812 0x109439f87490d72) (w 0x172422782610c8e 0xe8c36a873682a7 0x74c14e81790d26 0x7b4104815303e2)) (q (w 0x23343a486830d72 0x1cfc44c84310e82 0x10242e4844f084a 0x37c18a861d149e) (w 0x54e32380e504c2 0x2264218808f0209 0x172422784250e7e 0x182400f86470812)))) (q (q (q (w 0x1d441ce82530836 0x1a0c0a98271114a 0x25c3a088cd0e92 0x1cfc44c8431011e) (w 0x10242e4844f084a 0x14413080df0c12 0x78c00f864701ca 0x17cc1b1851a820b)) (q (w 0x7c40e28229040e 0x17c0e988a5029e 0xe841e181790ea2 0x129420d8253073a) (w 0x1d2434181050c1e 0x240c3a08755119a 0x10c40478097149e 0x113c212873f1132))) (q (q (w 0x187c30484090b92 0xc54337861d0e62 0x394028826101be 0x17e0f1801f0c8e) (w 0xa6c3488145066d 0xea4097818f0b5a 0xf1c45281b9050a 0x140c4b0848f0ac6)) (q (w 0x240c0bc81d312f6 0x1a22082c2610c3a 0xa0c14d829d04aa 0x53e2e187f4828b) (w 0x20fc3bb820f0ec1 0x21840a780cb134e 0xb4c19b818f029f 0x187414c86d505ae))))) (q (q (q (q (w 0xe8c06f826101ca 0x1a24171833682a7 0x22940e6829f031e 0x1cdc28481f703e2) (w 0x187c050814502a6 0x4141ef83dd074a 0x1ab444a81e300be 0x106c30b80df01ca)) (q (w 0x1d2435c86830296 0x10c40478097149e 0x1824323873f1132 0x23342e4805104c2) (w 0x102400f84250e82 0x63c19b4105889e 0x29040f888a5053e 0x98408281b905e2))) (q (q (w 0x1a0c35c80e501be 0x25c0288a4f0e92 0x1cfc44c8431011e 0x10242e4844f084a) (w 0x78c00f86090c8e 0x185c0a7405f80be 0x23c04b80a10532 0x109439f88990862)) (q (w 0x78c20485c9089e 0x191c028805f04e2 0x1cda02fc609003e 0x17a082c2a305ae) (w 0x6c3fa405f8c22 0xb3405b805104e6 0x8420d87490d06 0x10c4047809700be)))) (q (q (q (w 0x191c2e4873f1132 0x10943a088cd0c12 0x6e2278409003e 0xa0413280b10521) (w 0x7e204824f03a2 0x7a00dc6190035 0xd740e8401f86ba 0x3843f5405f868e)) (q (w 0xd1c02f83a9086e 0x133426480ab0812 0x12fc3618078811f 0x15d40b082ed0e52) (w 0x12140d78297136a 0x6f4204841d0e0a 0x2c60cd877a812f 0x38421b8031006d))) (q (q (w 0x133426483a90fd6 0x233419540378812 0x26143d540b7912a 0x2dc1a68037101a) (w 0x267425d82610812 0x113c2e48895037a 0x22643a486830e82 0x25c44484250e7e)) (q (w 0x18cc3a088cd112a 0x98400d84250e92 0x18240eb888b089e 0x12d427d40378c2e) (w 0x6dc1798296812f 0x516140861c816f 0x1bfc21b80df05b5 0x52e1e084a7048a)))))) (q (q (q (q (q (w 0x1a4a04cc0df0131 0x73439b83e10a3e 0x19b436980810752 0xc54083861d0352) (w 0xb940a480990006 0x6ec48186ad0e8e 0x25542e4873f028e 0xf0413e8291090a)) (q (w 0x1024227841d083e 0x23540db8741119a 0x20621287490c66 0x187c00f80df086d) (w 0x12fc26082ff123e 0x12141e080810296 0x1d04466841d083e 0x1d2431981bb1132))) (q (q (w 0x25542e4873f028e 0x1024227842504fa 0xc0c0ea8382803f 0x1b541ed83d902e2) (w 0x1824243870d09a2 0x6dc09783b70e6e 0x1a0c3568581012a 0x1d1c3688741119a)) (q (w 0x2e42e4873f028e 0x2ac30f83150fd6 0x113c13e8955003e 0x18cc0dd82610812) (w 0xdc00d84250e92 0x11fc253401b8c32 0xc5430f8094803f 0x6c0de88d50156)))) (q (q (q (w 0x9f40dd814712aa 0x113c20485c9006e 0x18cc341873f04c2 0x6e30884250e92) (w 0xf6c26680e7086d 0x1fac00183a90c96 0x2ac05d82610812 0x1fe42e28870806f)) (q (w 0x25605482848103 0x2402054c58d0bf5 0x162c4db40e781be 0x67c10e412f8bf6) (w 0x53e0cf889e8297 0x19720a9c19f05f5 0x67c3a14161833e 0x2e0cf800a82e3))) (q (q (w 0x52008c19f0021 0x67c1b64015833e 0x6a60cf8a1e82f3 0x5720d7c19f1449) (w 0xa0c082415d833e 0x49407486b0820b 0x5e0058016833f 0x1de20dbc2731111)) (q (w 0x5436f40d181a2 0x27440d781bb8016 0x11cc3cd819b1216 0x75630b8860838b) (w 0x6c0ebc6430229 0x54358401b83d6 0xff40d7800b03c7 0x185c3c641ed8802))))) (q (q (q (q (w 0x25e239809683df 0x2c00a80110df5 0x7d625684b1025e 0x14600d80510ecd) (w 0x1de405a87350bb5 0x3c3ca42078ff6 0x82e13e89548413 0x2304360420f8fd6)) (q (w 0xe741cf84d0843b 0x8a6281850e8443 0xfac08c83750b1d 0x83a08cc4fd09f6) (w 0x142107c44f0812 0x10da028c2bd0576 0x38c2c480e7148a 0x8ae35e83a90612))) (q (q (w 0x78e005801103c5 0x6aa116c4731475 0xa9c183822f8a2e 0x188a124c42f054a) (w 0x10da126c2e105d6 0x1324115424f86ba 0x66c4ab422b899a 0x5ea128c77b0f0a)) (q (w 0x1b04434417b8646 0x1dcc05a87f484a7 0x1d8c05c876884c7 0x2d43b84265926a) (w 0x185c13142678fe2 0x10943a088cd083a 0x9b6204844f0c86 0xe9a142c3230c05)))) (q (q (q (w 0x12d4145c4fb08e6 0x201405c87830342 0x107420d84bb0fce 0x190c2128741119a) (w 0x268c1368409089e 0x68404b429b8c32 0xa763f787ed012f 0x25e3ec80970fad)) (q (w 0x10dc065822d10c1 0xa7a151c3db053f 0x1af424386970492 0x6aa124c5810546) (w 0x4141ed83e1117e 0x121c2f286bd041a 0x41633b89030e6e 0x185c12483fb1469))) (q (q (w 0x414284828f05be 0x6c2e48933012e 0x18cc4d185e70976 0x50c050873f1132) (w 0x19dc107870d0442 0x106c010820b062a 0x233420e80ab04c2 0x23e4204844f0e82)) (q (w 0x1ab414d827d0b02 0x9b430c84250e92 0xa140658252812f 0x77c51a815302f6) (w 0x25c3df826f0f4e 0x1c342c0822111f2 0xa74107827d0d8a 0x1ab413084bb0286)))))))) (q (q (q (q (q (q (q (w 0x28439f88990e92 0x233420e841b0042 0x113c32184250e82 0x18644d1826d0812) (w 0x3bc00b40978536 0x8b437b84ad01d2 0x1e640cd89d109f6 0x1fc4239834d0456)) (q (w 0x10243e887ef0fda 0x2e40f740178976 0x6c2e48097002e 0x1d2435682611346) (w 0x84050873f1132 0x1d04466841d0836 0x10242278643084a 0x5e14d861904da))) (q (q (w 0x268a010c0e5049d 0x1e1a00bc0170b7e 0x1f7a04bc8f90162 0x5c4cf40b18c2e) (w 0x2334131841c802f 0x113c20484250e82 0x6843c641058c2e 0x255a0efc0b910c2)) (q (w 0x23c3ef883b057e 0x2840ef88610f56 0x233444c841d0836 0x1fd421287410e7e) (w 0x113c2e48409130a 0x186408282610036 0x41625d8643002e 0x54c00980090f29)))) (q (q (q (w 0x1dec0c584a9146a 0x288c2f380970f2e 0x1a520c5c5ff063e 0x4120efc0130012) (w 0x65451b41058c2e 0xafc27684c301e2 0x1a409c86d88443 0x1ec4078812102ba)) (q (w 0x12a44ab8841011e 0x88443381a1096a 0x106c05080b90f26 0x1cfc4668899083a) (w 0x1fec15f84250e82 0x1f9441587cf040e 0x268c3218017020a 0x176420484270826))) (q (q (w 0x12ec00d844f0b92 0x107a047c4ef002f 0x170c4084105869e 0x20fc1628956840f) (w 0x81a110c7e310ca 0x6c532422b8c22 0x1c423981268493 0x9b60a98a3484a7)) (q (w 0x17fc18f85fb0232 0xc40304119857e 0x44c0c28349069e 0x3540888a4b086e) (w 0x11fc1eb86bd0c76 0x102420f84a1093a 0x39c099809880c3 0xa4c20f80230c3e))))) (q (q (q (q (w 0x1024105827d041e 0x1ab43a3844f0b92 0x1d0446687490c66 0x36c52541338cb6) (w 0x33e22785c9019e 0x26920c2c333052d 0x40c3f187af105a 0x23e04781d484df)) (q (w 0xf0438687eb083d 0xa1623f86bd09a2 0x1e438381330e01 0x113c105847f050a) (w 0x4ce3a088cd0812 0x19c431381e104a9 0x1464197832705d6 0xf8c1f086ff04fe))) (q (q (w 0xa4c35d829707b6 0x452c84a7022e 0x89c1e0801d0046 0x23344818261083e) (w 0x1d0439f86550c66 0x34405a85db0e92 0x113c2e484090c22 0x75c00b847f0036)) (q (w 0x89a000c08f09da 0x22645258061020a 0x1cfc19e8655119a 0x176c06a87490e82) (w 0x113c2e48409016a 0x13b40eb80170036 0x448784cd011e 0x23c2768a5e8003)))) (q (q (q (w 0x172406a8a2880c3 0x405c8061121e 0x7ba000c1d7089e 0xe9c40840618342) (w 0x9b4054880881a3 0x107c1bf80a106b6 0x11cc1fb87ff01a2 0x184440884fb09fa)) (q (w 0x12ec22784090f6e 0x1b443a088cd0926 0x403084250e8e 0x93a068c017011e) (w 0xd2c0a2410581c2 0x41401b841f0522 0xea422785c90812 0x20ea01bc261099a))) (q (q (w 0x82408c41458c26 0x62c3cb80bf0186 0x62e276826f1446 0x1f8c2ff831f04d9) (w 0x77c08c41e18f66 0xfac20341df907e 0x17404485fb09fa 0x4141c284350c72)) (q (w 0xafc254895703be 0x28405d80ab03c2 0xee41de83c1083e 0x18440c584cd14b2) (w 0x113c2e4840901a2 0x11fc24984bb0036 0x2334081826109da 0x1b4439f88990e82)))))) (q (q (q (q (q (w 0x403084250e8e 0x22600b81d7011e 0x79c0fe8279080d 0x19ec02281b50f16) (w 0xf043c48385136a 0x133452c85bf0772 0x58423988d307ee 0x13f43bd857f07d6)) (q (w 0x288c2fd85ff09f6 0x1df447186110f22 0x18404487830efe 0x1d1c44a89030da2) (w 0x172421287410e7e 0x124c25d801b089e 0x23c276801708fe 0x2c2044c00104c2))) (q (q (w 0x185c3d540d18036 0x9a43ae41058336 0x1a3418683370317 0xdc30b891f0146) (w 0x9fc0118105099a 0x233444c84bd052e 0x1d0439f86b90c66 0xbb413d84250e92)) (q (w 0x1724204817d034a 0x984047847f089e 0x75c05c80010206 0x41600b80890946) (w 0x1ea20efc28b1021 0x10dc28c80cb06ea 0x78635e83db07c2 0x185c27d84731075)))) (q (q (q (w 0xafc4d281e1006e 0x12f42d880d103be 0x18cc46688991206 0x10943a487410e7e) (w 0x128c08282ed04f6 0x40c1308089094a 0x113c2e484090002 0x5c23f84930976)) (q (w 0x604784ed03ae 0x1b54339822f0e6d 0x2ec055820f086a 0xc4c18883c1083e) (w 0x22ac52c82a7086e 0x184409984cd01c6 0x5c23f801b0b92 0x1024105808f09da))) (q (q (w 0x1d24356826104fa 0x1cfc44c8741119a 0x75c227800112ce 0x1cdc28481c2806f) (w 0x187416d86d50cd6 0xb940a482f30132 0x2354148841f0046 0x233401b80b9094a)) (q (w 0x1d0439f87470c66 0x82c13e82610e92 0x10240eb800112ce 0x11fc00d844f0b92) (w 0xc5c0a54001802e 0x44d04017863a 0xde13e85808003 0x17ea044c0db0c8d))))) (q (q (q (q (w 0xddc1f7808f87e2 0x142405e87368133 0xa4c14882470c3a 0x15541bb40bd883e) (w 0x13cc1ca839b0086 0x4e40ae410589be 0x1ebc06a87768267 0x32c10388cb0b86)) (q (w 0x4e600086110c8e 0x191c0a4c0d512d1 0x186400081390ed2 0x146028822a8273) (w 0x191c02881490ed1 0x14630c80010272 0x4028808901b1 0x1b6c271813280a3))) (q (q (w 0x18c03480cb1306 0x27c206cc0cb0242 0x9443bd838509c6 0x4e43e280d88273) (w 0x3660658121008a 0x299416282530e11 0x233420e841b0142 0x191c06584250e82)) (q (w 0x6c227840914ae 0x430c80510c22 0x7943584139822a 0x1c8c38c896c8293) (w 0x79c43c858706b6 0x2040d6883f0396 0x94c2e185c91022 0x191c06582490812)))) (q (q (q (w 0x430c861114ae 0x20600d805111c2 0x170c40881490359 0x32c04080c1018e) (w 0x14430882490c8e 0x25406c40818002 0x107c022835912c6 0x1a1409082210ec2)) (q (w 0x113c204825300da 0x32c53282c504c2 0x269c0cd801b0926 0x7440a688bc80db) (w 0x1ac41e0849900c6 0x304063841f0f22 0x269c03680a1018a 0xb14130844f0812))) (q (q (w 0x170c00d80cb14ca 0x233444c86d10862 0x1d1c07180df01ca 0x109432387410e7e) (w 0x102452b80810532 0x144308844f0b92 0x45409c80010c32 0x1b630c81d480a3)) (q (w 0x20617581bf051d 0x25602880b5121d 0x98405e85bf0ee1 0x297a060c777083a) (w 0x21e2062c64701aa 0x243a063c9a90a9e 0x3160008619018a 0x36625a817b04d9))))))) (q (q (q (q (q (w 0x25414882ef0181 0x314044827d01be 0x233444c8431006a 0x1d243a0873f0c66) (w 0x172420484250c8e 0x2260288001089e 0x17ea04ac0a904d9 0x15541fe84f30b1e)) (q (w 0x2032060c397072a 0x58c0a740c58c2e 0xdd43c54139896a 0x268c09c878506b6) (w 0x31415f879d02e2 0x6c0588061045a 0x31605c80a10196 0x1dfc06cc4e301b1))) (q (q (w 0x5263d987e30f2e 0x138c0bd87b904d9 0x2520a6c4b50f3e 0x54c1e94095896a) (w 0x188c181892082bb 0x90c0ae41638356 0x16fc3d3808102c6 0x20625a827d01b2)) (q (w 0x2400786170db5 0xd6c040815d8026 0x18cc35689a3029a 0x10d433983150e92) (w 0x2ac13080350176 0x6c3088149045a 0x38c04b80a10196 0x1cfc44c8431018a)))) (q (q (q (w 0x10242e4844f084a 0x2e4000864700da 0x7bc044861900a2 0x62a040c0510172) (w 0x188c0b583370c2e 0xc5430f81070146 0xa5c3de805f0046 0xbb424c828104fe)) (q (w 0x5f40d28061097a 0x18cc35c810304c2 0x107c20e80350e92 0x10943a088cd0812) (w 0x9bc4084061889e 0x135415f81c4818b 0x11cc27d87c70252 0xb7c062815f00e2))) (q (q (w 0x32c08182610f7a 0x284c41f40c58926 0x6ea0a4c103105a 0x1bdc26a82bf0022) (w 0x11cc38e84fb0252 0x2fc0a0414d80e2 0x4e417e824109aa 0xad418c814f0232)) (q (w 0x5c420f80c502ca 0x5343ff82bf0f3a 0x102420e84930292 0x5240a687850196) (w 0x102420e84930196 0x31e0638810818b 0xafc1ba85bf10d1 0xd6c1a480c7074e))))) (w 0xd5c06580c506f2 0x316204841f006a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,38085627907365398196707413),(1,1805979735667294212),(5,119860593524869),(6,954862087519248519),(8,119860593524871),(10,119860593524883),(11,860288145685758111),(13,544992735355641897),(15,105181121531400815439872028),(16,846786653429897554816993255431),(18,7969880750134456926341),(20,574473094970082794893888102536),(27,1396163716932083743),(28,4503229785279919867520021058207892),(29,7969822190145161560199),(30,7969822202789545279623),(31,963883583378350217),(32,9187518998432269648040),(40,631387505663451305596213174324),(47,2150158273491421285300415744196626),(48,2509053002102932041216520250253646840583086100),(50,65289410570967669760229511),(54,1835129),(60,12839492374438441771036),(62,4462669916623847844076646281920645),(64,631387505663451305596213174293),(68,631395363865813796518007332949),(71,140202632405191),(72,9408852906269245431953),(74,5172640916414822477991840629104788),(75,725163659088871452),(76,1148544363179597958),(77,7969822190145161552008),(81,1387164214124453908),(83,124824616379946375282081811),(84,140203236507823),(88,11275280424),(91,11363433064927097757716),(94,169915421148263577692534336923561477473795044197077510275566026758),(96,42373706442655867874167606435227377800),(98,9387413094494067398980669682017333216352998039387215568247316173400760340),(102,84628054382804577703632915),(103,321047155025504792638101754159215139189909801022988308),(104,756671264831758421),(108,5172640914599109179591783097745556),(115,11437512798288868728851),(121,123709487833241),(124,999917878961954969),(127,963857191877664901),(130,347125403320250879887809131271706008281224),(131,462800636147486141472262206144633223823364),(138,12080586804),(140,347130055658815803393863585041862202990745),(145,4381493223491685054086858595696774),(151,9408879931166215995504),(153,36890539414285154468593473256208629907),(156,42374274372402249739397722304966475924),(157,67102393593621030745907350),(162,13422796872),(163,1860051524471373874),(164,5111724344220918893913296299687990),(165,102266259734690),(166,42374274372413433336278350949690556470),(167,631425893301488660818970255510),(169,1139514621251829917),(171,837758051981418645),(174,1335417),(176,1148522920622260386),(180,2535556242401824443232662807896093),(181,1783483730783207455),(184,9408668240540165488790),(188,65894390187793823386845316),(189,9408839372927153725590),(191,84628054238688839737745430),(194,1387137824704438292),(204,1148544913069760719),(206,8486502191785355886792),(207,41875063323309536113839768890453819516),(212,1148548759145513122),(215,1013429776953188487),(216,108312969494662),(217,8560329690579020873862),(219,138546787000361),(228,1026919682631049348),(231,2150190453584585897409895756611588),(238,3991994021096221501340137090413146846458331140),(241,1135026966690889852),(244,139654017433774),(246,9298172442926567202940),(250,631425892895669319290288210022),(264,262474118076930293647676858374),(268,103915929854108),(270,103064726547790922779271190),(273,59488956659663841706005026728650768388),(276,13134568226422474448932),(278,68009493705636830541693076),(281,126941195826498353548787724),(286,2150128559605231334346751075393563),(287,103367511432038389324652566),(290,1382790498649770401601173323471359296974061572),(294,1819512527668027438),(297,68009493773195772754575508),(299,105015240130704),(300,139654017433777),(302,3166850113202627131669033295454382120826470417),(304,67),(305,810731503327289365),(306,810733705034899477),(307,8412526029114077519893),(310,76472675441733133845897364),(322,254429715534027740598867908510826402683321820509356038),(323,12027736550504854511622),(326,567647482688692371098211988829132670017573),(336,1396149973036613654),(340,2064481),(341,17282053251296826546188019068156821526),(344,5172588908726744346357628562178184),(355,833250051756556328),(360,1535760461839237140),(365,1751936540138848260),(380,10330573013989153996808),(394,1823994134176776196),(415,125359158239381),(417,896305396087570564),(424,124825059259460919339827225),(426,1026937276964839556),(441,89464348029142593159110664),(442,1040432681274646678),(443,1035945575865442438),(468,15053020595190753755202),(470,923326993851793540),(472,932334193106534532),(474,986377388634980484),(479,126034354072504369630814285),(483,7221379649562506723196548432937037),(485,9187518998432538239112),(489,76472970796818189708927124),(498,129661352860747545828704270),(500,1013430876934627488),(502,70126220762173494038659208),(519,12618036865012607426579),(520,8302025743848065728657),(530,1693419987324821589),(537,12617996333166656798742),(538,1769950938648330244),(540,11363577188362450542617),(541,19608019699752977633698428442313408531),(546,1121523315305422983),(556,102762421346446116274118676),(560,1117009261793714201),(580,1866192158128120523177374324523020),(582,1013430327178428571),(586,123314344747336099095494722),(589,107598235332395619655786537),(604,5111724360241326109880550195560604),(606,1387155418031472669),(610,125357748330601),(622,1121520016703086742),(624,68010194893607205894095007),(626,1148538315999994054),(629,140202162503839),(642,1026900988382969956),(674,13208440776058035019846),(676,136353804632183),(677,1117018059497611305),(692,130307430383788),(693,136897519493157),(704,1396163716932059167),(707,13208332683068834390054),(711,131407076245678),(712,11438129865658947002390),(715,257522057164172478927826354196),(720,31133566489239492302766102),(724,14610298722576773791788),(730,2393557092557860909331686183059476),(742,99135643833552435346219033),(782,1842008532686258180),(783,1787965337157812228),(784,3209981195945246973981),(786,136354877857879),(788,124825649438156246720233486),(789,3189150858733424164177580376726053472253952017),(790,13134568226422340083780),(792,12581242454956271116313),(793,3547445),(794,2793769),(801,1482873),(803,4464580491881843695638),(809,3514649),(810,3547417),(815,3514653),(816,3547421),(817,3383583),(819,160630060596891669320068071977207424327702),(820,3547423),(829,886400735498763035597402202185),(831,3481897),(832,2695465),(835,14794766178158820032578),(837,1842030525603495980),(842,900800198816596040),(843,15385134061506068627506),(845,2531609),(846,3449141),(849,84628054391824420939399176),(850,2548009),(854,3547447),(856,1134987379439861884),(857,103366404595866019574505497),(859,18740564052032768300023828),(860,3547457),(864,103366958002694580072947734),(869,103669226351078687398985736),(871,3481929),(873,14757962780698666025018),(875,14610298737421724516418),(876,1143994578694602878),(877,80273342496880),(878,981902380337037398),(880,17613609726801645310645872814238875652),(882,140200082071727),(883,108203214782563847118823462),(885,2535551290943898797158613677056029),(887,1148541614534877334),(889,9664077865),(891,9335065929974206242976),(893,1035908187637710950),(894,1008926177124515936),(898,881506399244266231986032812052),(903,126034354072493372836585513),(904,138548934582325),(905,51177427936563469212387987540404125700),(906,1117012568181407864),(908,3514711),(909,1148541614467629206),(910,9408852908468201922720),(911,2393596711475411687838498813190182),(915,1032535084037082625523725967380),(919,9150409303414520447096),(924,732935766268472266421847793681),(925,69125028087449841710086479250392236105),(926,1044962120432017577),(933,12654997893409333985302),(934,14647012062339038109700),(935,1148539963253899422),(937,9371972920119111884869),(939,93698466445689402946150431),(940,3121461),(941,1026919679208005684),(951,977347096280104984),(986,1144039658134380649),(989,1026920778719633462),(992,126451958227045),(993,1121524411662123108),(997,65288783422205408773832837),(1005,1026913082138239016),(1013,15089819494550180372486),(1022,3210003715043230998548),(1034,9150292209824074612856),(1035,252559716987521837668862312452),(1036,102762421323924269040902169),(1037,227807566732794247322431307796),(1038,227807566732794247322431291400),(1040,126033763704625420093005844),(1042,1116972980930379896),(1044,10921224649951651635236),(1063,1035953272983052388),(1071,262470492037476332790507159556),(1086,126033652970117782307250201),(1090,68009493773203470409785497),(1097,103367511432038939215175702),(1098,3416421),(1099,1148536666665377990),(1100,3383639),(1101,3383607),(1102,2393542236369772647757286555721750),(1104,84628017489329074735357972),(1105,11437373172956055117849),(1107,12617996333166656643094),(1108,11437512784544503603222),(1110,12544200349122673844244),(1111,999917878961758361),(1112,103366367693365725098336287),(1113,10330559503190271901704),(1114,11363464594523139842073),(1115,1387154318519672857),(1116,16711122996),(1117,12147720312),(1119,108203214782563847118823494),(1121,1866130252360779871084523250941964),(1122,12654862798066708676628),(1123,1121515067961442473),(1124,2548021),(1125,1148519072331456662),(1126,3416405),(1127,247607956756593339174915981316),(1128,1026930674592751688),(1130,1387138925356941332),(1131,16979525716),(1132,138555176222820),(1133,16979525684),(1134,232759326963799318555384815636),(1135,139654620700759),(1138,3416373),(1139,833258850064728118),(1140,2793781),(1141,217903139613466041255649902612),(1142,2190757759251544668354817846444052),(1143,2109620692289638961272484285153300),(1144,1026904286045216792),(1146,963880278937100359),(1147,3514709),(1149,1044936279962443912),(1150,139102986403949),(1151,140203236532431),(1153,3383655),(1154,16644038776),(1155,17047683192),(1156,12544182333623511703572),(1157,9408852906269245431961),(1158,5172586437984637465499444226162824),(1159,10201538584),(1161,136904768421977),(1163,2531625),(1164,65288783422205409042309253),(1165,139100838273117),(1166,125351372595241),(1168,11437512784544503603238),(1169,1396185707164639270),(1170,11363649242107862130708),(1171,2810167),(1172,11363649245956354228265),(1173,89464680070535919931039782),(1174,127558852092039),(1175,15790975923781733097497),(1176,217903744076384856869003640854),(1177,102762421323925919114084425),(1179,11363577185613537116185),(1180,812122821652252239999162458182),(1181,139654687867004),(1182,1866199586674829216723113083084820),(1183,2039905),(1184,10920981453922841731110),(1185,11363577184513824161817),(1186,2695449),(1187,2793753),(1188,2810165),(1189,2109588490735310581555671108583432),(1190,26297272838392927807021076),(1191,15975263202941212065817),(1192,227807566732857297717214494740),(1195,68009493773195773224362132),(1196,15033409632),(1197,14362320982),(1198,1400652473018236948),(1199,140203706294487),(1201,812122821762932697843544236040),(1202,1121500773102117017),(1203,1693419987324829751),(1205,841875394796582911109273108500),(1207,1013430327178879174),(1208,140202833592479),(1210,8302021240249377882269),(1211,3481957),(1212,127558851551271),(1215,812120101089506725772176728081),(1216,125352446599209),(1217,819742001116930071),(1219,1134986279256465449),(1220,232759024658503399257558917151),(1222,1013430876934242399),(1223,102763306749625409194074141),(1224,846786653983331405525146026057),(1225,12080619572),(1226,1148546013588078791),(1227,465542171322968919444188243786843137130518),(1228,17114579007),(1229,93701159859475345064738838),(1232,2080889),(1233,2064505),(1234,1148519072331456665),(1236,9298185943824139460677),(1237,292182262275129505533585989652),(1240,13909241365938074451976),(1241,13134568226422474448964),(1243,119860593524848),(1244,1035945575865442455),(1245,15384980920975722315796),(1246,122060219670551),(1247,15385071003414905503812),(1248,574473094970082794893887996036),(1249,574473094970082798742581878982),(1250,8302034751047723122833),(1251,131407076245695),(1252,140203169398990),(1253,1076488417469587590),(1254,11437841561061196996633),(1255,8302034751047723458720),(1256,8302007724501753921695),(1257,549707643026093256057979797638),(1258,557139212270719285252192338054),(1259,1148544362642653358),(1260,11275313192),(1262,56829060906724880375799227617009877062),(1263,1013431976445870173),(1264,1076488417872240814),(1265,103366958029716727928627222),(1266,812122821762932697843544301585),(1267,2150190453584401461496005454520324),(1268,1387141674270367764),(1269,8302034753247350333593),(1271,10330613578821393367060),(1273,217903139613466045104142041108),(1274,1013431976378703895),(1275,2924853),(1276,12654862768925824958484),(1277,302093036513242585241462652948),(1278,122060287959175),(1279,8302034753247350349981),(1280,11437553347727475490838),(1281,10330573013989154013204),(1282,1139534415481462938),(1283,1148541614803345562),(1284,140201759989950),(1285,1121506820483260569),(1286,1121523865665077401),(1287,1139540462862327995),(1288,1121523315305423032),(1289,68009493773195773224362134),(1290,14647174191377277050886),(1291,9298122900031526633561),(1292,16913465464),(1293,84628017489329076144701465),(1294,881444743842984925567394422825),(1296,1121515067961434281),(1297,140202833535135),(1301,107598235323386772274618404),(1302,84628054184646193696636945),(1303,140202833797310),(1304,70126220897290830721892486),(1305,1032472521387962221729939890201),(1306,9335043396579886342292),(1310,11400502217102437531668),(1312,10920940921525658525704),(1313,5030594721826793206153853552230545),(1315,122406174453919455710953476),(1317,31243389005767659297109763554034080070630761480212),(1322,556758779173054506858215528194726961496068),(1324,2515281263158786803703400460992540),(1325,11363649242107258052628),(1328,8120614942)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2712254,get4 s2712254 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2712254 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd7c15f8375106d 0x187c0a686d70ffe 0xa5c02f80230292 0x12f417684990502) (w 0x6c03080d1018a 0x1d2431980cb04c2 0x22642188611006a 0x432385c90e7e)) (q (w 0xf04249806d0112 0x1024040841f083a 0x1442128741119a 0xbac4674061889e) (w 0x235414880bd0046 0x107c030827d01be 0xd43088081083a 0x18cc46688990862))) (q (q (w 0x191c3a487410e7e 0x10240288261084a 0x400d844f0b92 0x6e1a7885e8003) (w 0x1cf2000c0011341 0x79c15940358aaa 0x18c077812080a3 0x206074813280c3)) (q (w 0x292a032c47300c9 0xf1a044c41f0692 0x2f644a88cd0a06 0x28405c80970241) (w 0x3160d0822c812f 0x462000c6090001 0x21ea063c4b50342 0x5c2000c0010c2e)))) (q (q (q (w 0x28c429540d18272 0x1b341c041338aa6 0x1e3c05787748273 0x52623888c68283) (w 0x5360d084750249 0xacc0fe823702c1 0x3ac2db86b082bf 0xf0452c416381ea)) (q (w 0xd3403a84888317 0x251c45040758946 0x29620d5c409083e 0x6344a841ad869a) (w 0x5063ba878f0282 0x6ee204821d1265 0x233432987191495 0x20920e1c6a70d56))) (q (q (w 0x486030812100d2 0x7162aa836f0051 0x67a0e8c55510ed 0x1ac2030c19b00c2) (w 0xdfa0cfc06900c6 0x1a9c15241d58b2a 0x2bc0c681aa83af 0xd840ed82aa815f)) (q (w 0x77e0d784f883b7 0x8d409980050391 0x520f0c2010406 0x1b2a0f7c4af0966) (w 0x81e2eb802106ba 0x54a104c6cb0d65 0x1b3c1c1420b84be 0x88625a89fe841f))))) (q (q (q (q (w 0x179c113c0011431 0x1dca115c0011176 0x182c49d422f8c26 0x8ae2de822a846f) (w 0x972123c5eb137d 0x91c3784249882a 0x93e2dc8868848f 0x94641f86051075)) (q (w 0x95611589930ff1 0x140c0dd82470d81 0x1fdc2db8254848f 0xa32115c22b0002) (w 0x1b042d086f1119a 0x140c1a4844d0812 0x976078837484ab 0xc2c21c88c91145))) (q (q (w 0x9a64458773101a 0x68448c81630299 0x11d405080b90f22 0x66c3e5806084df) (w 0x9ee1ab843080c3 0x4a40a680bf033d 0x14120cfc1a108ea 0x24640a6803b01d6)) (q (w 0x99c3c484750342 0x99e14480a10172 0x2063e480810241 0x292a090c18302d1) (w 0x1a8444c865311ee 0x79c099427f8d32 0x3a448c86b08267 0x65c164847501de)))) (q (q (q (w 0x2e4062878e81d3 0x77c41240c58142 0x66c061815b027a 0x161c43b409d813a) (w 0x20da061c1cb03ce 0x24c2077c5530ab6 0x56e1ae8207005e 0xa9a0efc8e90979)) (q (w 0xc244c442078396 0xa3635688a28517 0x1432147c56f11d9 0xd2412a81bb0bd2) (w 0x1b0437888950a06 0x77c4c741bb8812 0x4ee18d813a83bf 0x9fa12ac4d50e29))) (q (q (w 0x102421c89f30692 0x36c13e85d7016a 0xa6e0c3811084ff 0x28cc0dd864f0f52) (w 0x1b0214ec2ef016a 0x1e9c127818713f2 0x93e05a8409053a 0x72c51987210b0d)) (q (w 0x35415b87a70f52 0xd244f9429d8196 0xa7412785a7109e 0xb0405a8409084e) (w 0xa0452a424f85de 0x22641d48291069e 0x125c26688e51042 0x16d4327864d0942)))))) (q (q (q (q (q (w 0x61c2e9811112a2 0x1e7c41a883701aa 0x1024177824f1026 0x222a127c22b016a) (w 0x8ba14ec6070c26 0x1bea14fc2c1134a 0x32c07580690376 0x1e32151c1250256)) (q (w 0xa8c0d082ab8c26 0xa8e11580b90142 0x68448c80eb0d29 0xf41518785029a) (w 0x8bc23a85dd0aa6 0x52405080b904ce 0x89c11585b90582 0x21d4281873a84cf))) (q (q (w 0xd2420f88cd0c26 0x3d428242a38812 0xada04dc1290136 0x18c0fd850501d6) (w 0x1e240d089190136 0xa8c3d387c30242 0x11d42ee85530b72 0xb040a481450582)) (q (w 0x8ac14f8267045e 0x3ac37d409b844e 0x1e2c0d08919029a 0x11d42ee8553007a) (w 0x28405c822f0582 0x4861a4828e807b 0x154c07787c310ea 0x1dcc090877081df)))) (q (q (q (w 0x3bc2ee84750ede 0x26c2d185d3007a 0x13b411580010812 0xa7411385b90582) (w 0x6ec065814c807b 0x2e405088750f1a 0x21b204dc1450c26 0xb2404d81218c26)) (q (w 0x175c404409b8456 0xa8c09041fb8ba6 0x154c0fd809b028a 0x11d42dc81490bba) (w 0xa7411782270592 0x1514448403d807a 0x1b8c46689030e76 0x26a4204826f083e))) (q (q (w 0x52441f835b0ba6 0x21c42a988790a06 0xb2423a85dd0ab2 0x22c449385808137) (w 0x1c44074819e8243 0x1ebc03080a113e6 0x26c408827d0242 0x156443c89a906b6)) (q (w 0x5242ee883f0aa6 0x22243bb82c908ea 0x89c1158409007a 0x232c06581ba807b) (w 0x21b4160824f10ea 0xfc39e40618456 0x1842a988ff07da 0x27cc2d888ef036a))))) (q (q (q (q (w 0x1024213886d0692 0xb040a485b9016a 0x184c11582ef044e 0x5240a2803d053a) (w 0x78201fc2270582 0xb040f38133125a 0x184511824e80c3 0x174c4f980ef0ea6)) (q (w 0xfc2d385a30b9e 0xa24204842705de 0x16e4115803d016a 0xfe11382c10292) (w 0x25c2030c55300c1 0x1eac04dc89b139a 0x203421c87fd0d32 0x3a605a810304d2))) (q (q (w 0x3a2077c4e313fd 0x3a611582ef0c26 0x226415389790d65 0xf401f80e8833f) (w 0x1862dc8060807f 0xd6c33d81d511d9 0x18443c85d30a06 0x1b8c37489030d9e)) (q (w 0x21c44d4883f083e 0x109c16085b90292 0xc9c14640618812 0x9fc20f81ab0dda) (w 0x3a605a84090692 0x1ff434c809b0f5d 0x227204dc0b50872 0x7b20ddc1870612)))) (q (q (q (w 0x65c07784ff095e 0x224404d871109c6 0x6ec3d784710c16 0x7a04dc5d701b6) (w 0x6ac46e87070782 0xc1c193868b12a2 0xbac17081c31146 0x20fc13f80e905da)) (q (w 0x20442eb80db0136 0xfc413888900c2 0x1024276803d016a 0x7e113822b0512) (w 0x256201ec32112c9 0x18600f803f8c2a 0x219204dc2c91415 0x18400f80e98552))) (q (q (w 0x1cf41c68202803f 0xd7c42f406183ce 0x231c0a240ef86c2 0x7c224844d044e) (w 0xb24228822e8387 0x70e00f82270386 0x70c50b809b0eed 0x104c113801f08a2)) (q (w 0xbc1c1401f884e 0x41c011841e8137 0x41e47288cd0526 0xb840ed87eb0521) (w 0xea434386d30606 0x102447280bd0d2e 0x8ac13e801f0bce 0x249c44940bd8a06))))))) (q (q (q (q (q (q (w 0x2f40eb41c38b02 0x26a05ec22b04fa 0xd7437a89310d9e 0x6b420e40218042) (w 0x239446684bd083e 0x27409189d28137 0x6a04ec19b0f92 0x1e3c17689f3069a)) (q (w 0x7140148369013a 0x8b42a288770aaa 0x39c01980cb085e 0x1a9c3908923054a) (w 0x102420985070136 0xc2c038827d1046 0x132c25d88630336 0x8c122401b898e))) (q (q (w 0xa4c20f841d086e 0x23944668719097a 0x102415286a70d56 0x1d2c449402384fa) (w 0x276305888e8067 0x48e20f818b0839 0x133c3d680f10101 0x1f2415f8119111e)) (q (w 0x2060d084b50976 0x1e414283090179 0x8ac204893308fe 0x21dc10e801f0bce) (w 0x7c204888f012a 0x218c25d87c91046 0x4fa05ec0010f1e 0x163c5038375013e)))) (q (q (q (w 0x13dc1fe84010e2a 0xd24249883d0ede 0xafc4d2841f083a 0x17fc18c831f0bf6) (w 0x1f243ba8863018e 0x23bc2d88294835b 0xc2c04d81d6838b 0x9f420484cb098e)) (q (w 0x1bb4356899a8137 0x13ec3b78349083e 0x9f420484b50342 0x1dbc4ef841c83ab) (w 0xd240cd81d791ee 0x76e4f987ad0d42 0x1fac38389050179 0xfdc3b7827d0042))) (q (q (w 0x13f427d880f0a92 0x1e3c25a81a10102 0x102421380a10172 0x1dd4411801f0456) (w 0x8600088630976 0x2f625684b10e29 0x13fc25683eb0e29 0x20f43b786f709f6)) (q (w 0x166c47641e190c6 0xd2414883370b62 0x60c2fd840903c2 0x17fc1808a230f5a) (w 0x223c063878f05da 0x1f243ba88630c16 0x13c30e41fb8002 0x1261a489630092))))) (q (q (q (q (w 0x72c0ec81d10401 0x1fc0b6823d0c52 0x208c0da81c10c3a 0x10dc1ab80c0809f) (w 0xa540e285a7068a 0x20f43b78071009e 0x9dc03a83a90092 0x87c0fd81a50ebe)) (q (w 0x19a431988990d9e 0xc7c0b082ed0d72 0x1334053857f0602 0x1b8c37481830992) (w 0x17ec2ff878f0dda 0x288c06381ad0f5a 0xafc443860b111e 0x208c00f822b0812))) (q (q (w 0x218c25d87750f92 0x76a024c0210002 0x1e3c17684bd0ffa 0x9f404d888f03aa) (w 0x84024880f0a92 0x179c1158409084e 0x12ec3ba8823003e 0x241a010c00110c6)) (q (w 0x203c07187ad01b2 0x2e43c781a10102 0x32c00087c90142 0x107c47481c48093) (w 0xea430e834f0382 0x132426680e101ba 0x1d7c3d682ed00ea 0x6840d2819b0f1e)))) (q (q (q (w 0x4411840902fa 0x240c06182b6809f 0x20f41a4841f0dc6 0x102415f807f9426) (w 0x1dd443180490196 0xfdc1bf40818002 0x12d411084fd0ede 0x1ba417686cf0f1e)) (q (w 0x26e431841f13e6 0x13ec4e884ad0e29 0x5b641e876f0dee 0x38c3d6809b0692) (w 0x13c040880f04fa 0x218c010842f0092 0x1dd400f822b0812 0x221a010c4bb0002))) (q (q (w 0x13e00080498c36 0x3c404b40218042 0x2802040c165057e 0xb8419b409784fa) (w 0x5bc0458483026a 0x1eb4187818902e6 0x17404b880f0102 0xb6c00186370cb2)) (q (w 0xdfc1c2835d008a 0x19a446686cf1266 0x1bc437a86b90d5a 0x237c44788930df2) (w 0x8441181eb0812 0x13f41fb80bb0156 0x12d427d876f0692 0x2e43c781a1003e)))))) (q (q (q (q (q (w 0x443187750456 0x187c0df85a88007 0x9f40ad85a10066 0x203c2a4824310ee) (w 0xc063826d012a 0x109c27d876f0692 0x843e488230812 0x12d405d80ab0142)) (q (w 0x2e43c781a1003e 0x43ba88630456 0x17600089068007 0x1f6075807d0e5d) (w 0x12d43e482bf01a2 0x9f40e140818342 0x1c54040880f0a92 0x138c26f84d50f5a))) (q (q (w 0x2e43c7800300ba 0x7c11584270142 0x443180210eea 0x199c2d389f28007) (w 0x17ec20481e10692 0x60c11582ed0602 0x288c3d680c70f1e 0xc02e801f0bfe)) (q (w 0x1f243ba802110c6 0x23340d640818002 0x1d7c03a862b0cca 0x60c10f8081034a) (w 0x1e3c180816105da 0x8ac20480c70bfe 0x288c3d687c91046 0x84001805d003e)))) (q (q (q (w 0x20600088630eea 0x218c41e876f0ded 0x57c034872e8117 0x6d42b685f706ea) (w 0x168c31288ef11da 0x226448188930186 0x10241a4841f0dc6 0x26e15f80010f92)) (q (w 0x6d4312855507d9 0x18cc44c81c51126 0x102420f86ed0dc6 0x155400683768187) (w 0x4141cd839504a6 0x1e3c17680c3068a 0x22c03884010342 0x12c404d883d0ede))) (q (q (w 0x20426f84d50e2a 0xa242138413057e 0xc02e801f0456 0x43ba802110c6) (w 0x26e0ea878e8103 0x18cc3d684bd09c6 0x224c01986f90612 0x204407854904fa)) (q (w 0x8ac213800300ba 0x218c0108775003e 0x239c06840038002 0x3643d680e3101e) (w 0x2060d080cb0f92 0x28405c878f00ba 0x218c3ba801f0456 0x1c52061c0030002))))) (q (q (q (q (w 0x1c52063c9d109ae 0x53c26f84d50af6 0x5c425a81a10232 0x1fa068c7c9057e) (w 0x32c15f80c30812 0x443187750006 0x4c424c815080ff 0x189443b843101de)) (q (w 0x7140e082b703ce 0x1b8c31986611132 0x8ac204841f0dda 0x262082c0011046) (w 0x94c060800d121a 0xd2441e876f00e2 0x1d7c03a8105068a 0xbb40c1807f034a))) (q (q (w 0x84c06e80d10f1e 0xafc51181710f5a 0xa2420484270826 0x843ba87c90456) (w 0xc065800110c6 0x8600f805d0186 0x7f42fd85230ab9 0x52c11d8239040a)) (q (w 0x47c2fb8473023a 0x2040a982210276 0x138c0bd87c9096a 0x75a03fc19b0196) (w 0x12f44f986a10692 0x138c03f878f05da 0x9f407187ad0336 0x102402e8021101e)))) (q (q (q (w 0x141c3ba801f0456 0x30c001800110c6 0xc240114003809e 0x5b2010c5d70992) (w 0x8e43187750336 0x1dbc011808b018d 0x218c3ba819b107a 0x2e451e84bc8047)) (q (w 0x13e24984b50f1e 0xc02ec5bf10dd 0x241a001c001003e 0x1fe00088631446) (w 0x20626484cd0315 0x10cc31283570069 0xd2441e80811356 0x19344668899083e))) (q (q (w 0x61c08889510c9e 0x50c03f87ad01aa 0x208c00f85e70812 0x41158003016a) (w 0x3bc01a88768187 0xd3c2d3843706ae 0x226405384bd107a 0x12644728a331042)) (q (w 0x504327864d0946 0x1fc3d680d502fe 0x1024061878f05da 0x2d408180011046) (w 0x203c024822b0006 0x7c000805d0002 0x11f41ed818a806b 0x1c540d5894d12a2)))))))) (q (q (q (q (q (q (q (w 0x1d7c20083fd0322 0x88452184fd08f6 0x102421384130976 0x36c08188230bce) (w 0x1fe43181970286 0xc9c37c86330871 0x2d446e823f0066 0x29e06d827d0bae)) (q (w 0x63425e869b1435 0x13c03f40c384fa 0x9f405a840910c6 0x36c2eb81bb0f5a) (w 0x13e061878f014e 0x239434582eb0871 0x193c24a8303060e 0x27bc25f889d12a2))) (q (q (w 0x36c053804f0326 0x7c20480350bae 0xc05a80011046 0x62c4dd40038456) (w 0xd608889510c9e 0x7a03fc2c106e9 0x13fa00fc0030b6e 0x16e443640a788ea)) (q (w 0x34606a829a818f 0x3760de834911d5 0x4162fe83f30bfd 0x46623b85570bb9) (w 0x37408ec5b111dd 0x107a06ec1bd0692 0x14fc443411f8a16 0x1f6a09ac86f0263)))) (q (q (q (w 0x14f442d413b9302 0x1c447d414190c2 0x246c382415b8f72 0x23944668895083a) (w 0x194c47b80ce82cb 0x1a8444d8899028e 0x102413e84390d32 0x14e443440cf8b92)) (q (w 0x151c06e414790da 0x2d413080ce81bb 0x5b62858296819f 0x1ada0b7c5370451) (w 0x59432741738602 0x59620480b501a2 0x5fe0d4858d02a5 0x6f440387bf10e6))) (q (q (w 0xbf4148829704fa 0xbf40bf418b85be 0x1540c8894a82ff 0x250435289208327) (w 0x48a0d4c307039a 0x6842804123919a 0x4144eb41ab88ea 0x70e2e98990835b)) (q (w 0x54c0a5857b0bed 0xc3450a816a8297 0x1ec1ea41538612 0x5ae2db804880f7) (w 0x8c511804f101d 0x62a0e2c86310fe 0x3440b2864f11ca 0x1c7412a41658a0e))))) (q (q (q (q (w 0x1dbc0d084fb0116 0x12d40b2818b8eea 0x7143d68863107a 0x14841ca4165911e) (w 0x135438a84010736 0x7462ff81050bfa 0xd140e8818302e5 0x34420f80450ede)) (q (w 0x19fc32988f703ee 0xbb414b869f0d42 0x6f42a081650f1e 0x218c41e82730812) (w 0x17444781c50f5a 0x1fdc0b588870fc2 0x2044a841658b6e 0x179c20480d51356))) (q (q (w 0x5ce12a84fa8103 0x50c25a80810315 0x218c41e882310fe 0x278c06582b88103) (w 0x17f444c84bb04b6 0xc0434c85ff035a 0x188435b8297101e 0x9cc040878f05da)) (q (w 0x23bc31281c50f5a 0x21dc29d84090a06 0x1042040c1bd110e 0x1dbc3c7875f096a) (w 0x5f40c381830312 0x1720c4c863107a 0x1eb40b281890102 0x1f843fb816b038a)))) (q (q (q (w 0x952040c5b7111e 0x12d427d83e90116 0x5ac431876f0342 0x2d405c87750f1e) (w 0x16dc3fb888f0102 0x2062db88870c16 0x5962ff810504a9 0x1fdc3f080dd00b9)) (q (w 0x3762db84090102 0x218c25a81a11469 0x5fc0b5c8870c36 0x2d43ba80a10f92) (w 0x1eb20bfc0b90f1e 0x25427184bb0516 0x203c30d88630342 0x20444387c902fe))) (q (q (w 0x1e3c05a87750142 0x223c3fb80dd0172 0x15e443740958b6e 0x1f444a814f143a) (w 0x13540e187150de2 0x5842ff81050976 0xbf425a81a11446 0x102430d816b10c6)) (q (w 0x284443854d0f92 0x2e43c780b50eea 0x11e4092407d90ee 0x1eb4065819501b2) (w 0x9f40e981211262 0xd6c03e880f0596 0x104c447809510ee 0x1f843e48409084e)))))) (q (q (q (q (q (w 0x1dd4050808106f2 0x37405c878f016a 0x241403ec5b70fee 0x14dc24d40818b6e) (w 0x3662eb80e6812b 0x25a073c2bf1109 0x184c11b40978ba2 0x48622e8a32820b)) (q (w 0x18202fc33b00bd 0xcec07740618aaa 0x53e06981ba81df 0x1c7a0b5c4511355) (w 0x175c019417f8a6e 0x62e0de82228067 0x1a8a0c0c1810c55 0x186c402419580b6))) (q (q (w 0x70e1a4841e8377 0x27420e9c47f14b1 0x47c14941d58336 0x1bc431988cd020e) (w 0x15c08b41078df2 0xb24506411f8322 0x240c33f818a83af 0x766215851c8317)) (q (w 0x218a0edc0ef0a39 0x7ee2db81e18092 0x221c22881c50139 0x169c21b42058b6e) (w 0x142c39e894306ae 0x2264027841f101e 0x193c32688e5119a 0x8143d680d501a2)))) (q (q (q (w 0x16fc437853110ee 0xde40fd84ed110e 0xc29787f70812 0x21fc3ba845101ba) (w 0x16fc09a404f8b6e 0xc027883d040b 0x21fc3ba845101ba 0x232c447404f8b6e)) (q (w 0xafc2db88630c1a 0x3c602780f101ba 0xafc29a825d10ed 0x3c4073883d00ba) (w 0x21fc06e8003009e 0x4c441e40e78b6e 0x41c13d802881e3 0x32c07280df045a))) (q (q (w 0x11cc443801b0066 0x104c2f3837900e2 0x374001852f1046 0x13b4213854910fe) (w 0x9f40fd804f0336 0xc2c28384090fee 0x3c42db80e7101e 0x16dc43f80dd0006)) (q (w 0x223c09881c48037 0x37400187f70036 0x7ec27685b710fe 0x218a00dc5b700ba) (w 0x37e2db888f0c1a 0xca072c5b7120d 0xce13e830901c6 0x724073c02b03a1))))) (q (q (q (q (w 0xfb4101823502c2 0x141c298887703ce 0x11cc02e852f0f92 0x221c40788e700e2) (w 0x20f429f805c81e3 0x82078c88701e2 0xcc17684bb0136 0x3c43fe80e30bae)) (q (w 0x1eb407281fb09da 0x13c00d80030206 0x21fc2f387f701ba 0x6e2e185b71046) (w 0x86095833f0729 0x15c4039869d0465 0x6f413a80b705e6 0x205426a81ae809f))) (q (q (w 0x12d41e9850109f6 0x1ce16f82ed0f1e 0x1cc35b830102c9 0x22c0c4888704e6) (w 0x8c3d6883d0eea 0x1ce0de850710c6 0x22fc1af82490129 0x21fc43b86250a6e)) (q (w 0x11c0a9409b9046 0x1504027892b03ee 0x15fc04d8515110e 0x19fc4bb865f0bfa) (w 0x1a84180830d1206 0xa5c35b86990d3e 0x1d7c176827100ea 0x5f40d081a50f1e)))) (q (q (q (w 0x112443f840900e6 0x39401187ad0eea 0x1134228844b10c6 0x16dc3f081bd0036) (w 0x13e1f48172808f 0x2f4039c4df139d 0x218c41e808b009e 0x1fdc023805c809f)) (q (w 0x39a023c5c30b6e 0xac411a872f02c2 0x15540f383ed0406 0x802045c0710f92) (w 0x13cc0d885ff055e 0xa41cc8397024e 0x1c400380050132 0x2640f282b08053))) (q (q (w 0x1c401489c10e5e 0x84c0604029834a 0x960388171004a 0x146421483010301) (w 0x1b8c2bf86691206 0x13c421083f50dda 0x8e42fb8493017a 0xe3c0d8821f03fa)) (q (w 0x2140b082af068a 0x21fc37281ad0182 0x189407880711046 0x10243af817d00ea) (w 0xa443788770a06 0x9406580070826 0x109c04580050132 0x1ff440788e7034a))))))) (q (q (q (q (q (q (w 0x1eb40d0878f05da 0x39402787f70046 0x218c226883d008e 0x112422887750896) (w 0x2162db87c90036 0x30415781b102bd 0x940428219035a 0x1c400380050132)) (q (w 0x239c21387c90116 0x1e3c17687fd101e 0x1fdc01187ad0342 0x11c072804f034a) (w 0x112c431844d107a 0x6c22484510eea 0x7640c040258b6e 0xf92042c6631206))) (q (q (w 0x38430f86d70106 0x1c9439186690302 0x164c2cc80ef0dce 0x144428684990382) (w 0x21437187170842 0xcfc0e584f70976 0xadc1808345071e 0x26404981ad0182)) (q (w 0x340648213043e 0x94397825302e2 0x21bc03a85030052 0x1c4411887f0812) (w 0x221c20980f102fa 0x22c31288770ebe 0x203c47384270f92 0x6843c782ed0ffa)))) (q (q (q (w 0x6943fb80230f5a 0x20f402380e5009e 0x1dd42258863089a 0x16dc00d844908a2) (w 0x19f200dc5c30b7e 0x291c12640258e1e 0x26da014c1a91282 0x6ec40640478c36)) (q (w 0x112c2e1807c80eb 0x218a03ec0df0bf2 0x13f203ec07d0b6e 0xc3c19b4083832e) (w 0x9c438786b50312 0xf4c3af854b05be 0x8c20287ad110e 0x20f425a886f0a02))) (q (q (w 0x1dd40d0804f111e 0x1124226841709da 0x2e405a878f0102 0x1f400d80a10fee) (w 0x16fc2e185b70fc2 0x13e02789068047 0x1e3c0d084ed0ede 0x2d43ba81fb0172)) (q (w 0xc10285b70036 0x1fdc2db887f0046 0x13a001c5c30b6e 0x6c16380c50236) (w 0x112c431844903d6 0x11443ba844d107a 0x13e01185b70006 0x6843c780b911b5))))) (q (q (q (q (w 0x218c41e804f12ae 0x1144225844d0eea 0x28401185b70006 0x6e30c80038036) (w 0x4ea011c3fd09c1 0x13e00180010b7e 0x33c19483331139 0xbb40b6841e80fb)) (q (w 0x193c01a88e5119a 0x102406a80d1030e 0x1efc2a1815a806b 0x34453040818a5e) (w 0x51a042c6ed0caa 0x132401a408b8f82 0x21ec3d5816b099a 0x42e4844f0a7a))) (q (q (w 0xd430b886c806b 0x5042f387b51446 0x21420f83390036 0x113c00088f10532) (w 0xc30480030812 0x6c2e1875a8037 0x1d6a00dc0030002 0x42e4844f00fa)) (q (w 0x6c3dd85c301b6 0x4478804f03d6 0x190c3ad401b8006 0x4478801b016a) (w 0x17fc4d0401b8006 0xe6c0d284f304ae 0x18640a0847312ae 0x8d40e480270056)))) (q (q (q (w 0x1c429783ed0406 0xafc04581e7098a 0x13c00180010036 0x7d427d40278b86) (w 0x11cc0cd84e303aa 0x1a9c17681228057 0xcc3fe84cd0992 0x21ec01587ab0eae)) (q (w 0x18640a089a10c2e 0x172420485e70eb6 0x984262808b0a2a 0x401387bb0036) (w 0x9e2e18003089e 0xd60f381610565 0x80c04082351342 0x14bc0f382bf0402))) (q (q (w 0x426280710116 0x430c814080e3 0x2634019407d8006 0x1e343d584b50342) (w 0x11cc4d086170056 0x2e403887bb00fa 0x1314027844f0eb6 0xc000808b0a2a)) (q (w 0x16fc2e180270036 0xa5c0e087128003 0x239439340038146 0x4cc021873c8037) (w 0x9ac00140278aa6 0xfe410786508057 0x1cf2019c11f00ae 0x71c1f640438686)))))) (q (q (q (q (q (w 0x3ec02182ad002e 0x934001401781fa 0x20ec2a088348007 0x245c14b4043923a) (w 0x114050804f83ee 0x24a2038c129024a 0x1864024407d84fa 0x226445382908093)) (q (w 0x444327864d11ca 0x216103852a8103 0x202045c9f7052d 0x2574451408181aa) (w 0x26630b88468127 0x26204dc4df09fd 0x446b85c10002 0xd5c2178084816f))) (q (q (w 0xd6c20781dc810b 0x14aa05ec8991206 0x17fa060c36b0aaa 0x119c26d85dd055a) (w 0x165c2d988ee818b 0x3260de85470692 0x110418f83f10b1d 0x119c26d85ff0bf6)) (q (w 0x3764d885da819f 0x1b8206fc5510a4d 0xf2403b40e1839a 0xa443ac85f280ef) (w 0x38e17b80b9094a 0x194c47b87190111 0x4fa044c44d0812 0x5d404f82dd02b2)))) (q (q (q (w 0x8ec0ab802c81cb 0xe2c1a182170482 0x11044fe8569070e 0x5d407285f70b7e) (w 0x39e221802d813e 0x5d422140ef940a 0x235c0008855140a 0x3c62db84ad09f6)) (q (w 0x110c07dc61710a5 0x3c405b849102ea 0x3ea078c4ad09f6 0x17dc2b4821501ce) (w 0x41d7849102b2 0x13dc20281a70b7e 0x39e07884ad09f6 0x27c016821b027d))) (q (q (w 0x3c41d78a050886 0x12b427d81a109ee 0xb600080e701f6 0x39e22f845b0ed9) (w 0x15a207ec00101f5 0x4fc2fb82170b7e 0x27e221809f01ca 0x101c0d180fd140a)) (q (w 0x13dc1d783b3005a 0xb607884ad09f6 0x12b427d83af013d 0x101a04fca0501e2) (w 0xebc1d9809f0346 0x27e25684f709f6 0x404f85b710a9 0x3bc42a409f805a))))) (q (q (q (q (w 0xebc04f85b70f92 0x425684f709f6 0x26446b402d805a 0x20f2016c02d0b82) (w 0x266209845f08c2 0x18b204fc3491365 0x22542fb841f0ada 0x13644e740e5919a)) (q (w 0x13644e240ef88ca 0x3f6269802c81e3 0x211a06ec45f01b9 0x48e42581078c26) (w 0xfb2093c5b71095 0x24a098c2c10aa6 0x22dc360409384fa 0x193c32688e51132))) (q (q (w 0x4ce22a80ad1406 0x4ee06485af0385 0x4fe2db86130f99 0x5060ae87c90f8a) (w 0x1a7a09dc0b50275 0x51e13e86990316 0x4ea0a9c9490d65 0xf3427d413b88ba)) (q (w 0x56630b882482af 0x24009800f027e 0x134c25584fa8013 0x4e0c88a2c801f) (w 0x110209fc8fd0a19 0x184c358415b88ce 0x11e02386fc82bb 0xd0c26d815b02b1)))) (q (q (q (w 0xeb41d880470012 0x1b62023c009076a 0x7a2023c0470c16 0x566295852704b6) (w 0x5720afc4db02b5 0xec402386dd016e 0x2600483b5075a 0x11e2288531003d)) (q (w 0x6540aec9470385 0x28620b2c44d0812 0x2e4484416b816e 0x5b646688e5097a) (w 0x5c64db800b0011 0x5ce20081af002a 0x13ec1f4850109aa 0x54c21c417588e2))) (q (q (w 0x2020a9c4510812 0x270a040c451016a 0x2f20c0c55106d2 0x2f6029804d0ba6) (w 0x62629383f30881 0x62e0de85030b2d 0x107c16f85af027d 0x4fe466889510fa)) (q (w 0x1720c8c4d30885 0x182c44441958b6e 0x33c4ca8440834f 0x1bba0d4c4db08ce) (w 0x6b60d480c5818a 0x5e60bc83670015 0x5641d583eb0301 0x25e4219418181be))))))))) (q (q (q (q (q (q (q (q (w 0x6be06d889906a2 0x11041b3836b1391 0x6ee23281b189b6 0x187a0e0c4711421) (w 0x225a0e2c053009a 0x11b445741c787ce 0xd611a80348393 0x2722048c4050121)) (q (w 0x13a42fd41cd89b6 0xe14018828683a3 0x26f41c0403186fe 0x1f8c164877683ab) (w 0x8c26b81e283b3 0x7762d785968047 0x1b6a0f2c6151099 0x5ac42a40098012))) (q (q (w 0x7a64d18a1882d7 0x1e34429840903bd 0x21520fdc8471112 0x25aa0fec8490002) (w 0x107a100c84704ca 0x8c403b420385a2 0x81626a802c80ef 0x52a0e4c4e70391)) (q (w 0xdc40c4414b896e 0x2be22880ae8313 0x64a0c5c5370315 0x1154104419384e2) (w 0x2f602d80bc840f 0x4fa042c42d0109 0x2d43fc413f816a 0x40f442098eee)))) (q (q (q (w 0x8c27c420f8bb2 0x12bc26b80828047 0x5860a081608107 0x22d2109c4db0881) (w 0x116c2ed421585ee 0x86625789ea842f 0x37408f85a502b9 0x25c4448405780ae)) (q (w 0x107206ec3010616 0x1a8420288f7142e 0x341488409010e 0x5dc388884b0142) (w 0x123410c84ab0072 0xf342fd83eb03c6 0x242c0bd84fb0926 0x11d413e828909c6))) (q (q (w 0x275201cc4270336 0x21e0f68405091a 0x124c24c805f13b9 0x20fc50b88ad083e) (w 0x212c20484271106 0x21c006806480bf 0x226447b80d900be 0x12f434c86a11136)) (q (w 0xa240cd884b0172 0x212a006c79104fa 0x6c4448405f8b76 0x70a032c467034e) (w 0x1a8445488f70b4a 0x48422e84390d4e 0x212c18080cb016a 0x16ec2ff86ef10e2))))) (q (q (q (q (w 0x20fc23384db0b72 0x1754180889c81b3 0x13fc43c860102fa 0x136c1f3837107e2) (w 0x5de25981e282bb 0x1d840d184fb12ea 0x2224438853f0066 0x2d422e815d0b72)) (q (w 0x1bbc06580d90e22 0x20fc0ad835708ce 0x382019c05f09b6 0x1adc150812d044a) (w 0x226c32f81511186 0x1a843888183059e 0x12f40de83250d32 0xa64413888303b2))) (q (q (w 0x1e4405c87af04fa 0xe244e540d98602 0x21c400c80d90bba 0x17fc2dc83b504be) (w 0x27f406580ed0bf6 0x72410c844312de 0x124c1e681c703c6 0x136c3e684fb014e)) (q (w 0x1ddc2dd884b08ce 0xcdc13b88888033 0xc2425e88e50d6a 0x1e443d787610e22) (w 0x5f40d0819b034a 0x1ddc2dd884b0032 0x194019401984fa 0xb0c0d485dc8067)))) (q (q (q (w 0x1ddc45c80191022 0xcc45c401988ce 0x119c0d680191022 0xce23380c48033) (w 0x64062c1a71121 0x102446286c081b3 0x215c50b801e825b 0x64305889082b7)) (q (w 0x156c06c815a82bb 0x16ec42588830a5e 0x22ec0eb820882b7 0x56c2dd884b0bb2) (w 0x56c0eb417b8fc6 0x4b406c8856835b 0x26a40d6877708ba 0x16ec425883f0b72))) (q (q (w 0x7c2988888825b 0x21c444181b188a2 0x215c2dd884b0b72 0x86e0eb87768393) (w 0x56c09680650392 0x142096c17b0fc6 0x3fc08080170582 0x11c45104007800e)) (q (w 0xc9c35688a8802f 0x1acc4a681530df2 0xd5c00b88110bae 0x11c40ad85b91382) (w 0x212c22884091172 0x1400340178b76 0x40c0ad87cd002e 0x2884408400790ae)))))) (q (q (q (q (q (w 0x233420f850b126e 0x114089864f11ca 0x1024228801f000e 0x16e4438888310ae) (w 0x22e423885bb1096 0x214359400780ca 0x1b8c3568899035e 0x20440e1827d0dda)) (q (w 0x36442b80270812 0x22e4003883f08ba 0x16ec42585b910e2 0x11340e1400782b6) (w 0x1c10d40178812 0x56c0bd812d10f2 0x6c40ec40078fc6 0x16e443887e31106))) (q (q (w 0x20fa028c5bb1096 0x7a032c5350292 0x220c02880651226 0x16ec42585b910e2) (w 0x36442b87e302b6 0x1aac0cf86e280a3 0x1ddc1048089002e 0x220c41f8a1703ae)) (q (w 0x21c42ec88bb104e 0x212c204815b0b72 0x175c45c827d0b76 0x20c0bb40ff90ae) (w 0x65c4e880870a02 0x11443c8814f0f5e 0x5240ec80c3088a 0x20442eb80ff08e2)))) (q (q (q (w 0x215c028887900fe 0x22e43f1800701b2 0x1eba003c5bb1096 0x36c069885709ba) (w 0x1f8c0ec82c11022 0x1772028c0070196 0x19400f408388ce 0x1144408807f10f2)) (q (w 0x215c0d6877701b6 0x1c06580510106 0x16ec438884b02b6 0x1e3f188830b72) (w 0xc2445c898900bd 0x14625d84e30f5e 0x312032c54706e5 0x2bc0e9405180a2))) (q (q (w 0x220c43889a91266 0x102422a8379104e 0x20e2ec88ba80ff 0x6e433e88951455) (w 0x16c414180e11482 0x21e2a382a50542 0x224c1ac83bf00fd 0x36c02d82070b9a)) (q (w 0x141c22684090bae 0x1a9c46683490a8e 0x1aac38c86a90d9e 0x1c3c0d0871080ff) (w 0x1ddc23a88b909f6 0x2334499849300fe 0x102402884ed0d4e 0xd240038547089a))))) (q (q (q (q (w 0x78c1808a0880ff 0x32c10c84b3054a 0x66c01c879109f6 0x23ac3d780b91216) (w 0x22e413e81bd006e 0x1442eb800708ea 0x113420481a71122 0x21a01cc07f0692)) (q (w 0x59405980a51332 0xe43bb80db00b6 0x1c413888300fe 0x69c44880510bae) (w 0x7b441f403991b2 0x212c00680390432 0x22e42eb80dd0b76 0x3623a890b09c6))) (q (q (w 0x12f428084b30f21 0x1a9c41f88e503da 0x204413e80370072 0x11d445c82c30236) (w 0x13540f1801910ae 0xddc010405189be 0x5c41f81c100d6 0x204447b80f502c6)) (q (w 0x1c4452d87fd0d42 0x21c400c8857000e 0x1e4405c80510b72 0x13540f185010966) (w 0x212c23a88b909be 0x19fc41482b280b7 0x1adc34f88110602 0x9c43888a5b0c42)))) (q (q (q (w 0x6943c887610172 0x1ce2035c17d0342 0x261c3b0897f0d02 0x100c41f8a171352) (w 0x1ac02d83f703da 0x17742b588710a5e 0x13540f180510b72 0x11d445c800709be)) (q (w 0x146425801910ae 0x2e406485b111d5 0x20fc50b89a90f22 0x271c0f185510432) (w 0x29c27d83eb079a 0x215c20484131172 0x1c2b585dd0032 0x17fc2fd85b910e2))) (q (q (w 0x1ac3d7405b88ea 0x21c4297805b0336 0x1c2dc85dd0ad6 0x6442b84751172) (w 0x2e40c786b680b7 0x17fc3c887110602 0x8643b08987037a 0x16e40f6840510e2)) (q (w 0x20440538039107e 0x1c02d82c30236 0x6442b84751172 0x138c02887ae8073) (w 0xe602f84130072 0x15ac438852f00d5 0x204416185b90bba 0x1ebc05c82ed0ffa))))))) (q (q (q (q (q (q (w 0x1c0d0819b0f22 0x16ec425801910ae 0x1c2028c4751172 0x11d40038711036e) (w 0x14bc003856b1172 0xe423a80510bba 0x5c31a806480d7 0xe44201883f130e)) (q (w 0x78c03584b30356 0x28402284df09aa 0x494094805b10e2 0x22e400385b90bba) (w 0xe400c885708ea 0x14602885bb1096 0x2ac05d80291111 0x16e443889251252))) (q (q (w 0x1a9c35488e50cfe 0x20442eb827d006e 0x209c44180510586 0x6442b88b9000e) (w 0x2042014c5bb1096 0x138c02d82c3001a 0x16ec42580290f5e 0x31400c88570072)) (q (w 0x10fc1f789b8801b 0x29c28081290042 0x11d40d2840500de 0x253a00cc1c10232) (w 0x4ec06486ed0b62 0x8622e80b5037a 0x1ddc003883f1172 0x16e402f8871001a)))) (q (q (q (w 0xe622880d08053 0x612028c11d11d5 0x7dc4a5867d11ca 0x1441a2839b008a) (w 0x15040de840908a2 0x1ec011405b84e6 0x6c20e856d0926 0x1441a28471119a)) (q (w 0x1c4448541037a 0x265a00dc029080a 0x1bc40fb80450212 0x1e443d7801b0cfa) (w 0xd140be818d030e 0x174c139840900a2 0x101402d855110f2 0x6f42a081930ec2))) (q (q (w 0x1ddc238888908a2 0x6e0148007001a 0xe444880910f5d 0x343bb864f0c16) (w 0x8e444802908e2 0xc4f3858302fd 0xc5401188e50146 0x1441a788830502)) (q (w 0x154443c85d30812 0x64c3b0840500b6 0x12c014882708e2 0x1504139801b1296) (w 0x1ddc22881bd1112 0x8a001c007001a 0x1d84001894311ca 0x343bb84510326))))) (q (q (q (q (w 0x1c4448541037a 0x11c4048400390ae 0x2364001805e8037 0xe444815d1172) (w 0x34041820900bd 0x12bc24840038006 0x83c446400d827a 0x51a011c0e90006)) (q (w 0x264c45c4029869e 0x16e1ab871a8097 0x12e02581150fed 0x12a02fc3b31391) (w 0x118c007406b8b86 0x215c011884a801f 0x2494014818a80df 0x135c006402984fa))) (q (q (w 0x1c605b884c801b 0x256403dc00310c9 0x96401a813080ff 0x14a403083f1071a) (w 0xb042a981410e7a 0xd616088c703ce 0xdd4013843d0bb9 0xd416085530e7a)) (q (w 0x1a01ac075004f 0xd40f585b70c26 0x1402003c027101a 0x16dc40840278806) (w 0x39201ac80d0c26 0x45c40e864f0926 0x1d62de804a80c3 0x184c041c5b70005)))) (q (q (q (w 0x2460d4829c810f 0x24604880330539 0x9c4177802500c9 0x11400480670eba) (w 0x53401d812b01d6 0x1443c680a10342 0x214c204844d0dd6 0x1dcc16184750122)) (q (w 0x20ec02180210692 0xc436804b037a 0x70201dc7df0b6e 0x173c21840678586) (w 0xe4c44584bb06ae 0x68c202801b09f2 0x10743ae87ab0926 0x23dc00980390402))) (q (q (w 0x1a841a288990ca6 0x114414b82030d32 0x1024033877304c6 0x1544423886d037a) (w 0xc02582ef08e2 0x6ec0c040138b6e 0x11c4009885306d6 0x1f7c423803b0aa2)) (q (w 0x16e404385bd0b76 0x2182003c035000e 0x4e2db80070552 0x16bc02840358c36) (w 0x184c03d40398192 0x184c2db88648077 0x19e05b803a80a3 0x1c01a80510025)))))) (q (q (q (q (q (w 0x4e303807a800f 0xe201ac46d0bb9 0xe61a48547037a 0x14605a8089125d) (w 0x222a01ac2c90069 0x16ec0834089820a 0x2442dd81268123 0x154c0eb87728123)) (q (w 0x1ea050c61310c2 0x28630a80a10b6e 0x104c05085b700dd 0x16dc3bb40918122) (w 0x154c01a80a1845e 0x3dc00440358122 0x1c18580888123 0x11d40ab80a68147))) (q (q (w 0x1eac03387a2814b 0x17fc033c4db09c6 0x2ae18080070612 0x184c03d84eb00e1) (w 0xc243d2830110c2 0x1c605180ab000e 0x28e43085b70075 0x5f40d286f3066d)) (q (w 0x19c01b88528157 0x1ad405584fb09b6 0x1f434c88e51136 0xde23a800710da) (w 0x19e2c583e70a59 0x28ac4db800f108d 0x294021883b038e 0x214c26d81bb014e)))) (q (q (q (w 0x21b423a85a30bae 0x1d7400d8144801f 0x214c0c7844d1306 0x6443c681fb108e) (w 0x19c4db82190956 0x1ec14c80a7014a 0x11d4003827d0b6e 0x6e06580a10146)) (q (w 0x136c271898310a5 0x214c226883a8087 0x64420281fb108e 0x26dc37982190956) (w 0x29400d8067066e 0x72c0658043014e 0x2ac0078921054a 0x239444d89770d6a))) (q (q (w 0x6f403e86990d3e 0x9f414c803710da 0x1ec303808905de 0x11d400380710b6e) (w 0x1f7c2dc80a10146 0x244221400f806a 0x184c00780748037 0x110a007c5b700f6)) (q (w 0x3a00dc01b01da 0xe5a007c5b70552 0x5c201ac36f125a 0x184c03740118022) (w 0x12bc008403790c2 0x42021c4b303de 0x68c0134011802a 0x25d40788010802b))))) (q (q (q (q (w 0xa013c1a3002a 0x162c0e84067853a 0x1bc235883e80e3 0x1f4237883e80fb) (w 0x2460ee88ea80fb 0x2862db861500dd 0x1600283550069 0x14ac01ac1f90bb9)) (q (w 0x16e42dd80050366 0x162a880070532 0x139401bc2a9006d 0x2c2a885b702b2) (w 0x270c1f580051382 0x15442dc85bb01be 0xde2db8036800b 0x2494125802f0421))) (q (q (w 0x195431988a90226 0xbd417386f90d5a 0x11440a984371262 0x175c06d80b50812) (w 0x213442e885b108a 0x16dc037861504fa 0x1d42dc835706d6 0x1428a8007001e)) (q (w 0xd41e540058b76 0x15442dd80370182 0x16ec0374005800a 0x1c14c80050082) (w 0x222002c03f0b6e 0x1c180830b12e2 0x2d43fe80930f56 0xbbc309884710a6)))) (q (q (q (w 0x16dc001800f000e 0x2140d7402f80ea 0x54c21c86991136 0x1201ac45104fa) (w 0x562017c5bb005e 0xbc1b5818902be 0x792002c0050aa2 0x1403e846b08e2)) (q (w 0x2112017c3790b6e 0x11ac23784710142 0xbbc01a4037800a 0x15440078007006e) (w 0xde42db800500fa 0x2362002c02f00ea 0x1441f88f708b2 0x1a8425e402f8b6e))) (q (q (w 0x1854425849f005e 0x2b42db800704fa 0xbe2017c075001e 0x8543508653015a) (w 0x9f42db802f00f6 0xd6007800700ea 0xb5402a88171241 0x195c09b8077041a)) (q (w 0x1d340a881550c7e 0x98406980d70212 0x1a6444d82f7015a 0x9f410a86a10cbe) (w 0x103400e80e31406 0x108c2d285ab0816 0x2b428a84a503be 0x85435088f70ca6)))))))) (q (q (q (q (q (w 0x3c003807504fa 0x34c26e87a0803b 0x210c50180378196 0x2b401a801d108a) (w 0x1ec10a86a10ca6 0x1d413e85b7005e 0x1ea00ec00f000e 0x38a01ac5b7020e)) (q (w 0x136c2dc859111a2 0x226c00280970112 0x1d413e82150d32 0x20c4419800f000e) (w 0x14085803508ba 0x3c2db802f00f6 0x194c4594035803a 0x1d413e82150d42))) (q (q (w 0x1e7a020c00f000e 0x10406580d309ba 0x1422e88311066 0x1c2db802f00f6) (w 0x7601a801d001e 0xde0038037001d 0x210c01b818d0219 0x194c01a801d108a)) (q (w 0xbc03d82150d42 0x2b42db800704fa 0x762dd8075001e 0x47a009c5b70025) (w 0x117409080b50c9e 0x20ec43688470eba 0x10c01382ef0c26 0x1d400980890332)))) (q (q (q (w 0xaac2338005001e 0xfc2dd85b700f6 0x24fc2dc85b700f6 0x256c42b4013803a) (w 0x4e009801d8b6e 0x9e088869b13d1 0x13ec1f484d50021 0x186c03d4015802a)) (q (w 0x2224017c5b70c26 0x14442340358b6e 0x175c130887b0b76 0x1c007801301b6) (w 0x20ec03a8035005e 0x9a002c005005e 0x36c1778093065a 0x11440008023016a))) (q (q (w 0x14c4224801e800f 0xcc41a85dd1062 0x20dc41c85b90582 0x20ec2dd882f000a) (w 0x119c0038830801f 0x3c3ff85bb105e 0x16f402581d70eda 0x110404789c88027)) (q (w 0x4c003883109b6 0x1db4417800f0ffe 0x12c2dd81d7000a 0x1c117400f8b7a) (w 0x12c0eb81bb12b6 0x3c2db80030b7a 0xe2dd85b70246 0x11c40ba80730085))))) (q (q (q (q (w 0x201c0238802800f 0x1dac400880b101a 0x6ec16080031012 0x16ec00781490b72) (w 0x672001c00503ae 0x20ea007c441011e 0xe001855b010e 0x12e2007c4db001d)) (q (w 0x27242fd83ab07d6 0xc033401380be 0x16dc12840038b6e 0x135402f401f9082) (w 0x27643f14027800a 0x2c43f0402f8b6e 0xa24131402f805e 0x1dd411780828067))) (q (q (w 0x17040dd81fc806b 0x7a201bc083111a 0xfe2dd80370bce 0x4a020c3fd02e5) (w 0x11e23880050bce 0x12e30981870f55 0x214c3d58081108d 0x12c2f387110c26)) (q (w 0x11c25d84e309b6 0xd401b803f00ea 0x14dc02a804e808f 0x21b443a875d037a) (w 0x2d417786f30c26 0x1d42f3812313b2 0xc02380070346 0xfc01a8379000a)))) (q (q (q (w 0x12c40bc4003806e 0x40114035895a 0x1bdc01680108003 0x2152011c46501de) (w 0x10427b401d803a 0xde05a811e805b 0x201fc46901f1 0x82c2fb40478c0e)) (q (w 0x12e25a895f145e 0xb2027c5f10845 0xb623284db040a 0x14607380990ee9) (w 0x27a02ac005019d 0x18c017405f8a6a 0x1eb40c3877480c7 0x1e3c0c6877480df))) (w 0x1de2e588a880e7 0x203ec0051391 0x68c00a408182d2 0x2b))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8322211925),(1,77078208505925740832948344),(2,2040039),(3,9408960997607634895005),(4,9798992004),(5,119860593524869),(6,123709756268701),(7,9408875429215721939144),(8,14631420108),(9,631425590848695367719399882908),(10,9408852908468805542033),(11,12544240881519320178708),(12,9187491969136782942353),(13,999917878961709188),(14,14362280022),(15,139654688473160),(16,3726625148993387438105),(17,9335065933273412214944),(18,89766579484054497595400233),(19,140204444491995),(20,31133566480215799031472148),(21,51177570012478289886240828373113929734),(22,9408979012007419896009),(23,1376296),(24,54504960150234700260387877024921362500),(25,684608721716158485),(26,76472860120872193237770402),(27,84628054382827119168397329),(28,30528623955072463600427028),(29,138555176132704),(30,1148554806459359385),(31,1013431976378949785),(32,123709689569481),(33,123709890871453),(35,8523538517),(36,2031713),(37,77078356115907128467931293),(39,841837009667708115662812979220),(40,1117002668951937109),(42,1148554809278390455),(43,20106683056936119791347782569626337297),(45,1148541614467235911),(46,139104864895076),(47,13134568225872584286281),(48,344396994291511359815161997369650767364104),(49,84121834545192),(50,89464237222577361335427080),(51,139654890201313),(53,2072628),(54,1835129),(55,1116979579208007713),(56,140203236450511),(57,1116978479696379937),(58,2039860),(59,11437526295343385714710),(60,12839492374438441771036),(61,138555176222816),(62,140204444467406),(63,138555177042016),(64,255041945365640239256397144093),(65,16711950460),(69,1607818055877165076),(72,2109620689267213655194331299217428),(74,13134545706772720951337),(76,1117002664724045849),(77,9408852906269245825184),(78,139654620708977),(81,16711942240),(84,140203236507823),(91,2072663),(94,68623504908040331697814292930874253321),(97,3210116305033915244569),(99,16711024740),(102,84628054382804577703632915),(121,123709487833241),(125,14362288214),(126,1139534415481471191),(144,126034243319974085320417305),(151,9408879931166215995504),(153,31133049917337438513209366),(154,1117018059967373385),(156,125732122559045669837373448),(159,567633029321879689881552235532509650526233),(160,163),(165,9334975841486903722141),(169,26297272838395678129823769),(176,140200551833772),(181,16644751480),(182,15384980920974782668829),(183,13134568225872583925796),(202,16979525732),(221,140202833797321),(226,14647043593583743614985),(227,1148536666665394383),(230,1148544363917926606),(231,2150190453584585897409895756611588),(234,6653180060358790731307307306770440),(237,3991994021428548795083833469492981830307168260),(240,16644833400),(244,2064632),(250,631425892895669319290288210022),(253,623986465153303151583282241586),(265,1148541614534877382),(267,13872496543862660702281),(286,2150128559605231334346751075393563),(291,170158465513752715301670901531484764012566),(334,2080893),(340,2064481),(538,1769950938648330244),(541,19608019699752977633698428442313408531),(560,1117009261793714201),(610,125357748330601),(792,12581242454956271116313),(793,3547445),(815,3514653),(831,3481897),(854,3547447),(859,18740564052032768300023828),(889,9664077865),(935,1148539963253899422),(1036,102762421323924269040902169),(1037,227807566732794247322431307796),(1038,227807566732794247322431291400),(1098,3416421),(1126,3416405),(1131,16979525716),(1143,2109620692289638961272484285153300),(1146,963880278937100359),(1147,3514709),(1151,140203236532431),(1153,3383655),(1154,16644038776),(1157,9408852906269245431961),(1159,10201538584),(1180,812122821652252239999162458182),(1182,1866199586674829216723113083084820),(1186,2695449),(1199,140203706294487),(1203,1693419987324829751),(1211,3481957),(1216,125352446599209),(1233,2064505),(1249,574473094970082798742581878982),(1251,131407076245695),(1264,1076488417872240814),(1266,812122821762932697843544301585),(1267,2150190453584401461496005454520324),(1274,1013431976378703895),(1277,302093036513242585241462652948),(1281,10330573013989154013204),(1287,1139540462862327995),(1292,16913465464),(1297,140202833535135),(1303,140202833797310),(1325,11363649242107258052628),(1328,8120614942)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2712254 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x15a01bc45d006d 0xb24017405788ba 0x91a043c5dd010b 0x429a8409089a) (w 0x9e401740898692 0x24e2ad802e811f 0xba04bc2c1005d 0x79c017406980d2)) (q (w 0xbe0ff802e813f 0x4fa050c1eb0abd 0x13c09040a588ba 0x233405a834900be) (w 0x2f409c404f912a 0x8f40a840a78dc6 0x24c04340ab8306 0x2be0da802e810f))) (q (q (w 0x21a040c1830101 0x279c0ed408788ee 0x125c2f489fb0502 0x23dc0b7841d0ae6) (w 0x1a7c350890312ee 0xa5c1a6834f0d32 0x140c29b81bd11de 0x600084090ba6)) (q (w 0x2c62b981bf0a1d 0x12c3c6816d00d5 0x1d0444a805f0ada 0x222c0a085c7042e) (w 0x2dc07d86170c12 0x17e1a4845b00da 0x29403b89f5121d 0x259c3a487410d5a)))) (q (q (q (w 0x1ac1a4845b0602 0x21d403881f5145e 0x182444584db00be 0x1b405b80fb0c2e) (w 0x2444f080ae80ef 0x1142d3808f088e 0x45c2ed875d0196 0x193c3a080570222)) (q (w 0x243c01980a5030e 0x29840b0809f007e 0x7d40358077101a 0xd2402f887500e2) (w 0x136c41d84c508b6 0x222c517895f04be 0x1b405b80fb0c12 0x15e30b85bf10da))) (q (q (w 0xb423280350881 0x136c423814100ae 0x3ec30b86091116 0xca02bc06d016e) (w 0x20340358039007e 0x222c26d845b00ee 0x1b405b80fb0c12 0x16fc4c0861710da)) (q (w 0x270c09780a08067 0xd427a84b1095a 0x20ec011802d08ca 0x136c02b85bf0066) (w 0x1b42ec888b108e 0x185c05b80fb0282 0x12b400840238c12 0xf3c50740338962))))) (q (q (q (q (w 0x3f427b800b0e9e 0x11a400d80f3007e 0x136c0388033145e 0x268c2e080228017) (w 0x17b404681548037 0x8e28781f303e2 0x2603180690011 0x257c25a83eb09f9)) (q (w 0x42019c4db039a 0x29201ac31b0296 0x16dc02440398692 0x12604b85dc807f) (w 0x25201fc03f0551 0x1f202bc1bd0116 0x17e26d84f7038e 0x42031c03f0145))) (q (q (w 0x17a008c3ff0806 0x1ec249829d08ce 0x17e031803f0b6e 0x17c42485c11431) (w 0x86010805c80d3 0xde01b894513c9 0xd202ec05f1209 0xcc51788ff0152)) (q (w 0x5040cb800d09b6 0x17444781e9001b 0xd601f805f10c6 0x1e41fb85150061) (w 0x1c0427e80330d8e 0x1340e281a3086a 0x184066875f00a6 0xd2432786cd006e)))) (q (q (q (w 0x21bc09a85f50072 0x12c2df883d00a2 0x208c21385e7005a 0x136c3ba80b50286) (w 0xd43d6806f110e 0x218c034805d111e 0x50402f8493007e 0x272018c05f03d2)) (q (w 0x221c01f886309b6 0x11a40d084fb00be 0x17c43184930062 0x16c49c4031807e) (w 0xcdc501859d0196 0x48435a864f0d9a 0x20f404c8301032a 0x17040168a2f1092))) (q (q (w 0x7a444380ad05da 0x1dd4039805d111e 0x1e3c01f88630926 0x271a016c05f0062) (w 0x28bc109800b07e2 0x7a423484db0bf6 0x218c016805d111e 0x43a016c03f00be)) (q (w 0xc632786cd03aa 0x862e080211091 0x7a201ac1410095 0xac19b403f8b7e) (w 0x207435a8633009a 0x20641a481210dda 0x28bc46b84610602 0xb4305888f0b82)))))) (q (q (q (q (q (w 0x20f40f0882310fe 0xbb43ba80ad00e6 0xfc0f4886f0f1e 0x1484017402b910e) (w 0xcc047823b0a4a 0x32c0d18161088e 0x206c3af8045101e 0xd2401b8031127a)) (q (w 0xc043d6806f016a 0xd442484610072 0x17042fd8a2f001a 0x4d4482888f09b6) (w 0xb425a85bf10de 0x221c41e877503c2 0x1dd2006c1e90056 0x7a4006883d0042))) (q (q (w 0x860dd888e801b 0x221c0f0800d0c16 0x182c007888e801b 0x7840068469110e) (w 0x7a4005888e8057 0x3401588870c16 0x2414010400b83c2 0x22005c1e10016)) (q (w 0x260948125017e 0xaa4006c5b70015 0x119c015c0a30043 0x181c445402f8016) (w 0x3401d800a8063 0x16ec00540338042 0x1ec0198030806b 0xc60058021001a)))) (q (q (q (w 0x15421186311019 0x2d422e886d0692 0x1dcc43088470b72 0x1ec01a80310c26) (w 0x84005802d001a 0x20cc007801e801b 0xbc0058005001a 0x18c005400d8042)) (q (w 0x3c2db8066803f 0x2c2368005003e 0x6ec015400d801a 0x2e005800d0062) (w 0xd24012400d82d6 0x4ca007c54700ca 0x16dc006401f81b6 0x7e00f880c8043))) (q (q (w 0x1fa012c0210551 0x86012800d0042 0x184c012c00d0106 0x214c00f883a8057) (w 0x14005802b10ea 0x20c006401f801a 0xa72017c613005b 0x4cc06a87ab1446)) (q (w 0x20ec016800510ea 0x2c00f802f10a6 0x7ea00fc021001a 0x9f42dd8847089a) (w 0xb42f3800d1076 0x84005801d0056 0x1eac01e888a805f 0x16ec42380810c0e))))) (q (q (q (q (w 0x1dcc016802f101a 0x7401588751076 0x34002800b003e 0x21c3b9401d8042) (w 0x20342dd88470186 0x34005802b10a6 0x11c40498049003a 0x7e010800d003a)) (q (w 0x31a016c5bb0019 0x203442380b90052 0x14016861310ea 0xa600f8025001a) (w 0x73c0b3835f0875 0xc1405584bb02a2 0x63c01186b7061a 0x1d7437987ab0026))) (q (q (w 0xb0c00c890b0162 0x1dcc33f89770cbe 0xd3c228869f0d42 0x452d8057069a) (w 0x21b428181bd0a6e 0xa7401385b90082 0x16ec42380b9094a 0x207c43d88530ba6)) (q (w 0x7c014802b10ea 0x11c401285e705ee 0x34002800b003a 0xac3c640018042) (w 0x26c02140018002 0x460d180150022 0x5a009c6070049 0xd240278535014e)))) (q (q (q (w 0x54c2dc886d0a06 0x1443a88f51076 0xbbc22880b5103e 0x2c429802d108e) (w 0x56006802b004a 0x40c00a85b90005 0x3401580131116 0x22443640038042)) (q (w 0x222c00385b91076 0x21400480cb008e 0x68423a800510ea 0x3c06340058ee6) (w 0x20ec3ae86f300b2 0x222c01380070022 0x11d40d080050026 0x211c001877305de))) (q (w 0xb4010802b10a6 0x340058001004a 0xe03a80018036 0xc0f4800100d5) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h64 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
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
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2712254 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4054,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1039,Z2048,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z308,Z4157,Z308,Z308⟩,(R u57 Z1245 57),(R u37 Z2284 37),Z3514⟩,⟨Z562,Z1553,(R Z2487 u128 128),Z3745⟩,⟨Z779,Z1842,Z2811,Z3944⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4096 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1077 21),(R Z2142 u58 58),Z3319⟩,⟨Z459,(R Z1362 u28 28),Z2346,Z3569⟩,⟨Z612,Z1598,Z2626,Z3786⟩,⟨Z816,(R u37 Z1876 37),(R u57 Z2919 57),Z3970⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4113,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1112 85),(R (R Z2217 u105 105) u123 123),Z3399⟩,⟨Z488,Z1429,Z2388,Z3637⟩,⟨(R Z670 u69 69),(R u101 (R u65 Z1692 65) 101),Z2660,Z3859⟩,⟨Z903,(R u37 Z1910 37),(R u122 (R u121 Z2978 121) 122),Z4004⟩⟩,⟨⟨⟨Z164,(R Z4137 u120 120),Z164,Z164⟩,(R u85 Z1171 85),Z2243,Z3458⟩,⟨Z530,(R u32 Z1501 32),Z2417,Z3689⟩,⟨Z721,Z1785,(R u37 (R u21 Z2710 21) 37),Z3916⟩,⟨Z960,(R u37 Z1972 37),(R u57 Z3112 57),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4058,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1046 21),(R u57 Z2067 57),(R u64 (R u32 Z3271 32) 64)⟩,⟨⟨Z353,(R Z4163 u120 120),Z353,Z353⟩,Z1288,(R u37 Z2296 37),Z3521⟩,⟨Z570,(R u32 Z1559 32),Z2551,Z3752⟩,⟨(R u32 Z785 32),Z1850,Z2832,Z3953⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4100,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1081 21),Z2175,Z3325⟩,⟨Z466,(R Z1366 u28 28),Z2354,Z3577⟩,⟨Z616,(R u64 (R u32 Z1610 32) 64),(R (R Z2642 u113 113) u123 123),Z3816⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R Z1888 u5 5) 37),(R u57 Z2923 57),Z3974⟩⟩,⟨⟨⟨Z148,Z4121,Z148,Z148⟩,(R u21 Z1133 21),Z2223,Z3424⟩,⟨Z510,Z1440,Z2395,Z3651⟩,⟨Z681,Z1726,Z2664,Z3864⟩,⟨Z934,(R u37 Z1915 37),(R u57 Z3002 57),Z4012⟩⟩,⟨⟨⟨Z181,Z4141,Z181,Z181⟩,(R u32 Z1190 32),Z2256,Z3467⟩,⟨Z539,Z1510,Z2425,Z3712⟩,⟨Z737,Z1797,(R u101 (R u85 Z2736 85) 101),Z3923⟩,⟨Z983,(R u101 Z1986 101),Z3166,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4063,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u57 Z2083 57),(R u64 (R u32 Z3277 32) 64)⟩,⟨⟨Z386,Z4167,Z386,Z386⟩,(R (R Z1311 u28 28) u58 58),(R (R Z2325 u105 105) u125 125),Z3536⟩,⟨(R Z588 u28 28),Z1565,(R Z2565 u58 58),Z3765⟩,⟨(R u32 Z794 32),Z1863,(R Z2856 u120 120),Z3959⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4104,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1086 21),Z2191,Z3337⟩,⟨Z473,(R Z1388 u89 89),Z2369,Z3613⟩,⟨Z622,(R u64 (R u32 Z1621 32) 64),Z2648,Z3825⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1894 101),(R u57 Z2927 57),Z3980⟩⟩,⟨⟨⟨Z155,Z4128,Z155,Z155⟩,(R u21 Z1143 21),Z2227,Z3436⟩,⟨Z516,(R u21 Z1449 21),Z2406,Z3658⟩,⟨Z694,Z1734,Z2681,Z3871⟩,⟨Z944,(R u101 Z1936 101),(R u57 Z3012 57),Z4017⟩⟩,⟨⟨⟨Z187,Z4146,Z187,Z187⟩,(R u32 Z1199 32),Z2266,Z3498⟩,⟨Z544,(R u32 Z1514 32),Z2465,Z3718⟩,⟨Z748,Z1808,Z2766,Z3932⟩,⟨(R Z1011 u28 28),(R u101 Z1996 101),Z3178,Z4042⟩⟩⟩,⟨⟨⟨⟨Z35,Z4086,Z35,Z35⟩,(R u85 Z1066 85),Z2135,(R u64 (R u32 Z3283 32) 64)⟩,⟨Z429,Z1341,Z2336,Z3563⟩,⟨Z595,Z1592,Z2615,Z3776⟩,⟨Z808,Z1869,(R u64 Z2873 64),Z3964⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4108,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1106 85),Z2195,Z3352⟩,⟨Z478,(R (R Z1393 u89 89) u123 123),Z2380,Z3619⟩,⟨Z645,(R u37 (R u1 Z1666 1) 37),Z2652,Z3835⟩,⟨Z896,Z1905,(R u122 (R u121 Z2974 121) 122),Z3994⟩⟩,⟨⟨⟨Z160,Z4132,Z160,Z160⟩,(R u85 Z1159 85),Z2234,Z3446⟩,⟨Z521,(R u21 Z1467 21),Z2413,Z3666⟩,⟨Z700,Z1770,Z2688,Z3876⟩,⟨Z955,(R u37 Z1960 37),Z3052,Z4025⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4152,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1220,Z2270,Z3506⟩,⟨Z548,Z1525,Z2483,Z3724⟩,⟨Z773,Z1818,Z2796,Z3939⟩,⟨Z1023,Z2030,Z3211,Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4055,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1040,Z2052,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z309,Z4158,Z309,Z309⟩,(R u57 Z1248 57),(R u37 Z2285 37),Z3515⟩,⟨Z565,(R u32 Z1554 32),(R u57 Z2490 57),Z3746⟩,⟨(R u32 Z780 32),Z1843,Z2813,Z3945⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4097,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1078 21),(R Z2143 u58 58),Z3321⟩,⟨Z460,(R Z1363 u28 28),Z2347,Z3570⟩,⟨Z613,Z1599,Z2627,Z3791⟩,⟨Z818,(R u37 Z1879 37),(R u57 Z2920 57),Z3971⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4114,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1129,(R (R Z2219 u105 105) u123 123),Z3401⟩,⟨Z496,Z1430,Z2389,Z3639⟩,⟨Z671,(R u101 (R u65 Z1698 65) 101),Z2661,Z3861⟩,⟨Z906,(R u37 Z1911 37),(R u122 (R u121 Z2979 121) 122),(R Z4009 u120 120)⟩⟩,⟨⟨⟨Z175,Z4138,Z175,Z175⟩,(R u32 Z1187 32),Z2250,Z3460⟩,⟨Z531,(R u32 Z1503 32),Z2418,Z3707⟩,⟨Z723,Z1788,(R u37 (R u21 Z2716 21) 37),Z3918⟩,⟨Z962,(R u37 Z1973 37),(R u57 Z3124 57),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4059,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1048 21),(R u57 Z2070 57),(R u64 (R u32 Z3273 32) 64)⟩,⟨⟨Z359,(R Z4164 u120 120),Z359,Z359⟩,Z1294,Z2299,Z3524⟩,⟨Z574,(R u32 Z1560 32),Z2557,Z3756⟩,⟨Z788,Z1851,Z2849,Z3954⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4101,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1082 21),Z2179,Z3327⟩,⟨Z469,Z1367,Z2356,Z3578⟩,⟨Z617,(R u32 Z1614 32),(R (R Z2644 u113 113) u123 123),Z3817⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1889 101),(R u57 Z2924 57),(R Z3977 u120 120)⟩⟩,⟨⟨⟨Z149,Z4122,Z149,Z149⟩,(R u21 Z1140 21),Z2224,Z3427⟩,⟨Z512,(R Z1442 u96 96),Z2399,Z3652⟩,⟨Z684,Z1727,Z2665,Z3866⟩,⟨Z936,(R u101 Z1932 101),(R u57 Z3003 57),Z4013⟩⟩,⟨⟨⟨Z182,Z4142,Z182,Z182⟩,(R u32 Z1191 32),Z2257,Z3488⟩,⟨Z541,(R u32 Z1511 32),Z2427,Z3713⟩,⟨Z741,Z1799,(R u101 (R u85 Z2742 85) 101),Z3924⟩,⟨Z989,(R u101 Z1987 101),(R u64 Z3172 64),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4079,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1060 85),Z2117,(R u64 (R u32 Z3279 32) 64)⟩,⟨Z406,(R (R Z1312 u28 28) u58 58),Z2329,Z3543⟩,⟨(R Z589 u28 28),Z1570,(R Z2567 u58 58),Z3773⟩,⟨(R u32 Z796 32),Z1865,(R u64 Z2861 64),Z3960⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4105,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1102,Z2192,Z3339⟩,⟨Z474,(R (R Z1389 u89 89) u123 123),Z2370,Z3614⟩,⟨(R Z642 u5 5),(R u64 (R u32 Z1622 32) 64),Z2649,Z3829⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1895 101),(R u57 Z2928 57),Z3982⟩⟩,⟨⟨⟨Z156,(R Z4129 u120 120),Z156,Z156⟩,(R u21 Z1144 21),Z2231,Z3437⟩,⟨Z518,(R u21 Z1456 21),Z2409,Z3661⟩,⟨Z695,Z1735,Z2682,Z3872⟩,⟨Z945,(R u101 Z1941 101),(R u57 Z3013 57),Z4018⟩⟩,⟨⟨⟨Z261,Z4147,Z261,Z261⟩,(R u32 Z1200 32),Z2267,Z3500⟩,⟨Z545,Z1517,Z2470,Z3719⟩,⟨Z749,Z1813,Z2771,(R Z3936 u120 120)⟩,⟨(R Z1013 u28 28),(R u101 Z1998 101),(R Z3183 u58 58),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4088,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1069 85),(R Z2138 u58 58),(R u64 (R u32 Z3284 32) 64)⟩,⟨(R u65 Z434 65),Z1353,Z2340,Z3564⟩,⟨Z597,Z1595,Z2616,Z3780⟩,⟨Z810,Z1870,(R u64 Z2874 64),Z3965⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4110 u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1109 85),Z2196,Z3353⟩,⟨Z479,Z1422,Z2382,Z3620⟩,⟨Z647,(R u37 (R u1 Z1672 1) 37),Z2654,Z3841⟩,⟨Z897,(R u37 Z1906 37),(R u122 (R u121 Z2975 121) 122),Z3998⟩⟩,⟨⟨⟨Z161,Z4133,Z161,Z161⟩,(R u85 Z1168 85),Z2237,Z3449⟩,⟨Z522,(R u85 Z1475 85),Z2414,Z3668⟩,⟨Z704,Z1773,Z2693,Z3881⟩,⟨Z956,(R u37 Z1969 37),(R (R Z3076 u28 28) u58 58),Z4026⟩⟩,⟨⟨⟨Z288,(R Z4154 u120 120),Z288,Z288⟩,(R (R Z1232 u96 96) u120 120),Z2273,Z3508⟩,⟨Z550,Z1536,(R Z2484 u128 128),Z3733⟩,⟨Z775,Z1819,Z2799,Z3940⟩,⟨Z1025,Z2035,(R (R (R Z3258 u123 123) u125 125) u128 128),Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4056,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1041,Z2055,(R u64 Z3266 64)⟩,⟨⟨(R Z347 u69 69),Z4159,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u57 Z1251 57),(R u37 Z2287 37),Z3517⟩,⟨Z566,(R u32 Z1556 32),Z2511,Z3747⟩,⟨Z782,Z1844,Z2827,Z3949⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4098,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1079 21),Z2161,Z3322⟩,⟨Z463,(R Z1364 u28 28),Z2348,Z3572⟩,⟨Z614,(R Z1600 u96 96),Z2639,Z3792⟩,⟨Z821,(R u37 Z1880 37),(R u57 Z2921 57),Z3972⟩⟩,⟨⟨⟨Z141,Z4115,Z141,Z141⟩,(R u21 Z1130 21),(R (R Z2220 u105 105) u123 123),Z3408⟩,⟨Z497,Z1434,Z2392,Z3641⟩,⟨Z677,Z1712,Z2662,Z3862⟩,⟨Z908,(R u37 Z1912 37),(R u122 (R u121 Z2981 121) 122),(R Z4010 u120 120)⟩⟩,⟨⟨⟨Z176,Z4139,Z176,Z176⟩,Z1188,Z2254,Z3462⟩,⟨Z532,Z1506,Z2420,Z3708⟩,⟨Z724,Z1791,(R u37 (R u21 Z2719 21) 37),Z3919⟩,⟨Z970,Z1983,Z3129,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4061 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1050 21),(R u57 Z2074 57),(R u64 (R u32 Z3274 32) 64)⟩,⟨⟨Z365,Z4165,Z365,Z365⟩,Z1296,(R u101 Z2311 101),Z3525⟩,⟨(R Z586 u28 28),(R u32 Z1561 32),(R Z2562 u58 58),Z3757⟩,⟨(R u32 Z789 32),Z1853,Z2850,(R Z3957 u120 120)⟩⟩,⟨⟨⟨Z87,Z4102,Z87,Z87⟩,(R u21 Z1083 21),Z2187,Z3328⟩,⟨Z471,Z1373,Z2358,Z3579⟩,⟨Z619,(R u64 (R u32 Z1616 32) 64),(R (R Z2646 u113 113) u123 123),Z3821⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1890 101),(R u57 Z2925 57),Z3978⟩⟩,⟨⟨⟨Z150,Z4124,Z150,Z150⟩,(R u21 Z1141 21),Z2225,Z3432⟩,⟨Z513,(R Z1446 u96 96),Z2400,Z3653⟩,⟨Z689,Z1729,Z2666,Z3868⟩,⟨Z941,(R u101 Z1933 101),(R u57 Z3010 57),Z4014⟩⟩,⟨⟨⟨Z184,(R Z4144 u120 120),Z184,Z184⟩,(R u32 Z1193 32),Z2259,Z3491⟩,⟨Z542,(R u32 Z1512 32),Z2435,Z3715⟩,⟨Z745,Z1800,Z2753,Z3928⟩,⟨Z990,(R u101 Z1988 101),(R u64 Z3173 64),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4080,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1061 85),Z2128,(R u64 (R u32 Z3280 32) 64)⟩,⟨(R u1 Z408 1),(R Z1313 u58 58),Z2330,Z3559⟩,⟨(R Z590 u28 28),Z1571,Z2594,Z3774⟩,⟨Z804,Z1866,Z2862,Z3962⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4106,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1103 85),Z2193,Z3341⟩,⟨Z475,(R (R Z1390 u89 89) u123 123),Z2371,Z3615⟩,⟨(R Z643 u5 5),(R u64 (R u32 Z1626 32) 64),Z2650,Z3830⟩,⟨Z883,(R u101 Z1898 101),(R (R u57 Z2929 57) u58 58),Z3984⟩⟩,⟨⟨⟨Z158,Z4130,Z158,Z158⟩,Z1154,Z2232,Z3439⟩,⟨Z519,(R u21 Z1461 21),Z2411,Z3663⟩,⟨Z697,Z1763,Z2683,Z3874⟩,⟨Z946,Z1957,(R u57 Z3014 57),Z4020⟩⟩,⟨⟨⟨Z262,(R Z4150 u120 120),Z262,Z262⟩,Z1201,Z2268,Z3501⟩,⟨Z546,Z1518,Z2476,Z3721⟩,⟨Z751,Z1814,Z2777,Z3937⟩,⟨(R Z1014 u28 28),Z2009,(R u122 Z3202 122),(R Z4046 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4090,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 (R Z1075 u69 69) 85),(R Z2140 u58 58),Z3317⟩,⟨(R u65 Z437 65),Z1355,Z2341,Z3566⟩,⟨Z606,Z1596,Z2618,Z3783⟩,⟨Z812,(R u37 Z1873 37),(R u64 Z2879 64),Z3968⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4111,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1110 85),Z2205,Z3359⟩,⟨Z480,Z1423,Z2383,Z3632⟩,⟨Z648,(R u37 (R u1 Z1677 1) 37),Z2658,Z3854⟩,⟨Z898,(R u37 Z1907 37),(R u122 (R u121 Z2976 121) 122),Z4000⟩⟩,⟨⟨⟨Z162,Z4135,Z162,Z162⟩,(R u85 Z1169 85),Z2238,Z3454⟩,⟨Z525,(R u85 Z1481 85),Z2415,Z3670⟩,⟨Z719,Z1774,(R Z2694 u120 120),(R Z3914 u120 120)⟩,⟨Z957,(R u37 Z1970 37),(R (R Z3103 u123 123) u128 128),Z4028⟩⟩,⟨⟨⟨Z291,(R Z4155 u120 120),Z291,Z291⟩,(R u57 Z1239 57),Z2276,Z3509⟩,⟨Z555,Z1546,(R Z2485 u128 128),Z3735⟩,⟨Z777,Z1822,(R Z2802 u120 120),Z3942⟩,⟨Z1036,Z2042,(R (R (R Z3259 u123 123) u125 125) u128 128),Z4052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4057,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1044 21),(R Z2060 u120 120),(R u64 (R u32 Z3268 32) 64)⟩,⟨⟨(R Z349 u69 69),(R Z4162 u120 120),(R Z349 u69 69),(R Z349 u69 69)⟩,Z1256,(R u37 Z2290 37),Z3519⟩,⟨Z567,(R u32 Z1558 32),Z2541,Z3749⟩,⟨(R u32 Z783 32),Z1845,Z2830,Z3952⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4099,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1080 21),Z2170,Z3323⟩,⟨Z465,(R Z1365 u28 28),Z2353,Z3574⟩,⟨Z615,(R u32 Z1609 32),(R (R Z2641 u113 113) u123 123),Z3810⟩,⟨(R Z824 u96 96),(R u37 Z1885 37),(R u57 Z2922 57),Z3973⟩⟩,⟨⟨⟨Z147,(R Z4120 u120 120),Z147,Z147⟩,(R u21 Z1131 21),(R (R Z2222 u105 105) u123 123),Z3412⟩,⟨Z499,Z1436,Z2394,Z3644⟩,⟨Z678,Z1723,Z2663,Z3863⟩,⟨Z921,(R u37 Z1913 37),(R u57 Z3001 57),Z4011⟩⟩,⟨⟨⟨Z178,Z4140,Z178,Z178⟩,Z1189,Z2255,Z3463⟩,⟨Z533,Z1507,Z2421,Z3710⟩,⟨Z736,Z1796,(R u37 (R u21 Z2720 21) 37),Z3922⟩,⟨Z971,(R u101 Z1985 101),Z3158,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4062,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1057 21),(R u57 Z2080 57),(R u64 Z3275 64)⟩,⟨⟨Z377,Z4166,Z377,Z377⟩,(R (R Z1310 u28 28) u58 58),(R u101 Z2317 101),Z3530⟩,⟨Z587,(R u32 Z1563 32),(R Z2563 u58 58),Z3763⟩,⟨(R u32 Z791 32),Z1856,(R Z2855 u120 120),Z3958⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4103,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1085 21),Z2188,Z3331⟩,⟨Z472,Z1384,Z2359,Z3601⟩,⟨Z621,(R u32 Z1620 32),Z2647,Z3823⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1891 101),(R u57 Z2926 57),Z3979⟩⟩,⟨⟨⟨Z154,Z4125,Z154,Z154⟩,(R u21 Z1142 21),Z2226,Z3433⟩,⟨Z515,Z1447,Z2401,Z3656⟩,⟨Z690,Z1732,Z2677,Z3870⟩,⟨Z943,(R u101 Z1934 101),(R u57 Z3011 57),Z4016⟩⟩,⟨⟨⟨Z185,Z4145,Z185,Z185⟩,Z1194,Z2263,Z3495⟩,⟨Z543,(R u32 Z1513 32),(R u64 Z2438 64),Z3716⟩,⟨Z747,Z1801,Z2764,Z3931⟩,⟨Z992,(R u101 Z1995 101),(R u64 Z3174 64),Z4041⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4084,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1062 85),Z2132,(R u64 (R u32 Z3282 32) 64)⟩,⟨(R u1 Z420 1),(R (R Z1314 u28 28) u58 58),Z2335,Z3560⟩,⟨(R Z591 u28 28),Z1591,Z2610,Z3775⟩,⟨Z807,Z1868,Z2863,Z3963⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4107,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1104 85),Z2194,Z3351⟩,⟨Z477,(R (R Z1391 u89 89) u123 123),Z2375,Z3616⟩,⟨(R Z644 u5 5),(R u32 (R Z1627 u28 28) 32),Z2651,Z3833⟩,⟨Z894,(R u101 (R Z1904 u69 69) 101),(R u122 (R u121 Z2973 121) 122),Z3986⟩⟩,⟨⟨⟨Z159,Z4131,Z159,Z159⟩,(R u85 Z1157 85),Z2233,Z3445⟩,⟨Z520,(R u21 Z1462 21),Z2412,Z3665⟩,⟨Z698,Z1765,Z2687,Z3875⟩,⟨Z954,(R u37 Z1959 37),(R u57 Z3015 57),Z4022⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4151,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u32 Z1202 32),Z2269,Z3505⟩,⟨Z547,Z1519,(R Z2482 u128 128),Z3722⟩,⟨Z772,Z1817,Z2778,Z3938⟩,⟨(R Z1015 u28 28),Z2011,(R (R Z3208 u125 125) u128 128),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4095 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1076,(R Z2141 u58 58),Z3318⟩,⟨(R u65 Z443 65),Z1358,Z2342,Z3568⟩,⟨Z607,Z1597,Z2619,Z3784⟩,⟨Z814,(R u37 Z1875 37),Z2882,Z3969⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4112,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1111 85),Z2214,Z3375⟩,⟨Z486,Z1428,Z2387,Z3635⟩,⟨(R Z665 u69 69),(R u37 (R u1 Z1678 1) 37),Z2659,Z3858⟩,⟨Z901,(R u37 Z1908 37),(R u122 (R u121 Z2977 121) 122),Z4002⟩⟩,⟨⟨⟨Z163,Z4136,Z163,Z163⟩,(R u85 Z1170 85),Z2239,Z3456⟩,⟨Z528,Z1500,Z2416,Z3686⟩,⟨Z720,Z1782,(R Z2695 u120 120),Z3915⟩,⟨Z959,(R u37 Z1971 37),(R u57 Z3111 57),(R Z4030 u120 120)⟩⟩,⟨⟨⟨Z305,Z4156,Z305,Z305⟩,(R u57 Z1242 57),(R u37 Z2278 37),Z3512⟩,⟨Z560,(R Z1547 u96 96),(R Z2486 u128 128),Z3742⟩,⟨Z778,Z1839,Z2806,Z3943⟩,⟨Z1038,Z2046,(R (R (R Z3260 u123 123) u125 125) u128 128),Z4053⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
