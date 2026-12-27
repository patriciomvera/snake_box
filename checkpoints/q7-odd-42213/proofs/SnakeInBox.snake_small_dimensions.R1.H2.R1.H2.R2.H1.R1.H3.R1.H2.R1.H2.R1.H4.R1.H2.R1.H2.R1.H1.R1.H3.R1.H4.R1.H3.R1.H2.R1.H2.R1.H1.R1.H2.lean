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
private def s2712254 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 10920940892388331913224) (lf 6107586579) (lf 3326217)) (node (lf 95118293082253) (lf 797232803100295312) (lf 1810525) (lf 3178821)) (node (lf 100615985504407) (lf 105015911309471) (lf 1071984270166769830) (lf 3285391)) (node (lf 2214846489) (lf 8560262142083443769540) (lf 1007667) (lf 138549740404776))) (node (node (lf 4630683653) (lf 876603) (lf 103367511405016791359471638) (lf 3277083)) (node (lf 7674566190327676371080) (lf 30239992635415) (lf 139103053652125) (lf 3244363)) (node (lf 10330573015638421454856) (lf 581699) (lf 136904835915945) (lf 3277179)) (node (lf 303139) (lf 1053962173398220994) (lf 8523800663) (lf 786499))) (node (node (lf 13355835527) (lf 15906218149) (lf 66526963769431) (lf 3457321)) (node (lf 46732801155093) (lf 136901614297257) (lf 122610245099679) (lf 3539287)) (node (lf 50029859676187) (lf 112713432342661) (lf 15906676909) (lf 138548666662936)) (node (lf 99517413531813) (lf 8707854109071898083468) (lf 8389369917) (lf 136353804124246))) (node (node (lf 92918464454791) (lf 11745419407) (lf 136903762026649) (lf 3424565)) (node (lf 17044108140551) (lf 4094124085) (lf 57731139018789) (lf 3309923)) (node (lf 8117414157133615939732) (lf 127007486189767) (lf 140203773452495) (lf 138549069316126)) (node (lf 88859811120685952352403462) (lf 53331750412361) (lf 991329) (lf 138553901154406)))) (node (node (node (lf 1597573) (lf 101716168335497) (lf 51132995510293) (lf 3522833)) (node (lf 43432789811215) (lf 3691405331) (lf 68725718605853) (lf 3162439)) (node (lf 118209782161559) (lf 140200551833775) (lf 57731273498697) (lf 3359091)) (node (lf 18143888220177) (lf 8560262142083443769480) (lf 13651140118577370775602) (lf 12080472116))) (node (node (lf 13221601413) (lf 1053944579064430754) (lf 122060287959238) (lf 3490077)) (node (lf 7674638256168252833928) (lf 11437512780695877238806) (lf 53332690034775) (lf 3178833)) (node (lf 119307280507017) (lf 1630403) (lf 16712016041) (lf 3416479)) (node (lf 1351843) (lf 5436448781) (lf 7986667575) (lf 16912449603))) (node (node (lf 1122313) (lf 3288719399) (lf 53332287332377) (lf 3195179)) (node (lf 86321931657363) (lf 136901614280857) (lf 140202699579551) (lf 3277149)) (node (lf 87421711769747) (lf 8412670172895966150788) (lf 139104127393965) (lf 10469769244)) (node (lf 125906229469349) (lf 7449747535) (lf 2089087) (lf 15435874400))) (node (node (lf 110510650499205) (lf 3288719401) (lf 1117012018962530456) (lf 3359031)) (node (lf 47830433718279) (lf 8389107765) (lf 13134568226422339960868) (lf 3457381)) (node (lf 52231030448159) (lf 7896134315035445444742) (lf 16040730801) (lf 1335392)) (node (lf 127005875364007) (lf 12396576851988690042896) (lf 3227907) (lf 16912449643)))) (node (node (node (lf 1597587) (lf 6789194545579406164104) (lf 12544200348022960848916) (lf 3211543)) (node (lf 96217938911367) (lf 33538661834773) (lf 68725987057693) (lf 3375433)) (node (lf 100615985488007) (lf 4228358177) (lf 66527500738633) (lf 3375481)) (node (lf 2214797329) (lf 876621) (lf 2039989) (lf 109963377180726))) (node (node (lf 4764803079) (lf 7315267629) (lf 999917878962077846) (lf 3178789)) (node (lf 84672462880915) (lf 105015777091735) (lf 69825498701855) (lf 3424597)) (node (lf 7969714099905612644488) (lf 46734143692805) (lf 909419) (lf 9664462864)) (node (lf 55528357437477) (lf 7315628109) (lf 8523849851) (lf 13422559304))) (node (node (lf 22541666164741) (lf 3154436111) (lf 53332287234073) (lf 3326251)) (node (lf 99516071190661) (lf 1531963) (lf 6510321753) (lf 3211615)) (node (lf 120407060603027) (lf 56630687899719) (lf 69826438291503) (lf 139648446742556)) (node (lf 30239724216359) (lf 7449862223) (lf 17114579134) (lf 16912449632))) (node (node (lf 92919001391241) (lf 26941055115281) (lf 8255152219) (lf 3522871)) (node (lf 47830836371463) (lf 139100905971869) (lf 108202919607636519910162470) (lf 3408231)) (node (lf 86441664369572614550798350) (lf 40136939708425) (lf 130857723101360) (lf 16912449571)) (node (lf 8486322024707295297670) (lf 14027432137) (lf 3326211) (lf 139654889193596)))) (node (node (node (lf 1409359877) (lf 8560118009301034123400) (lf 52232641372183) (lf 3473689)) (node (lf 26939175837705) (lf 1387137825643986964) (lf 105181121531399715726917660) (lf 3490121)) (node (lf 1253401) (lf 499745) (lf 128108608659625) (lf 3506553)) (node (lf 88521357631633) (lf 1695949) (lf 1876149) (lf 125356540198966))) (node (node (lf 9597689991) (lf 11879686309) (lf 48934106603593) (lf 3227943)) (node (lf 29139004497941) (lf 101167352037526) (lf 69825364418591) (lf 3359063)) (node (lf 7969822190145161560200) (lf 97926090784102505085681668) (lf 68726792429613) (lf 109961363914776)) (node (lf 55528894341157) (lf 15906513101) (lf 114248139091603012690067514) (lf 14227865684))) (node (node (lf 40134926016521) (lf 91277957943850287122137102) (lf 136903762043081) (lf 3277107)) (node (lf 1237015) (lf 8254873627) (lf 6913040483) (lf 3408225)) (node (lf 85837127663781805736280084) (lf 56630687883271) (lf 16040911055) (lf 10603986974)) (node (lf 56627600613383) (lf 13893165199) (lf 1040505) (lf 136354743648356))) (node (node (lf 1155085) (lf 11879702673) (lf 104576584825608357357961242) (lf 3440961)) (node (lf 84023517546404981246148614) (lf 4228309039) (lf 131407143297191) (lf 3178861)) (node (lf 8191210140627843104918) (lf 99135754527527676485877768) (lf 974931) (lf 11274838056)) (node (lf 26940786647049) (lf 5839167571) (lf 3547567) (lf 26940786647049))))) (node (node (node (node (lf 1106053) (lf 92919941079177) (lf 1744981) (lf 3178765)) (node (lf 112710479126669) (lf 3691421747) (lf 53332555817045) (lf 3227973)) (node (lf 118208171548823) (lf 140200551866551) (lf 130857387475110) (lf 3309935)) (node (lf 53328528793625) (lf 7969930299079227113608) (lf 811091) (lf 139649252048936))) (node (node (lf 4630814725) (lf 10994736881380318609442) (lf 103367511432038939215052822) (lf 3326235)) (node (lf 7674638247921714299016) (lf 11437260579116744491030) (lf 1135028616763703452) (lf 3260747)) (node (lf 10330573015638421438472) (lf 680003) (lf 15638241481) (lf 3309947)) (node (lf 319523) (lf 1679437) (lf 8523800631) (lf 1597536))) (node (node (lf 11208417415) (lf 15906349229) (lf 53332287348761) (lf 3506473)) (node (lf 46732801187861) (lf 136901614297241) (lf 140202699612319) (lf 3391835)) (node (lf 10404369013426501156891) (lf 117111478853765) (lf 16980484301) (lf 139648178307096)) (node (lf 95119098552453) (lf 1695823) (lf 68726792364093) (lf 138552827412566))) (node (node (lf 110510650499207) (lf 16040452263) (lf 136903761928345) (lf 3473717)) (node (lf 30238650343447) (lf 33539064504349) (lf 13134568226422340206660) (lf 3342691)) (node (lf 8117414157133615939724) (lf 127008023060679) (lf 140203773452463) (lf 139648580960286)) (node (lf 127005338443943) (lf 53331750412305) (lf 3162371) (lf 139653412798566)))) (node (node (node (lf 1335431) (lf 128105521160359) (lf 12544200349672429731908) (lf 3490067)) (node (lf 87420906365063) (lf 3959840787) (lf 53332555767885) (lf 3211591)) (node (lf 100615985488019) (lf 140200551833759) (lf 57731273498665) (lf 3391859)) (node (lf 2214830105) (lf 8560262142083443753096) (lf 2072825) (lf 136351522422836))) (node (node (lf 13221798021) (lf 1417261) (lf 999917878962077846) (lf 3522845)) (node (lf 1543675923) (lf 11437512784544503480342) (lf 53332690001999) (lf 3342673)) (node (lf 119307817394313) (lf 1613893) (lf 15638012073) (lf 3383707)) (node (lf 1368227) (lf 6241755205) (lf 2039929) (lf 16913031292))) (node (node (lf 22541666164743) (lf 4228259887) (lf 66526426865737) (lf 3244331)) (node (lf 117108525670547) (lf 136901614182553) (lf 140202699514015) (lf 3293533)) (node (lf 102815008792731) (lf 1630279) (lf 9298226494919463764140) (lf 125354795368476)) (node (lf 125905424130181) (lf 6375989319) (lf 140203773386943) (lf 876640))) (node (node (lf 92919001325701) (lf 26941189333009) (lf 1117012018828214424) (lf 3408183)) (node (lf 47832447000599) (lf 8389107741) (lf 1062977070777794724) (lf 3506533)) (node (lf 34636696870935) (lf 8486430125394151096454) (lf 130857723298000) (lf 15302156388)) (node (lf 6715398561535624495238) (lf 12396644407632502292496) (lf 3252619) (lf 16913358972)))) (node (node (node (lf 873787397950718084) (lf 8560118009301034123428) (lf 12544200349672429617172) (lf 3277079)) (node (lf 927837190414786694) (lf 29140480991253) (lf 68725718556749) (lf 3408201)) (node (lf 118208171532423) (lf 516157) (lf 66527500738601) (lf 3408249)) (node (lf 6509830169) (lf 745551) (lf 2072805) (lf 116560447045686))) (node (node (lf 2617434119) (lf 7315234853) (lf 122060220711062) (lf 3227941)) (node (lf 1220629) (lf 855785096552431766) (lf 52232909938719) (lf 3473749)) (node (lf 7969822190145161576596) (lf 55530236715013) (lf 876643) (lf 136349106503696)) (node (lf 29139809902597) (lf 7315496973) (lf 8389615707) (lf 136352864600136))) (node (node (lf 40133852209157) (lf 7449468967) (lf 66526963769369) (lf 3522863)) (node (lf 117108525670533) (lf 4228358203) (lf 6510321745) (lf 3318163)) (node (lf 120409073885339) (lf 47833655336967) (lf 13503584176538450182222) (lf 92369580261406)) (node (lf 56628003282983) (lf 14027448519) (lf 140203706269886) (lf 17046683744))) (node (node (lf 110511187435657) (lf 3288670225) (lf 6376087635) (lf 3350935)) (node (lf 47832447049751) (lf 139100905906333) (lf 108203214755541699262988326) (lf 3457383)) (node (lf 86441664369572064459407374) (lf 44535120453641) (lf 130857454665904) (lf 16912769148)) (node (lf 1384489) (lf 114912724066449) (lf 3350935) (lf 1384489)))) (node (node (node (lf 2483101701) (lf 8560118009301034107016) (lf 103367511432038939215151174) (lf 3490073)) (node (lf 44531361882121) (lf 11363464594523139899412) (lf 121510733455517) (lf 3539273)) (node (lf 84628054144109948558278664) (lf 401441) (lf 16712016103) (lf 3539321)) (node (lf 88521223381137) (lf 1679555) (lf 8121147495) (lf 126456051843126))) (node (node (lf 11208302727) (lf 12685025453) (lf 66526426882133) (lf 3309863)) (node (lf 46731190542357) (lf 104465886920854) (lf 105785658228184424664121374) (lf 3408215)) (node (lf 1269787) (lf 97926681079912863791333380) (lf 13429788191944845393964) (lf 116558433779736)) (node (lf 55528894275589) (lf 15906480325) (lf 2072701) (lf 136353669906516))) (node (node (lf 40134926082057) (lf 11879702695) (lf 119311441666201) (lf 3309875)) (node (lf 17044108140563) (lf 12819341499) (lf 106993846205060452603936802) (lf 3440993)) (node (lf 85837127663781805736230924) (lf 98531217785703672605851654) (lf 16040911023) (lf 125354929586206)) (node (lf 56628540203047) (lf 16040845519) (lf 1040481) (lf 138553766936676))) (node (node (lf 15944059559941) (lf 11879686313) (lf 14967087323) (lf 3473729)) (node (lf 84023517546408279781031942) (lf 4228309023) (lf 130857454854342) (lf 3244397)) (node (lf 8191210140627843072142) (lf 99135754527527676485861384) (lf 974899) (lf 11275075624)) (node (lf 10920940892388331929636) (lf 6107603027) (lf 3383707) (lf 10920940892388331929636))))) (node (node (node (node (lf 1204357) (lf 128104447402149) (lf 51132995624981) (lf 3244301)) (node (lf 112711552868493) (lf 3959857203) (lf 68725718605909) (lf 3260741)) (node (lf 100615582834823) (lf 140200551866527) (lf 1908841) (lf 3342703)) (node (lf 2214846481) (lf 8560226109437932765320) (lf 811059) (lf 100067638165556))) (node (node (lf 10000343173) (lf 1433773) (lf 122610110881991) (lf 3391773)) (node (lf 7674638256168252850316) (lf 11437512784544503578662) (lf 1135028616360984732) (lf 3293515)) (node (lf 88520954929289) (lf 811075) (lf 136904835899561) (lf 3342715)) (node (lf 417827) (lf 5436448837) (lf 7986798679) (lf 16643981379))) (node (node (lf 13355901063) (lf 8707709976289488437388) (lf 53332287332425) (lf 3522857)) (node (lf 46732801122309) (lf 101716973658265) (lf 140202699579599) (lf 3178845)) (node (lf 10404369013426366930962) (lf 125907571875973) (lf 16980484269) (lf 98966515908636)) (node (lf 125905692598437) (lf 5436465223) (lf 14020088513050138345532) (lf 139652339056726))) (node (node (lf 92919001325703) (lf 16040583343) (lf 1117012018962530504) (lf 3506485)) (node (lf 47830836387863) (lf 4094074925) (lf 13134568226422340206628) (lf 3375461)) (node (lf 8117414157133615890572) (lf 118210990497927) (lf 16040960233) (lf 12215148598)) (node (lf 100616656707719) (lf 53331750395977) (lf 3187075) (lf 16643981419)))) (node (node (node (lf 1597575) (lf 101716705222793) (lf 12544200349672429731860) (lf 3522835)) (node (lf 96217938927759) (lf 92484965266054652776169490) (lf 68725987057749) (lf 3227975)) (node (lf 118208171532435) (lf 140200551768223) (lf 66527500754985) (lf 3539315)) (node (lf 53328528777241) (lf 647245) (lf 2040037) (lf 138550545711156))) (node (node (lf 1543577607) (lf 4094042157) (lf 122060287959190) (lf 3408159)) (node (lf 1812127763) (lf 93696104730988573316399126) (lf 69825498701911) (lf 3375445)) (node (lf 119309428007049) (lf 46734412161093) (lf 136904835670185) (lf 83572547584016)) (node (lf 1351717) (lf 7315497029) (lf 1693419988264484952) (lf 116561655005256))) (node (node (lf 40133852209159) (lf 7449485359) (lf 48933972287513) (lf 3260715)) (node (lf 86321931657349) (lf 833265998702641304) (lf 1004422578034032798) (lf 3342685)) (node (lf 120407194837147) (lf 47834058006599) (lf 1957999) (lf 136349911810076)) (node (lf 8412526040113556504708) (lf 7449731143) (lf 17114710238) (lf 1925216))) (node (node (lf 110511187370117) (lf 3288719377) (lf 1794139) (lf 3473719)) (node (lf 47830836371475) (lf 68723570810909) (lf 108203214782563847118798918) (lf 3539301)) (node (lf 52228882915351) (lf 8486466157489704943750) (lf 130857723297968) (lf 16643981347)) (node (lf 8486285992611741450374) (lf 14027448521) (lf 3260675) (lf 138555109113976)))) (node (node (node (lf 1089541) (lf 8560081976655523119240) (lf 990910679573102740) (lf 3375385)) (node (lf 927837191354310790) (lf 1387141674136125476) (lf 51132995575837) (lf 3424585)) (node (lf 118209782210711) (lf 516129) (lf 57731139051561) (lf 3449251)) (node (lf 6509830161) (lf 876635) (lf 2072789) (lf 117659958689846))) (node (node (lf 4764917767) (lf 7315365933) (lf 1777753) (lf 3309861)) (node (lf 46730922074131) (lf 104465954168998) (lf 69825364418639) (lf 3490133)) (node (lf 7969822186296669536392) (lf 55531042086981) (lf 1007723) (lf 138548129792016)) (node (lf 55528894308389) (lf 14027432133) (lf 8389615675) (lf 138551887888456))) (node (node (lf 22541666230281) (lf 4228243471) (lf 119311441764553) (lf 3211569)) (node (lf 7822230220957885309074) (lf 8254890043) (lf 6510321697) (lf 3342687)) (node (lf 1286173) (lf 56629748359175) (lf 13503584176538449985582) (lf 98966650126366)) (node (lf 30239321546759) (lf 14966972615) (lf 140203706269886) (lf 126459138850916))) (node (node (lf 110512261177481) (lf 11215841098488869093392) (lf 8255168603) (lf 3375425)) (node (lf 47832446984199) (lf 1564735) (lf 108203214782563847118569510) (lf 3506535)) (node (lf 122608365592719) (lf 99135754527527676485877828) (lf 129757943038128) (lf 98967321215016)) (node (lf 26940786663461) (lf 14027432081) (lf 3416479) (lf 26940786663461)))) (node (node (node (lf 4630585349) (lf 385069) (lf 103366625961301253300994070) (lf 3522841)) (node (lf 82209907429036952849072140) (lf 1387141674136010772) (lf 139103053766813) (lf 3162443)) (node (lf 10330573015638421454868) (lf 1441185969645944864) (lf 15638257865) (lf 3187075)) (node (lf 88521290514584) (lf 1794253) (lf 8121147479) (lf 136351656640566))) (node (node (lf 13355786375) (lf 15906250925) (lf 48934106603545) (lf 3375401)) (node (lf 29138736029701) (lf 101717107974297) (lf 105785658223678075989245982) (lf 3473751)) (node (lf 17044376608787) (lf 117111747322053) (lf 16980484325) (lf 10201333784)) (node (lf 88255274378863047984037892) (lf 13758931085) (lf 68727732019293) (lf 138552693194836))) (node (node (lf 79791760533807327459983364) (lf 12819243183) (lf 136903762043033) (lf 3375413)) (node (lf 30238247673875) (lf 104466222637210) (lf 1876069) (lf 3514795)) (node (lf 121506840682637) (lf 98531217821735768159698950) (lf 17114718415) (lf 126454441230366)) (node (lf 56628540137479) (lf 14966972559) (lf 1024121) (lf 139653278580836))) (node (node (lf 9887797121270329483268) (lf 11879686289) (lf 14967070875) (lf 3522881)) (node (lf 100615582834835) (lf 8523341879) (lf 130857454854310) (lf 3309933)) (node (lf 2214846493) (lf 119311039013063) (lf 1007715) (lf 11275165736)) (node (lf 10920940888539839889416) (lf 5704933395) (lf 3178761) (lf 10920940888539839889416))))) (node (node (node (node (lf 1335429) (lf 101716705222823) (lf 48933972254741) (lf 3326221)) (node (lf 112711552966797) (lf 3557187603) (lf 51133398294557) (lf 3293509)) (node (lf 118207768879239) (lf 105015642808479) (lf 66527500755045) (lf 3482023)) (node (lf 6509830175) (lf 8560262138234951729288) (lf 679987) (lf 12080382004))) (node (node (lf 13221568645) (lf 1532077) (lf 122609976533143) (lf 3440925)) (node (lf 7674638256168252850312) (lf 11437512784544503578646) (lf 1826911) (lf 3342667)) (node (lf 101715631349911) (lf 1614019) (lf 16712016073) (lf 3391869)) (node (lf 811043) (lf 6241787981) (lf 7986798647) (lf 16644595832))) (node (node (lf 13356032135) (lf 1433647) (lf 66526963769429) (lf 3162411)) (node (lf 83418980732527781374738436) (lf 136901614280873) (lf 122609976598687) (lf 3244381)) (node (lf 10404369013426501148690) (lf 7822338331541218279556) (lf 15906480301) (lf 116558702215196)) (node (lf 99517145063557) (lf 6376005711) (lf 139104060407996) (lf 15301640288))) (node (node (lf 110511187370119) (lf 1450033) (lf 977398781112287384) (lf 3522869)) (node (lf 30238247673863) (lf 4094074909) (lf 13134550210374361710628) (lf 3391845)) (node (lf 1302559) (lf 127007083520135) (lf 16040960209) (lf 786467)) (node (lf 127005875314855) (lf 53331750363153) (lf 3195139) (lf 16644923512)))) (node (node (node (lf 1335443) (lf 128105521160329) (lf 12544182333624451366932) (lf 3178773)) (node (lf 113810124972175) (lf 1482805) (lf 53332555767837) (lf 3342663)) (node (lf 118209782145171) (lf 860289795624386718) (lf 57731273269289) (lf 3252619)) (node (lf 6509830173) (lf 745549) (lf 2040021) (lf 139650057355316))) (node (node (lf 2617319431) (lf 3288702989) (lf 118761685827734) (lf 3522847)) (node (lf 82814444134824463330082835) (lf 105015777091751) (lf 53332690001951) (lf 3391829)) (node (lf 6789122479188201341064) (lf 55531042054213) (lf 893035) (lf 86871082516496)) (node (lf 29140078370853) (lf 5167947789) (lf 136904768684216) (lf 117661166649416))) (node (node (lf 40134925950983) (lf 4228243495) (lf 66526426865689) (lf 3309867)) (node (lf 117108525703317) (lf 1116994424494424216) (lf 6510338141) (lf 3162463)) (node (lf 102814874558611) (lf 56630151028807) (lf 69826438291535) (lf 138548935098396)) (node (lf 1368103) (lf 5302181903) (lf 17114710206) (lf 16643981408))) (node (node (lf 110512261111941) (lf 3288703017) (lf 6376104027) (lf 3506487)) (node (lf 47832446984211) (lf 139100906021021) (lf 108203214782563847118798886) (lf 3359079)) (node (lf 52231030431767) (lf 1646665) (lf 1071986469257216176) (lf 16644333688)) (node (lf 8486322021408760414342) (lf 14027448465) (lf 3293443) (lf 139654620758136)))) (node (node (node (lf 872488965) (lf 8560118005452542083208) (lf 1761367) (lf 3408153)) (node (lf 1187857) (lf 1387141674136125460) (lf 68725718556701) (lf 3457353)) (node (lf 118209782145159) (lf 499761) (lf 15638257893) (lf 3473785)) (node (lf 88521357631641) (lf 12175328519692063703106) (lf 2072757) (lf 12214599734))) (node (node (lf 4765048839) (lf 7315234829) (lf 53332287348821) (lf 3211559)) (node (lf 46732801122323) (lf 104465954168982) (lf 52232641437727) (lf 3539285)) (node (lf 7969822190145161576584) (lf 55531042021381) (lf 1941613) (lf 86871619387416)) (node (lf 55528088969221) (lf 14832771277) (lf 8255135803) (lf 117661971955796))) (node (node (lf 40133852274697) (lf 7449600047) (lf 119311441764505) (lf 3244337)) (node (lf 7822230220957885309060) (lf 4228341787) (lf 106389051217826615441096736) (lf 3375457)) (node (lf 51131384569883) (lf 56630687948871) (lf 17114718439) (lf 117658348077086)) (node (lf 56628540153895) (lf 16040714439) (lf 1040509) (lf 15301697636))) (node (node (lf 110512261243017) (lf 11879702697) (lf 6107586587) (lf 3408193)) (node (lf 84022336846697872777953286) (lf 4228341815) (lf 128108608413863) (lf 3539303)) (node (lf 7010483411371519295630) (lf 99135754527523827993837576) (lf 974947) (lf 100066832859176)) (node (lf 22542605918217) (lf 14027399313) (lf 3514795) (lf 22542605918217)))) (node (node (node (lf 2483200005) (lf 483373) (lf 103367511432038939215151126) (lf 3244315)) (node (lf 6493974569610265067656) (lf 1499191) (lf 121510330736797) (lf 3195211)) (node (lf 10330573011789929414664) (lf 565315) (lf 15638257833) (lf 3219847)) (node (lf 88521290514576) (lf 1794255) (lf 8121147447) (lf 138550679928886))) (node (node (lf 11208351879) (lf 12684992677) (lf 53332287348809) (lf 3408169)) (node (lf 46730922074117) (lf 101717107875993) (lf 140202699612375) (lf 3490135)) (node (lf 32437673631771) (lf 125907840344261) (lf 15906676941) (lf 136349643374616)) (node (lf 88255274414894044026257412) (lf 15906480269) (lf 8389501021) (lf 14362083414))) (node (node (lf 79791760605864921497911300) (lf 12819226791) (lf 136903762026697) (lf 3391797)) (node (lf 47830433718291) (lf 1548349) (lf 55531981545509) (lf 3539297)) (node (lf 6936696433977169445004) (lf 118211393167559) (lf 17114718383) (lf 136350046027806)) (node (lf 88858040197222780681601030) (lf 1712209) (lf 1024097) (lf 136354877866086))) (node (node (lf 9887797121271134789636) (lf 11879653521) (lf 122060556427418) (lf 3547567)) (node (lf 118207768879251) (lf 69823216672815) (lf 127558852591782) (lf 3342701)) (node (lf 18144022437905) (lf 119310502125705) (lf 1007699) (lf 136350717116456)) (node (lf 10920940892388331929608) (lf 5839151123) (lf 3227913) (lf 10920940892388331929608))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x106a2dcc5350b71 0x106a21fc351087e 0x1ee23f9c3570956 0x1efa220c7b70882) (w 0x110622084470876 0x1b9a223c3f9083d 0x15e420e46e78e52 0x17ec35c841d8846)) (q (w 0x110c20e44238c2a 0x30414b47b7895e 0x131421447f58506 0x1fe639586b88fef) (w 0x1cac33447fb8d22 0xa9c3ffc6150ffb 0x304400c283023a 0x1c9e39487269007))) (q (q (w 0xc242e782630575 0x171c17782f30452 0xbfc0e882a4900b 0x18c432581bd0446) (w 0x178c2f485e50bd6 0x47217fc5a30002 0x1852318c0eb087a 0x161c20f48078ff2)) (q (w 0xa0c15348098af6 0x10b2406c0f31017 0x3cc210480f8206 0x20461fc85a90872) (w 0x1e323dbc0e50f6d 0x165c3f648138b16 0x136427648158b22 0x1f3c23187b0902f)))) (q (q (q (w 0x1ca431248198e7a 0x1ae439586ac8c4b 0x198438a86269037 0x207e3948676903b) (w 0x1622410c81b081d 0x16ba384c5fb0e12 0x1c5433048238a5a 0x1ec422d87be8cc3)) (q (w 0x1dec41187ce904b 0x1c1c35e48278f62 0x1ff432e48298de6 0x20b62c184e69057) (w 0x1aba417c30b056d 0x207414d48318e52 0x207c32f481d82b6 0xd8c217481f863a))) (q (q (w 0x189c38a86b09067 0x20d60ad84110d63 0x10c626483650861 0x3da41bc5070f8d) (w 0x65c0bb40f78c22 0x19e4330829c82ef 0x149c2d74679863a 0x95412882a49073)) (q (w 0x20ee19e841484ab 0xa6241ec6690549 0x1644409483f8506 0x14f629e85c69027) (w 0x1eea2fbc5f70c51 0x21062c586298b2a 0xe5c32786d30d49 0x162c3c548438446))))) (q (q (q (q (w 0x79415c48458b2e 0x211e1b2801283cb 0x194611185f30ca1 0x212632f87290e25) (w 0x1fba425c58509cd 0x1324407484d8b42 0xe1c1da8388901f 0x213e11c8228876b)) (q (w 0x4a428c7290cbd 0x1e723d3c76f0f4e 0x171a429c2bf0596 0x199242ac4a10a86) (w 0x216635a88578dba 0x2176207885b8532 0x118c3e0485f8506 0x11743d7486188b6))) (q (q (w 0x1aca3d7c8610f66 0x103c430c6e90e0e 0xd94217486389ce 0x127c065841490cb) (w 0xc0c11440cb867a 0xa6c2c38410867b 0x1ad636e86b48537 0x1d62423c329108d)) (q (w 0x14dc2e34867832e 0x21ae418871290d3 0x1b94436c72b0ddd 0x19e6173867890df) (w 0x88a438c587081d 0xb2c3e7464f8c9e 0x54423f48738ef6 0x151413d857490eb)))) (q (q (q (w 0xa9c2fa866a90ef 0x167c41f82830cbe 0x6ac15c876490f3 0x86c120856c8ecb) (w 0x127c41d42418a56 0x162c2ef87c29077 0x11143de487b86c6 0x11143c9487d8f6a)) (q (w 0x111439d487f8f22 0x177c43e47398e72 0x1cee43d858b0b1e 0x162c43dc5df0f79) (w 0x197c394863e9103 0x33409c488383f6 0x1cec21b8880910b 0x161c14b473b8b1e))) (q (q (w 0x1cde0c38736910f 0x17a234ac7150d29 0x432587158e1e 0x438a86a09113) (w 0xa0c14a4715872e 0x223638786a09117 0x1684447c4ad0835 0x53424e847e9123)) (q (w 0x225614182a49127 0xbcc11445a38b46 0x6d4273489785de 0x17c62f985f09133) (w 0x19bc2f9c6dd0d7d 0x22760da81fa9137 0x10322d1c2fd0b45 0x139a44fc48f0186)))))) (q (q (q (q (q (w 0x1d02450c1b50a2a 0x22962c588a38bbe 0x106a453c2e90fe9 0xba414b48a98b52) (w 0x22a61fc88a89157 0x15b41e985470741 0x15aa456c3290ae6 0x173211ec573047a)) (q (w 0x2032212c5af084a 0x81c0f5480d8b52 0x226c15448af84b6 0x3ac141841d1163) (w 0x22d636e86989167 0x102a30ec5f90c39 0x17a400048b7865e 0x17ec41e45e98bd6))) (q (q (w 0x20f630b81228bd7 0xa6445cc5870819 0x15aa45dc65f0d5e 0xee42a548bd87be) (w 0x5e245fc56d0ae6 0xcbc3c848c18296 0x17e432248c38f32 0x19c62fc86708c8b)) (q (w 0x20fa0b1c14b02c5 0x17e433348c58182 0x199e44482228bf3 0xe5a325c64b0445) (w 0x53423f46a18d42 0x12409148898986 0xc3c26185cc918f 0x81c45f8227115a)))) (q (q (q (w 0x173c12f82af03d6 0x162c3f587f1084a 0x13e427b80470356 0x197c3948616840f) (w 0x81e2c68206844f 0x81a456c6e70d25 0xa62103c5df0bb6 0x197e32f86af10e2)) (q (w 0xa62464c6e70c7d 0x1c1c34b48cb8182 0x185a466c6190d2f 0x178c00048cf9062) (w 0x6d43ed48d18bca 0x1972469c58d1026 0x3ac46284210ff2 0x190246ac3f90b52))) (q (q (w 0x186630c86418e0e 0x223c25385d50fe1 0x1cec27c834b0836 0x16842e787f08bab) (w 0x152c1df8162911f 0xfdc11e856b0452 0x1794340833b09ba 0x1cd43b081990bc6)) (q (w 0xb7c3a780010f6a 0x12c02a80df01ca 0x1204245801d00b6 0x48c08e829d113e) (w 0x197435688bb0cbe 0x1aec2fd85f50c2a 0x64c44785d50d72 0x79c0f482af0f02))))) (q (q (q (q (w 0x6ac1a588d50f3e 0x1fac39d84f909ee 0x3041fc87a90ee2 0x18c4403842082c7) (w 0x7a61fc85a901d6 0x1fc4185888f0ba9 0x13e43db87611122 0x64c0f4879f07f2)) (q (w 0xefe1a5873b0182 0xa0c2a5c8b10841 0x1fc22eac5a901d6 0x1d8418585e38bb6) (w 0x47406c80e5056e 0x1ae42fd86150326 0x234c0b183bf0182 0x17543cf81e70f02))) (q (q (w 0xd2c3e183f91026 0x81c452873b039e 0x81e2fc88ca82c7 0xefe20688cf0239) (w 0x22ba0b1c5df02c5 0xfe444845d58356 0xaac2bd82a28bcb 0x58e2c581628547)) (q (w 0x1e7a155c5a91165 0x2f409145f58bbe 0x6d428a81fc8cbf 0x17ec33482a88f6f) (w 0x162c0b1887a8bf7 0x19a604080a482c7 0x215e30d8857052d 0x58a447c27d0149)))) (q (q (q (w 0x1cac34841638b1e 0x13a429b856a915f 0x179435c872b0dca 0x1fc4469832f0a2a) (w 0x1f0c3da87810fb6 0x162c2c685cd0f7a 0x11741b483d507a6 0x11c194834b0b5e)) (q (w 0x79c39d84f909ee 0x16ba459c1630586 0x58c16188bb88c6 0x22ce2c788b309ee) (w 0x152a465c72b0c79 0x19bc2d1454b8b52 0x168e2f286bf0dba 0x7ac23182cb0b5d))) (q (q (w 0x173c1ea825f06d2 0x1f0c2d187f10b9a 0xca41a581ab039e 0x1cec27c84f7008e) (w 0x22cc3cf881302c6 0x168e2c5858f0f7a 0x17540f58225117d 0x168c22e85af0596)) (q (w 0x13e427b80470356 0x16343f588b302c6 0xbec44a41638b16 0xab444d84208b47) (w 0x177c0b142ad8b52 0x17341ea836882c7 0xca42d7842508c6 0xb0c16581ea8bab))))))) (q (q (q (q (q (q (w 0x1f4c2e7825f0baa 0xa5a2eac0470356 0x10f415545e59056 0x1e5c3df87870f72) (w 0x1734253858f0e7a 0x58c2c8834b039e 0x11343d8473b89f2 0x20ae2c7873d0f72)) (q (w 0x30415187ff0239 0x1e1c3dc80e30302 0x173426487590f2e 0x173c17a858f039e) (w 0x1cec1b1882b0e7a 0x1cee0b184f90b22 0x13e439d82af0b9d 0xc0c11e8228855f))) (q (q (w 0x8f63e6825f0356 0x1e1c11e82ab0f2d 0xdbc1be88190f7e 0x173425383d506d2) (w 0x10942c884350b9e 0x16ac0e782af0b5e 0x13dc02383290696 0x17543e9816309f2)) (q (w 0x8f60b184f909ee 0xada155c72b0dc9 0x1392157c2c30202 0x15b2212c2990b0a) (w 0x2521dcc5730772 0x10f40f4409584c2 0x98602d81fe83d3 0x103227bc4970819)))) (q (q (q (w 0x1bd22eac4471036 0x46a34cc6990dba 0x1bc208dc379119a 0x11c15c472b8e52) (w 0x1544421473b808a 0x160c279454f8a9e 0x1ffe3fd83768aa3 0x161436e86f509e5)) (q (w 0x125c14d46bf8d7e 0xab214dc0c305da 0x1afe2d284210d7e 0x1bca37ac86109c5) (w 0x1cac35746f38e0e 0x1cae46586ee8d5f 0x1f0c3f884b90ec1 0x1acc331829a9057))) (q (q (w 0x73c06c82b88537 0x1ba638386e890c3 0x9609b80250265 0x1082383c34b09fd) (w 0x1fe438848b38aa2 0x21ae435840c917f 0x108427382ab0d71 0xaae26c8351065e)) (q (w 0x13fa35cc25d109d 0x17c4000484f807a 0xcf6184833c8be3 0xc242e782630569) (w 0xadc12f82b89197 0x235626c84ee919b 0xada33ec67f0cf9 0x136427948d7867a))))) (q (q (q (q (w 0x236e2d2835111b3 0xcbc37788af06ed 0x10e422346ef91b6 0x10ec1fc84f6915f) (w 0x237e06184f691bb 0x18ba2eac3f90ba9 0x1674426462f8cfe 0x238617a85d0909b)) (q (w 0xcec1cb888d0d05 0x8a418285d0911b 0x1ed419787da91c7 0xfe01f809491cb) (w 0xdb204ac1ab03dd 0xca41b541ef8652 0xda6194836886d7 0xd1a1a4c3270691))) (q (q (w 0x6ac0f54327864e 0x7c60d581f083d7 0x7320d5c1ab03d9 0x162c46941cd8352) (w 0x6a60d486b883db 0x77a1a3c52f0a75 0x68c0f041df8346 0x6960d2828c8347)) (q (w 0xd720f0c31f0675 0xc841ad428d8642 0xd6e29885548677 0x154a19cc31f0671) (w 0x14cc26d435d8a62 0x6f60d081bc86db 0x10c20dfc1a1037d 0x142446d44318226)))) (q (q (q (w 0x10fe2d2843e89b7 0x90229dc5a50fe5 0x14c42a7424184f6 0xaae2d282aa8a9f) (w 0x20d0c1a105fd 0x179c00042ff8bde 0x62f680008aa7 0x2ba2aac60b015d)) (q (w 0x191c11140af8c1a 0x17b632482228bcf 0x962111c64d0445 0x19640d242598ca6) (w 0x69632d81a48bdf 0xe5a305c69d072d 0x1a8c1cb460d8d3e 0x192635283968c8f))) (q (q (w 0x11e21cbc6a7072d 0x1b8c1b644798d86 0xdb6370836c8c9b 0x1622329c70b0b11) (w 0x1c842dc45898e1a 0x196e39285b88cb3 0x11e22dcc7230b71 0x1ca432944798e52)) (q (w 0x186e36e861a8ca7 0x18aa2aac6dd0aa9 0x19fc304462b8cfe 0x2be33f80ae8c13) (w 0x1a2212cc67f04b1 0x1c74367467f8e3a 0x179e38e85e68d13 0x154a305c71d0c15)))))) (q (q (q (q (q (w 0x1c7c2f645538e3e 0x183638f860c8bdb 0x18ca2ffc70f0bfd 0x1c3c31c46338e1e) (w 0x1a0e38786828c73 0x1a12346c70f0d19 0x1c0400046858e02 0x88e38082228003)) (q (w 0x1a1a323c7010c8d 0x1b4c36546878da6 0xbfe36982fe8d3b 0x188a324c6d30c91) (w 0x19cc30046238ce6 0x181e33986068c03 0x4a194c3290025 0x1eac009439b8736))) (q (q (w 0x4e3d180128ce7 0xe82008c0110741 0x341d040098012 0xe860d3864c801b) (w 0x19ca0d3c1a706d9 0x1da4009436d8ee6 0xaae28482aa8027 0x13a2212c1b50849)) (q (w 0x212c14a464d836a 0xa143334673836a 0x1b9c339469f850e 0x443d3467390a2) (w 0x1a8e3f38009001a 0x1a9608280fd0f4d 0x1a9e17d80f3054d 0xa9a35cc1e709fd)))) (q (q (q (w 0xeb442146c38ce2 0x1394273852f0462 0x1744132830e8d97 0xd4c2f4430f8b9a) (w 0x1b3e20f841d07fe 0x1b4e2ce843b088d 0x85c15a83030351 0x1b760f3851f0432)) (q (w 0xbec14185e51019 0x155c0f384fc8dc3 0x1c0622487ba8dc7 0x1c52385c6810671) (w 0x104a386c3fd07f6 0x1c76091870f919e 0x21444188871052d 0x74c0ec86668e3f))) (q (q (w 0x1c8606e85e883a7 0x1732391c1d711a9 0x224a392c54d094e 0x430947298982) (w 0xa2415340fb81f6 0x102a3b9c0dd0c27 0x13242e847a38906 0x1fce24088688f57)) (q (w 0x472425c4df0ca5 0x1a8a434c0b501b6 0x75c2794893897e 0x1fde1af87f691a7) (w 0x1c8246dc1d50551 0x44c432472181ce 0x2196263842a8227 0x239e191831f0815))))) (q (q (q (q (w 0x14bc30586f9068d 0x1aa2475c23111d3 0xd8c21446a98c16 0x23be118834691db) (w 0x1742478c5570b99 0x14cc27248f38616 0x23de01a84f291eb 0x936126824911a9)) (q (w 0x23e602880bf0245 0x16b427286e90e2d 0x1c3238bc59b09b2 0x239c2068413066a) (w 0x23ee1e884ec91cf 0x1c6a47bc03311ed 0xc2c3d548fd8c3a 0x1fc4264876091ff))) (q (q (w 0x240e26c84e29203 0x24161d583b109d1 0x14bc47786510dfd 0xec61d884e2920f) (w 0x24262cd84d911ed 0xde246cc59b11b1 0x14bc47a490b80b6 0x24362cd88d491eb)) (q (w 0x186609186190401 0xaea280c5570a01 0x181c355490f822a 0x181e1d4807d07d2) (w 0xca2488c1cf0575 0x1a3435049138022 0x9a4137864e8d1b 0x245e2ab84fa922b)))) (q (q (q (w 0x24661b28117085d 0x102a48dc33d0ba1 0x1274351491d87f6 0x176c3f7491f8942) (w 0x248e2ef88149243 0x169c39149258bc2 0x1cae39581fe924f 0x142c39183cd09e5)) (q (w 0x1c8e0eb85a709b2 0x24a61f683f10d45 0x1f6a495c5df0f69 0x19c437b492d8bbe) (w 0x1e8e1fd87a2925f 0x13ca2f5c5eb0c79 0x13642d381d70e56 0x454417472b8a16))) (q (q (w 0x24ce0d582b89263 0x138a49ac48d0f3d 0xd9448949378dce 0x169c469491386be) (w 0x24e61a0838a91a7 0x177c1b6493b87e6 0x1a6034893a927b 0x9e1c480270701)) (q (w 0x23613c808d0149 0x157c052c30d0b9d 0x24ee045809e84f3 0xa9a49fc34f11f5) (w 0x102a4a0c0e305f6 0xa924a1c6eb0d6a 0x25162d382f903b6 0x13b24a3c1dd0551)))))))) (q (q (q (q (q (q (q (w 0x15ba4a4c3c9078a 0x12fc214456f8aae 0x155c28e84fa9297 0x1b8e28f86e2929b) (w 0x13f24a7c2fb0545 0x8f62e484fb047a 0x1141ea842706d1 0x12941ce84a292a3)) (q (w 0x128e2c58780873b 0x34603680d10271 0x104209cc5d90f05 0xec42744118d6a) (w 0x213e29f8574894b 0x6aa4a9c1090859 0x98e023826309f2 0x10ba251c5df0945))) (q (q (w 0x15e420644f98212 0x1784251877e8af3 0x1a040f044a38ef6 0x154421f468191a2) (w 0x13ec0b184fc8aa3 0x255e2d2844692ab 0x17c24acc23311d1 0xe5c36780df01d2)) (q (w 0x163c23346cf8d42 0xcbc43144678b5e 0x103a4adc4d90a12 0xcbc209495d8dea) (w 0x10324b0c44512bf 0x1082239c46f08e6 0xa0c14b496381d6 0x1c3e387811c92cb)))) (q (q (q (w 0x472442c06b1109 0x123c20949678326 0x216414b49698176 0x25b62af85d292d7) (w 0x34e06983430829 0xd0e2b0836109f5 0x1e821b0c457101d 0x30c14b44158bc2)) (q (w 0x157426585d288af 0x181e04d860692df 0x1bb2361c6c30d81 0x201c08e49718bf2) (w 0x10b41ea842e92e7 0x25ce4b9842092eb 0x25de384865d052d 0x1e824b4c44912d1))) (q (q (w 0x11421649798bbe 0x10c21740458852 0x146c2ab823c8087 0x10a62ab85ce847b) (w 0x16b24bdc25d0ae1 0x25ac207497d8876 0x25fe29485ae92d7 0x25e62c589790f51)) (q (w 0x10564bc84150f49 0xae24bcc3ed0ae5 0x79c10b498183ce 0x261614986529307) (w 0x8024c3c4631045 0xf427c498984e6 0x262e18582ba89f3 0x173a4c6c0c10c61))))) (q (q (q (q (w 0x2ac333498f867a 0xa944a282a905ee 0x156c13b856c9323 0xdda4c9c5c7112e) (w 0x265626d835103ee 0x13b4279825303bd 0x265e160882284a7 0x1cbe0ca81870e5d)) (q (w 0x17c239bc1930e6d 0xa5a4ccc0b7018a 0x146435c469f8d3e 0x3d446d81bc8a33) (w 0x193c32582ff0c66 0xaa401b8420837b 0x1c6c38886710ff2 0xf1419d463381ea))) (q (q (w 0x19bc2f988ae91b7 0x22be2d4880d01e6 0x16b24cdc6490b71 0xaaa47ec11d11fa) (w 0x177c3b342ab87f2 0x267e19784e6933b 0xda24d0c2f50f55 0x4ba1b4c4fd07ae)) (q (w 0x25e24d1c10500ca 0x17843b349798aba 0x4bc03b84648ecf 0x1d9c3b649a58266) (w 0x1d9e4ce87710b16 0x1fca3b6c34b1121 0x3fc419477185be 0x15142ab898e9067)))) (q (q (q (w 0x26762a285c69123 0xe820d3c325034d 0x116c4194325864a 0x20ce28388d88743) (w 0x242246cc5071219 0x16744be49098a0e 0x25f615f89a2921b 0x1c5a353c5a90d4d)) (q (w 0x16a44b147178a0e 0xaae21c82aa92c7 0x264a319c5a90c65 0x1406b49938a3e) (w 0x142c493400581aa 0x120c245839681ab 0x226626c889881af 0x106a493c985081d))) (q (q (w 0x1aec1a884ed0e4a 0x23dc33347258de2 0xa5412582d30156 0x225415481fb0532) (w 0xa0c33886450bf2 0x92e3b381d70b4e 0x92c0fd822d0529 0x75c14186450bf2)) (q (w 0x95c2f581fa845b 0x75c2d3850b049a 0x2ac17f424b81aa 0x139c154802111ee) (w 0x214437387fd0532 0x1054141863f0c7a 0x142c0da85a709b2 0xa62055c76703ae)))))) (q (q (q (q (q (w 0xa0c2fc822d0032 0xff42c4422d882a 0x23bc17f83390b66 0x1b2c00e8371075a) (w 0x8b437684e709ca 0x2ac0fe81fb0062 0x193c2f386870df2 0x142c2798723082a)) (q (w 0x92c26c85a703ae 0x35429881b50506 0x10042c440ab8ece 0x1c342c4424b8b6e) (w 0x23a434185b50672 0xb4e3b383ad0d42 0x162446883fb0e15 0x2ac16985b70496))) (q (q (w 0x13941b883ad0462 0x105411686ed09ce 0x7ec06a85310e46 0x142c27981fd0062) (w 0x1d9c26c85a703ae 0x8b619287088157 0x1a02125c1bb0531 0x265427342d38ece)) (q (w 0x1acc43686970dd2 0x10e41fc88b70d5a 0x266406b433989b2 0xfee3b388b7081e) (w 0x100614c897109cd 0x16d608e8807088d 0x17ae2ce85a50fbd 0x13b626c835109d9)))) (q (q (q (w 0x1c5231ec0eb023d 0x255c20d80df06ae 0x1b4425d46678ece 0xd4421046818c1a) (w 0xa2415446838b4a 0x22fc486468781de 0x12bc3e246d38da6 0x12b43b144b18962)) (q (w 0x1e52258c4b10eae 0x1f02385c59d0b3e 0x1c2e385879d0b52 0x139c2718233068d) (w 0x1b9c21242338b06 0x1c6c38985f90e2b 0x1d5e22780c10b5a 0xcea086c10d0859))) (q (q (w 0x1d9c2a747638d1e 0x74e3b381d28a9f 0x2342365c7670d95 0x1d9c00047958ece) (w 0x154e3b385528003 0x17c2386c7670e19 0x1d9c2f445f18ece 0xbfe3b382fe8bd3)) (q (w 0x1942327c7670c9d 0x1d9c32546518ece 0x179e3b385e68c97 0x88a2f6c7670bd9) (w 0x1d9c47342238ece 0x3ee3b380fa8f8b 0x2452403c7671085 0x1d9c48348438ece))))) (q (q (q (q (w 0x1c863b38720917f 0x2642367c7670d9d 0x1d9c34f48d18ece 0x239e3b389988d3f) (w 0x193a0dec7670379 0xeb41a3476785fe 0x6d426c889909ca 0x17f63ca85fc875b)) (q (w 0x16343ed490780be 0x192c31c81de922b 0x1f14238899a83bf 0x4da31cc8310ca6) (w 0x221435287a700ca 0x16a407585b48f8b 0x240068012910b 0x15aa4c2c7cd0022))) (q (q (w 0xe5a4c8c54307e2 0xbdc42149958be2 0xf841a683749333 0x268e087842c9337) (w 0x16b24d3c1b50531 0xaf446649a98b3e 0x26ae21e8446919b 0xd441a988e70649)) (q (w 0x3de2a980f6935b 0x26be0c080e50b69 0x26c625584a90d41 0xa9a22bc2e708ad) (w 0x26ce14185a901d6 0x8024dac5851141 0x42415c49b7836a 0x26ee0eb88949373)))) (q (q (q (w 0x258a3b1c5f10ec5 0x4ba4dec2a90b0e 0x3bc20f49bf819a 0x270e08481369383) (w 0x4c406680c90651 0x17843e643298336 0x271e17c8806938b 0x1f9c2c585df0fd5)) (q (w 0x74a3e6c7cd138a 0x22623f3c285050e 0xd442a847eb865e 0x1762fe805c8aa3) (w 0x17f61ac80f51165 0x10a459c1030855 0x21b42a84043808e 0x143c19c40478ff2))) (q (q (w 0x154617f863a8673 0x18ee27188ad06e9 0xdaa456c1b50529 0xcbc38f40418082) (w 0xbfc42149c58182 0xfae35483ea9393 0x2d606f80b5023d 0x1aa60db833709cd)) (q (w 0x272e0ec83591065 0x19524e6c67d0639 0x9d4029804d0aa6 0x192c0ea85e8939f) (w 0x37c07485f093a3 0xc401789bc93a7 0xb5c0a149bd81d6 0x26fe03589be85af))))))) (q (q (q (q (q (q (w 0x17f24eac465026d 0x95c27745fd83ba 0x24440fd4257849e 0xcbc41644ef8c8a) (w 0xbd40e78894905b 0x275e06285e89223 0x276602580e9023d 0xcec018803703fd)) (q (w 0x60407288fc83ff 0xb4c20549db8b3a 0x17c41ac842093bb 0xec420549df93a6) (w 0x165c3e843b1866a 0x1c224f1c5dd13c3 0x17be29a82210bde 0x235441983cd06b5))) (q (q (w 0x1c14477871703ea 0x277c2ec824d0dfe 0x11c438441f58b3a 0x23d40fb88d4879b) (w 0xd5c47d48ef8a62 0x6c42a746678cce 0x17a0d8c8d503f6 0x23ac38b454f8322)) (q (w 0x10840fc84730796 0x7d406f80b51356 0x1fe438d861d0b3a 0xeac18f871110da) (w 0xfe42078337081a 0x10ec48687131062 0x17bc33386a083eb 0x1fe41fc80010bd2)))) (q (q (q (w 0xa2c384466790da 0xf2c38b86cb0b7a 0x2d44d5842103f2 0x7d4242866701be) (w 0x18742ce84d91396 0x21b43fc86e70e36 0x10341d5831f0e22 0x20c41fc840f066e)) (q (w 0x9a421d890d0e26 0x191c3648498816b 0x11cc366849883eb 0x1fe4210841b13a6) (w 0x103c1d5831f0e22 0x1c4c41883f9081a 0x199e1c984988517 0x7fe34786cd03fe))) (q (q (w 0x88447a81f70361 0x1a24305833b0976 0x12620d8c3cb0cfe 0x16740d886c50bba) (w 0x21b4373871b0c8a 0xeac18f89db0e22 0xfe4207832f081a 0x1c4c41884730bc2)) (q (w 0x6c6025843b121a 0x7e419d88f50d19 0xc7c37381b1016a 0x103c197840d0756) (w 0x1c4c418847307f2 0x12c1e5843b121a 0x6c62f089e2816b 0x102a0fcc5330bdd))))) (q (q (q (q (w 0x17c406b8397066a 0x1a1c29889948443 0x183206ac1d701aa 0x1a1c34581f711ea) (w 0x26f406a87630676 0x11cc1d5832f066e 0x19c4206840f0c7a 0x1b9c418871b0c3a)) (q (w 0xf2c20a886d0e26 0x26ac21d83f912c6 0x243438887f901d6 0x9240d140d58b3a) (w 0x182a19dc1fd0402 0x126414586c50796 0x103420783ab08e6 0x14c6389883107f2))) (q (q (w 0x274c2f8804b023d 0x183601b81fc8bdf 0x6240bf82d70aa9 0x17c402f87730512) (w 0x26f41cb86230c02 0x11cc1d5832f066e 0x103420786310c7a 0x10ec1fc89630796)) (q (w 0x6262ce80eb1356 0x1c240df821f0349 0x18dc31a84710676 0xc9402d834d0d9e) (w 0x274c169855305fe 0xc8407480df01d6 0x6961d587f90836 0x8c47c831b0401)))) (q (q (q (w 0x7e40d241bf803a 0x3a406f80eb0002 0x6963fc841b0642 0x37c0d2835105a5) (w 0x1fe420d832101d2 0xf1c1cb41a58756 0x416981f91216 0x37c075831f13a6)) (q (w 0xc6c47c41f98832 0xc6e2dc87088513 0x18d600e837105a5 0xf2c00e83711119) (w 0x11cc31ec421023e 0x103420783ab1356 0xb941d6467f87f2 0x1e3a344c1b5053a))) (q (q (w 0x1e14345c755105e 0xe4c3b185d90d12 0xa72344c3210932 0x1a363ab81b50b86) (w 0x17e419785dd0d11 0x3a407580d90dce 0x103420783ab01ca 0x1bfc36687131062)) (q (w 0x167420d83210bde 0x37c38887f907f2 0x243438d861d0da6 0x1e7a365c1550876) (w 0x73c15c87990b26 0x1c24142884304c2 0x36424c839508e2 0x18740aa85ef0d9a)))))) (q (q (q (q (q (w 0xb4c1a882ff034e 0x106c19080e901be 0x69407583ab0ff2 0x1c4c418840f081a) (w 0x2434388871b0c8a 0x16741fc843b0da6 0xe5a0aac6cb0bba 0x1c4c373876311de)) (q (w 0x696190871110da 0x9860da82e70539 0x1b9c2fc86890f0e 0xeac07280eb01b2) (w 0x1bfc36680e9081a 0x167420d83210bde 0x1b4c06f87110ff2 0x103c197871b0c3a))) (q (q (w 0x2434389883107f2 0x1a343a245ef8876 0x17e42ce85ef11ba 0xfe421d840d0e36) (w 0x55448687131062 0x48c0c587488bdf 0x18740aa85ef0c6a 0x1b4c07480df0e36)) (q (w 0x1fe42ce841b0642 0x103420783ab0e22 0x1c4c41883f90876 0xfe420781bf121a) (w 0x1c6c322861d0876 0x3a648687131062 0x3a40aac0c10f0d 0x16ac08c81b1059e)))) (q (q (q (w 0x6fe1ca849881d3 0xa7429782e70a61 0x17e42ce8757036a 0x10ec207831f0e36) (w 0x2434389883107f2 0x7e431e43958f0e 0xc7c4ec87f90f12 0x16c0c5812283f3)) (q (w 0x37c20c82d30516 0xc7c38d861d13b2 0xfe4206840f0756 0x1c2202dc7131062) (w 0x18d429a8533050e 0xa2e210811f0cfe 0x16741ca81f900b6 0x1c6445a87110ff2))) (q (q (w 0x11cc38d861d13b2 0x103420783ab063e 0x1c4c41883f90876 0x12d4345405b921a) (w 0x1e2406c89d3072e 0x108405a811e872b 0x3543c289db072a 0x17e430e859d0d1a)) (q (w 0x11cc38887f90e36 0x103420783ab063e 0x16c46e83f90876 0x1c4c41880e9059e) (w 0x16ac08c81b1121a 0xf1c3e5839680b7 0x10644e982d31216 0xa2c18f89d901be))))) (q (q (q (q (w 0x11cc4ec87f903f2 0x103420783ab063e 0x10ec2ce805b07f2 0x1c4c418871b0c3a) (w 0x243438c88b50e22 0x55202dc0e90362 0xa2202dc05b0362 0x103c01182010c3a)) (q (w 0x1c4c41883f9017e 0x243438d86450876 0x1462f0805b00a2 0x16e17281b90539) (w 0x364167882f0271 0x3943a980eb0eee 0x16ac08c81b10da6 0xc42a740b580a2))) (q (q (w 0x274c210811f11fa 0x20ba05fc59d0c02 0x12d4210878301b2 0x1ddc05f83970796) (w 0x167419b8189065e 0x1c6c30e86710e32 0x1df43bc87110ff2 0xfe4206840f0756)) (q (w 0x1c4c41880b508e6 0x276c3a982cf121a 0x3042d581190876 0x2fe02881b10eea) (w 0xa740c582e90931 0x1b1400e80230cbe 0x12d41cb860b13a6 0x3ac3bb882f0f06)))) (q (q (q (w 0x1d4c05f867f01b2 0x18742ce82cf13b6 0x1c443fc871b0bf2 0x103c1d5877d0ef2) (w 0x2d423983f9081a 0x20c402887750182 0x4640d8890d0e26 0x1462f0843b0b56)) (q (w 0xc7205ac9e10f0d 0x177405a40bf9086 0x37e15e82b881ab 0x3a6198834d1329) (w 0x1f5c2c985dd0fd1 0x62616a87088273 0x1c220fcc5e101a9 0x1402144c5350a66))) (q (q (w 0x9ac325428b8a3a 0x6bc172829c84d7 0x8d611a8346857b 0xe560da8425053a) (w 0x102c32687710ce5 0xdc41a8833a896b 0xa0c0d781a08677 0x164c46141a1836a)) (q (w 0x1f5444888048a63 0x1f343ee876b0e96 0x14c629885930a67 0x1f8429ac517122d) (w 0x121429887f10fb6 0xdbc1a880e9090e 0xeac24081b505a6 0xe5416944878696))))))))) (q (q (q (q (q (q (q (q (w 0x121c14e833b0b82 0x17c42a986ff0c6e 0x17e432280d9082a 0x103c1d586e70e36) (w 0xd43898831081a 0x243438887f90836 0x1b4c1fc859d0876 0x1f4429e87c68677)) (q (w 0xa5c0da82df0b82 0xe5624082870532 0x7414e83170401 0x103c1ca833b0366) (w 0x10ec3898831081a 0x1c6c32285f907f2 0x109409c433b921a 0x1c6c2fc833b0a5e))) (q (q (w 0x4e648687130dce 0x182c342834d03c1 0xeac24c86c50d92 0xd4432481a683c3) (w 0x192418d433b869a 0x7e218dc34d0676 0x1e6209cc5d90272 0x1f1a1cac5930a66)) (q (w 0x14be3e884878b26 0x1402298c5dd036a 0x1fc43ed87e10a2e 0x210c0fd81cf072a) (w 0x196a1cac5dd050a 0xa5438482e108e2 0x16741a889ad072a 0x191438880c307f2)))) (q (q (q (w 0xd2c486871b0bf2 0x2dc06282ff11ce 0x1e7a1cac5dd0902 0xc7417a848709de) (w 0x210c100805d030a 0x191433e82850522 0x13be2ee841505fe 0x74c3b1838d03fd)) (q (w 0xc5c17282e103f6 0x30c1ca84ef052a 0x17e432280b7018a 0x1054473890d0e36) (w 0x8d433941ff8bba 0x14c40ff890509d2 0x243438986e701b2 0x1bfc05b80c501ee))) (q (q (w 0x102420a803511ce 0xe440df41ff8bba 0x1b3406185dd03fe 0x6fe20a803511ce) (w 0x7fe24984850d41 0x14ba11ac27104d5 0x5ac23c426b8bba 0x6141ab831d034a)) (q (w 0x7ec10e805d0346 0x139442183470402 0x16042c282850522 0x3dc38d86450cfa) (w 0x154c31b86ff05fe 0x6d447a8415006a 0x27207bc7130dce 0x192c02e88db04a2))))) (q (q (q (q (w 0x8040fd83ad00fe 0xc5c18c82e505c2 0xcd447a80f7052a 0x177413581b5065e) (w 0x18242fc86450186 0x1bfc34786e70e36 0xd42f4860511ce 0x102c20a80c5016e)) (q (w 0x1c443fc841b037e 0x1c4c41886d30b3a 0x1fe21d83f9121a 0x8d4124805d03f9) (w 0x17620a85e90c96 0x4e42ec805100fd 0xe34333405183f2 0x74c02e81fa80ff))) (q (q (w 0x69c1e6405d882a 0x103c0da83ab01d2 0xa2421d883f081a 0xd442ce83f90506) (w 0x22540fb837a813b 0x196c24c82f7074e 0x6d44d6870908e2 0x1024366828307f2)) (q (w 0x7ec0e8864a81ef 0xc5c17282e10273 0x9620d2c283052a 0x210c17c81d104aa) (w 0xcb407485b7037a 0x3dc4d6840b0e12 0xd341a8835d013a 0x1c4c41886710876)))) (q (q (q (w 0x1c441448719116a 0x1c1417f859d07f2 0x1c6c2fc84570be2 0x6bc0da8283121a) (w 0x103c1d582d281ef 0x75c46841bf881a 0xe3403f89dc843b 0x6fc10e8763046b)) (q (w 0x6940da81af01ee 0x19c421d85dd08ae 0x20c438d85f90c8a 0x1c4414182890e26) (w 0x17a42ce83f9121a 0x196a07bc5f10d9a 0x3da0d2c47105aa 0x3de07a80ef082a))) (q (q (w 0x6ce06281b3107d 0xb9417088430271 0x225209cc283052a 0x1b3411a424983ee) (w 0x6cc07b42358be2 0x7e4486871b0bf2 0x1c443fc841b0bb2 0x10ec02886d3121a)) (q (w 0xa5a028c59d07f2 0x3a4143831b0312 0x14207bc3f90676 0xd4c07b40518bc2) (w 0x1e64479875a81ef 0x164c3ee41898b26 0xd4c07442518fe2 0x12bc0c440e9865a)))))) (q (q (q (q (q (w 0x239a0c4c4a7090e 0x3a41cb842101e2 0x95605b83f9065a 0x62412cc5e10fa1) (w 0x17843e9418980a2 0x6260c4825084d7 0x1bf4255869d00fd 0x24141a388e905ce)) (q (w 0x109423982bd053a 0x9460da83f9081a 0x9c63cb88f30eb1 0x1084148c0310c19) (w 0x12cc1cb88e701e2 0xcd413883f9096e 0xaf60da84a7082a 0xb5637388310969))) (q (q (w 0x6d447a83f9057a 0x23c43ae42bd8dce 0x23cc478879a862f 0x26c42f489cb062e) (w 0x10ec1fc82d5066a 0x23d4388886d094e 0x243438986e7036a 0x10ec2ce82bd095e)) (q (w 0x1c6c3228713082a 0x31448687110ff2 0xb40fe42bd816e 0xc2c25385d085ab) (w 0x1f4418bc4af0ec2 0x1b9c12882bd0f3e 0x1c6c2fc87131062 0x10ec20a8051121a)))) (q (q (q (w 0x108401982d4857b 0x12a411082918522 0x2dc15e87d30956 0x6d447a8251018a) (w 0x10ec1fc859d0312 0x17e43228051082a 0x1c4c37388310e36 0x176448687110ff2)) (q (w 0x88613887d28313 0x1b1421080ef0f29 0x7861d5849903c2 0x69a128c0ef0aa9) (w 0x74438483d109ea 0x6f432c809d072e 0xbfc0df85f10342 0xb8c0ab82510002))) (q (q (w 0x6cc43686710e32 0x18cc2ce87110512 0xeac141829708e6 0xfe421d840d081e) (w 0x20fc0d787131062 0x276486871b0bf2 0x17a407b80ef0841 0x12ac25689b1111a)) (q (w 0x11cc1d5809d03c2 0x1c4c418840d081e 0x1c6c2fc81b30ff2 0x18cc2ce87110512) (w 0xfe421d890d0506 0xbdc1248378813b 0x196c1e583c7046a 0x176423a86d50976))))) (q (q (q (q (w 0x6bc10e83250e12 0x191433886a70272 0x1c6445a87131062 0x30c2ce87110512) (w 0x2dc2f482ff11ce 0x10ec1418633013a 0x17e40d9841507f2 0x624028890d0e36)) (q (w 0x17a409c40518bc2 0x6d441f80b705fe 0x6cc144863300a2 0xfe42ce81890506) (w 0x191438884150876 0x1774486871b0bf2 0xd4c027837680a3 0x3de0eb84f4813b))) (q (q (w 0x8a209cc0ef0c25 0x1f3440241578f9a 0x6863e688968313 0xcf20d3c7cd0351) (w 0x1f3447141a98f9a 0x6ce3e688d6835f 0x220dec7cd0db9 0x1f3400640098f9a)) (q (w 0x463e68010801b 0x246a0f0c7cd1225 0x1f344c7421d8f9a 0x8d63e689928453) (w 0x9260d6826703f5 0x1f42138c2f90c9d 0xaf62f082898bba 0x7cc2f0805101a9)))) (q (q (q (w 0x356008836c80a3 0x6be2e8830d035d 0x16b216ac51f0a01 0x1e3c3a180c110d6) (w 0xc66141863285c7 0xc6e1e583c706e9 0x1a0a192c31911cd 0x4040d9433b9036)) (q (w 0x11d449f8680867b 0xe3c25d434d8afa 0xc344b6435d871a 0xde626c84e486db) (w 0xc921c8c30d02ad 0x94a192c43b07f2 0x3406a425391ee 0xb9432740d58012))) (q (q (w 0x55439e439585c2 0xf1e1a9842082ab 0x1e5a1e6c4d909cd 0x23c43e444738bc2) (w 0xf2c1e8881708f3 0x136423c43d1894e 0x1a0423a865308f3 0x167435384a707a2)) (q (w 0x1b541ae871110da 0x20c42068415064a 0x1a9c1fc843b0e26 0x1c6c33884730506) (w 0x1e1c3e385e1121a 0xf1a1e8c5e10362 0x164c15e447381ea 0x219c3a443d187a2))))))) (q (q (q (q (q (q (w 0xf461e8826a88eb 0x261224cc1a10b8d 0x151442a85c7093a 0x1d240d4855d0342) (w 0x30c25ac3090ed2 0x24343898831081a 0xfe42e685d10f0e 0x6c41e885e10876)) (q (w 0x269215ec4a7057a 0xafc2588101032e 0x2cc06187510fa6 0x24343898831081a) (w 0xaf43c182e30f1e 0x105c20181b107a2 0x10ec2ce85ab07f2 0xaf626781b180a2))) (q (q (w 0x133c3c342e393c6 0x1c92171c2e30362 0xc402f43d19062 0x47c0bf832f066e) (w 0x39408e867f0842 0x11bc0ff86810bfe 0xfe42078493091a 0x324066801280bf)) (q (w 0x9dc13d815682ff 0x13be29582150963 0x17a409c82d704a1 0xc9414c840f0046) (w 0x16741fc83190506 0x17e433887190876 0x188c38988310e36 0x121c23c83b08273)))) (q (q (q (w 0x243438986e71062 0x11bc21d83f903ea 0x88425b84150362 0x129c15e85dd0fa2) (w 0xa14126880683eb 0x115c02d87c9063a 0x21b43e3855705ea 0x17342e8867d0bf2)) (q (w 0x243438d87110b26 0x30c24a82e702fa 0x167411084b703ea 0xb8c0d8846f094e) (w 0x177415e87d1082a 0x1b54473840e83eb 0x11bc34084bb0756 0x1b3409c86c68443))) (q (q (w 0xc64237822100fe 0x1c4c41883f90876 0x19c414184150d4e 0x1c6c2fc84570e36) (w 0xaf40fa89a90506 0xb8c0d8843b0bba 0x6c607883c68273 0x7d6183830102ad)) (q (w 0x4e609c82bd0fa5 0x1a9a110c2670639 0x3ac36942518506 0xf541eb85cc857b) (w 0xf6c26642d783de 0x622171c5d10b9e 0x157c24c43078a8a 0x69438443198ace))))) (q (q (q (q (w 0xa5c12585f109be 0x10a2192c40f0532 0x171a145c28b1222 0x9ec2a2821b047e) (w 0x132c4c2423f8a56 0x1dc11f43c78986 0x6fe01181be87ab 0x1cc2105c20b0575)) (q (w 0x12403a81230322 0x103c195820b070e 0x1f2428c87c68417 0xf5e3d88351065e) (w 0xd2c185882f0416 0x394207841b0eb2 0x187441887f901b2 0x1c4c38886d30f2e))) (q (q (w 0x5542d682bd0e36 0x105c20184690e7a 0x10ec2ce85ab07f2 0x1dec0fc828f0272) (w 0x25e2105c5e100a2 0x22dc4c287b10a56 0x21543e38481093a 0xbcc2c9830704f6)) (q (w 0x10ec1fc80c30e92 0x6cc48687131062 0x1e5c15f80d90ed2 0x6fa15ec0510ef6) (w 0x103c2068299064a 0x1da41ea81b2837f 0x12043cb82bf01b2 0x1c4c41882bd081a)))) (q (q (q (w 0xfe421d85dd0fa2 0x1b4c028877b121a 0x4e40fc85e10416 0x1e5c15e840f07ae) (w 0x1c4c41880510ef6 0x106c2ee87d10696 0x10ec48687110ff2 0x4e436983f90b3a)) (q (w 0xaf62f081f90416 0x6fc032836f13a9 0x100c4d280b302fe 0x16742d583f9082e) (w 0x193a1eac7a10876 0x25141cb86530b6e 0xa521ebc35709b2 0x1f221edc2e50372))) (q (q (w 0xcd41ed83d70516 0x19c4389859d07f2 0xd2c486871b0bf2 0x31417f88e70506) (w 0xa2e3e884870f42 0xf6c26c83b107ad 0x19c421d859d07f2 0x1b9c418871b0bf2)) (q (w 0xf5e141890d0e26 0x121a237c2e10c9d 0x102c03f876307ae 0x10ec1fc836f0516) (w 0x115c3e887131062 0x243438d85f90506 0x239c36680c505fe 0x14043e4407f8f42)))))) (q (q (q (q (q (w 0x4c41a8820f0412 0x2cc03f84650f62 0x1dec2d584170806 0x115c23a834b00a2) (w 0x243438d85f90506 0x11c42f8822c80ff 0x6fc074802306a2 0x1034207883f064a)) (q (w 0x1d2423a83d500fe 0xa0c07980ef08ae 0x106c01a85dd057a 0x3642fc88310ff2) (w 0x1b4c38d87130e22 0x1e843bd820b121a 0x14421d859d07f2 0x8e0fc85e10272))) (q (q (w 0x147c2ab827b0ad9 0x8e011826a806b 0x1b9c41884d90761 0x30c23a812e80a3) (w 0x17a40ff407f8166 0x103c20580b7018a 0xd443ff841a81d3 0x8e2ec8022825f)) (q (w 0x8c09cc5e10f95 0x1a0c41484da8047 0x14841b484fe837f 0x1d3405d873e83f3) (w 0x82e19583848413 0xad4108823b0351 0x1d2405d873c8423 0x9ae1e888b6845b)))) (q (q (q (w 0xdda145c55b09f9 0x233c31842bd8092 0xefa192c3f9081e 0x1cfc3a682090316) (w 0xec626186a286d3 0xcee1fc833b116d 0xda63a6848f06d1 0x14ec1cb85fd0be1)) (q (w 0x17a44d843d18b52 0xf5e4a184e687ab 0x22f2238c1cf042d 0xd4427683750a9a) (w 0x125601b876288f3 0x1afa25dc66b054d 0xf42266c35903ba 0x7321e8c7f910da))) (q (q (w 0x73611c81f90006 0xaac0df81ad08e1 0x73410c41bf87f2 0x1bd420541cd842e) (w 0x11c6348899a8473 0x16a423983530ffd 0x13641fc826a88e7 0x137e01187ce84d7)) (q (w 0x20bc3af44ed8b22 0x248a27fc0d901ca 0x24da276c4ed0046 0x14dc11c45198b7e) (w 0x21b419784d908f2 0x22dc35986970d5a 0x1ad445b423987f2 0x14be47887de88f3))))) (q (q (q (q (w 0xcfc2754531894e 0x129c478433f8a7e 0xcec29884468a67 0xfe445b86ad0ff2) (w 0xec626583b08a63 0x6fa258c3050961 0xd443ed88e5057a 0x1ed434186bd0d2e)) (q (w 0x146435d41bf87f2 0x132e2ef8786857b 0x1a0a28cc4ed0f1a 0xaf626c833b057a) (w 0x8c3c5858b0a31 0x20c449344ed89da 0xfe434182ab0d76 0xaae26c832f0872))) (q (q (w 0x194c207829309cd 0x217a149c8310dce 0x20ac4d745198376 0x1fc42d084170ec2) (w 0x186c35a867e8a7b 0x14fe32e86650ff2 0x1f7a0fcc1e703f1 0x153e0e781e709b6)) (q (w 0x111c15483cb0929 0x1f4a24ac3f90842 0xa0c24a45558bae 0x17e1e5805e892b) (w 0xd4c239802f0a95 0x266c3fd844686a7 0x239c2f480d71362 0x11ce24580b7018a)))) (q (q (q (w 0xa9c4cd82f7138d 0x1acc0dc86710d2e 0x11cc207885f0d6e 0xcbc1a9848b0906) (w 0x115a1a9c3f90506 0xa0c44f856790b2 0xcbc410843e8afb 0x16c403458187f2)) (q (w 0x167617b82f910a2 0x7c22dbc7fb06e9 0xbec457425b84b6 0x19c44d945bf895e) (w 0x17be2de84e28b83 0x136419782ab0676 0xfe434186bb0dce 0x9540d880e88557))) (q (q (w 0x12dc25988310be6 0x2034457866b0cde 0xba41fc86e105f6 0xa0c2b388de81d3) (w 0x95618288c08363 0x8c3f685df09bd 0x159e1f885748677 0x14fa2f9c4370f9d)) (q (w 0x14fe3fa896b065e 0x258c4d5805f0819 0x19943fc861b0d6a 0xfe429f405f8cba) (w 0x3ac14185a90182 0x17fe0c0811c8a7f 0xa5c19b828713bd 0x214438f87f9072e)))))))) (q (q (q (q (q (q (q (w 0x18542498485096e 0x4741df85b50c2e 0x16942d4879a896f 0x7e425281cc8c03) (w 0x73629082c103ce 0x3ac2d483f900bd 0x7362c681cc80bf 0xc9435b83110b81)) (q (w 0xfe4197853f081e 0xbec40141f98182 0x123411c44a58302 0x14862eb87d30fc6) (w 0x14842d085a50fc5 0x14fe2ef87c88a43 0x1c9437385ef0525 0x14fc2d2823909b2))) (q (q (w 0xdbc19781cd0a42 0x13b414783f9082e 0x235211cc33b0a52 0x15340e789571052) (w 0x173c15a80d9094e 0x1694185882f0ba2 0x8e42ef88188a43 0xb0429485af0046)) (q (w 0x177c3e342398676 0x8e619d858d0472 0xdbc29fc52908cd 0x46419d82c1082e) (w 0x17be2ef85548b83 0x1d640728181096d 0xfe42d285ef0a42 0x1e8417480c10582)))) (q (q (q (w 0x12de19d84ed0bbe 0x8642aa8303034d 0x1ae415a837f1306 0x208c25b87c903ce) (w 0xb042e087b10a5a 0x177c3e385df0676 0x8e611c833b0b1a 0xd74149886d0699)) (q (w 0xddc09786930d22 0x239c03f86d50092 0x3642eb80f512d6 0xd4414180e909b2) (w 0x1f24165832f0556 0xfe439e87b10f2e 0x180427682e9082a 0x261a074c33b0bbe))) (q (q (w 0x177c39e42938596 0x3a619d80e90526 0x3a42ef823d0aa9 0x16343e340e98676) (w 0x3a419d85df0557 0x175c02f87f481d3 0x3a406085df0f2e 0x105427681f305d2)) (q (w 0x176c3e8405f8472 0x11c211cc05f01d3 0x12bc07883fb008e 0xae43b08831039e) (w 0x6fc290872501b2 0x1ea43e883f90a52 0x169447287b50596 0xa4c0e687e109b2))))) (q (q (q (q (w 0x1f6c20b84ed051e 0x8e43f8833b0b1a 0x6fe02f874100be 0x133c26985b7087d) (w 0xd442ed87f104d6 0x1e7c2d487d107f2 0xa4c3da832f037e 0x6fe02f833b0e82)) (q (w 0x1f842ed823d0fe1 0xcec02f87d1037e 0x6fe02f833b122a 0x7e43cf82c10a7d) (w 0x1ea419d841706de 0x13b40df811900be 0x7e625789ae839b 0x7e43b085210bc5))) (q (q (w 0x6fc06087d10b4a 0xcec02f82c109da 0xc0c180853c8473 0xdfc4c18219034e) (w 0x1f840f386b9056a 0x30416089970472 0x1ed429684ed037e 0x69e19d805f039a)) (q (w 0xcd41e584a90b39 0x7a444288030c2e 0x16a4075898d064a 0x3043d481a70f3e) (w 0x1f440df819309da 0xcec02f891500be 0xd641ab899480bf 0x10d44bf833a834f)))) (q (q (q (w 0x10dc39e41bf80be 0x6fc16581cd887a 0x82a02fc05f0676 0x120424e840b1252) (w 0x13344738296837f 0x191c32c82f705c2 0x21440288653072e 0xa0c02f85bb07f2)) (q (w 0x111a0f4c4d909da 0x82e25786a71136 0x13b414181e90975 0xbe40ed82ac83d3) (w 0x17c4328835701de 0x103417081a50c72 0x1441ed82970496 0xfe442888310ca6))) (q (q (w 0x13b4141805f0b76 0x3cc10541db89b2 0x8e619b85188417 0x111a135c8e70be2) (w 0xd642a542938d86 0xad629782ad83ba 0x1e941fc80d711ce 0xc06479879d0506)) (q (w 0x17f417b82f90ecd 0x21b415383db092a 0x1ab433885f90ff2 0x1e94180840b0d6e) (w 0x1e7414184170e16 0x2dc01183f911e6 0x14c2180c4ed018a 0x1e743d284ed06a6)))))) (q (q (q (q (q (w 0x12b43f788f30e16 0x129c01184af0ebe 0xad42f44303882e 0xc0c18083351362) (w 0x12ac3d280b7018a 0x1fbc479879d0506 0x129c257875f095a 0xad601183f909da)) (q (w 0x1adc3388313054d 0xa0c1fc840f12d6 0x23cc3ce84170e16 0x1fbc25384af0ebe) (w 0xc0601184ed095a 0x16e40a180af0b11 0x7a415682f70bd2 0x17c2dd83f909b2))) (q (q (w 0x188429784ed0506 0xcdc4d886490c8e 0x15f415a8301066a 0x12a425587a507f2) (w 0x23cc3ce84170e16 0x12bc3af84ad0fde 0x2be2768023094e 0x50e40b894506b5)) (q (w 0x21b43f788f10fbe 0x102c35b86ad0ce2 0x1c1406b8397066a 0x3bc13582830f4a) (w 0x1c2c057841901ea 0x1d7c3f788f30f3a 0x12bc25684ab0952 0xfe420b84a709be)))) (q (q (q (w 0x2be01187a509da 0x2604108806b0d49 0x25740d685370b8e 0x153c2bb85eb10c6) (w 0x1ab43fc886d088e 0x1dbc1fc832f081e 0x24820f4c2bf0046 0x69c40b42118046)) (q (w 0x6f411487df0a9a 0x9ae3b787a5047e 0x9ac0d4846d05c5 0x1bcc02881bf047e) (w 0x111c35d86bd1062 0x1dbc02f83f9082e 0x30c3a680c5016e 0x6f43ef852b09da))) (q (q (w 0xb5c2f581bf8046 0x1f140358465037a 0x25f407e81010d4a 0xafc20b8403134a) (w 0x30c3a680b30422 0xdd2135c02309da 0xf9c239837b0062 0xad61fc832f116e)) (q (w 0x1ecc0de82d7037d 0x1af44188697056a 0x1e9420b84470d76 0x1ccc0cb8211057e) (w 0x13b4061874d0336 0x41413581250046 0xc040de85ea8603 0x9ac15f8211024a))))) (q (q (q (q (w 0x6fc1be88768603 0x1dc09a805f0a56 0x20c434b82b50f66 0x1e9422386bb0d7a) (w 0x65c0cd87330166 0x13b4061874d04d6 0x1dbc10883010366 0x17aa0dfc2bf0046)) (q (w 0xafc18081bf1302 0x8a418c8384837f 0x14ac0de823f05ae 0xafc3b78417020a) (w 0x7943d3410580ee 0x4144d289bf0192 0x7a420787b30656 0x175435d84811062))) (q (q (w 0xfe420b8403088e 0x6f20f2c2bf0046 0x260415f86a500d6 0x8c0f285eb04d7) (w 0x8fc0d941e5857e 0x1ecc1958077020a 0x120441881e9081e 0xfe422385d50d76)) (q (w 0x41601182bf0ede 0x260415f81250379 0x8440f281050bd6 0x4160df82bf00be) (w 0x10740f3834b05a9 0x1ab42ea87f90bd6 0x4143a6889f091e 0x13b401183f9037e)))) (q (q (q (w 0x10a43ef41058422 0x2dc06282ff055a 0x49614187a507f2 0xa6420781a51095) (w 0x194409285d5052e 0x17e441883db0c9e 0x1aec17a82f705f2 0xa0c22382930d82)) (q (w 0x1724082879d0e16 0x8c1fc84170422 0x1cfc02f85bb09da 0x41626f80af0046) (w 0x1b941ed834709c5 0xa0c26c83d10cba 0x6964c883b0824b 0x4920dfc8f10aae))) (q (q (w 0xfe424584830812 0x31405b805f0b76 0xbdc138412589da 0x2962b180a483cb) (w 0x23c42ab83b90761 0x83c106812f0fbe 0x119419781310092 0x1c2c01183f90f66)) (q (w 0x105c20189a5057e 0x73c16884ee825f 0x19c44a288d10c9e 0xf5c35b81ad0372) (w 0x2dc17f82830816 0x13ba098c4d9018a 0x13940e782d1035a 0x194c1a388d10cb2))))))) (q (q (q (q (q (w 0x1b0435d83db0ce2 0xf4429d865d0dca 0x1bfc0008283072e 0x1bcc0a1400189b2) (w 0x22a436086bd0ce2 0x11b449483850696 0xcac19a80010726 0x6fc3ef81250262)) (q (w 0x1c1409780770a56 0x3d43af88e70dfe 0x214c385828301e6 0x105c20189a5057e) (w 0x1dbc3d285bb07f2 0x8442e480d90046 0x31405b80b300be 0x8142b6400189da))) (q (q (w 0x1a8c122855d0572 0x9ec42a815d093a 0x6cc17983070a8a 0x1d7c079879d10a6) (w 0x30c3a68001032e 0x8c3b7805f09da 0xec2000c21101b2 0xb7c478812590aa)) (q (w 0xcbc2c0896b0fbe 0x1abc46a412f87f2 0x12042a681cf081a 0x14ac11f82410432) (w 0x1f7c2c087b300ee 0x151413d80350bd6 0xfe43ce88530366 0x11ba098c0230ede)))) (q (q (q (w 0x1adc2fc829700b6 0x251429d80d7081a 0x1f7c0ed866b0d76 0x4bc3d9852b037e) (w 0x1d7c3a682ff0be2 0x15f407a80ef0472 0x4c42d4828301e6 0x1e9402f84ed07f2)) (q (w 0x8442e480d90046 0x2bc26f81050002 0x1f62000c0230e7e 0x17c00080af8b26) (w 0x12e44d740018046 0x151411a41058b42 0x50e2ed84de8263 0x64c2da84290bd5))) (q (q (w 0x3642a1818882bb 0x129c1d884a102ba 0x50c3f788f30616 0x4060876f00be) (w 0x8c3ce84df09da 0xf141b986068287 0x5c2bd841b09ae 0x16c22b815b094e)) (q (w 0x1fe436c88f30246 0x1fbc30e85f90c56 0x176c35b86ad1062 0x1d34173889f091e) (w 0x13b406083f90286 0x8c3ce84df0326 0x4c40d441438002 0x21342f5848102ba))))) (q (q (q (w 0x12bc0fc8369077e 0x64c0a1875f01ca 0x1dbc02f83f909be 0x13b400080c10232) (w 0x8c05780230f3a 0x23cc3f7413180be 0x1fd20a1c4a7095a 0xa4c18886c10bf2)) (q (w 0x16a406088851356 0x1fd20c4c0eb0506 0xbe4428865105ca 0xefc30b80d705ee) (w 0x259c0dcc4ab1006 0x6243e781db8326 0xfe409885a901d6 0x406080230f4a))) (q (q (w 0x50c3af400189da 0x162c02f4131895e 0x3942ff405f8002 0x16a41fc81da8287) (w 0x3ac0c480c1082a 0x76e458841e8313 0x21720f4c0f50559 0x1032102c1b5065e)) (w 0x1ad444f420f90b6 0x99c10042118cca 0x403 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,74959636293042663672438869),(2,954862087519273109),(4,119860593524869),(6,119860593524871),(8,119860593524883),(9,80273342496864),(17,66527433515093),(18,7969822190145161576581),(19,8560262142083443769477),(26,1148547662855119017),(31,113260906135695),(32,1035941177416278159),(33,118761685573767),(34,122060287959175),(35,8376927351593283010995480424947750),(40,1032473428635801320755160563789),(45,1387164214124453908),(46,27038962371691806019827908198121344988148683292676),(47,6235476935654840655957),(52,8560262140434175893637),(63,3732342222063664866699353446924309),(70,7674633752569565028492),(74,1035927981128999046),(78,812120101089538250969568321543),(82,140203236122783),(85,59488956659663841706005026728650768388),(87,139104864895076),(90,8322285620),(95,1000352269719145432245032263712),(101,7969952819276588228755),(104,65289410679069454651039877),(105,8117540287063193264261),(106,1135026966690889852),(107,123314344747336099095494722),(111,824258248752439446),(116,16912474236),(123,886400735498763035595321565225),(125,212945636025492529259076435972),(130,38386641791581348083998740),(134,999917878961758355),(137,972895730502197383),(141,17281748995341499459303909360840900616),(146,631425893744224032135459348600),(151,12806838611266342362771224264362890387210873492516900392288276),(152,9150409285268954406999),(156,991339),(161,10330573045875393896468),(170,810731502253547541),(171,102266259734690),(174,347129224181124578599144641683237430804500),(177,1121523314164293729),(187,57429843203460139597349006),(191,707149264137011296),(196,262472608026645089909498880025),(208,1139514621251829917),(209,10847144912193109417990),(210,5172640921553236871769465199779960),(211,2150190460839210870385628521054212),(212,1148522920622260386),(213,1035923583082487942),(215,1148539962314211487),(216,37782178872765186585305117),(217,9408668240540165488790),(220,14111648118372025330948272319299073711281201426707653165498388),(222,9408879910273145970824),(223,631425893744264588174424268920),(230,83568857112661),(233,2150190453584585897409895756611588),(237,2393557092557860895833533362520086),(239,262460819745340580137078677510),(240,65894390187793823386845316),(242,1819512527802261548),(244,31133086873891925379137543),(245,819750800968704134),(246,136897519493157),(247,1035945575865442438),(248,1035927981531652230),(250,860288145685758111),(252,292183168969494216505467019284),(255,119688268305299409180672066),(256,10921269685947455537160),(258,2048741273108432201377926166683668),(259,15975263202941212065817),(260,9150287705672744869909),(261,292183168969494216507077836831),(263,227807566732857309263764422676),(264,93393098629943905355210781),(270,1148539963052490914),(272,1441249191698858016),(273,1806001728584532012),(275,2531609),(276,1148548759145513122),(278,702645111196655637),(281,901327947572963502295234478148),(284,250090487439994155311661481989),(286,17114800359),(287,76472675563342419285319816),(288,8781555503777529012360),(292,10921269719486788083750),(293,11363649242107861958661),(294,108203214755541699464142895),(296,1396163716932083743),(297,59488916131983744046680402108340305943),(298,77077212197062438848536726),(299,108203214755541699262930991),(300,16912449657),(301,1035927981732978822),(304,11363649242107258052628),(305,131404995559591),(309,631424381959584572209290748024),(316,17114194079),(324,16912425056),(325,127558852403366),(326,12027736550504854511622),(328,56830500705233119050761780671291883527),(329,2393557092557860909348180870971414),(333,128150748948012475185659933),(337,1396149973036613654),(341,16710926432),(343,1121500773102117017),(350,170158465513752715301670901531484764012566),(361,247610980104290664207699984388),(369,1148537766109757598),(383,1823994134176776196),(387,631425892711026211776493756566),(391,1148539963253899422),(395,77078318983672667541594199),(396,77078356129415178168320157),(397,99135754559057272326660164),(403,954875284611965060),(404,4381493223491685054086858595696774),(412,255046176864326375480163336233),(414,77075810226505035684241561),(415,1044961021390299300),(417,1148545463832142025),(419,1639378441399271468),(420,1026937276964839556),(429,1648386740299874350),(432,1148536116774953113),(437,1035941177416278150),(438,140202632143007),(444,13134568226422474448932),(456,9408699767386824523935),(458,1819512527668027438),(459,15053020595190753755202),(461,923326993851793540),(462,138553297895580),(464,1040449724912705683),(470,7383678546517717019819654160678953),(472,9408956492908697215096),(474,8560262140434176327816),(476,130857454641328),(479,227807566732857297717214494740),(483,1148540514217484384),(486,13134550211474074664996),(488,309052973831569687480990393065853033804047152106848260),(490,2150175607069896720337864199553028),(491,2109620692289786548737523050905636),(493,1387164214124494893),(501,262472305868950137102397882384),(509,31058091870267404045425355146334599523536998932486),(512,257522057164172478927826354196),(520,15827720793143261036564),(522,67),(526,12617996333166656798742),(529,10367493556174091501590),(530,881506399244266231986032812052),(532,17114652862),(536,9408812373322373521543),(544,117661972242521),(547,103367511432038939215175702),(555,1387155418031472669),(563,9187523501482074112152),(570,725163659088871452),(572,129661020810351418251296841),(579,16979361888),(588,9335115471767049879709),(593,1376296),(594,292180448775575486367304720406),(600,9408699762438820872351),(602,77078356129399233504346140),(613,12080619572),(621,13208332683068834390054),(635,102763306749625409193877524),(636,7969961814377993674887),(639,631424380225586091040845275159),(640,1148545463832068262),(656,42372874782145378373332412087896039509),(665,17114652767),(666,140203236565190),(669,103366958043227526810714191),(677,217903744076384856869003640854),(680,1328598175166021636),(681,1769950938648330244),(682,17046675552),(691,1062977069167222960),(695,9408902454662783434928),(700,12544321949061593341972),(702,29319698135462782362361885),(721,11437512780696078565407),(730,2393557092557860909331686183059476),(735,29319661241969687140933663),(746,292182262422707962826025254932),(753,139654889177185),(754,1400652473018236948),(755,1751958533056086060),(756,1787965337157812228),(757,136354877857879),(758,1769972931565568044),(760,1842008532686258180),(761,1116958684258951253),(762,138550679707702),(763,3514653),(764,3547445),(765,15237542059880044871702),(780,2109588490735310581555671108583432),(781,3514649),(782,3547417),(786,3416349),(788,139104864895060),(789,3547421),(791,3547423),(792,84628017489329074735357972),(797,2190757759251544668352068463411268),(800,3481897),(802,3547433),(804,14942340130748496445506),(805,1783483730447679532),(806,107598382910851808959569961),(809,15385134061506068627506),(815,84628054238689389224984581),(816,3449141),(820,62870636653085369849487502),(824,3547447),(825,126034354072493372836585513),(828,18740305775091140891222036),(830,3547457),(832,2555846082366163931527589801771038),(835,11437512798288398827539),(842,3449161),(843,3481929),(844,2941257),(847,51177427936563469212387987540404125700),(848,14610298737421724516418),(849,1117012568181407864),(852,107598235323386772274356229),(856,2793757),(858,3514709),(860,1044962120432017577),(881,140203236188329),(883,3416421),(884,3481957),(887,17282053283483569983597810652654387208),(889,3481959),(896,9150539889658148102169),(899,127558852329543),(900,15237560108916392214578),(901,136353804632183),(902,262468981064678267941168398340),(903,227807566732794247322431307796),(906,1032535084037082625523725967380),(910,227807566732794247322431291400),(911,126033763704625420093005844),(912,14647012062339038109700),(913,13208332683068297371689),(915,3416445),(916,1139531116677685405),(917,31133566412661804285370376),(919,86871083065377),(923,86871619936289),(924,7822320290747717984280),(925,109413756493959),(946,101166009729078),(947,262463237744553761983627837444),(950,103370499953202615735214162),(970,1751936540138848260),(977,12544222869320035377220),(979,1116972980930379896),(981,140202162503839),(983,977365239832690760),(987,89464237222577360865640456),(1011,2150190453584401461496005454520324),(1013,881444743842984925567394422825),(1017,139100838273117),(1018,11363577188362450542617),(1019,1148536666665377993),(1020,3383639),(1022,3383607),(1024,2393542229418190921537392270819348),(1025,2393542236369772647757286555721750),(1028,12617996333166656643094),(1029,11437512784544503603222),(1031,1148536666664984729),(1032,103366367693365725098336287),(1033,16711122996),(1034,12147720312),(1035,108203214782563847118823494),(1038,1866130252360779871084523250941964),(1039,1391646373744869408),(1042,977365238222078024),(1043,7969822168151103176744),(1046,107598235323379625314820132),(1047,1148519072331456662),(1048,3416405),(1049,13208413748962578186278),(1050,1866192158128120523177374324523020),(1051,1026887242541228128),(1052,136903694819512),(1053,7969952819276588228756),(1054,15348087403687419478024),(1056,16979525716),(1057,1819512527466668073),(1058,16979525684),(1059,7933005284632488460420),(1060,3088693),(1063,1044961021591658672),(1064,3416373),(1065,833258850064728118),(1066,139101979771037),(1067,1265544484197122068),(1068,2793781),(1070,217903139613466041255649902612),(1071,217903139613466042355362856980),(1072,101167350997015),(1073,2109620692289638961272484285153300),(1074,7969961827575153287318),(1076,84628054382804577703632915),(1078,3383655),(1079,2941285),(1080,12544182333623511703572),(1081,833250051756916776),(1082,999920078253432979),(1083,1139538263033618601),(1084,36572293687334791498874900),(1085,138552692973652),(1086,9298113886230101631065),(1087,7822320307240392400950),(1088,136903425531988),(1089,11400556238304780271652),(1090,232759326963799318555384815636),(1091,1387154318989631508),(1092,1148538865956675741),(1093,1387141674270367780),(1095,7674624745369370738828),(1097,77078171589914098054824056),(1098,11437512784544503603238),(1100,107598235332395619655786537),(1102,89464348029142593159110694),(1103,102762273731957281459183645),(1104,107598124629397786098835497),(1105,138548666441752),(1106,136899399000088),(1107,11363757346091440709657),(1108,103366625961301253502320695),(1109,1387177408264028180),(1110,11363649245956354228265),(1113,8191327264457341788313),(1114,3514697),(1115,102762421323925919114084425),(1116,12544200349672429477908),(1117,1121523864054464665),(1119,37480722140567033904218156),(1121,8412616117598292582454),(1122,11363577185613537116185),(1123,10330793722806957973524),(1124,2924841),(1125,140200082071727),(1126,824258249356419222),(1128,3456776136663793465656812243666798028146130948),(1129,108202698242201285109932073),(1132,13208413752811003355174),(1136,17114579007),(1138,9298185943824139460677),(1139,15089819494550180372486),(1140,37480722203628425615786028),(1142,1040453574210543817),(1144,17114652894),(1145,140202632208543),(1147,108203214755541699262603271),(1148,84628054382809525573066757),(1151,140202162446495),(1152,9298163434072474353694),(1153,13134568226422474448964),(1155,178283314408939000453610389508),(1156,13208413748962577801223),(1159,968378385771577503),(1162,138555176222820),(1164,972895730502393991),(1166,12544200351321898524740),(1167,9335169515514481582200),(1168,139654620708961),(1170,1482849),(1172,1117012568382709880),(1173,138551887667272),(1174,138553766740065),(1175,2941239),(1176,1148536114828992671),(1177,69520023853914703256535174),(1178,9297978721614351212598),(1180,70125667467949770584162437),(1181,53198639737299335484866695),(1182,1134987379439861857),(1184,11437512780695877181465),(1186,1396172513025081391),(1187,93696104915636158038458375),(1188,108203214755541699263078479),(1189,1148538315999994054),(1190,140203236335814),(1191,1396146123605008406),(1192,122608969900183),(1193,999917878961954969),(1194,1121527164670107745),(1195,103366958029716727928627222),(1196,37480722203628425615786021),(1197,255046176716743414041964478484),(1199,102762421323925919114010644),(1200,102762421346446116274118676),(1202,1387141674270367764),(1204,12544222866020157857817),(1206,140202632265903),(1207,140201625632927),(1208,2924853),(1209,2393542236974973494869998593818644),(1210,118761685901462),(1211,302093036513242585241462652948),(1212,1148545462221480112),(1213,1071986467646464175),(1215,136903694680233),(1216,1040432681274646678),(1218,119860593524832),(1220,10920940888539705516040),(1221,1148518521434792086),(1224,1139541563179376841),(1228,14905446627756126642217),(1229,812120101421584155593287475268),(1230,139102986404013),(1231,107598235323386772274618404),(1232,140202162249791),(1233,999917878961954963),(1235,11363649242107862130708),(1236,1693419987324829751),(1241,11437373172956055117849),(1242,107598124516805045628854313),(1243,89464348029142593159110664),(1244,968375087236694169),(1245,93696104915640006664953897),(1248,846786653651262990050518294547),(1249,65289927187904618030112904),(1250,1032472521387962221729939890201),(1252,262463237744567271133242507268),(1254,1950092727538810912),(1255,12130544221903226470881691335905116169),(1256,17613609726801645310645872814238875652),(1259,119989023840511190087385094)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2712254,get4 s2712254 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2712254 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10242e385370c99 0x60c2da42358902 0x1614431427181ca 0x6d41978205055b) (w 0xad62fc829c840b 0x6a2108c2110539 0x55a168c4290a8a 0x7540ed40918122)) (q (w 0xf7c43b42d581ea 0x1dec28987c685af 0xa0c07982928603 0x1bcc35480aa8607) (w 0x19ac33686e70c82 0xc4614181b509b2 0x1b9c20687f30849 0xb72189c8511062))) (q (q (w 0xad438d42dd88fa 0x81628a8204856b 0x17e438f84e10539 0xd2192c6c10d76) (w 0x150c2ba40358a8a 0x1514114433b87e2 0x146c28e87b2869b 0xd5e2ed87ce86a7)) (q (w 0x8ec2b6435d8fde 0x1c2c18143698a8a 0x1d7c1b482290f3a 0x10a40df84a705ea) (w 0x1dbc20b88f10aae 0x53404386a28607 0x21e48f816102ca 0x11ec0f5834d0b8d)))) (q (q (q (w 0x13f41b386a304be 0xc0c1a184fb1322 0x1dbc47885570852 0x5860a9847e829b) (w 0x162c3e7858b1241 0x21143d9814d02cb 0x26ea0a6c3530b16 0x157c11441eb8622)) (q (w 0xde2179c1a105e6 0xd6427943038a16 0x9c4290875e8687 0x1e2c39f82cf0182) (w 0x23ca138c1310a16 0x3b43af82cf8762 0xb843a6805d10aa 0xd363f282e705ca))) (q (q (w 0x1ad418187f30819 0xa7433186650dd2 0xcdc1488957069a 0xc4c431863f0d76) (w 0x136428581b507f2 0x18fc37383ac8627 0x3c4473834d0dfe 0x142c0da87a50b76)) (q (w 0x2154167875f018a 0xd3617280c30e9a 0x1914379834300b9 0xd344ab86c10d7a) (w 0x1f9417282e103a6 0x136428581b50f4a 0x17618980b7018a 0xe141cb846d1251))))) (q (q (q (q (w 0xd2c1eb832b066a 0xfe429d841b01ae 0xd3626c87a50fca 0x15d404b855f0501) (w 0xf7c4a483e90ad6 0xeb426b85370456 0x1bcc36b82350606 0x1af43fc86e700a2)) (q (w 0x142c0da85bb0d76 0x14637f86ab09b2 0x24a204bc8cb1265 0x4b4058838102a2) (w 0x19c04b83490f4e 0x106c1a6834b00da 0x36407888e700a2 0x1ecc3d283f90806))) (q (q (w 0x61c059850b036a 0x1d3442a82cf0ebe 0x4c408c83130186 0x25e3ec87df0bd6) (w 0x1bcc47381d90685 0x25c4ab86bd00a2 0x136428587a507f2 0x2154167875f030e)) (q (w 0x46418980c30e9a 0x1f643ef85eb0262 0x1bb413389cc80a3 0x8ac2a283ad0ae2) (w 0xb8c2ae82f50352 0x142c3b785bb0d46 0x15941144097859e 0x25a096c5c7060e)))) (q (q (q (w 0x1bfc096849d1252 0x105c06c80f111ce 0xb3c3af876f0f4a 0x25e061874d10aa) (w 0x157417a82210ae1 0x171c24e86a305c6 0xc0c26b853707be 0x19f437386d7046a)) (q (w 0x255c36086bb0ff2 0x61c02e8051012e 0x1d3442a82cf0ebe 0x9c408c83130186) (w 0x6d42f587b3082e 0x5343ef850b0f16 0x1462c581310fb2 0xbcc3a680c30421))) (q (q (w 0x1dbc1fc805105be 0x162c3c587d9036a 0xd5c2c587ef0f9e 0x120c1e840518b16) (w 0xa6410783350cba 0xa0c1fc823910be 0x9bc44183da80bb 0x1f3c02e80c511a2)) (q (w 0x75c18881e90d0e 0x142c028879d0506 0x1f643ef85eb036a 0x162c3f287a50f16) (w 0x1462c983f9029a 0x146028858b0efd 0x5ea02ec3050721 0x2741fd409783ea)))))) (q (q (q (q (q (w 0xfe445a86b51336 0x140a04ec32f0a2a 0xf940e783750696 0x1bfc4218347113a) (w 0x156414888e705fe 0x1acc35187f90d2e 0x171c45b849d0d5a 0x3142dd8855046a)) (q (w 0x814061874d016e 0x1f7c2bb864307f2 0x145427485370fd6 0xa5417082df07b6) (w 0xcbc37588a10b0a 0x1f943d2809d0cca 0x1dfc05787cf036a 0x146028858b0f16))) (q (q (w 0x15602a81910c31 0x171a04ec3c711e5 0x4b60d081570a92 0xaba0a6c28308ad) (w 0x2943af415183ea 0x1dbc0d087cf0b7e 0x816291833e83b3 0x1a1a107c50b1131)) (q (w 0xc8c38642118b52 0x8a611888be8443 0x1faa118c31f05a5 0x169c4dd42358a2a) (w 0x3de2d380f68473 0x2212137c2bf0679 0x16940234271887a 0xa0622689c4808f)))) (q (q (q (w 0x12920d3c321034d 0x10f42da429181c6 0x82e21b820a855f 0xa4a0edc5a903b5) (w 0x16a416a42938b52 0x2ae0da80aa85a7 0xc4216ac32f0671 0x16a410543058a16)) (q (w 0xc1e197840e8417 0x48a188c50900bd 0x2aa189c19100ae 0xc7218fc86d0c82) (w 0x24bc07b43218cea 0x69c27940f78546 0x1fbc42a82ce8647 0xb7c173874d0bb6))) (q (q (w 0x10f43f281890f3a 0x1db43f743398b16 0xe2219ec6e30d72 0x13fc1a58575041a) (w 0x57420d83f10a86 0x1fbc1858131059e 0xc9419e85eb0bb6 0x428283f90672)) (q (w 0x10f43f281890f3a 0x4c62c585930fb2 0x7e43f786e30bd5 0x1e74098875f020a) (w 0x100c3e784690312 0x1cfc21e87e5082e 0x1cfc21e80510b16 0x1c7a082c58b0f16))))) (q (q (q (q (w 0x6243e74131866e 0x57621e858b0fca 0x1f7c3fc833d0f9d 0x1f6418385090d5a) (w 0x1ecc0ae879d0b26 0x1440008505020a 0x1f941fc873f087a 0x1fba082c58b0f16)) (q (w 0x162c3e785db105e 0x4140808051057e 0x176c0df87ee8203 0x1f9402880010a0a) (w 0x4ba0aec58b0f9e 0x1ecc2ed87ef0a66 0x15f43a6828302ba 0x1e2c080879d0f9e))) (q (q (w 0x174a097c58b07f2 0x5762ae89790962 0x173448f831910ed 0x21541d8815d035e) (w 0x176c3f782790342 0x4bc3ef85090f66 0x14400085050ede 0x1f3c2be874d0fca)) (q (w 0xfe43c581010f3a 0x4062c580af0b16 0x90411f855d123d 0x55c16e82e2825f) (w 0x232c09781a9043a 0x135a0c4c76f05e6 0x36436c81b305ae 0x123c44f85d51062)))) (q (q (q (w 0x6f42f581890e9a 0x1dbc1fc841700ee 0x1f9400085050f16 0x1d7c3e78187095e) (w 0x214c2c5879d0202 0x6f60b28051020a 0x79c47889510a01 0x1ecc28487df1302)) (q (w 0x1f940008505037a 0x214c2c5879d02ca 0xa4a082c051020a 0x59614182fb01e6) (w 0x12bc0b28105015d 0x1e2c080875f0f9e 0x24bc27941018b16 0x6f62fd8614820b))) (q (q (w 0x162c2f985970201 0xee01d83848203 0x6fe21b84390f61 0x14621b859700a1) (w 0x146028858b0f9d 0x157c18681a50ba5 0x57404381ae834b 0x6940d088550762)) (q (w 0x2cc49080878ede 0x1ecc3f280010a0a 0xa0c105875f032e 0x30c3a6805110a6) (w 0x162c08080c10e7e 0x5762c5878b0f9e 0x4bc3b7826f0311 0x65c043412f80ee))))))) (q (q (q (q (q (q (w 0x1e74141820b0ebe 0x14140598417025e 0x1f3c3f280510002 0x30439f80c30e9a) (w 0x1f3c490858b0202 0x5742c5878b0f66 0x68442a40878b2e 0x1f7c47880a50762)) (q (w 0x1fbc2c987d90a12 0x214c2df875f0bb6 0x1f9402880010ede 0x30c3a680870f9e) (w 0x162c08080c10e7e 0x304135873e814b 0x164c3ec85090fbe 0x408080a506ba))) (q (q (w 0x162c04387e500a2 0x764092875e814b 0x23c4052879d0b7e 0x164c3ec85090fbe) (w 0x404061874d06ba 0x1f3c3f280510002 0x1e2a000c0870b16 0x17cc2c580010b2e)) (q (w 0xc042f080018b16 0x1462c980010046 0xd621480350351 0x26440b283c70eb1) (w 0xd43d884a70f2e 0x1f4c288855711e2 0x14143c387690f8e 0x10ec02885e10046)))) (q (q (q (w 0x20dc3e440358002 0x401185e100a3 0x164c00085d9006a 0x108c08e40238b2e) (w 0xa740dd869e806b 0x214438a408780b6 0x2ce1708842814b 0x9740ab410185fe)) (q (w 0x21e1ca8086824b 0x2152097c2831281 0x183c063415d85e6 0x2702063c4150f2a) (w 0x161c14a416587fe 0x22e04580a08313 0x22b2050c2df0ce5 0x202414b41a58506))) (q (q (w 0x185c30a88510ff2 0x178449041a9823a 0xaa42c1810483b3 0x25c414e41058a96) (w 0x82e2ec87d283f3 0x14540db833309cd 0x107443084da836f 0x8361a887f910da)) (q (w 0xc4a11fc0e50351 0x17944d942418172 0x1ff416f832084bb 0x1ee42f0884084d7) (w 0xa52137c0230b2a 0x1644c44293872a 0xb3e133857080b3 0x21a100c0490401))))) (q (q (q (q (w 0x94a043c2ff128a 0xfc400442d78aa2 0xac42e842dd87da 0x10042c3886285c7) (w 0xc060da8515065e 0x1f2c2c585df0fd1 0x47209cc1390fca 0x10320b4c16902de)) (q (w 0x30408e416f910e 0x7444e8430d8892 0x7fc24480c68633 0x31e20a85e90d42) (w 0x16b20ffc1090575 0x24a15ac2e7056a 0x5e40bb83dd0072 0x1141b540398252))) (q (q (w 0x24e2c587c0808b 0x2102094c859060d 0x240a000c7c10002 0x9f40544177865e) (w 0x114c38040a987ee 0xb400e822084fb 0x4740918413081a 0xbc01884f28643)) (q (w 0x2c2017c9090242 0x22043dc4325821e 0xce62c587bc8667 0x1fc212ec28304b9) (w 0x160c183433d91e2 0x149c45d43078602 0xd0e4b8899e867f 0x25241a4c34f06e9)))) (q (q (q (w 0xd4e01087e6869b 0x13d21abc0b713ad 0xd562d381dd06aa 0xdaa1acc50d0b59) (w 0x21bc11a436787a6 0x30418343698e46 0x197418f8662860f 0x1134183431f8506)) (q (w 0x60e0c1830c860f 0x21c21bcc26f0fd9 0x20c442884570186 0x95c126831c86fb) (w 0x21b438d867d09b2 0x18c04542578e22 0x10f4060823e80c7 0x1b9c416840a8117))) (q (q (w 0x177c3f8423f9062 0x10b21c0c26f06ff 0xd4408243918982 0x482082c5a903ae) (w 0x48602681dd037a 0x6f624f849b0011 0xe560da84d90801 0x9a1bfc58b06fd)) (q (w 0x162c05743ad85ba 0xf1e2a385668763 0x221e5c0ff085d 0x55a0f0c1e106be) (w 0x15d42b9824304ca 0xfc4427424385b6 0x116022894a84cb 0x136029804d0bd1)))))) (q (q (q (q (q (w 0x251a1e8c45b12a5 0x17843c543d391ee 0xf760f0842a87af 0x15741f3c4c50b99) (w 0xdec018828c87d3 0x43c15c43fb86ea 0x1066265881287ff 0x17e40618887113d)) (q (w 0x106e36c88310dbe 0x1364126802f0ecd 0xef4193402f8b36 0xb2c3a0424d8052) (w 0x8ec09243278f02 0xfcc031412585b6 0x36c07085e880c7 0x10341d5823081b7))) (q (q (w 0x177c3df40e1881e 0x8ee4c5875e8463 0x61639881850eb1 0xb6e3dd80230f81) (w 0x21d5c3f10715 0x176c1c040018b16 0x5962d481648703 0x4b2132c52304c9)) (q (w 0x166c1ac412d8942 0x90e092824286b3 0x8fa055c2830155 0x142c1ca423f865e) (w 0x1561398054872b 0x4120f5c5a703d5 0x169c1e941058a1e 0x39e073812087a7)))) (q (q (q (w 0x1e32017c507005d 0xa8a090c7410182 0x83c3e442a391c2 0x112c3d8441d8f8e) (w 0x3fc0838012883f 0x18e041806281ff 0x1fc2211c2df10a9 0x14544db442591e6)) (q (w 0x10ee11e87e08857 0x2aa208c5830821 0x19ac42889a7017a 0xaa433686f30c82) (w 0x1adc2c28206887f 0x3040da83070602 0x10f40a14207889a 0xab6156885c8287))) (q (q (w 0x364072882f0ec1 0x64c2d28317055e 0x11643a081210f86 0x1ef428487b5067e) (w 0x16342c8858f0fb6 0xc1e16087d112fe 0x255212cc2590fd9 0x8f412c44658aae)) (q (w 0x1f84285891488d3 0x178c3c0825908d2 0x7dc46244698fa2 0x1b0430e85f9023e) (w 0x3ac060844703b6 0x76e14185a907f2 0x3820fbc337063d 0x1ad410881fd003a))))) (q (q (q (q (w 0x198c33287fd0c82 0x75c42e82990cba 0x3861fc828303d2 0x111e3c081ed04b1) (w 0xa640fd80c50201 0x19b44288641052a 0x11a43d487e90cd6 0xa0c0f4878103ae)) (q (w 0xfe43e884370f1a 0xb940f24101888e 0x26640fd446d8fd2 0x11b444586630c82) (w 0x1ea43f480c505fe 0xcb41ea804688db 0x7405540478662 0x190402381fd01c2))) (q (q (w 0xa6432e866310da 0x40411c846d10ba 0x75c23487a90fd2 0x1e3414181e90f02) (w 0x111c1fc87d1086e 0x41418280e0808f 0x11c0778211016e 0x1f4421b81d7088e)) (q (w 0x1e3414184690f02 0xd2c28087f0808f 0x59421081cf095a 0x19743fe87f90422) (w 0xfe407780b70532 0xa0c2d487d1086e 0xcf2070c2590a36 0x3be3e884a7095a)))) (q (q (q (w 0x19743fc87071151 0xa0c3e884370532 0x1f8407782590a36 0xd2c28085e28203) (w 0x1f4421b87f91152 0x41607782590a36 0x1fa4082865d0525 0x31417f81cf0506)) (q (w 0x73c0ea81d10202 0x1e343f080e10f52 0xa5405981fa820b 0x19ac33688510c82) (w 0x31423682ff054a 0x2ce14187a90fd2 0xdc43da8463070d 0x190445481fd0092))) (q (q (w 0x197433181630ff2 0x217414c81010656 0x11a407081050166 0xb4c12c851b0b52) (w 0x76c3a0828307f2 0x1e3402387e101de 0x7b43e884370f02 0x16ac40a878104b2)) (q (w 0x204c12c404784b2 0x14d44d387da8167 0x185c3f887e110a2 0x15ec2d085a50696) (w 0x10dc1578035023a 0xc2c2e740358fa2 0x3be26185d081c3 0xaec131803b0355)))))))) (q (q (q (q (q (q (q (w 0x1e040da82ad0656 0x3bc06a891507e2 0x25bc23280e10abe 0x1d841c085270616) (w 0x64c01a80d901ca 0x10dc1fc87410242 0x11c3cf84690fa2 0x9643c080b3051e)) (q (w 0xee161833e806b 0x964023879f006a 0x12b42128760806b 0x1f4401a84a7095e) (w 0x1b9201ac0470f3e 0x1f6c11a8317041a 0x1fc411e858d0fc2 0x1f4421b82c301d2))) (q (q (w 0x964023879f0f02 0x11e01a87b50166 0x11c3a082071229 0x1ed43c080b304b2) (w 0xc443f04035806a 0x1fc42c6823d0fb6 0x1fa419f87b501d2 0xc9c3a087d1086e)) (q (w 0x11e12c803503e6 0x9c206ac3070875 0x16a407586310372 0x64c060843707f2) (w 0x1e7c06a838081c3 0x1ea43f4805f01c2 0xd412c87d1086e 0xd612c8813008e)))) (q (q (q (w 0x11e242849307d5 0xca202fc583116d 0x223a039c36500e6 0x10641eb40d58102) (w 0x93412240e18f0e 0x1061ec804081d3 0x406102824904c9 0xa0c173881f052d)) (q (w 0x3820b1c0c3020b 0x123c3de41658b2e 0x74626288928373 0x7563e180350f79) (w 0xa0c4d381f70729 0x7a60eb843e83b7 0x7a20f6c25f03e1 0x211a0f4c2830b4e))) (q (q (w 0x10b20fbc4bf10ea 0xd8c01341fb897e 0x12443a340278a3a 0x9bc3df4205891a) (w 0x9162ef8796841b 0x382124c28f0599 0x11e4332424d8b22 0x111402f899e84b3)) (q (w 0x1ad433186e9091a 0x81c3ed405f8cca 0x98e49280e084bf 0x99618085830559) (w 0x1ee2138c58b0fa1 0x175c13842938b1e 0xabe11e82998fa6 0x2282166c5d70fa1))))) (q (q (q (q (w 0xa7437486650822 0x6d417680c30536 0x11742d7429b892e 0x14540da826485a7) (w 0xa0c4554265865e 0x176c1bf87d285db 0xbfa11ec23d0603 0xf6c0f280f5003e)) (q (w 0xaa41088295052e 0x105433885f9112a 0xce200fc5a90506 0x40c43240f58b1e) (w 0x8f611e82ae8423 0xabe22484510f59 0x1ed2183c56107cd 0x1ed2188c1d508b2))) (q (q (w 0x92a188c31108be 0x2f4029865f044e 0x7562ef81d4817b 0x89e08e822712c9) (w 0x1f82163c2c701c1 0x6ec20043178b16 0xd7c10841bb866e 0x27c01e83668423)) (q (w 0xf602080810cd2 0x27e2af897b0b9d 0x112194c4c9035d 0x3ba022c39f097e) (w 0x70407040ef8616 0xb2616480e08383 0x382198c59901c1 0x71c07042c5858a)))) (q (q (q (w 0x7260e480e0838f 0x382178c2f101c1 0xa3c00240d181a2 0xcf646680e0800b) (w 0x55206fc0df01c1 0xa3c09040e1851e 0xcdc438824a8243 0x92e26488b282ab)) (q (w 0x1fb2147c4550fed 0x12fc2e6435f8bbe 0xd6011803486cf 0x5ba1b8c8570239) (w 0x22520b7c8511062 0xaa614182a902d6 0xdfe06680c90735 0xe0629182dd0715))) (q (q (w 0xa6a1c3c58b0f85 0x24c3e1429b865e 0x1ba41e640938462 0x173c092856c8737) (w 0x83c01080aa87ab 0x1e9a010c283134e 0x83414440ab8bc2 0xc601885f087af)) (q (w 0xc4a0efc03703bd 0xf941ba43d98182 0x175c01a432d865a 0x104c1d2832087cf) (w 0x215404f81a08643 0x5521d2c3f10a86 0x170c2094155818a 0x14241cd86b287d7)))))) (q (q (q (q (q (w 0x5da1cdc961065e 0x6401841778a12 0x1e4a00cc37b06ea 0x6e43a74031926a) (w 0x161c1df41b9840a 0x7960f2831c840b 0x13c01bc03706ed 0xe0e16e83828803)) (q (w 0x128a10dc21b0945 0x24bc46941c98392 0x104e37383cc8823 0x128a0e8c1d10b99) (w 0x85c251406580ca 0x234c1a5842e842f 0x83417d82a50b0a 0x1bc433581d70b3e))) (q (q (w 0x38c39e882501b2 0x19ac0eb894f04de 0x1d640c0873c84df 0xf5c3e741818e6e) (w 0x6163978184854b 0x1cc220cc24d0f9d 0x1cf2210c72d0326 0x1cfa0c8c191032a)) (q (w 0x24f20cac74d0316 0x4c05580130b16 0x109629584a28157 0x842157c2af0e71) (w 0x644210421188b6 0x10862cf880a8323 0x23b2031c19900c5 0xd141c04437898a)))) (q (q (q (w 0xcb6222832c868b 0x6ea039c45b00e5 0x11341ec41bb818a 0xe609580388703) (w 0x11a073c5a701cd 0x1d940d94047891a 0xb2c251412b853e 0xaf21ecc5af0597)) (q (w 0xd428483f90872 0x14a425142bd865e 0x9ee13d84a28873 0x128a0e1c1c30945) (w 0x149425141c18382 0x10fe29684a28877 0x128a223c51f0945 0x9fc25142c18582))) (q (q (w 0x9de13b84a284ff 0x128a038c0710945 0x1dc251407580ea 0x1ae03584a280ef) (w 0x128a030c0610945 0xafc25141c7838e 0x78e0f184a2857f 0x128a0f3c1e70945)) (q (w 0x72c25141c5838a 0x1be03784a28397 0x128a101c2030945 0xb1c25142c5858a) (w 0x84e10984a2858f 0x128a10cc2190945 0x7cc04a4215842a 0x6ae0f981aa812b))))) (q (q (q (q (w 0x267a0f9c1f30491 0x92626c84db10de 0xc7a228c04f1391 0xfac14044558376) (w 0x20c4060832f02ee 0xafc4dc42818dce 0x176c17987ee87d7 0xb7c17887f50f3a)) (q (w 0x762178c5f90ede 0x135c0b684bd0b92 0x25a436888310db2 0xea41d780ad0aa6) (w 0x122c0ad8159002e 0x112401182df071e 0x1fd40b2438f805a 0x5c2fc802301f6))) (q (q (w 0x18ac0ac80ad02b6 0xb43a6848f05be 0xbc4104811d0246 0x3ee224861d0232) (w 0xc721c7c38d071d 0x5c16f807d0132 0x1f4117831c80fb 0x180c07d816b071e)) (q (w 0x56400b80ad0f2a 0x474016848f02b6 0xbc43a682090246 0x46433e861d0c56) (w 0x195a03ec44905be 0x251400b82750e42 0xa0c11c81230132 0x1f7c335861702c6)))) (q (q (q (w 0x5bc3ce82f50456 0x23cc3d581af11e2 0x1e940ec81650992 0x112420182db0ede) (w 0x2663af848f0176 0x5c40e85871069 0x51a00bc01b003a 0x9dc0ab401b88ee)) (q (w 0xb442e3401d84f6 0x2272056c76f03b2 0x2ee28a87b708a2 0x1fb416f84810159) (w 0x1f7c18c879d05d2 0xb9431f80bb03a6 0x3143f280b705c2 0x247c05640fb84ca))) (q (q (w 0x30c3a686a10786 0x1e7417487ed05be 0x2ec0e987df0632 0x2dc17082e50c7e) (w 0x2b613280c50fca 0x1acc37483470c99 0xcbc07d80ad123a 0x1bec17282e90a2a)) (q (w 0xfea056c26506ae 0x1a3c056838d07ca 0x1a4c28a832f11ce 0xb9431f80bb03a6) (w 0x3143f280b705c2 0xb8405d840104ca 0x2dc28a832f0fca 0x1a4c31f8265018a))))))) (q (q (q (q (q (q (w 0x13c01b81fc815b 0xa5201bc6930c7e 0xa1411080d704b2 0xddc42183e5078a) (w 0x6d4197842b06f6 0x31417f88e70a2a 0xd1a027c265016e 0x8d4326828d071a)) (q (w 0xa54331805f0dd2 0x6d4197821f050a 0x156c24c40fb8a2a 0x193448f85370a06) (w 0x198c02f86e90fda 0x14540da832f0ede 0x5cc11d81d880bf 0x3e40d18109049e))) (q (q (w 0x1f7c02f81a50f3a 0xd3c18d83cf028a 0x1d3404983c30726 0x187c349862d0186) (w 0xd2c2a986370c22 0x1a3c07d80bb039e 0xdc1ab86fb11ce 0x2b419781b50a2a)) (q (w 0x99405b80c50c7e 0x17e08c84150fca 0x1acc3318189116d 0x35c1fd820f0dd2) (w 0x239c347837300be 0x145401b804f04ca 0x1a4c056832f036a 0x13e20a87e50c7e)))) (q (q (q (w 0x17e437489b50529 0x35c20586b70d66 0xdd419683e10442 0x2b401b88e7009e) (w 0xcbc3f284150d26 0x9940628515036a 0x1ecc3d783dc809f 0xe7c1cc84170ede)) (q (w 0x1dc212838880bf 0x2b62bc82a68127 0x171431082370445 0x56c2bf83fd0036) (w 0x1fb417584f702b2 0xbe417d82f702ca 0x18943f28205015a 0x53430a87fd0e4e))) (q (q (w 0x47430b883110a2 0x1d3408c8209032a 0x13e406480aa8037 0x9408481370266) (w 0x1d6407181e8804b 0x2b648c81130f2e 0x34a05dc4530511 0x16ec05d40c9837a)) (q (w 0x252c24d81f68177 0x1f42069c28f0192 0x113c3dc80bb0b2a 0x34c14789848177) (w 0x33c41d83d70ed2 0x33e05d873d086a 0xffc15b83090355 0x1dc03380ab0742))))) (q (q (q (q (w 0x19e084813500da 0x15d2058c14f0161 0x3fc05580b1003a 0xe2c1bf83410776) (w 0x1da41da83f106ca 0xf2a058c42500ee 0x3fc05581fb03c2 0xb7404940d38ed2)) (q (w 0x9ac0af40f983c2 0x49c0c281530842 0x99c13f801d058a 0xa40158215042e) (w 0x15a41b3401d81b2 0x19ac20384128053 0x108443c87c700a2 0x85416281ad0396))) (q (q (w 0x741c580290432 0x1d643e4879705f6 0x203c1b180d90212 0x34c07c894b03f6) (w 0x1dc3dc876902fe 0x33c22080b1084a 0x7621a80bb0e7a 0x7ec04983ed1309)) (q (w 0x2c400e810706ca 0x110405d873d086a 0x1fdc4c2401d819e 0x153417a80f68053) (w 0x14340eb83670ba2 0x36408487c90f2e 0x7ec25f834b06c6 0x19c4151402b9296)))) (q (q (q (w 0x13640eb88d30dee 0x1443e4834b084e 0xd1401383830f8e 0x3fc3cb806d0682) (w 0xfc401580d90212 0x40441987c6804f 0x75c28686410de6 0x132417d87588127)) (q (w 0xc7421180b281a7 0x8e40c285dd04e6 0x1cc39884c901a6 0x24c33d873d0ed2) (w 0x10b41a583630f92 0x24c336873d004e 0x24e1b187c90696 0x1e5c059c15d0511))) (q (q (w 0x9c21787690126 0x10d400e802b0052 0x33c22080bb0e7a 0x2c4013842e803b) (w 0xd8c0598094804f 0x1da4058802706ca 0x7c40f6896c804f 0x12fc02183630212)) (q (w 0x9c014894b03f6 0x10d40678441003a 0xa2200ec0bb0e7a 0x24e3dc80278b2a) (w 0x24a04ac1e707d5 0x7600e87b10896 0xb0c217873b06d5 0x1ee2049c23d0212)))))) (q (q (q (q (q (w 0x1f242c783d903d6 0x1bcc01040b1847a 0x19b442886e70c82 0x10e411c80218cd6) (w 0x8f43e482fb0162 0x4244ba80928163 0x142405887970127 0x1d64126858d0f8e)) (q (w 0x1ec411e87c9101e 0x2ce00e87cf086a 0x1d6205dc58d0f9d 0x7ac12640cf901e) (w 0x142c084879705f6 0x1e5a069c23d0f92 0x4d416182c90162 0x33406487b901a6))) (q (q (w 0x8f43e4850b00da 0xb2409a406d8fee 0xbec39581eb0092 0xb0c03340b18a16) (w 0x9cc3dc80b10f2e 0x211c1bf87310196 0x26141a5836500e6 0x1b407f81fb085e)) (q (w 0x1da405d87c70fee 0x33c3e7823d0f92 0x19c165882680cf 0x1f3c21a80b306de) (w 0x10fc2d7406d803a 0x202c4d0875880e7 0x229c32e87fd025e 0x1e5c2d3858f0f72)))) (q (q (q (w 0x1f4403982c1058e 0x8f43e484350b16 0x1b439e801d0f9e 0x7a4155407381b2) (w 0x93439e823d0f92 0x743e780d900da 0x12fc1d6407380e6 0xac429385d1084e)) (q (w 0x45c05580b19072 0x10d40398797021e 0x15d2039c01d0f9e 0xcac29b838b0402) (w 0x1904374841d0606 0x261414e83f10cc6 0xba428581b50182 0x1f443e387b90fee))) (q (q (w 0x162c293858d0b1e 0x1cc0fd823d0f92 0x743e7806d0e7a 0x743e7824d086a) (w 0xa60fd80288167 0x1d6432e87fd025d 0x10b43dc84c9114e 0x1e5c3e885a70b1e)) (q (w 0x2cc16082c70b16 0x1f2421a80731072 0x1cf400e87cf047a 0x163c3e7407380da) (w 0x1ec422682928167 0x1f3c036873d00e6 0x2cc3dc406d803a 0x7403687bf039a))))) (q (q (q (q (w 0x2ce00e841880e7 0x142c14184550349 0xb0c16587b90f2e 0x2cc174833f0b1e) (w 0x1cc11e87c909b2 0x1f3c155801d0f9e 0x743e78271003a 0x1efc0df829280e7)) (q (w 0x743e7807300da 0x163c01387ce803b 0x1b62c782a4804f 0x1ce11e85dd0f9d) (w 0x2ce28e85571321 0x1f4205dc3b70b8d 0x10dc4c280730166 0x110422587b10056))) (q (q (w 0x1ee421a823d0f9e 0x5340b2402b804e 0x17743e8826f10a2 0x1f24286880f0eb2) (w 0xcf402181aa80e7 0x2ce3cb810901be 0xaec33c85cb059d 0xf443e381ab036a)) (q (w 0x150c04f85931232 0x30c084802907e2 0x6ac0ff40c98e92 0xa41f88543013e) (w 0x32417a89190212 0x5f447f87588193 0x2cc2ee87d10192 0x1ec403987970e92)))) (q (q (q (w 0x1d2421a84410896 0xac01387b9003a 0x76c01d879680e7 0x1d24061858d0f8e) (w 0x1f4414d82aa8077 0x1ec43a487b90b16 0x9c3dc801d0076 0x1cc3e7802b0f92)) (q (w 0xae03987cf049a 0xf643e7880f0881 0xee201802b086a 0x10e4212841f0f9d) (w 0x1b201dc02b0076 0x1d6401d87b906c2 0x1b61fa80a28077 0x169c039c23d0f91))) (q (q (w 0x1ff421082a70f9e 0x53417d82830cba 0x2ce06c81090f2e 0x10d4064c43907b1) (w 0xef405140cb8056 0x9fc10c838b007e 0x67c1f98399084a 0x28e03b8029026e)) (q (w 0x32c3e7844b0f62 0x2cc0b3802b086a 0x743a4803b0f72 0x109419d40cb804e) (w 0xa413385dd0fa2 0x1e5c3d882fb020a 0x32c43982bf0896 0xac21a80c30166))))))))) (q (q (q (q (q (q (q (q (w 0x743a4803b02fa 0x86a059c0270f72 0x3440e3819f04fe 0x1dc21280a301fe) (w 0x9343e7844b0f62 0xec0b3801d086a 0xac16280270f72 0x21cc19f403b8166)) (q (w 0x1efc22081bf0f9e 0xac01387b90076 0xee02181f08057 0x9c3dc844f0831) (w 0xf02021c02b0e7a 0x2c40fd802905ba 0x1e409d83250026 0x56c0ac832b0a6e))) (q (q (w 0x1ba42fb820f0606 0x98405686630cca 0x8f43e481f3036a 0x20e4173873d0316) (w 0xf1c23f898480f3 0x4ec19484c904f6 0x17dc4a081590eb2 0x169c32e86650ffa)) (q (w 0xb043cb814d0506 0x125c293883900f2 0x1fdc3e8839d0f8e 0x62c173858b0b1a) (w 0x8b439e87490ed2 0x1411e87c90f62 0x1f3c3df80430f72 0x1ee422781cd089a)))) (q (q (q (w 0x74015873d004e 0x104411c4005886a 0x9e002820a803b 0x9e01382710f9d) (w 0xae0da81f90469 0x143e985d7004d 0x9e21f83d8800b 0x10e0fa817501a9)) (q (w 0x163c0e786ef0f71 0x1ac00980fd0572 0xb2c002804900ca 0x8f43e4850906a2) (w 0x86c12d821680f3 0x36415e82aa8147 0x1ee43d8823d0f92 0xcc2056c0c908c2))) (q (q (w 0x1b043e3867104a2 0xd440798811057a 0x1ee411e87c90f62 0x94a058c0c908c2) (w 0x21b416b40b38c6e 0x267c4ad86e5018a 0x142426c81ad0382 0x10e413d821a8197)) (q (w 0x3c407680cb019b 0x16343e38079057a 0x1e5c2eb87d30366 0x1da43d087590162) (w 0xd4416585a5000a 0xd411e87c90f62 0x32423087b907f2 0x1940664079815a))))) (q (q (q (q (w 0x89411e81f10596 0x10e413d82128197 0x2b4165882f0196 0x1ee401a855500f2) (w 0x1bda065c0c908c2 0x93426d82e9003e 0x1f243e5858d0f8e 0x73c0a88797047a)) (q (w 0x1ee401a87b10ed2 0x32c03c80c908c2 0xbb409487c6819f 0x1410b807f0876) (w 0x1743e940d18596 0x84c13b85d70072 0x1c400981490872 0x6c43a480d100ca))) (q (q (w 0x1ec416580050ed2 0x11843dc83f9006a 0x1e40b380ad0192 0x4e12680cf0196) (w 0x4c3cb81f50565 0xb2c3b480cb019e 0x1e5a009c079015a 0x14241a140398572)) (q (w 0xa0c3e3829509b2 0x6b40e081c505d2 0x52c04880aa80cb 0x1c60bc817b0292) (w 0x1c402e83e70fa5 0x19743fc88a9094e 0x6c414a874908ea 0x143b482e90506)))) (q (q (q (w 0xfe411e87c906a2 0x1a0202ec167006a 0xdd41a688b7074e 0x1ad445485b10b66) (w 0x1fe44368709116a 0x92437286eb0542 0x142415e832f133e 0x1740e487c709b2)) (q (w 0x143e587a100ca 0x1f243d883510b4a 0x1ee401a83f9047a 0x59c05680c908c2) (w 0x17600981ad00f2 0x71403f895b0f8d 0xe410181510382 0x4c0d6805d0f2e))) (q (q (w 0x143b4807902ce 0x1ec4165823d0f92 0x32423087b907f2 0x21b40594013815a) (w 0x1b9401985530162 0x267c12480b700fe 0x136428482bd12b6 0x6b40e381cb0f8e)) (q (w 0xb2c2d280050f42 0x8f43e487b106a2 0x32423087b907f2 0x4c0358015015a) (w 0x1f4c06681b2802b 0xb2c01a87690bae 0x2b406484610f72 0xce00a801300d6)))))) (q (q (q (q (q (w 0x5401984390145 0x8f4009800300d6 0x118c01340138596 0x1aa43dc40138026) (w 0x7c18f86ed0b1e 0x75c3e582e9034a 0x8f43e4850b09b2 0x5400087d0802b)) (q (w 0xb243cb858d0f8e 0x16ac20b833f0586 0xd3406340018026 0x1b9c01b886d116a) (w 0x2dc24986e50dd6 0xb5411a832f018a 0x163c3dc8265006a 0x46400287cb036a))) (q (q (w 0x43d8850f0b4a 0x8f43e484d90026 0x105c15282ab049a 0x4e030893a8003) (w 0x25dc14387e70645 0x103429c84850b7a 0x21b437486b50606 0xcdc32e86630cca)) (q (w 0x6d4431829d066a 0xfe42d284d90a16 0xf5405d4015806a 0x12fc4c285430ad6) (w 0xc1c3b488f10aae 0x17743e8820d003f 0x164c14440278a0a 0x17643e9802700a2)))) (q (q (q (w 0x23641a98260804f 0x1e843e3841d115a 0x1b9c38d85f90f96 0xd64388886d0e26) (w 0x164c17380050f92 0x1e5c10e84b50456 0xd6438d86710472 0x23c42a682f50f92)) (q (w 0x1da425f83670ba2 0x121a019c20d000a 0x142cd82b5036a 0x9943d840398186) (w 0x7c28b851d0f8e 0x1406180390f92 0xe610685950f72 0x1f1c4d488490349))) (q (q (w 0x5742c982df0f2e 0x261401c874910aa 0x143b480b50066 0xce3e8820d07d2) (w 0x174200fc447003d 0x261425f8367096a 0x1d241f4876902ba 0x1ca40b0830e8073)) (q (w 0x1ec2028c4bf093a 0x1bec1f8834702ee 0x6844b2809f06ae 0x150c42a87b905be) (w 0x1444c283a30b2a 0x1e5c14183d307b6 0x1da43d087490072 0x1c6c2fc867107d2))))) (q (q (q (q (w 0x1c4443687130dce 0x1364002859b0b5a 0x834019801f0f92 0x16543dc40398fa2) (w 0x95c0ef405d829a 0x236440b87ab030a 0x15d42a6824304fe 0x150c1f889910b8e)) (q (w 0x1094388886d0b36 0x1cf4017831c80c3 0x17441e8817d05ea 0x261404e84bf0eb2) (w 0x5bc3d8848100c2 0xcbc143828500b6 0x5541be84570186 0xe4173805d0f2e))) (q (q (w 0x1da43e587a10f8e 0x19f42ca87b907d2 0x20c438d85f90c3a 0x16b4388886d0e26) (w 0xcc00f87c90b36 0x164c00287d1041a 0x1f443e981650fa2 0x7e01385dd0bb2)) (q (w 0x2562013c1c30429 0x13640bb83cd069a 0x111c0f1828a805f 0x7e2f0801e8067) (w 0x2400680110155 0x364ce821c8013 0x463de825f0e81 0x62000c0010f7d)))) (q (q (q (w 0xba00cc0b70812 0xafc4e140398f46 0x1c00580aa80bb 0xe940044007801e) (w 0x22005c3e900a2 0x116c108810303f6 0x12fc24e800c801f 0xfa40ae82f30012)) (q (w 0x1860718182801b 0x1cf2035c3c70011 0x15c4e740018002 0x1c6223856e80af) (w 0x23c06a84c7012d 0x1c0cc811507de 0x1fe0da823e80f3 0x1a4c37886e9005d))) (q (q (w 0xcbc14b871f0cc6 0x6434c8354805f 0x1924381835b11ce 0x66245848301ae) (w 0xc740b882d90451 0x1a4c33e862f0ca6 0x2241ba863b0d36 0xbc2028019069e)) (q (w 0x169c26c82fb0e66 0x27c3ef875f07ea 0x684123803304f2 0xcbc2a1885505be) (w 0x1f6435187b30506 0xfa400580510f3a 0x1e940ec800d0b26 0x1354269858b0fca))))))) (q (q (q (q (q (q (w 0x16ec2ed84d1099e 0xbe003848b0906 0x6841ea855b0fbd 0xce2a188550a12) (w 0x1443ec86a30f66 0x342c983e90016 0x226003850503b2 0x1443ec80330d45)) (q (w 0x1c282859307d2 0x162c044802e8067 0x18a2017c58b0c52 0x162c017874d091e) (w 0x1a82047c35f005f 0xdd40268091869e 0x185c34988690246 0x36c026811a812f))) (q (q (w 0x8cc47486fb069e 0x16c207817707fa 0x214441886e702aa 0x14243b084d3012e) (w 0x16343ed88e51262 0x1f843f487a90582 0x21f43f887b5047a 0x1ef4060848b0906)) (q (w 0x18ea026c1930b1e 0x1a841a383e1069e 0x136405e87210df6 0x1fa43d487db11ca) (w 0x13aa02dc2830f6a 0x9ec2a081c501d2 0x16c4708802813b 0xb7c04e87db0a12)))) (q (q (q (w 0x169c0c987b50872 0x1ef443e823d0fc2 0xbfc0f2405b8456 0x2514091805300ae) (w 0x3743fe861b0cee 0xdc432e866510a2 0xca4115805b0fea 0x39c14887611202)) (q (w 0x13401882830b4e 0x1fa43d480c10326 0x1fc43da823d0fc2 0x1ef4245848310fa) (w 0x1d02026c0070b1e 0x10e4026832705a6 0x9ec035404d8bb6 0xa443b083291112))) (q (q (w 0xb0401887f70b4e 0x1f8421c87f10b5e 0x11240dc8459047a 0x1204026858f0f7a) (w 0x16ba029c5db000e 0x13422c8053064e 0xbc04784390bbe 0x6d40fc820e805f)) (q (w 0x16bc171842c809b 0x177c2ca87ec80a7 0x1ecc10383b080af 0x1c006800a80b7) (w 0xbc02d81d90017 0x123c3a685df0fda 0x1fb202dc0570f76 0x2152035c5df1082))))) (q (q (q (q (w 0x1ecc197804f0142 0x155c00587d903a2 0x13440ec80890b26 0x1fb401784170fbe) (w 0x1d3402d873f0bbe 0x6202dc06b091e 0xda418281db128a 0x1e743ec87b30506)) (q (w 0x22400685930016 0x176c26884d303b2 0x1ac247874d00b6 0xbc3f287a50fda) (w 0x9200cc0070bbe 0xc5a012c45d0586 0x6402dc23d0bbe 0x9608480248113))) (q (q (w 0x62047c58b0371 0x245204ec5df01ea 0x161c15640a18b16 0x28e28581b5072a) (w 0x14dc02480a51079 0x28c19583c10716 0x1fdc25f80090106 0x1cd429383f700a6)) (q (w 0x1ed4188879f0fe2 0x64c22485db00aa 0x4843a0801103b6 0x13740da850b0b16) (w 0x28620184810142 0x134c1ba83570121 0x1bac37388b5006e 0x1ed443e820f0146)))) (q (q (q (w 0x1fa420a840311ca 0x122c3ed850b036a 0x168c3b040918906 0x203c0eb85a7060a) (w 0x24419f82c30062 0x16343ed85db0fe2 0x100c050845d0b16 0x22404e8403011e)) (q (w 0x6601785df0032 0x169c148402f8526 0x268c021890e8063 0x18c04681ab0156) (w 0x664004808300d2 0xe4400383f700f2 0x10e293823d022a 0x604031c8c70715))) (q (q (w 0x10c29383f70c36 0xcac3d887310cca 0xac02a829d0f2e 0x6d428581db009a) (w 0x143e882e90556 0x1cf4070823d0f92 0x1ec410382aa8087 0x10e39e804308b2)) (q (w 0x12408f80d90865 0x1ec401e8065042a 0x1cf411e87c9000a 0x38417686650c36) (w 0xf403a80a8807b 0x664040801303e2 0x1e5c13d8439047a 0x11641e380288027)))))) (q (q (q (q (q (w 0xe0411387b101b2 0x186c00987310322 0x23fc3cb82ed0cca 0x1324194836d04f6) (w 0x1cf4070800505d2 0x13c2009c0070872 0x3641e482b9039e 0x4741898047078a)) (q (w 0xcbc30b86f1012e 0x13643d882810a12 0x16342d787c708b2 0x60401887970582) (w 0xb343e980130eb2 0x124c24280430872 0x1e843e580050fa2 0x1cf4070823d0f92))) (q (q (w 0x4e00c802f0b16 0x11742eb880f0fa5 0x8d446480588053 0x1f1c3d881b50a16) (w 0x175c3e9858d00ce 0x1f24012819b0e62 0xaaa012c45d047a 0x169c0eb85a3060a)) (q (w 0xa43ac80250f2e 0x322012c23d0f92 0x1f44009802508ba 0x4e01780190b16) (w 0xa4c3a4849704e1 0x2ba009c0130032 0x99c0b14025840e 0x6400987ce8053)))) (q (q (q (w 0x48c14086168027 0x9e03780268033 0x19942fb809902b5 0x5343f680e3005f) (w 0x15c3dd85df0036 0x2e417381930026 0x10ba00dc73f0e9a 0xfd403880a70082)) (q (w 0x7ec0ce86a30a86 0x9fc0ec88ff07d2 0x48c39980d90092 0x1fb430b8241061a) (w 0x1eec23585df02de 0x2e400d879d00ae 0x64c009874d05ce 0x6e3d987cf0e7e))) (q (q (w 0x1f6403e86b712c1 0x1eec2c988550182 0xfa42ca80510d46 0xa7c2ef81d90fda) (w 0x1f3c0c987a50026 0x343f6403d8f66 0xf43ce85df03b2 0x1c3e7873f0036)) (q (w 0x534030802e8037 0x64c18680b905ce 0x189c330869e805f 0xc740ac822b04da) (w 0x129c0b4816d043a 0x2e4091802d05ce 0x1ac40ad403d800e 0x135c1f1809b0642))))) (q (q (q (q (w 0x1d7c4348907007a 0x5c017879d11fe 0x185c1868123005a 0x1eec20d816f0cee) (w 0x177c0ec87ed0b2a 0x1f9400982e70172 0x5e1b781930f4a 0x177c0ec800b0fd9)) (q (w 0x6c00b874d0017 0x9f200bc7cf0e7e 0x1cfc00b801b80ae 0x22e44d340178f9e) (w 0x2fa016c8511062 0x17dc0ac813f02d6 0x164c3ec82610cca 0x23fc3af886905fe))) (q (q (w 0x48c017804b0f3a 0x19dc30b88f9061a 0x1fb42ca87bb02de 0x4c17385df03b2) (w 0x63400b87a50fca 0x1cfc3a680b90f9e 0x6e3e7873f0036 0x1fb42ca80250f75)) (q (w 0x1f3c39f87b30bbe 0x1f3c00d800b002e 0x6e00381a0802f 0x492012c0070259) (w 0x1c194402f800e 0x1e003800c807b 0x203a006c4c500bd 0x9943ec404188b6)))) (q (q (q (w 0x1ad44b080ae8087 0x4c3d9814d0cca 0x1d3402b87bb0186 0x1b2023c7cf06be) (w 0x4ac0cf827b010a 0x12e08482bf00ba 0xd2202ac0570f9d 0xecc474805987c2)) (q (w 0x5640ad89030282 0x1acc31586970dd2 0x258419785090d6e 0x23fc3af85930fb2) (w 0x1ecc22287a50b76 0xafc095822b0f9e 0x1f7c173835f0212 0x7643dd80c3031e))) (q (q (w 0x11c3ce87cf00aa 0x11e00980170e9a 0x11c3ef802b0761 0x1eec06182e70f66) (w 0x1f3c1af874d00aa 0xbd401483b88057 0x155c21487bb03a2 0x63c01581d90b2a)) (q (w 0x1f3c1af874d0f9e 0xa404a879c8053 0xa60158017088e 0x164c06184450085) (w 0x1ecc3a685950f76 0x1f3c1af80290f9e 0x17a403d82748053 0x8bc2f6864b0caa)))))))) (q (q (q (q (q (q (w 0x4fc09e81dd063a 0x169c17382a905f6 0x1e9a015c283128a 0x3c08683f11272) (w 0x109422d84c90862 0xac0ad400f80ee 0x1ff42fb867702b2 0x53432e866510a2)) (q (w 0x4c02b87bb0186 0x63c17387e50f4a 0x12c351402b8e9a 0xfac00681fb007e) (w 0x1d7c015879d0212 0x116c1b78077001e 0x7643ef80170052 0x203c3af400f8f9e))) (q (q (w 0x53432e87fd0b46 0x75c02b85a70f76 0x5c014845b0e9a 0x179c134889c8057) (w 0x4fc09e86f903a6 0x5640ad8237068e 0x190437485f70606 0x1343318665066e)) (q (w 0x1f640da850b04c2 0x1f943d285bb0b26 0xd7c06183a305ce 0x1d7c35180570f76) (w 0x424020800d03f6 0x764007802b0f3a 0x1d3400987df031e 0x5c014845b06de)))) (q (q (q (w 0x25341ae400d8f9e 0xa4006800f86c6 0x9e401286a2801b 0x9541af83e90e52) (w 0x960cb81030992 0x1b9c43686950071 0x1b6436b86db1062 0xc3c1ef84a709ae)) (q (w 0xcbc00d82ef013e 0x1f641d188550a86 0xcc2c986a30b4e 0xfa400380510f3a) (w 0x1e2ef87a50fda 0x6e0068025002d 0x61c0358445000d 0x34009801b0ebe))) (q (q (w 0x1f3c0ec87b30fbe 0x1f3c005800c800f 0xbc1dc4007800e 0x155c21481d110aa) (w 0x111c00681d906be 0x13a005c0070f9e 0x4c20b851500fe 0x1ecc222800b002e)) (q (w 0x16543dd80af0f9e 0x1c00787cf06be 0x257a005c58b000f 0x3600287b901c2) (w 0x3e3e382070f71 0xa6200bc2450f3d 0x96003801b8602 0x1d82014c5df0fc1))))) (q (q (q (q (w 0x21a015c5df0062 0x1adc06e86710bf2 0x23944b080bd0e1e 0x3042ef87db0fd2) (w 0x21ec0c9828301ce 0x24ac1578415002e 0x364066812a805f 0x1c7438781ad0092)) (q (w 0x177c3ed88e50736 0xbc160887b0182 0x16342c5892b0052 0x163c1578193047a) (w 0x24ac2ef8010805f 0x163c017858d0016 0x2e0098007004a 0x86c0c080490031))) (q (q (w 0x6b413f82c111fe 0x229c14e87310f2e 0x185c35b85f90702 0x14070816f001a) (w 0x1ee43e387b10f92 0x10e42c587d105d2 0x3611e858d0b1e 0x1634006800f0f61)) (q (w 0x94009858f0016 0x229439e400b800e 0x9a005c0070016 0xec0f980ab04f6) (w 0x10c413c8053021a 0x16bc11e803d0992 0xaa006c4590a4e 0x18a007c87b0892)))) (q (q (q (w 0xb405186170656 0x1ef409087db0892 0x12fc00483f10bbe 0x3c00b82c100a6) (w 0x8f400981930052 0x16bc2c6858f0b16 0x3422c87f70a4e 0x3e003800b004a)) (q (w 0xcac00480490755 0x185c02684bf0246 0x1e5c0b782c100a6 0x60417480310182) (w 0x1415587b90eb2 0x4c00787d10f92 0x16bc2c7858b047a 0x3422c87f70a4e))) (q (q (w 0x2e003800b004a 0x162c00588a30e79 0x842d1400b800e 0x169c0eb87610fb6) (w 0xa42fa800d8bbe 0xd2c17a801c801f 0x34264824b0ba2 0x162c49684d90a16)) (q (w 0x117400d80c90b1a 0xfa4004400d80b6 0x1643d183970746 0xdc34986b511ce) (w 0x8d40da807f0dd6 0x1e6413288c30a1e 0x11420a887f0f22 0x6c064858d047a)))))) (q (q (w 0xccc09c805b08ba 0x24a006c58f001a 0x6dc3d6401188ba 0x198c18f86e90376) (w 0x142c26c8283034a 0x1f4417482ab0f2e 0x342c780730b16 0x3622e80c90022)) (q (w 0x75c2d383050b45 0xaac3dc87590f2e 0xb0c407800f0f92 0xcfc2c680c90b1e) (w 0x1174006858b0036 0x4c003823d0016 0xf 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14362083352),(2,786521),(3,14429388853),(4,14631420108),(10,144296839433664913013340230195304942870548),(15,121),(17,16979255381),(20,138553900974177),(26,8322211925),(55,110510113595432),(69,232759024658444847513057091609),(85,9798992004),(119,140202430881951),(152,1032472521387962214582644277253),(161,10330568541176254898196),(192,10604445729),(211,262474421489161483201370275844),(212,1906764406486521671394827677384724),(234,138552828133473),(247,1035945575865442438),(280,14362320982),(286,2040039),(294,2039860),(302,26296424243129542303227924),(305,794676),(352,136901614297128),(366,119860794826885),(412,136903425753172),(440,217895582757101217208311398420),(444,136347764326487),(451,136903559970902),(479,227807566732857297717214494740),(499,8523538517),(540,16712015912),(563,9187523501482074112152),(1024,2393542229418190921537392270819348),(1047,1148519072331456662),(1085,138552692973652),(1207,140201625632927),(1209,2393542236974973494869998593818644)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2712254 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (w 0x1f3c2ef83790f81 0x362c5800b800e 0xbf425385d10fa5 0x3ac40081a905ea) (w 0x8f43e485a5000a 0x462c7800a801f 0x2aa009c0290f91 0x20bc088882f0216)) (q (w 0x2c1188386802f 0xb042334019800e 0x2c00883388037 0x4443d87b8803b) (w 0x1200ec01d0b76 0xd041c240058886 0xc037800903de 0xc2c00b82dd12de))) (q (q (w 0xb0421c823d01de 0x97418a800e8007 0xba42ef80c10f2e 0x260058019006a) (w 0x3e00e83e70031 0x69a004c0090039 0x12cc14384930262 0xdc41df89730c2e)) (q (w 0x1d6407281430116 0x1f1c3e980030b4a 0x1c00d80130f96 0x8c21c8119047a) (w 0x177c21e80c107f2 0x6400e803505d2 0x3c00580090b1a 0x1f4c00181808027)))) (q (q (w 0x4c00784390036 0x7401a85df0012 0x2c00c8119000e 0x262c6800a8007) (w 0x1c008800d03a9 0x5400487c6801b 0x8f43e487cb0f42 0x177c17480c10006)) (q (w 0x2c00e8019006a 0x2001c019000a 0x7c0038003001a 0x98a001c24d0003) (w 0x7c3e740018002 0x30002 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h64 h112 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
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
  have good : Claims4 f s2712254 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1015 u28 28),(R u57 Z2083 57),Z3359⟩,⟨Z287,(R Z1229 u96 96),Z2329,Z3632⟩,⟨Z544,Z1591,(R Z2645 u123 123),Z3823⟩,⟨(R u32 Z783 32),Z1865,(R u57 Z2925 57),Z4032⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1057 21),Z2194,Z3446⟩,⟨Z401,Z1355,Z2375,Z3665⟩,⟨(R Z590 u28 28),(R u37 (R u1 Z1672 1) 37),Z2682,Z3870⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R Z1904 u69 69) 101),(R u57 Z3011 57),(R Z4085 u112 112)⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1109 85),Z2229,Z3512⟩,⟨Z475,Z1429,Z2421,Z3724⟩,⟨Z622,Z1751,(R u120 Z2792 120),Z3938⟩,⟨Z920,Z1957,(R u64 Z3174 64),Z4130⟩⟩,⟨⟨Z173,(R u85 Z1167 85),Z2265,Z3566⟩,⟨Z517,(R u32 Z1501 32),Z2557,Z3773⟩,⟨Z720,Z1797,Z2849,Z3979⟩,⟨Z962,Z2016,(R u64 (R u32 Z3283 32) 64),Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1023,Z2135,Z3399⟩,⟨Z309,(R u57 Z1251 57),Z2339,Z3642⟩,⟨Z548,Z1597,Z2650,Z3833⟩,⟨Z788,Z1869,(R (R u57 Z2929 57) u58 58),Z4044⟩⟩,⟨⟨(R u65 Z68 65),(R u85 (R Z1075 u69 69) 85),(R (R Z2217 u105 105) u123 123),Z3456⟩,⟨Z405,(R Z1365 u28 28),Z2383,Z3689⟩,⟨Z600,(R u101 (R u65 Z1698 65) 101),(R u120 Z2691 120),Z3875⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1909 37),(R u57 Z3015 57),Z4099⟩⟩,⟨⟨Z141,(R u21 Z1130 21),Z2236,Z3519⟩,⟨Z486,Z1436,Z2427,Z3746⟩,⟨Z645,Z1763,Z2799,(R Z3952 u112 112)⟩,⟨Z924,(R u37 Z1961 37),Z3211,(R Z4134 u112 112)⟩⟩,⟨⟨Z180,(R u32 Z1187 32),(R Z2272 u112 112),Z3572⟩,⟨Z521,(R u32 Z1513 32),(R Z2567 u58 58),Z3780⟩,⟨Z734,Z1813,(R u120 Z2895 120),(R Z4000 u112 112)⟩,⟨Z980,(R Z2034 u56 56),Z3321,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1036,(R Z2142 u58 58),Z3424⟩,⟨Z343,Z1294,Z2345,Z3652⟩,⟨Z555,(R u32 Z1609 32),Z2661,Z3858⟩,⟨(R u32 Z794 32),(R u37 Z1876 37),(R u122 (R u121 Z2976 121) 122),Z4053⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1080 21),(R Z2221 u123 123),Z3488⟩,⟨(R (R Z455 u89 89) u105 105),Z1373,Z2392,Z3710⟩,⟨Z613,Z1727,(R u37 (R u21 Z2716 21) 37),(R Z3909 u112 112)⟩,⟨Z896,(R u37 Z1913 37),(R u57 Z3106 57),(R Z4105 u112 112)⟩⟩,⟨⟨Z155,(R u21 Z1141 21),Z2241,Z3525⟩,⟨Z499,Z1447,(R u64 Z2447 64),Z3752⟩,⟨Z651,Z1773,Z2824,Z3960⟩,⟨Z941,(R u37 Z1972 37),(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z4139 u112 112)⟩⟩,⟨⟨Z184,Z1194,(R u37 Z2284 37),Z3579⟩,⟨Z530,Z1545,Z2617,Z3786⟩,⟨Z748,Z1822,(R (R u120 Z2909 120) u128 128),Z4013⟩,⟨Z988,(R u120 Z2049 120),Z3327,Z4167⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1040,Z2188,Z3436⟩,⟨Z365,(R (R Z1312 u28 28) u58 58),Z2353,Z3658⟩,⟨Z565,(R u64 (R u32 Z1622 32) 64),Z2677,Z3863⟩,⟨Z805,(R u101 Z1889 101),(R u122 (R u121 Z2981 121) 122),Z4057⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1103 85),Z2225,Z3501⟩,⟨Z471,(R (R Z1391 u89 89) u123 123),Z2401,Z3716⟩,⟨Z617,Z1734,Z2771,Z3928⟩,⟨Z901,(R u101 Z1934 101),Z3129,(R Z4115 u112 112)⟩⟩,⟨⟨Z160,Z1154,Z2257,Z3559⟩,⟨Z512,(R u21 Z1467 21),(R u57 Z2490 57),Z3759⟩,⟨Z694,Z1785,(R u120 Z2838 120),(R Z3972 u112 112)⟩,⟨Z946,(R u101 Z1997 101),(R u64 (R u32 Z3271 32) 64),Z4145⟩⟩,⟨⟨Z247,(R u120 Z1218 120),Z2299,Z3616⟩,⟨Z536,(R u32 Z1558 32),Z2639,Z3810⟩,⟨Z773,Z1843,(R u57 Z2921 57),Z4020⟩,⟨Z1001,(R u57 Z2067 57),Z3339,Z1001⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1018,Z2117,Z3372⟩,⟨Z288,(R u57 Z1239 57),Z2330,Z3635⟩,⟨Z545,Z1592,(R (R Z2646 u113 113) u123 123),Z3824⟩,⟨Z784,Z1866,(R u57 Z2926 57),Z4033⟩⟩,⟨⟨(R u1 Z45 1),(R u21 (R Z1059 u5 5) 21),Z2195,Z3449⟩,⟨Z402,(R Z1362 u28 28),(R Z2378 u112 112),Z3666⟩,⟨(R Z591 u28 28),(R u37 (R u1 Z1677 1) 37),(R u120 Z2685 120),Z3871⟩,⟨(R u21 (R u1 Z842 1) 21),Z1905,(R u57 Z3012 57),(R Z4086 u112 112)⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1111 85),Z2230,Z3514⟩,⟨Z478,Z1430,Z2424,Z3735⟩,⟨(R Z642 u5 5),Z1753,(R u120 Z2793 120),Z3939⟩,⟨Z921,Z1958,Z3178,Z4131⟩⟩,⟨⟨Z174,(R u85 Z1168 85),Z2269,Z3568⟩,⟨Z518,Z1506,(R Z2562 u58 58),Z3774⟩,⟨Z721,Z1799,Z2850,Z3980⟩,⟨Z969,Z2020,Z3317,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1024,(R Z2138 u58 58),Z3408⟩,⟨Z331,(R u57 Z1254 57),Z2340,Z3644⟩,⟨Z550,Z1598,Z2651,Z3835⟩,⟨(R u32 Z789 32),Z1870,(R u122 (R u121 Z2973 121) 122),Z4047⟩⟩,⟨⟨(R u65 Z71 65),Z1076,(R Z2218 u105 105),Z3458⟩,⟨(R u1 Z408 1),(R Z1366 u28 28),Z2387,Z3696⟩,⟨Z609,Z1712,(R u120 Z2692 120),Z3881⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1910 37),Z3052,Z4100⟩⟩,⟨⟨Z149,(R u21 Z1131 21),Z2237,Z3521⟩,⟨Z492,Z1440,Z2428,Z3747⟩,⟨Z647,Z1765,Z2804,Z3953⟩,⟨Z925,(R u37 Z1969 37),Z3257,(R Z4135 u112 112)⟩⟩,⟨⟨Z181,Z1188,(R Z2275 u112 112),Z3574⟩,⟨Z522,(R u32 Z1516 32),(R Z2590 u113 113),Z3782⟩,⟨Z736,Z1814,(R (R u120 Z2906 120) u128 128),Z4002⟩,⟨Z983,(R Z2035 u56 56),Z3322,Z4159⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1037,(R Z2143 u58 58),Z3427⟩,⟨(R Z349 u69 69),Z1296,Z2346,Z3653⟩,⟨Z556,(R u64 (R u32 Z1610 32) 64),Z2662,Z3859⟩,⟨(R u32 Z796 32),(R u37 Z1879 37),(R u122 (R u121 Z2977 121) 122),Z4054⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1083 21),(R (R Z2222 u105 105) u123 123),Z3491⟩,⟨Z459,(R Z1388 u89 89),Z2395,Z3712⟩,⟨Z614,Z1728,(R u37 (R u21 Z2719 21) 37),Z3915⟩,⟨Z897,(R u37 Z1915 37),(R u57 Z3111 57),Z4111⟩⟩,⟨⟨Z156,(R u21 Z1142 21),Z2242,Z3543⟩,⟨Z503,(R u21 Z1449 21),(R u64 Z2449 64),Z3756⟩,⟨Z654,Z1774,(R Z2827 u56 56),Z3963⟩,⟨Z943,(R u101 Z1985 101),(R (R Z3261 u125 125) u128 128),(R Z4140 u112 112)⟩⟩,⟨⟨Z185,(R u32 Z1199 32),(R u37 Z2287 37),Z3613⟩,⟨Z531,Z1546,Z2618,Z3789⟩,⟨Z750,Z1825,(R (R u120 Z2910 120) u128 128),Z4014⟩,⟨Z989,Z2050,Z3328,Z989⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1041,Z2191,Z3437⟩,⟨Z366,(R Z1313 u58 58),Z2362,Z3660⟩,⟨Z587,(R u64 (R u32 Z1626 32) 64),(R u120 Z2678 120),Z3864⟩,⟨Z814,(R u101 Z1890 101),(R u57 Z3001 57),Z4058⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1104 85),Z2226,Z3505⟩,⟨Z472,(R (R Z1393 u89 89) u123 123),Z2406,Z3718⟩,⟨Z618,Z1735,(R Z2777 u56 56),Z3929⟩,⟨Z903,(R u101 Z1937 101),Z3158,Z4121⟩⟩,⟨⟨Z161,(R u85 Z1156 85),Z2258,Z3560⟩,⟨Z513,(R u85 Z1475 85),Z2511,Z3760⟩,⟨Z697,Z1788,(R u120 Z2839 120),Z3973⟩,⟨Z954,(R u101 Z1998 101),(R u64 (R u32 Z3274 32) 64),Z4146⟩⟩,⟨⟨Z258,(R u120 Z1221 120),(R u101 Z2304 101),Z3617⟩,⟨Z538,(R u32 Z1559 32),(R (R Z2641 u113 113) u123 123),Z3813⟩,⟨Z775,Z1844,(R u57 Z2922 57),(R Z4025 u112 112)⟩,⟨(R Z1011 u28 28),(R u57 Z2070 57),Z3341,(R Z1011 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1019,Z2124,Z3375⟩,⟨Z289,(R u57 Z1242 57),Z2335,Z3637⟩,⟨Z546,Z1595,Z2647,Z3825⟩,⟨(R u32 Z785 32),Z1867,(R u57 Z2927 57),Z4034⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1060 85),Z2201,Z3452⟩,⟨Z403,(R Z1363 u28 28),(R Z2381 u112 112),Z3668⟩,⟨Z596,(R u37 (R u1 Z1678 1) 37),Z2688,Z3872⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1906 37),(R u57 Z3013 57),Z4097⟩⟩,⟨⟨(R u65 Z129 65),Z1128,Z2234,Z3515⟩,⟨Z479,Z1434,Z2425,Z3742⟩,⟨(R Z643 u5 5),Z1754,(R u120 Z2794 120),Z3944⟩,⟨Z922,(R u37 Z1959 37),(R Z3183 u58 58),Z4132⟩⟩,⟨⟨Z175,(R u85 Z1170 85),(R Z2270 u112 112),Z3569⟩,⟨Z519,(R u32 Z1511 32),(R Z2563 u58 58),Z3775⟩,⟨Z723,Z1800,(R u120 Z2886 120),Z3986⟩,⟨Z970,Z2022,Z3318,Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1032,(R Z2140 u58 58),Z3410⟩,⟨Z334,Z1256,Z2341,Z3645⟩,⟨Z551,Z1599,Z2656,Z3841⟩,⟨Z790,(R u37 Z1873 37),(R u122 (R u121 Z2974 121) 122),Z4048⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1078 21),(R (R Z2219 u105 105) u123 123),Z3462⟩,⟨(R u1 Z417 1),Z1367,Z2388,Z3707⟩,⟨Z611,Z1723,Z2693,Z3895⟩,⟨Z883,(R u37 Z1911 37),(R (R Z3076 u28 28) u58 58),Z4103⟩⟩,⟨⟨Z150,(R u21 Z1133 21),Z2238,Z3522⟩,⟨Z496,(R Z1441 u96 96),(R Z2430 u112 112),Z3749⟩,⟨Z648,Z1770,Z2806,Z3958⟩,⟨Z934,(R u37 Z1970 37),(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z4136 u112 112)⟩⟩,⟨⟨Z182,(R u32 Z1190 32),Z2276,Z3577⟩,⟨Z525,Z1519,Z2615,Z3783⟩,⟨Z737,Z1817,(R (R u120 Z2907 120) u128 128),Z4011⟩,⟨Z985,(R u120 Z2043 120),Z3323,Z4165⟩⟩⟩,⟨⟨⟨Z35,Z1038,(R Z2165 u105 105),Z3432⟩,⟨(R Z352 u69 69),(R (R Z1310 u28 28) u58 58),Z2347,Z3654⟩,⟨Z557,(R u64 (R u32 Z1616 32) 64),Z2663,Z3861⟩,⟨(R u32 Z797 32),(R u37 Z1885 37),(R u122 (R u121 Z2978 121) 122),Z4055⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1085 21),Z2223,Z3495⟩,⟨Z463,(R (R Z1389 u89 89) u123 123),Z2399,Z3713⟩,⟨Z615,Z1729,(R u37 (R u21 Z2720 21) 37),Z3916⟩,⟨Z898,(R u101 Z1932 101),(R u57 Z3112 57),Z4112⟩⟩,⟨⟨Z158,(R u21 Z1143 21),Z2251,Z3546⟩,⟨Z508,(R u21 Z1456 21),(R u64 Z2451 64),Z3757⟩,⟨Z671,Z1775,(R Z2830 u56 56),Z3964⟩,⟨Z944,(R u101 Z1995 101),(R (R Z3262 u123 123) u128 128),Z4141⟩⟩,⟨⟨Z186,(R Z1205 u56 56),(R u37 Z2290 37),Z3614⟩,⟨Z532,Z1553,Z2619,Z3791⟩,⟨Z770,Z1839,(R (R u120 Z2911 120) u128 128),Z4017⟩,⟨Z990,(R u120 Z2053 120),Z3331,Z990⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1044 21),Z2192,Z3439⟩,⟨Z377,(R (R Z1314 u28 28) u58 58),Z2365,Z3661⟩,⟨(R Z588 u28 28),(R u32 (R Z1627 u28 28) 32),(R u120 Z2679 120),Z3866⟩,⟨(R (R Z826 u96 96) u112 112),(R u101 Z1891 101),(R u57 Z3002 57),Z4062⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1106 85),Z2227,Z3508⟩,⟨Z473,Z1423,Z2408,Z3721⟩,⟨Z619,Z1749,(R u120 Z2790 120),(R Z3931 u112 112)⟩,⟨Z906,(R u101 Z1938 101),Z3166,Z4122⟩⟩,⟨⟨Z163,(R u85 Z1157 85),Z2259,Z3563⟩,⟨Z515,(R (R Z1496 u89 89) u125 125),Z2541,Z3763⟩,⟨Z712,Z1791,(R u120 Z2840 120),Z3974⟩,⟨Z956,(R u101 Z1999 101),(R u64 (R u32 Z3277 32) 64),Z4147⟩⟩,⟨⟨(R Z270 u5 5),(R u120 Z1224 120),(R u101 Z2317 101),Z3619⟩,⟨Z541,(R u32 Z1560 32),(R (R Z2642 u113 113) u123 123),Z3816⟩,⟨(R u32 Z780 32),Z1849,(R u57 Z2923 57),Z4028⟩,⟨(R Z1013 u28 28),(R u57 Z2074 57),Z3351,(R Z1013 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1020,Z2132,Z3380⟩,⟨Z293,(R u57 Z1245 57),Z2336,Z3639⟩,⟨Z547,Z1596,Z2649,Z3830⟩,⟨(R u32 Z787 32),Z1868,(R u57 Z2928 57),(R Z4041 u112 112)⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1062 85),Z2214,Z3454⟩,⟨Z404,(R Z1364 u28 28),Z2382,Z3670⟩,⟨Z597,(R u101 (R u65 Z1692 65) 101),(R u120 Z2690 120),Z3874⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1907 37),(R u57 Z3014 57),Z4098⟩⟩,⟨⟨(R u65 Z130 65),Z1129,Z2235,Z3517⟩,⟨Z481,Z1435,Z2426,Z3745⟩,⟨(R Z644 u5 5),Z1760,(R u120 Z2795 120),Z3950⟩,⟨Z923,(R u37 Z1960 37),(R (R Z3208 u125 125) u128 128),(R Z4133 u112 112)⟩⟩,⟨⟨Z176,Z1182,(R Z2271 u112 112),Z3570⟩,⟨Z520,(R u32 Z1512 32),(R Z2565 u58 58),Z3776⟩,⟨Z724,Z1801,(R u120 Z2888 120),(R Z3999 u112 112)⟩,⟨Z971,Z2029,Z3319,Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1035,(R Z2141 u58 58),Z3412⟩,⟨Z335,Z1288,Z2342,Z3651⟩,⟨Z554,(R Z1600 u96 96),Z2657,Z3854⟩,⟨(R u32 Z793 32),(R u37 Z1875 37),(R u122 (R u121 Z2975 121) 122),Z4049⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1079 21),(R (R Z2220 u105 105) u123 123),Z3467⟩,⟨Z429,Z1372,Z2389,Z3708⟩,⟨Z612,Z1726,(R u37 (R u21 Z2710 21) 37),Z3897⟩,⟨Z894,(R u37 Z1912 37),(R (R Z3103 u123 123) u128 128),Z4104⟩⟩,⟨⟨Z151,(R u21 Z1140 21),Z2239,Z3524⟩,⟨Z498,(R Z1446 u96 96),(R u64 Z2438 64),Z3750⟩,⟨Z650,Z1771,Z2823,Z3959⟩,⟨Z936,(R u37 Z1971 37),(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z4138 u112 112)⟩⟩,⟨⟨Z183,(R u32 Z1193 32),(R u37 Z2278 37),Z3578⟩,⟨Z528,Z1536,Z2616,Z3784⟩,⟨Z743,Z1818,(R u120 Z2908 120),Z4012⟩,⟨Z986,(R u120 Z2047 120),Z3325,Z4166⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1039,Z2170,Z3433⟩,⟨Z353,(R (R Z1311 u28 28) u58 58),Z2348,Z3656⟩,⟨Z558,(R u64 (R u32 Z1621 32) 64),(R u120 Z2674 120),Z3862⟩,⟨Z804,(R u37 (R Z1888 u5 5) 37),(R u122 (R u121 Z2979 121) 122),(R Z4056 u112 112)⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1086 21),Z2224,Z3500⟩,⟨Z469,(R (R Z1390 u89 89) u123 123),Z2400,Z3715⟩,⟨Z616,Z1732,Z2753,Z3919⟩,⟨Z899,(R u101 Z1933 101),(R u57 Z3124 57),Z4114⟩⟩,⟨⟨Z159,(R u21 Z1144 21),Z2253,Z3547⟩,⟨Z511,(R u21 Z1461 21),Z2457,Z3758⟩,⟨Z681,Z1782,(R u120 Z2837 120),Z3971⟩,⟨Z945,(R u101 Z1996 101),(R u64 (R u32 Z3268 32) 64),Z4142⟩⟩,⟨⟨Z187,(R u120 Z1215 120),(R u37 Z2294 37),Z3615⟩,⟨Z533,(R u32 Z1554 32),Z2630,Z3792⟩,⟨Z771,Z1842,(R u57 Z2920 57),Z4018⟩,⟨Z992,(R u120 Z2056 120),Z3337,Z992⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1046 21),Z2193,Z3445⟩,⟨Z400,Z1341,Z2373,Z3663⟩,⟨(R Z589 u28 28),(R u37 (R u1 Z1666 1) 37),(R u120 Z2680 120),Z3868⟩,⟨(R (R Z827 u96 96) u112 112),(R u101 Z1895 101),(R u57 Z3003 57),Z4063⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1107 85),Z2228,Z3509⟩,⟨Z474,Z1428,Z2420,Z3722⟩,⟨Z621,Z1750,(R u120 Z2791 120),Z3937⟩,⟨Z908,(R u101 Z1941 101),(R u64 Z3172 64),(R Z4124 u112 112)⟩⟩,⟨⟨Z164,(R u85 Z1166 85),Z2263,Z3564⟩,⟨Z516,Z1500,Z2551,Z3764⟩,⟨Z718,Z1796,(R u120 Z2841 120),Z3978⟩,⟨Z957,Z2011,(R u64 (R u32 Z3280 32) 64),Z4151⟩⟩,⟨⟨(R Z272 u5 5),(R u120 Z1227 120),(R (R Z2325 u105 105) u125 125),Z3620⟩,⟨Z542,Z1571,(R (R Z2644 u113 113) u123 123),Z3817⟩,⟨Z782,Z1853,(R u57 Z2924 57),Z4031⟩,⟨(R Z1014 u28 28),(R u57 Z2080 57),Z3353,(R Z1014 u28 28)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
