import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s1538428 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 876640) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12282306727) (lf 53331750363153) (lf 3375433)) (node (lf 7379454317793297612932) (lf 62125695639569) (lf 68725718491165) (lf 3187075)) (node (lf 17044108140563) (lf 68723570810909) (lf 68727060930637) (lf 10469900316)) (node (lf 8117414155484147122316) (lf 13490512007) (lf 14020088513050675347516) (lf 116560312827956))) (node (node (node (lf 10000343173) (lf 1015920) (lf 10000343173) (lf 10000343173)) (lf 92919873962120) (lf 12544200348022960848916) (lf 3473749)) (node (lf 927837190414786694) (lf 12550824083) (lf 105785658223678075989245982) (lf 83572547584016)) (node (lf 118208171548823) (lf 11732412989545260630046) (lf 62129856913489) (lf 10604118046)) (node (lf 53328528793625) (lf 12175328519692063703106) (lf 3350935) (lf 12214689846))) (node (node (lf 10134610055) (lf 7315267629) (lf 14967038151) (lf 3440993)) (node (lf 12013756563) (lf 3691405335) (lf 107598678076771388835266596) (lf 85772107743256)) (node (lf 1677910025) (lf 581699) (lf 1007667) (lf 14362632278)) (node (lf 319523) (lf 15906513101) (lf 3293467) (lf 1597547))) (node (node (lf 40134926016521) (lf 7449600047) (lf 1810525) (lf 3309933)) (node (lf 99516071190675) (lf 171527438237736) (lf 62129454227529) (lf 10201464856)) (node (lf 102815008792731) (lf 97926681115943859833552900) (lf 7852564533) (lf 11274838056)) (node (lf 125905692598437) (lf 14027448519) (lf 3424565) (lf 117661971955796)))) (node (node (node (node (lf 1597573) (lf 1032288) (lf 1597573) (lf 1597573)) (lf 11745419399) (lf 114912791199944) (lf 3490121)) (node (lf 86321394720901) (lf 11879702673) (lf 121510263619740) (lf 3416479)) (node (lf 30238247673863) (lf 12685107357) (lf 110016382146554406048989228) (lf 10940039198)) (node (lf 86441664369572614550798358) (lf 7896134315035445444742) (lf 14020088509751603462204) (lf 12080472116))) (node (node (lf 11074117765) (lf 385059) (lf 14295916741) (lf 3408215)) (node (lf 6493974569610265067656) (lf 4094074901) (lf 12986944728738600452128) (lf 10939924496)) (node (lf 118208171532435) (lf 12819292319) (lf 13577312605488510795824) (lf 11275624488)) (node (lf 53328528744465) (lf 1925325) (lf 3482023) (lf 12214845494))) (node (node (lf 13355901063) (lf 12685025453) (lf 1761493) (lf 3539297)) (node (lf 46731190509587) (lf 105015642841255) (lf 129757741859012) (lf 92369177608216)) (node (lf 10330320810210796666888) (lf 1630403) (lf 111830139851395718072385586) (lf 15302156388)) (node (lf 1368227) (lf 15906611405) (lf 3326245) (lf 1597564))) (node (node (lf 110510650499207) (lf 12819226791) (lf 68725718605909) (lf 3309935)) (node (lf 86321931657349) (lf 12685107355) (lf 1621357445551554600) (lf 10469269532)) (node (lf 102815008776339) (lf 125907840311429) (lf 7986667575) (lf 117659019165736)) (node (lf 99517413499013) (lf 14966972615) (lf 3211577) (lf 15772319828)))) (node (node (node (node (lf 873787397950718084) (lf 15301836900) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288670245) (lf 5704933395) (lf 3260747)) (node (lf 95118293049477) (lf 797232803100295312) (lf 53332690001999) (lf 3539325)) (node (lf 47832446984211) (lf 12684992669) (lf 1957999) (lf 13087522846)) (node (lf 7010483411371519295630) (lf 12101424440460528091144) (lf 14093884496544365527102) (lf 12080627764))) (node (node (lf 13221798021) (lf 1417379) (lf 47834326425623) (lf 3539287)) (node (lf 7674638256168252833928) (lf 99517816152213) (lf 1859683) (lf 13087408144)) (node (lf 118209782210711) (lf 1564861) (lf 1007733) (lf 12215148598)) (node (lf 88521357598865) (lf 1053962173398220994) (lf 3244303) (lf 14228676692))) (node (node (lf 22541666164743) (lf 11611185293) (lf 1745049) (lf 3375461)) (node (lf 46730922074117) (lf 104465887019158) (lf 129757741613220) (lf 13087473688)) (node (lf 10268876937) (lf 46734412161093) (lf 1859795) (lf 917539)) (node (lf 55528357437477) (lf 5436465223) (lf 3244331) (lf 117661166649416))) (node (node (lf 92918464454789) (lf 16040583343) (lf 68725987057749) (lf 3457393)) (node (lf 117110136316053) (lf 16845889723) (lf 1007723) (lf 100066027552796)) (node (lf 33537051025429) (lf 8412670172895966150788) (lf 8389615675) (lf 15771959336)) (node (lf 6641602578041397330052) (lf 16040714383) (lf 3277119) (lf 14362083414)))) (node (node (node (node (lf 4630585349) (lf 1015915) (lf 4630585349) (lf 4630585349)) (lf 92919941079177) (lf 14430134419) (lf 3293521)) (node (lf 96217938927759) (lf 12550840499) (lf 69825498701855) (lf 3441023)) (node (lf 87421443301523) (lf 69823216705567) (lf 16040714415) (lf 10603986974)) (node (lf 8191210140627843072142) (lf 13490512069) (lf 3227907) (lf 116560447045686))) (node (node (lf 4764917767) (lf 1053944579064430754) (lf 12618104422856248672278) (lf 3211615)) (node (lf 10403094675) (lf 99517749035156) (lf 59930162520133) (lf 9664462864)) (node (lf 1253401) (lf 1548449) (lf 974931) (lf 13423108168)) (node (lf 10805813393) (lf 7315529805) (lf 3408153) (lf 1597536))) (node (node (lf 22541666164741) (lf 1433647) (lf 104576584825608357357961242) (lf 3506533)) (node (lf 46732801122309) (lf 3691421737) (lf 15973761190) (lf 10201333784)) (node (lf 50029859676187) (lf 55530236715013) (lf 8389566565) (lf 1032227)) (node (lf 55528894275589) (lf 5302181903) (lf 3178801) (lf 15772221512))) (node (node (lf 110512261177481) (lf 62125695688745) (lf 68725987057693) (lf 3424627)) (node (lf 117110136283269) (lf 1548349) (lf 2056427) (lf 117658213859356)) (node (lf 6936696433977169445004) (lf 12027628456416746422278) (lf 68727732019261) (lf 100067638165556)) (node (lf 100617059377319) (lf 62128917192783) (lf 3178821) (lf 14362214486))))) (node (node (node (node (node (lf 1106053) (lf 1925216) (lf 1106053) (lf 1106053)) (lf 11342766215) (lf 62127843385361) (lf 3408201)) (node (lf 24740152582149) (lf 11215841098488869093392) (lf 121510666338508) (lf 3219847)) (node (lf 47830433718291) (lf 68723570745373) (lf 68727060930605) (lf 10469998620)) (node (lf 8117414157133615890572) (lf 14430101703) (lf 14020088513050675216444) (lf 117659824472116))) (node (node (node (lf 11074084997) (lf 1032304) (lf 11074084997) (lf 11074084997)) (lf 96768366002312) (lf 12544308438262509879316) (lf 3490133)) (node (lf 927837191354310790) (lf 6863008549520194945170) (lf 122610177982670) (lf 85771570872336)) (node (lf 100615582834823) (lf 12819325111) (lf 62129722695761) (lf 10604216350)) (node (lf 53328528793617) (lf 1695949) (lf 3391749) (lf 15772074038))) (node (node (lf 11208351879) (lf 7315365933) (lf 14430036119) (lf 3473761)) (node (lf 14161240211) (lf 4228309015) (lf 107598678076773038304034852) (lf 86871619387416)) (node (lf 2214797333) (lf 680003) (lf 811091) (lf 786467)) (node (lf 417827) (lf 14832738501) (lf 3522845) (lf 917571))) (node (node (lf 40134926082057) (lf 11879702695) (lf 53332555817045) (lf 3211631)) (node (lf 99516339626131) (lf 1531963) (lf 62129454227497) (lf 10201563160)) (node (lf 120407194837147) (lf 125908377215173) (lf 7852433461) (lf 13087604776)) (node (lf 99517145063557) (lf 14966989007) (lf 3522869) (lf 14227865684)))) (node (node (node (node (lf 1204359) (lf 15301697636) (lf 1204359) (lf 1204359)) (lf 12282290311) (lf 1728595) (lf 3162443)) (node (lf 95117487743109) (lf 11879686313) (lf 1826911) (lf 3441021)) (node (lf 47830433718279) (lf 103916399665309) (lf 110016824868412175078228012) (lf 92369580261406)) (node (lf 86441664369572614550798350) (lf 1646665) (lf 14093884496544902529118) (lf 15772057652))) (node (node (lf 13221601413) (lf 483363) (lf 14295802005) (lf 3424599)) (node (lf 7674638247921714299016) (lf 93091568025196665124454420) (lf 1585320401457348640) (lf 92368640737296)) (node (lf 118209782145171) (lf 12819226783) (lf 13577312605488242360368) (lf 12080021539)) (node (lf 10625473221738958618640) (lf 1695939) (lf 3547567) (lf 13422362691))) (node (node (lf 13356032135) (lf 11879686285) (lf 1761481) (lf 3228003)) (node (lf 46732801122323) (lf 100617327796375) (lf 129757741858980) (lf 98966247473176)) (node (lf 10268893333) (lf 1728707) (lf 2056419) (lf 876579)) (node (lf 1466531) (lf 14832738445) (lf 3522857) (lf 1032259))) (node (node (lf 92919001325703) (lf 11745419407) (lf 51133398294557) (lf 3342703)) (node (lf 99516339658901) (lf 16845873339) (lf 893035) (lf 10940022812)) (node (lf 981886983818403986) (lf 125908377182341) (lf 2056315) (lf 11275075624)) (node (lf 125906229502117) (lf 16040714439) (lf 3309881) (lf 14227996756)))) (node (node (node (node (lf 1089541) (lf 15301853284) (lf 1089541) (lf 1089541)) (lf 3288670217) (lf 6107619411) (lf 3293515)) (node (lf 918828891648401540) (lf 3691421747) (lf 69825498701911) (lf 3359103)) (node (lf 47830836371463) (lf 103915996946589) (lf 69826572574799) (lf 109961766567966)) (node (lf 8191075032088930599054) (lf 12101532526851584983048) (lf 14093884494345342271550) (lf 12214362166))) (node (node (lf 1105927) (lf 1532077) (lf 52232641372183) (lf 3391835)) (node (lf 1543675923) (lf 103915996881045) (lf 13060772240729089523746) (lf 109960827043856)) (node (lf 118209782145159) (lf 1564849) (lf 958547) (lf 548899)) (node (lf 10805829785) (lf 1679437) (lf 3178773) (lf 14362001475))) (node (node (lf 40133852209159) (lf 15906218149) (lf 1646745) (lf 3391845)) (node (lf 46732801155093) (lf 100617260679318) (lf 15235342503) (lf 109961363914776)) (node (lf 720660063086346376) (lf 55530505183301) (lf 1859763) (lf 1335408)) (node (lf 55528894308389) (lf 6376005711) (lf 3309867) (lf 13422559304))) (node (node (lf 110510650499205) (lf 16040452239) (lf 53332555767837) (lf 3482023)) (node (lf 99516339626117) (lf 12550824091) (lf 1941739) (lf 13087506460)) (node (lf 33537319477269) (lf 1630279) (lf 8523833435) (lf 11275206696)) (node (lf 8412490009117514285188) (lf 1712209) (lf 3309887) (lf 125358687682646)))) (node (node (node (node (lf 4630683653) (lf 1925244) (lf 4630683653) (lf 4630683653)) (lf 97318121808009) (lf 8043744303020015894674) (lf 3375445)) (node (lf 113810124972175) (lf 12148170899) (lf 69825364451415) (lf 3473791)) (node (lf 100615582834835) (lf 69823216672815) (lf 131407344681134) (lf 125354929586206)) (node (lf 8191210140077751713934) (lf 13490512009) (lf 3252619) (lf 117659958689846))) (node (node (lf 10134560903) (lf 1417261) (lf 12618104419007622332438) (lf 3318163)) (node (lf 14161191059) (lf 846776247694688404) (lf 107598678076773038304280644) (lf 9664593936)) (node (lf 18143619768341) (lf 1450145) (lf 974899) (lf 14227767331)) (node (lf 10805780625) (lf 5167947789) (lf 3424537) (lf 15301640259))) (node (node (lf 40133852209157) (lf 3288719399) (lf 14967070875) (lf 3228009)) (node (lf 83417800140907063963435012) (lf 3691421721) (lf 15168225446) (lf 125354526933016)) (node (lf 10404224882845128286226) (lf 55531042086981) (lf 8389566549) (lf 1335422)) (node (lf 88253503491431971867082756) (lf 7449862223) (lf 3211569) (lf 13422690376))) (node (node (lf 110512261243017) (lf 62125695688721) (lf 68725718556749) (lf 3506547)) (node (lf 7822122132367603810436) (lf 68723570860085) (lf 1941613) (lf 10469769244)) (node (lf 8117288054694580748428) (lf 12027664488512300269574) (lf 68727329366077) (lf 12080144436)) (node (lf 96218610196615) (lf 53331750395977) (lf 3227973) (lf 14362312790))))) (node (node (node (node (node (lf 1204357) (lf 917600) (lf 1204357) (lf 1204357)) (lf 100617059360903) (lf 62128917192721) (lf 3424585)) (node (lf 9887797121270329483268) (lf 11879702697) (lf 121510666338460) (lf 3375485)) (node (lf 17044108140551) (lf 11658617006051033448476) (lf 68726792429645) (lf 10470015004)) (node (lf 1302559) (lf 13893165191) (lf 14020088513050138345532) (lf 12080382004))) (node (node (node (lf 13221568645) (lf 1032316) (lf 13221568645) (lf 13221568645)) (lf 96768365985928) (lf 12544308434414017740820) (lf 3539285)) (node (lf 44531361882121) (lf 1482805) (lf 53332555735073) (lf 86871082516496)) (node (lf 118209782161559) (lf 12819325087) (lf 13577312605488510992464) (lf 10604232734)) (node (lf 53328528777241) (lf 1679555) (lf 3416479) (lf 12214730806))) (node (node (lf 13355835527) (lf 90673421238059478307602444) (lf 122609976533143) (lf 3490145)) (node (lf 7748434236364146507923) (lf 34638307680279) (lf 125909316706469) (lf 10200834072)) (node (lf 1677893641) (lf 811075) (lf 811059) (lf 1335392)) (node (lf 811043) (lf 15906480325) (lf 3522847) (lf 1597552))) (node (node (lf 84122371432583) (lf 12819243183) (lf 68725987057755) (lf 3244399)) (node (lf 117108525670547) (lf 4228358203) (lf 57731139051561) (lf 10201579544)) (node (lf 102814874558611) (lf 125907571875973) (lf 8523800663) (lf 109962437656616)) (node (lf 125906229469349) (lf 16040730831) (lf 3359031) (lf 125358553464916)))) (node (node (node (node (lf 1335431) (lf 15772450916) (lf 1335431) (lf 1335431)) (lf 6715398561535624495238) (lf 5839167571) (lf 3195211)) (node (lf 95118293082253) (lf 11879686289) (lf 53332690034775) (lf 3473789)) (node (lf 47832447000599) (lf 12685058221) (lf 130307497500845) (lf 98966650126366)) (node (lf 105014032031895) (lf 57729259987013) (lf 14093884496544902529086) (lf 12080513076))) (node (node (lf 11074183301) (lf 10994736881380318609442) (lf 990909030104334484) (lf 3473751)) (node (lf 7674638256168252850316) (lf 103915996995749) (lf 1585320401457250336) (lf 98965710602256)) (node (lf 100615985488007) (lf 105015911309471) (lf 13577312604388730732592) (lf 12080930868)) (node (lf 88521357631641) (lf 1794255) (lf 3383707) (lf 13423370312))) (node (node (lf 7305658333200028598407) (lf 15906250925) (lf 1761433) (lf 3309923)) (node (lf 29139004497941) (lf 105015642742935) (lf 125909249589412) (lf 100065759117336)) (node (lf 10805780631) (lf 1859779) (lf 2056403) (lf 1925155)) (node (lf 1859747) (lf 15906480269) (lf 3162411) (lf 1597566))) (node (node (lf 110512261111943) (lf 16040452263) (lf 68725718605853) (lf 3375473)) (node (lf 117108525703317) (lf 12819325107) (lf 909419) (lf 92369446043676)) (node (lf 981886983952621714) (lf 7822338331541218279556) (lf 8523849851) (lf 125355600674856)) (node (lf 125905692565637) (lf 13893165199) (lf 3178813) (lf 14228095060)))) (node (node (node (node (lf 1409359877) (lf 917611) (lf 1409359877) (lf 1409359877)) (lf 89464347790445215167578120) (lf 5839151123) (lf 3342667)) (node (lf 9961593105863934074886) (lf 3691405331) (lf 53332690001951) (lf 3383707)) (node (lf 47832447049751) (lf 1564735) (lf 69826572574767) (lf 116558836432926)) (node (lf 8191210140627843104918) (lf 12101532530700077023240) (lf 3162371) (lf 13087719478))) (node (node (lf 4764803079) (lf 1532079) (lf 12618104422856248672326) (lf 3440987)) (node (lf 5570224147) (lf 103366241173668) (lf 1876195) (lf 116557896908816)) (node (lf 7895918115861830975622) (lf 1564833) (lf 1007735) (lf 1597475)) (node (lf 10805829777) (lf 5436448837) (lf 3227925) (lf 14362894422))) (node (node (lf 40134925950983) (lf 15906349229) (lf 117661972889752) (lf 3424613)) (node (lf 46731190509573) (lf 104465886920854) (lf 16040648871) (lf 116558433779736)) (node (lf 1269787) (lf 55531042054213) (lf 1728691) (lf 1015843)) (node (lf 55528088969221) (lf 7449747535) (lf 3326251) (lf 125357748158536))) (node (node (lf 92919001325701) (lf 8781505959783715618958) (lf 68725987057741) (lf 3359091)) (node (lf 117108525670533) (lf 16845856923) (lf 1958123) (lf 109961632350236)) (node (lf 85837127663781805736280084) (lf 47834058006599) (lf 8523833403) (lf 11275305000)) (node (lf 8412526040113556504708) (lf 53331750412361) (lf 3350935) (lf 14362173526)))) (node (node (node (node (lf 78582687194285503361908741) (lf 1032299) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 792726454291169416) (lf 1744981) (lf 3391829)) (node (lf 96217938911367) (lf 12550856883) (lf 69825364418639) (lf 3506559)) (node (lf 87421443301511) (lf 69823216672799) (lf 62129856946281) (lf 10604077086)) (node (lf 1318945) (lf 13490495625) (lf 3293443) (lf 12214599734))) (node (node (lf 11208302727) (lf 3288703013) (lf 12618104422856248573974) (lf 3375457)) (node (lf 10403111059) (lf 103366241058964) (lf 107598678076773038304280612) (lf 9664692240)) (node (lf 1677910037) (lf 104466222547104) (lf 1007715) (lf 14228414548)) (node (lf 1335331) (lf 7315628109) (lf 3522841) (lf 15302418532))) (node (node (lf 40134925950981) (lf 4228259887) (lf 14698569883) (lf 3178861)) (node (lf 83418980732527781374738436) (lf 3691323417) (lf 15973531814) (lf 10201423896)) (node (lf 10404369013426501148690) (lf 55531042021381) (lf 8389566517) (lf 98967321215016)) (node (lf 99517413531813) (lf 7449731087) (lf 3326257) (lf 13422788680))) (node (node (lf 7379382255801213173892) (lf 62125695672361) (lf 51132995575837) (lf 3252619)) (node (lf 7822230218758660702340) (lf 68723570860061) (lf 68727060930661) (lf 125354795368476)) (node (lf 8117414157133615939732) (lf 13893181639) (lf 68726792364093) (lf 13087703092)) (node (lf 11745435815) (lf 62128917192781) (lf 3227975) (lf 14362329174))))) (node (node (node (node (node (lf 1335429) (lf 1015904) (lf 1335429) (lf 1335429)) (lf 12282355879) (lf 101553901283135817486237712) (lf 3457353)) (node (lf 9887797121271134814221) (lf 97318524493969) (lf 121510666272924) (lf 3391869)) (node (lf 47830836387863) (lf 12685107381) (lf 68726792429613) (lf 10603487262)) (node (lf 34636831121431) (lf 14430036103) (lf 114852565098911132447113276) (lf 125356405981236))) (node (node (lf 10000375941) (lf 483373) (lf 12544308438262509764628) (lf 3359063)) (node (lf 26940249612297) (lf 33538661834773) (lf 1585320401457348688) (lf 9663963152)) (node (lf 100615985488019) (lf 12819292335) (lf 13577312605488510992432) (lf 11274616867)) (node (lf 53328528777233) (lf 1794253) (lf 3449251) (lf 12214829110))) (node (node (lf 11208417415) (lf 11879686309) (lf 999917328870719638) (lf 3514795)) (node (lf 1220629) (lf 93696104730988573316399126) (lf 130307497435301) (lf 10939990040)) (node (lf 2214797321) (lf 1614019) (lf 679987) (lf 15301640227)) (node (lf 1351843) (lf 13758931085) (lf 3326241) (lf 1015875))) (node (node (lf 92918464454791) (lf 16040468655) (lf 53332555816989) (lf 3285391)) (node (lf 117110136283283) (lf 12819341499) (lf 62129453998121) (lf 86871887822876)) (node (lf 120407060603027) (lf 125908377247941) (lf 8523800631) (lf 116559507521576)) (node (lf 125905424130181) (lf 14027448463) (lf 3522871) (lf 14227955796)))) (node (node (node (node (lf 1335443) (lf 15301738596) (lf 1335443) (lf 1335443)) (lf 1384489) (lf 6107603027) (lf 3244363)) (node (lf 112710479126669) (lf 11879653521) (lf 69825498701915) (lf 3506557)) (node (lf 47830836371475) (lf 12685058205) (lf 130307833036972) (lf 100066161770526)) (node (lf 105014032031887) (lf 12101532530700077023300) (lf 14093884496544902398014) (lf 12080611380))) (node (node (lf 13221666949) (lf 1433773) (lf 1761367) (lf 3490135)) (node (lf 7674638256168252850312) (lf 103915996995733) (lf 1585320401323032608) (lf 100065222246416)) (node (lf 118208171532423) (lf 105015642808479) (lf 974965) (lf 12214255651)) (node (lf 10805829789) (lf 1925327) (lf 3178765) (lf 14227767363))) (node (node (lf 1122313) (lf 12684992677) (lf 1745097) (lf 3342691)) (node (lf 46731190542357) (lf 104465887019174) (lf 1062975421309026468) (lf 10201096216)) (node (lf 10268893321) (lf 1613893) (lf 2056371) (lf 1335403)) (node (lf 1351717) (lf 1695823) (lf 3195179) (lf 116561655005256))) (node (node (lf 84122371432581) (lf 12819226767) (lf 53332555767885) (lf 3408241)) (node (lf 99516071190661) (lf 12819325083) (lf 876643) (lf 98966515908636)) (node (lf 1286173) (lf 8412634141899923931268) (lf 8389615707) (lf 11275165736)) (node (lf 125906229436549) (lf 16040845519) (lf 3211583) (lf 14228111444)))) (node (node (node (node (lf 2483101701) (lf 1925232) (lf 2483101701) (lf 2483101701)) (lf 97318121824421) (lf 14295916691) (lf 3359055)) (node (lf 87420906365063) (lf 12282405043) (lf 69825498701903) (lf 3408255)) (node (lf 47832446984199) (lf 69823216705591) (lf 13503521126143666798638) (lf 117658348077086)) (node (lf 8191210140627843104910) (lf 12101532530700077006856) (lf 3187075) (lf 109963377180726))) (node (node (lf 1543626759) (lf 1532067) (lf 12617996332616565440534) (lf 3490139)) (node (lf 10134659219) (lf 103366241173652) (lf 1876069) (lf 117657408552976)) (node (lf 7896026202252887867526) (lf 1548465) (lf 974947) (lf 13422362659)) (node (lf 10805813401) (lf 6241787981) (lf 3375385) (lf 786499))) (node (node (lf 40133315338245) (lf 8707709976289488437388) (lf 6241869907) (lf 3457381)) (node (lf 46732801187861) (lf 855784546461073558) (lf 15973761222) (lf 117657945423896)) (node (lf 32437673631771) (lf 46734143692805) (lf 137454121795762) (lf 1335420)) (node (lf 29140078338053) (lf 7449731143) (lf 3457325) (lf 13422649416))) (node (node (lf 92919001391241) (lf 1450033) (lf 53332555702301) (lf 3391859)) (node (lf 117110136348821) (lf 9224227824150620029082) (lf 1925347) (lf 116558702215196)) (node (lf 85837127663781805736230924) (lf 47833655336967) (lf 138004414546106) (lf 11275321384)) (node (lf 1368103) (lf 62127843434569) (lf 3547567) (lf 15772336214)))) (node (node (node (node (lf 9463472261) (lf 1925246) (lf 9463472261) (lf 9463472261)) (lf 96768366002340) (lf 12544308438262509879364) (lf 3424597)) (node (lf 113811198828687) (lf 12282388627) (lf 69825364418591) (lf 3539327)) (node (lf 100615985504407) (lf 69823216607263) (lf 62129856946257) (lf 15771877406)) (node (lf 53328528793629) (lf 936859236700815496) (lf 3326211) (lf 125356540198966))) (node (node (lf 13355786375) (lf 4094042157) (lf 14430134471) (lf 3408225)) (node (lf 14161207443) (lf 1499191) (lf 107598678058756990325784612) (lf 9664708624)) (node (lf 2214797335) (lf 565315) (lf 1007699) (lf 14362001443)) (node (lf 303139) (lf 14027432133) (lf 3277083) (lf 1925187))) (node (node (lf 40133852274697) (lf 7449485359) (lf 9224371956933029675162) (lf 3195245)) (node (lf 86321931657363) (lf 3557105689) (lf 130857051930790) (lf 15771828248)) (node (lf 87421711769747) (lf 97926681079912863791333380) (lf 7852564565) (lf 100066832859176)) (node (lf 95119098552453) (lf 100949364644900102929432590) (lf 3391797) (lf 13422805064))) (node (node (lf 7379454313395251101828) (lf 62125695672337) (lf 68725718556701) (lf 3449251)) (node (lf 1237015) (lf 68723570810925) (lf 62129722662989) (lf 10469859356)) (node (lf 8117414157133615939724) (lf 14430052551) (lf 14020088513050675347548) (lf 109963242962996)) (node (lf 100616656707719) (lf 62128917192777) (lf 3342663) (lf 15301640288))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16ee2dd867f0c81 0xaf2413c29705a1 0x163a414c0f303c6 0x159c18e882b8ada) (w 0x20be2068438905b 0x20c62bf853f083d 0x169c2d4868b0c42 0x138426186550cae)) (q (w 0x163a419c4fd06aa 0x194a41ac5390a7e 0x20e633788378d12 0x10de21e8539086d) (w 0x10da21ec3c70125 0xc3c15b483b892a 0x20fe34a8626907b 0x126441648418c02))) (q (q (w 0x211634486869087 0x21262bf88478c7e 0x141423a884b8956 0x14402c8000909b) (w 0x16613980a080a3 0x5b2427c55309b1 0x5b60bd818305d2 0xba629d85470871)) (q (w 0x4229dc40d0845 0x1a4a428c0e101de 0x215634288538d2a 0x159424f85830b1e) (w 0x45421d48578ada 0x19ba42cc40d0ad2 0x14942bf885b908a 0xa7c14e816a90bb)))) (q (q (q (w 0x20ee083883a90bf 0x2186192832b0471 0x1dfc431c44f0f01 0x219e22987ce90cb) (w 0x113c36a486988a2 0x21b643486d310d7 0x1b64437c4530fa5 0x189c34a861a90e3)) (q (w 0x21d6341860c90e7 0x18f243bc1b30e31 0x21ee34988798d2a 0x19d42a4487d895a) (w 0x150c25f46758b5a 0x2206344861c90ff 0x21e431348838c7e 0x136a442c43510f3))) (q (q (w 0x191c32248878402 0x222e33f861e9113 0x10d4446c53f0b15 0x7944068238911f) (w 0x132448c1c703ba 0x6dc37348938406 0x225e0d68190912b 0x8e244cc1dd0471)) (q (w 0x114c3bf489b8516 0x227e0d68192913b 0x184a450c6950cd9 0x8b41d085d30c76) (w 0x229614d82b69147 0x39c00848a781ce 0xf641ee888e9153 0xf760ee82bc87b3))))) (q (q (q (q (w 0x10862108533084d 0x175611685a10ba9 0xb52447c1150de1 0x12ba0ffc32903fe) (w 0xa5c15b48ab8c7e 0x177e34485de915b 0x22be229844d0fa1 0x22c632b86730c41)) (q (w 0x1372459c883095d 0x20d421248b58402 0x16b42d286930c3a 0x1b6a45bc63d0c7e) (w 0x22cc21348b989fa 0x188e32386229177 0x88245ec1ad0e31 0x8b245fc1c70392))) (q (q (w 0x228434948c18ba6 0x230e10182229143 0x231614581dd0449 0x42463c2850445) (w 0x1cc2384c7090e22 0x1c460e481cb05a6 0x2326091811b0021 0x22de24c88b70959)) (q (w 0x23263e688c90f51 0x232e1c1837d0fa1 0x22a2466c67f0d15 0x11e42c148a981f2) (w 0x234642a8580919f 0x11c43f284fd0fd5 0xcf2469c5830b02 0x4246ac26904c6)))) (q (q (q (w 0x1b6a46bc0e901be 0x236627d84fd0996 0x128a46dc3c50a1d 0x6441f4845b88b6) (w 0xd8c26648dd8332 0xe8443a866286c7 0x2bc35048df8a2e 0x19fc31548e1833a)) (q (w 0x1812472c69911c7 0x23a632088e78cfe 0x18447048eb872a 0x18f41ca84ad009e) (w 0x18141ca48e18c02 0x1a8432080610b4e 0x6740da84ad11db 0x3fc36188ef8332))) (q (q (w 0x189c34984371086 0x1b3427388e10b5a 0x98c0fe82070d92 0x23c61ff849304d2) (w 0x23ce18c831f0459 0xe5414680610d41 0x166247ac60111c2 0x42e888f78cfa)) (q (w 0x163c05a811311e6 0x189c3498435086e 0x4c11d88f50b5a 0xa7436180110472) (w 0xd2416888ef053e 0x1b7436286df06e6 0x2d624985650d9e 0xd3c29684c91171)))))) (q (q (q (q (q (w 0x23d41c782770a1e 0x1b7c300866d11c2 0x22e627386e307fe 0x163c07f83150169) (w 0x16b43138693086e 0x83c273820d1172 0x159402581c906e6 0x1b8c2b683ff0926)) (q (w 0xd3c26486da816b 0x15fc1c784fb09fa 0x16942d386870c0a 0x18fc32084791173) (w 0x6740d784ad0d82 0x3fc18a86c30332 0x10dc2c788430a66 0x15943138693086a))) (q (q (w 0x23862b683ff0926 0x29c28a823f0505 0x156429685250b02 0x17642fc836109fa) (w 0x11941d0860b0b2e 0x12b4253801908ea 0x19b43428395071e 0x23842d686010c7a)) (q (w 0xffc24986cf0dba 0x94c28740a78ada 0x8921b0c4c9099a 0x1766287824d04a6) (w 0x10f418481650301 0x85c0f080af0472 0xe4402785d90996 0x67423084790d82)))) (q (q (q (w 0x180431e84ad094e 0xd3c37183ff0392 0x155a0b2c6df06c2 0x3040b481818aee) (w 0x3fc18a86c30336 0x1a4c21b858f1086 0x440b285ad0c4e 0xd84215842906d6)) (q (w 0x1b3405384e10db6 0x23c405a86c90402 0x1b7c0e486e30ada 0xf3c1d683a3083a) (w 0xe241f683e107d2 0x134c22786d30692 0x124c2b283730096 0x183a053c4490dae))) (q (q (w 0x2d61d0800111ee 0x5962d686850afd 0x155c16882f10aed 0x29c3704169853e) (w 0x10a642484a6814f 0x10f62d286870b05 0x12bc424c8470b05 0x226644c82b891c3)) (q (w 0x183a477c36b06c1 0xa5c15c48f18cfa 0x29e05386e491eb 0x159447bc4930869) (w 0x1874344860291f3 0x115247ec38f11f7 0xe2c05388ff885e 0x240e14c82389203))))) (q (q (q (q (w 0x163a482c19d0331 0x16842cf490790f6 0x133412688da8b3f 0x9360f284cb044a) (w 0xcf4063819d1175 0xbc417a82eb018a 0x10fc22182a10aae 0x85c0f385a18022)) (q (w 0x14341e28239099a 0x12c0e483490bb2 0x79c2d082388a1b 0x1434265821703c2) (w 0x1b7c02581c90692 0x1b5437184710ab6 0x1b6c27086e08a1b 0x236437045a18a1a))) (q (q (w 0x1a1c20f853f0afe 0xe4430185a50c3a 0xdcc2d0804f0432 0x1b5437184710ab6) (w 0x16940ce88aa8b43 0xbac2bf8687067a 0xa842ab856b05e2 0x13ec11c8011087e)) (q (w 0x132410b81e103ce 0xd3c1aa86db099a 0x7241a485a10543 0x11c42ad86df0096) (w 0xa822d0c6d50dc6 0x1b7c02581c90692 0xa8637184710ab6 0x13f410c850d0db5)))) (q (q (q (w 0x107c29f857f11b2 0x180c2d2861d0d0e 0xdcc37082a1071e 0x1b5437184710ab6) (w 0xa862a184ba8433 0x169430e8653083e 0x8662d082188a1b 0x7f410c83ff0dc1)) (q (w 0x86605386d709a6 0x6622d0c0e30021 0x222425348ab8886 0x236e42184990d3a) (w 0x6740da88ed095d 0x1b9446d86c31156 0x9ac13482070d9a 0x1b8c23886d706e6))) (q (q (w 0x139c1ff80a70daa 0x240410c86c90dc2 0x13f40f686da91db 0x7b426648d991b2) (w 0xe3c1a783550db6 0x15fc34385a50c06 0xa74008823911b2 0x1b7c1b98349053e)) (q (w 0x22e432041ed8ab6 0x1b0c24c84a70c7e 0x110c0f682d10652 0x156c1b986e50ada) (w 0x1b841ff86e308e2 0x1b8427388ed041a 0x1b5c269804b0392 0x86436480a70daa))))))) (q (q (q (q (q (q (w 0x147c2c541ed9202 0x1a1434c84a70afe 0x18ac2d685a70c7a 0x11c410cc4350c4e) (w 0x1594249856d0ab6 0x1b7e20686e50dc6 0x229245cc6470c5d 0x20a400888a581c6)) (q (w 0x23b614e823891b3 0xdfc36b86df0dc1 0x29c36a81ed0da6 0x15b42bf41ed86e6) (w 0xe2c22083889203 0x7b41f4804b0692 0xdfc36f86d683db 0x1b5437081ed0da6))) (q (q (w 0x108a053c373014e 0x7b62b1847301ae 0x22aa36fc56d0b05 0x211c25748ab835e) (w 0x12fa484c57f108f 0x12aa485c1d309ca 0x220c2554885910a 0x169c345857e921b)) (q (w 0x2446211861f121f 0x1e92489c5690869 0x244a48ac79f09fa 0xffc2574913881a) (w 0x246642484aa922f 0x20ec48dc8790955 0x2374387491d8342 0x12b407f810d033a)))) (q (q (q (w 0x189c320883b086e 0x180430285ad0b4e 0xffc03184e7072a 0x182241dc49306e6) (w 0x16ac2de46098c8e 0x247e20284ac8b7b 0xd543cd837f0f2d 0x24862118421081a)) (q (w 0x1bba491c355083d 0x222c3454925819e 0xd3c2bf8421124f 0x156c26584cd09f6) (w 0x2486490879e9253 0x24ae2cd85990001 0xe42496c4c91025 0x1fca497c42111f6))) (q (q (w 0x24c627d84fd0992 0x1594211887311ed 0x13941c948f7881a 0x24d60b081949267) (w 0x1f6a498c9310ff1 0x24ca49bc7d509fa 0xd543c3493380c6 0x175433549398efe)) (q (w 0x1e7c1aa87969277 0x81c47682d0927b 0xd543b6493f8392 0x8044a1c7651283) (w 0xea40b44945927a 0xc4008836d074e 0xad24a3c4c90996 0xbc42ab4949852e))))) (q (q (q (q (w 0x8e449f829d1297 0x172a4a6c2070392 0x16ac2f345cb8b56 0x254614d8010929f) (w 0x8e24a9c2b71052 0x13943ae495583fa 0x34c3bf87870976 0x169c30f86550842)) (q (w 0x255e2ad857f0d16 0x25663c384fd0f19 0x13f43ed890b0ee5 0xe4c273880e92b7) (w 0x256c3b687d500c6 0x16942d486030cae 0x34c213861d0c42 0x16a62ad895712b2))) (q (q (w 0x1e3403184e70725 0x34c301877f0eba 0x94c34389290b4a 0x13cc27d894d0afe) (w 0x150c2d48443128e 0x7241b983490816 0xdfc2b684d30096 0x16a6100855b083a)) (q (w 0xd24221843f128d 0x255e27e8772928f 0x256416f895b8eda 0x1a2c2bf84fb128e) (w 0x16a420f861f0b4e 0x15b4269804b0392 0x8042ad841d06fe 0xffc27383948b53)))) (q (q (q (w 0x25124afc06312bb 0x25324a2c93905be 0x13cc1298443087e 0xd3c4a284c9099a) (w 0xdfc26982bf0b52 0x5840bf45a988e2 0x2354378870f0472 0x6740d281a105f2)) (q (w 0xffc2a384af0556 0x1e9421183c9079a 0x1de43cb80d306c2 0x94c0e784f30392) (w 0x8e24a2c4c9099a 0x654377826b02c2 0x7240ce81a50332 0x7243c68861122e))) (q (q (w 0xb6c386877f12c3 0x178430f89451086 0x16942d386930c7e 0x1a14343868b0b5a) (w 0x13cc27d82530afe 0x156c2b684c9099a 0x1c41b645e188e2 0x7842658225078a)) (q (w 0x6a410686ad0516 0x7244b084af045e 0x1dfc3c683ff0f16 0x10840a2839080e3) (w 0x16942d3861d0c0a 0x1c34038863f0c82 0x1dfc3c683ff11b6 0x107402583730692)))))) (q (q (q (q (q (w 0x1c62f0834f08e2 0x1c22d5c5ab0bc5 0xa3c058407185b6 0xefc1e386af0ebe) (w 0x6740d4804f00c6 0xc445d892f06da 0x34c3d2892907fe 0xd3c03887790f2e)) (q (w 0xd2422084430bc2 0x156c20e856d06e6 0x2454487407188e2 0x17862ad89210c3e) (w 0x178e1ae83570fa9 0x17823c5c28f0679 0x11c42b680d305b6 0x1694301838e921f))) (q (q (w 0x1e3434384e107fe 0x1e1c4ac89390afe 0x16a4038890f0efe 0xdfc2b684d306e6) (w 0x1c605384710ab6 0x253419881eb1291 0xf141b645a9904e 0x93426584cd004a)) (q (w 0x251c106490f83ca 0xe9c2ab8577046a 0x441b684190536 0xd2426484cb0062) (w 0xd82490c04b0392 0x83411a8577074e 0x4ac4a649398392 0x106414d85571272)))) (q (q (q (w 0x13340f581ef0022 0x8bc28749398392 0x31c4a2c8f5041a 0xd3c26383c50842) (w 0x1a2c2d3861f1272 0x13cc27d890f0afe 0x134c02581c90692 0x11c42ad837f083a)) (q (w 0x2482263c0710ada 0xc40f2836d0752 0x131c1d4c4c90996 0x1074269834900e2) (w 0xd241d444c786fe 0x18c4ae88228753 0x169430187df0eee 0x155c2b5857f0d0e))) (q (q (w 0x7bc00884190536 0x12c0e483730692 0xbc4a2456b89f6 0x15ac26683c506da) (w 0xd241d484f3121e 0x1e421d4c04b0392 0x1ea22b5c77705be 0x8043c8892185b6)) (q (w 0x134c26383a90ad6 0x156c1bf841d014e 0x23f421343a988e2 0x204c27083ff06aa) (w 0x1c4263c7df1046 0x29c1b982a501a6 0xea4238855b06fe 0x17462e8822c8ad7))))) (q (q (q (q (w 0x244249cc9270845 0x25162ad85350a72 0x1a14211853f0afd 0x24424a3c55b0c36) (w 0x151e2ad85410a8e 0x25863b282010f2d 0x131a4b1c53d0975 0x11c42ad837f06e6)) (q (w 0x2596272880e898f 0x259e031895d0726 0x259c4ae8355101d 0x15fc4ad893700c6) (w 0x16942d386030d16 0x11c42ad861d0c3e 0x1e7c194882692cf 0x12bc0d082dd0e36))) (q (q (w 0x257430285a70c82 0x18c1aa880f07fe 0xb7449e496988e2 0x25aa4b6c94912d7) (w 0x25ae4b68331104e 0x25aa4b6c60f0741 0x169c32a84bd039e 0x24dc271857f0d16)) (q (w 0x10844b487d50fb6 0x15b44b384230a86 0x10844a184710ab6 0x250e2b6847112ce) (w 0x2824b3c30f11b1 0xc940cd833d036a 0xadc44882170172 0x8e2050c29b056a)))) (q (q (q (w 0xaf414c8021118a 0x28400881e3056a 0x169434388d305f2 0x1bf40d284af0c7e) (w 0x203c1ff88db0e36 0x156c20e8355101a 0x7244b3856d08e2 0x203618382388143)) (q (w 0x13c18a88c5067a 0x40848149058e 0xa3c0da859b0b32 0x10441d086b30c1e) (w 0x108c1fc8405091e 0x187c38984af0956 0x169c42185b90c7e 0x1a2c2f286930b4a))) (q (q (w 0x151c2bf85ad0d0e 0x24dc0d2835b128e 0x1f6439b87d50fb6 0x178c05086f50fae) (w 0x11c42ad81f7067e 0x7244b385670ada 0xad404589508143 0xcf443081dd04ae)) (q (w 0x100435d828f036a 0x1c0439081a51176 0x1bf2045c967102e 0xffc27e88bb034a) (w 0xbe427d89370116 0x1a2c42188d30afe 0x187c2d685a70d26 0x259c05084270c36)))))))) (q (q (q (q (q (q (q (w 0x250c10081fd0bc2 0x15b403884410886 0x7241b98349098e 0xdfc20e80a70096) (w 0xea4238855b0706 0x15fc42286028117 0xffc27e8355071e 0x1bf438086f509c2)) (q (w 0x1e92050c4710ab6 0x1e5a213c77305ba 0x1c6a263c76505ba 0x20cc1ff879f11b6) (w 0x9a44558427098e 0x73c14b820d04d6 0xc3c4b382bd056e 0xdcc1a484410142))) (q (q (w 0x11c42ad804b0392 0x73c15e40a18ada 0x8e2263c4bf084f 0x254c185c3130616) (w 0xdfc05080708a8f 0x22c06780c70752 0x78c4a84071814e 0x2262050c2bd056e)) (q (w 0x178627c854f05d6 0xd242f2c9670e09 0x160a3ecc04b0392 0x1874343841f0a7e) (w 0xe4c30188178b4a 0x1ddc1aa84e500c6 0xbe42ad87df1026 0x19c2448c47106e6)))) (q (q (q (w 0x23a41c746718ce6 0xffc1aa84e1095e 0x131e2a184c69133 0x169430e8653083e) (w 0x139403183930c06 0x1f7c409877706aa 0xdfc1b987d91122 0x33c06384710ab6)) (q (w 0x15ac04580710f22 0xe3a038c0a70752 0x180a045c35509c2 0xb415b43a9906e) (w 0x20601180808ad7 0x181a329c24f056d 0x34c49246078ce6 0x30606082a28fb3))) (q (q (w 0x2c2448c0890305 0x22042dc48ab8812 0x165c2ca800091a7 0x1e9c10087748b2b) (w 0x22da2cbc2db05be 0x157c1aa81a1018e 0xcc44088723056e 0xb442d483150652)) (q (w 0x1e3c14b8443087e 0x134c100877505be 0x20841ff88251036 0x226245bc37f0fba) (w 0x1c0c4088473034a 0x1e3c3ba8967121e 0x22dc3d382db05ba 0x12c0e483730692))))) (q (q (q (q (w 0xdfc3ee841d09a6 0x29c03888211036 0x1c0c239842280e3 0x249646a820c916f) (w 0x694381830f12ce 0x16824a1c1c9033a 0xc2c4a482b7005a 0x11cc25545a1852e)) (q (w 0x20944b384930e06 0x1e3c0e482011286 0x69425549438b2e 0x16843818473128f) (w 0x20943d38493040e 0x7244a1877505ba 0x165e2cb878f1036 0x16b431388f91049))) (q (q (w 0xdcc1a485970c7a 0x1fec20680a70096 0xc54413459780e2 0x125448e494381fe) (w 0x234e4698422923b 0x16824a8c34f1261 0x8322d0c1c9040e 0x1e6a2a3c1c90a8e)) (q (w 0x7f4103876905ba 0x25a60da833c92a7 0x101415a86b7042e 0x218425783070532) (w 0x1c5c46281a50472 0x210c22a839b0df2 0x1e0c3fe87f912ce 0xd243cd820d05b6)))) (q (q (q (w 0x18fc3fb804b0392 0x104402849678d2e 0x3fc2cc84230292 0x169c413859b0c3e) (w 0xe8434583290c1e 0x12641fe857f0e2e 0x12bc49883d3091e 0x69406783990956)) (q (w 0x1fe437c856d08aa 0xb7c3c185a10ffa 0x18fc4b382010ed2 0x134c02583490b72) (w 0x165c238855b083a 0x1fdc3fa873f0f66 0x146053807112a6 0x11542bf83991261))) (q (q (w 0x107426987fd0ada 0x165c238855b00e2 0x14602885a50d0e 0x23dc47c81431235) (w 0x17921e9c40d0926 0x186c3c88423019e 0x10ec313869505b6 0xd243d48569021a)) (q (w 0x12c0e4840d06e6 0xb743bb459b8ab6 0x166e2cd87a90b73 0x251427d84fd1259) (w 0x186c2d686270876 0x115406783990846 0x1684413870501fe 0x1ddc19482df0f22)))))) (q (q (q (q (q (w 0xd2440f87251046 0x103420e84d30096 0xf4c2cd8201123a 0x11c402883730ab6) (w 0x14605380710b2e 0x1c6249891b11f1 0x1c3a1e9c40d11f1 0x113c3f04597820e)) (q (w 0x250c41a459b86fe 0x189c34988f9086e 0xffc3fc45e58926 0xd2422483888c3f) (w 0x10b401280109237 0xae411285550536 0x22a405081dd0492 0x78c20b8010923b))) (q (q (w 0x240c45482b90aae 0xebc2a38487123a 0x113c1c483a3075a 0x7f405085e10892) (w 0x12c45484d30402 0x1dda243c3490392 0xbac2ab840b00e2 0x93c0d284790472)) (q (w 0x168447a82b70dda 0xdcc1a4820d052e 0x1dc4269804b0392 0x15644ad85808bc3) (w 0x7bc2d6876d0d0a 0x23e4008856d0c4e 0x155c20584170eee 0xae42bb83730692)))) (q (q (q (w 0x1dc43ba83491152 0xce40cc490385f2 0x169c34c88430e16 0x1ddc24984370c56) (w 0xdcc481829b026e 0xfa41f683ad0eea 0x1d7c08683490712 0x18f425541378ed2)) (q (w 0x189c0d485ad0b4f 0x2ac21b84610d56 0xc40148493085a 0xa6c04080110eee) (w 0x4dc15b82bd0aaa 0x98c103875f021a 0xf842f0823504d2 0x11243b4838907da))) (q (q (w 0x22a405384d306e6 0x113c1a481c90096 0x1332040c4870eea 0xb74053413786d6) (w 0x20ec3d442638102 0x98c3cb87a50f36 0x9a41358081014e 0x206224844f040e)) (q (w 0x113c1c483af1019 0x23d415b824f0892 0x121c040820d052e 0x12c0e483491152) (w 0x7f418588d88103 0xb743cc42638392 0x29c0fe82070ece 0x169a1b5c08100a2))))) (q (q (q (q (w 0x1bdc2d681a508f2 0xdcc1a485a10bca 0x124c3f480a70096 0x14404087ed0fde) (w 0x69423c8908890f 0x1f9437b855909fa 0x1fb43f4890f04c6 0x15fa2d3c7cf07fe)) (q (w 0x156427e85a50d0e 0x1bdc3f2860308f2 0x18c2d085a912ba 0x1f3c2d38767041a) (w 0x1f842cd8443087e 0x12c0e483730692 0x15b43f480a709a6 0x2043f687eb0fde))) (q (q (w 0x5922cdc36b00a2 0x189c23c855909fa 0x93421b86f70fca 0x8341cd810d04c6) (w 0x124c24384550f32 0x1fac1b5859b085e 0x1fa43f687ef0ada 0x7241b983490102)) (q (w 0x14405384d30096 0x80416f87668103 0x2043c082db0f32 0x5f2028c0a700a2) (w 0xa3c057416582be 0x17c0ce875f0d5e 0xe4425684e7009e 0x1e5c1a783ff071e)))) (q (q (q (w 0xfb41f0837d06c2 0x18043d183730746 0x23405642638c7a 0xe0c30f88ca86d7) (w 0xc440488182890f 0x440b080f50472 0x1c2c3768127032e 0x189c2d6860112be)) (q (w 0xd2407f82cd086e 0xb3602581c906e6 0x12b22cdc32911b9 0x124c2d0c43710f2) (w 0x253411985768b4b 0x1dda2a6c54d09f2 0x155a2d3c7690926 0x1e1a2d4c417053e))) (q (q (w 0xe541a784e106c2 0x51c34a86010722 0xebc21b85a50c4e 0x1e341ff84930746) (w 0x66c0d7885e8b5b 0x1786194859b05a2 0x41c086870d0ef2 0x1dfc3c885ad01fe)) (q (w 0x29c26983730f06 0xfb41f483ad0102 0x1c2a040c37d0706 0xfa41d682010bc2) (w 0x1e7a2d6c38307da 0xe541a784e106c2 0x190433f86050722 0x16b43d283ff095a))))))) (q (q (q (q (q (q (w 0x3fc0a08107027e 0xe8c1d784d306e6 0x13840a383948bc3 0x98c1ff879f095a) (w 0x18f430083730f4a 0x118416685ac84c7 0x129c0ce81a1034a 0x81c3b983ff095a)) (q (w 0x1a5431e82630402 0xdcc2f084370c4e 0xfb41f483af09a6 0xe0c2d3876904c7) (w 0x1ea2166c37d12c2 0x1e6c13185ad8926 0x25841c182cd0402 0x20416f82db06fa))) (q (q (w 0x14448d8051014e 0x146028844f0096 0x1c0c106830f11a9 0x2044239819d121e) (w 0x18f404584a7095a 0xf4c31386950c02 0x1fb40e488250926 0x106a040c7dd07fe)) (q (w 0xbac41385570236 0xadc127823905ce 0x29e14b820711ea 0x2082131c0c30835) (w 0x114426983730102 0x114c1a48389075e 0x11343fd878f0096 0x1e3c42880a700a2)))) (q (q (q (w 0x114c1c483af075a 0xd240e4844d08a2 0x20602884d30096 0x142053c41b0aad) (w 0x113402842cd88a6 0x60c12a850e8bc3 0xdb4018802b0996 0x1c0c0ce836111ae)) (q (w 0x22c0f684ad1022 0x1a54300861b0c7a 0xf4c1ff84830c4e 0xe8c1d68493081a) (w 0x114c1c487fb0fba 0x114441087ed089a 0x72440d834906e6 0x22cc0f645e58096))) (q (q (w 0x209230fc40d08e6 0x20402884d30bca 0x1cec1aa890a8103 0x8b42848407038a) (w 0x18ec2e7865f0c32 0x145c33186690d06 0x68c18f83d50a3e 0x13ac1dc824305f6)) (q (w 0x12ac253858f0b16 0x194434c857f0b06 0x1a5433f86850c7a 0x159421b86270c56) (w 0x101e24c856d0aba 0x1574180819f1231 0x186627e857e8bcb 0x23740af82c9014d))))) (q (q (q (q (w 0x29e1a481ad113e 0xfb432fc1b30b35 0x113422987170712 0x19a6028804b0692) (w 0x3042bb82630aad 0xd2446e819305de 0xeb41f681b304c7 0x114c3fb82ef8712)) (q (w 0x12c1a481c9089a 0x1c5a343c41d054a 0x124c3348687089a 0x1e8e02884d30916) (w 0xfa43fbc4530711 0x113438b86871037 0x24ea343c04b0692 0x9842a48517038a))) (q (q (w 0x147c17d82a707aa 0x162c41584eb0486 0x19ec2bf8583094e 0x191c342863d0d32) (w 0x18ac31786950cfe 0x10341e988f70c4e 0x11c42b6855d0aca 0x18be22687f687ab)) (q (w 0x1e8c1ea86690d0d 0x20402884d306e6 0x24640ce859a8cd3 0x29c37b84790602) (w 0xeb41f483ed0a9a 0x1c5422684530712 0x134c025834908a2 0x29e040855d00a2)))) (q (q (q (w 0x1c54226845305dd 0xd240e484510fd2 0x18ba177c2a50096 0xbbc1f4804b0692) (w 0x15b402884d3014e 0x142053c6690102 0x11343f042ef88a2 0x29c24982ef0a9b)) (q (w 0x602053c0510cd2 0x1bdc0b081818546 0xfb423c841b032e 0xffc1c484a7075a) (w 0x6cc3f5845310d2 0x18f434c882b062a 0x189c31586950cfe 0x1f842b38493086e))) (q (q (w 0x47c09081190f32 0xd241b981c90e2a 0xa8e07f82a50096 0xbd617a82f30aad) (w 0xbd40cb82ed1295 0x60608c841b0302 0x602176c49307a9 0xfb41768717023e)) (q (w 0x114c0a68389075a 0x72417782a3089a 0x134c025834906e6 0x29c152808100a2) (w 0xd24222881a8547 0x4843fb42ef8096 0xbbc15183af0e3e 0x1440258349014e)))))) (q (q (q (q (q (w 0xd241d787f6814f 0x1e6c1ea87988547 0x11c424388da85df 0x179c16381150fc2) (w 0x20b418e869f0bee 0x114417782930ace 0xdcc0fb82cd0712 0x204028804b0692)) (q (w 0x2572166c0a70932 0x19fc0a98605009e 0x1bdc32088d7036e 0x101c2f284a701fe) (w 0xffc24c83d50ada 0x3fc11d893e85df 0x20ac21b831511e6 0x191c34a869d0c4e))) (q (q (w 0x11162b286450c7a 0x166e28182ff0b01 0x198c2e9822d0a2e 0x1a0c31d831f0632) (w 0x1834309858b1056 0x19fc1d086850d32 0x18ac23a84650d2a 0x157421b84070c4e)) (q (w 0x1ebc3f385650ada 0x101e24c83d50e76 0x61c25683ff0fd5 0xfec25341878932) (w 0x19f430783a108ea 0x4400980010b32 0x23e4205841302d2 0x163c34c867f0c56)))) (q (q (q (w 0x159424c856d030e 0x3fc39d87af0fce 0xbba087c113021e 0x104c1d0851708ea) (w 0x23e43318613063e 0x1a0c31d858b1056 0x173c2e9869d0c4e 0x18f422286470d2a)) (q (w 0x1f3c203810f0c8a 0x1f9c3d7873b0ece 0xdcc0e4856507aa 0x1264040856d09a6) (w 0x114410082a3014e 0x114c1c483cf075a 0x12c1a48051059a 0x15fc4a8838e821f))) (q (q (w 0x191c33f868f0c0a 0x139c25386450c82 0x1da423887f9090e 0xe2408787e10fa2) (w 0xb34100845108a6 0x134c025834906e6 0x2042b6855d00a2 0x14422680a70932)) (q (w 0xd240c08262814f 0x216443c84a6821f 0x6cc0874169892a 0x208c1ff81690e4a) (w 0xa941b981c90f52 0x1ff43f78471103e 0x5a608f865e821f 0x31c07f804f02a5))))) (q (q (q (q (w 0x181429d843712ba 0x1a5433f861d0c4e 0x18fc31e86410d12 0x1c120c0c3ff094e) (w 0x6040ce81b70c3e 0x1c9424a882307fe 0x43c100877702d2 0xe241d683e907da)) (q (w 0x114c23887fd0fbe 0x29c22887ef089a 0x134c025834906e6 0x29e040855d00a2) (w 0x12841d088750c71 0x5a60af8192821f 0x6640cb811902d5 0x61e34786188303))) (q (q (w 0x15b424985650431 0x156c20687910f1a 0xdcc3c1878108e2 0x11442f080a70102) (w 0x24dc48040a780a2 0xd3c1ff83610fbe 0x186c31e841f094e 0x8662ad84710d0a)) (q (w 0xa5c4138331056d 0x10dc3d480ff04c7 0x1a5431388f91226 0x83210cc40d0432) (w 0x9a419483310142 0xa8e02583490392 0x5ac18788d50a8d 0x47c166c41b05ea)))) (q (q (q (w 0xa8c0cb81990232 0x124c24a87250366 0x214422883730432 0xeb41d183af0392) (w 0x114c1c483ed07d2 0x249210cc04b0692 0xbe405082b7052e 0x67434a86850b06)) (q (w 0x15b447c80710c4e 0xdcc20682191046 0xd2402581c910a2 0xb3210cc55b08e2) (w 0xa8c0cb81990232 0x1e6c46d87170366 0xd2402581c910a2 0xb36186880c8547))) (q (q (w 0xa8c14b8207056e 0x134c10c87fd090e 0xebc0e4885108a2 0xe241f683e9075a) (w 0xd2402880a708a6 0x204238804b0bc2 0x169408a87148433 0x83446a819d0366)) (q (w 0x28415b82970f32 0x12c0e4885106e6 0x60438a40a18692 0x81c23c879911b6) (w 0xce419882390dee 0x284186830f060e 0x1fbc3e787eb07fe 0x2040e482190fc2))))))))) (q (q (q (q (q (q (q (q (w 0xfa41d683af08a2 0x29c229838907da 0x12c2f0834900a2 0x2060d3891880a3) (w 0x13f42b684790851 0x1fac37b849307fe 0x1f843e787e50fde 0x162c45085268143)) (q (w 0x132a053c51504f2 0x20220c0c4cd078a 0x249c20f421980a2 0xbbe1aa82a38b12) (w 0xb421d7c6950ca1 0x249c2c143d5823e 0xc0406b847f0a76 0x9ac05143e98aba))) (q (q (w 0xe0c1be84548147 0x3c006813486fb 0x11160638148880f 0x108a243c099015d) (w 0x56445144a188fe 0xebc349415782ae 0xebe450852a82b3 0x12d426d44d38b16)) (q (w 0x1400181348a4f 0x166647d83968a8f 0x16042d2c8cd0ca9 0x15ac4a445cf8986) (w 0x21cc211456b852e 0xc4411c45d3905e 0x234c0a445e18612 0x18162af84248bcf)))) (q (q (q (w 0x15b423f89390b05 0xad2307c0cf0ab6 0x1876119829903e6 0x189e024804b05a5) (w 0xcf2315c3eb0a35 0x21041c9462f861e 0x191625a84d88c73 0x20b232fc66d0a55)) (q (w 0x249c2c34669893e 0x195633f86548d0f 0x12ea349c5a50979 0x15b4269471f9162) (w 0x1c46092871089a7 0x1e8e180847f10ad 0x137a3f4c4fd0b01 0x173a3fbc51106e6))) (q (q (w 0x195a2e7c35509fa 0x31c21346578ce6 0x26413a442785f2 0x203618782bc84eb) (w 0xb3a40dc37309b5 0x58417b481f840e 0x2106472882e9077 0x210e01080230579)) (q (w 0x19a2428c0b7104d 0x15a408a849f1082 0x215e01f84da9083 0x21662bf885b0a59) (w 0xad2243c337090d 0x217e265885b8aa6 0xe5a0f4c1e910c1 0x154c15c48738806))))) (q (q (q (q (w 0x167e2cf800090eb 0xb4a44fc56d10b1 0x2640cc48a98416 0x232e0f782b89167) (w 0xb4a466c26d059d 0x9a614b882704d2 0x10e2329c6530571 0xa0437048d391ca)) (q (w 0xa0441048d78d42 0x81c16648d98d7a 0xf402180a891cb 0x240e02382ce91e7) (w 0x173a485c32f103d 0x35c25045cf8ab6 0x10342e944a18ac6 0x1e8e2ae87a28ba7))) (q (q (w 0x20aa2e2c5f70b89 0x23c42fd48d191a2 0x20422fdc35f0742 0x20aa478c7dd06aa) (w 0x9440f9490f893e 0xfc402c491b8052 0x10e02180a280b3 0x15da051c1c71235)) (q (w 0xd241c444f989f2 0x106e1a5841a8713 0xdb21b8c34706e1 0xd1c1b7436d868e) (w 0x8360e4820c86df 0x143a28dc4f50a35 0x71c0f9450f89e6 0x7c60e381f083e7)))) (q (q (q (w 0x3020fac1c703e9 0x13d431540c185e6 0x15de075883c85e7 0x1422285c4eb0a15) (w 0xcfc1af450989d6 0xdee1a0837a86bf 0x76a1bcc34106f1 0x13b428b41db837e)) (q (w 0x12ce27784b28a2f 0x230a0ffc12d03fd 0x1d6c464462b80da 0x23262b2890e907b) (w 0x1872279c4f30bb1 0x15644264237846e 0x18762ac88328bb3 0x17921ecc49d07b1))) (q (q (w 0x156c48845e588f2 0x173e27085ce9067 0x72000c59d0001 0x1734116401d8b46) (w 0x9162eb8244845b 0xe822cec60b0741 0x18441d045a38c1a 0x175e30983a08b9b)) (q (w 0xf7a1d0c6150741 0x18cc22c43df8c2e 0x183631b84588c17 0x12ca22cc63508b1) (w 0x193c25946118c96 0x12ce32684b28c27 0x152230ac6770a91 0x19ec2a446178cf2)))))) (q (q (q (q (q (w 0xf7e34a83de8a93 0x182a00ec6890039 0x1a2430a460b8d12 0x91633982448c2b) (w 0x183230bc67f0c2d 0x17dc2e1460d8c8e 0x8b6340822c8b87 0x168a2cec6810b39)) (q (w 0x19f42da45a38d06 0x17de33e85fc8b6b 0x18422fec67d0cb5 0x199c2e646118cfa) (w 0x170631d85c08b9b 0x175a000c63b0001 0x17d42e445d78c76 0x171e2fa85c68b93))) (q (q (w 0x422eec5f50bb9 0xd2c00843ab8756 0xd1e1a380108697 0x422fac7350021) (w 0xd2400846338f82 0xd361a680108693 0x421d2c3a50021 0x1ef400846358ec6)) (q (w 0x18ee3d680108c6f 0x42323c7b10021 0x1f34008464b8f92 0x193e3e280108c9b) (w 0x4232dc7b50021 0x1b4400846678f2a 0x19de3dc80108ce7 0x4233cc77d0021)))) (q (q (q (w 0x1bcc008467b8d62 0x2600483b08023 0x17d2060c1cb0181 0x1d3c31943b1837a) (w 0xd360e6834c8beb 0x12ca309c1c50c25 0x71430844b3838a 0x18ce39486348c23)) (q (w 0x18ea31ac7490c6d 0x1cf432346378e72 0x191e3ab864a8c77 0x193a325c75b0c99) (w 0x1d0432d464d8ea6 0x196e39886668c9f 0x19da333c6c70ce5 0x1cb433c46738e8a))) (q (q (w 0x19e6354867a8cef 0xb52008c6eb0021 0x15941ec467b927e 0x19f60e984c287b3) (w 0x19fe091811b068d 0x24aa340c5590fd1 0x10e421b841506ee 0x204c1aa87de8d07)) (q (w 0x48c08d86768d13 0x1aa632b84bc8d2b 0xa64358c02d0569 0x28c0c14237846e) (w 0x14f42bf46d1857a 0x156441b8845097a 0x104420780b48de7 0x1cd60678420816b))))) (q (q (q (q (w 0x22ea3b1c3ff072d 0x131a3bec473019e 0x157c210841f018e 0x111a263c881106e) (w 0x8dc15b47958916 0xa2411c42378532 0x4a406247ad851a 0x38c0af829b0832)) (q (w 0x8de11b87ac818b 0x1ec635781b90de1 0x4c43dac32905a1 0x12aa3dec2970f73) (w 0x1c923e0c463091e 0x108a3e2c7a90652 0x18f44408853106a 0x164a3e4c4ab0c7e))) (q (q (w 0x2c23e6c31d0932 0x1cc05847e98112 0xca419e40738112 0xc6618c858e909b) (w 0x6fc0e284bd0e8d 0x243e0e789489177 0x1eec3e384fd0975 0x12ba488c33f068a)) (q (w 0x15b4340491b88e2 0x24963f687e5123b 0x1bca182c5ed0609 0xdba2f6c4fd08e2) (w 0x60c21683c70056 0x13c42bf492d81ee 0x2304172858c9263 0x107a087c5d7021e)))) (q (q (q (w 0x164a49cc343067e 0x9d212ec25d04be 0x13bc25e425f865e 0x4cc095864684eb) (w 0x17762ee83a09277 0x2d2498c4eb1261 0x24e4211842106b6 0x250e1878702927f)) (q (w 0x252e27884ed0b15 0x160213ac4eb04e9 0x16024a6c507047e 0xfd41ca495192c6) (w 0x2576018834692a7 0x25724b0c0f90c8d 0x1984284495d838e 0x19ac28b46618bae))) (q (q (w 0x12b4474839692cf 0x23ae47584ae91d3 0x16424b5c40f083d 0x22b229ac5930a6a) (w 0x12ea2c8c30f01ee 0xed42bf85938b4a 0x23024b7c5590a0a 0x15ac0f949718636)) (q (w 0x15b448c49739292 0x1f224bbc49912eb 0x25923e4c473019e 0xd3c474496589ce) (w 0x25ee1aa88e892f3 0x12aa4bec4710955 0x71c15a497f88f2 0x18fc25449818396))))))) (q (q (q (q (q (q (w 0x131c17c88169307 0x11c427e850c898f 0x3e4008450d8abe 0x15b4214498581ee) (w 0x262641b84ba930f 0x1bae375830f1301 0x26124c5c56f0afd 0x9b4106498581ce)) (q (w 0x108a4c6c4db09ae 0xada4c7c4ab1106 0x21ec2c546b18d62 0x15b42c549918956) (w 0x28c2aa82ba9327 0xf961f2851a932b 0x12ea4cbc4710c39 0x26662ac83530a0a))) (q (q (w 0xe5c1c7805306f5 0x14141ad88309337 0xd6e42288810ab2 0x2b2263c559098d) (w 0xb3a418c0af003e 0x344210499d83f2 0x86426c499f86ba 0x268605f841a8433)) (q (w 0x121624483a70909 0x12260d284791095 0x268e0d484010959 0x1db24d2c29705a5) (w 0x269e27d84fd099e 0x10e201ec03d10ad 0x179242bc4ab10f2 0x1a5a2f2c4990ada)))) (q (q (q (w 0xc04415856d087a 0x14fc48c443d88f2 0x22042b184a10602 0x26a623884ab0c7e) (w 0x214c21c82c30b1d 0x108a161c569107e 0x1a1430d85830552 0x158c238856d0586)) (q (w 0x101429649ab881a 0xbe436f8774935b 0x26be43a84cc8dbf 0xd7e2ca85f906bd) (w 0x7ca2fcc8470b11 0x26ce15c89b18ca6 0x228a4dac08d0161 0x163c1eb85150aea))) (q (q (w 0x20fc42984350a6a 0x26e6298858e936f 0x132427d89010eed 0xd3c1aa876d096a) (w 0x18fc4408845083e 0x10342ad8471094e 0x11443b487670b4e 0x1dac1ff8775089a)) (q (w 0xcf2480c4530eca 0x213c16749bb8622 0x24064808772937b 0x1e524dfc63d094d) (w 0x14426c47958816 0x270e28889c189ae 0x248a4e2c51109b1 0x1bc0a949238abe))))) (q (q (q (q (w 0x12d426449c781d2 0x20aa4e5c4fb1393 0x9c446649cd8aca 0x273e2248768919b) (w 0x18ca4e8c44b0ec9 0x149a4e9c0f901ce 0x189e31389d58416 0x240e14b8903104d)) (q (w 0x1aaa4ebc12d1151 0x27661f98405015e 0x18ca39ac3550e69 0xb4416780b7008e) (w 0x241e48384aa93b7 0x1db44eec4b51381 0x26444ab89df8a22 0x255e3bb856d1096))) (q (q (w 0x8e44f0c1eb12b5 0x22b44ed83270646 0x1d7c14b856b1292 0x1ca43b889570ace) (w 0x15b448c82f91096 0x1d9a4edc75d0eee 0x108c3b489e38892 0xaa44ab85390aca)) (q (w 0x18fc440891913b6 0xaa63bb856d0956 0x26424abc51113b9 0xaa4297855913be) (w 0xaa63ba87770ada 0x115c25d83bd12d9 0x1a0c1ba85330a86 0x1dd21dec5650872)))) (q (q (q (w 0x144c2c549db88ea 0x14e429f80b513bf 0x11243b3855f084a 0xe3c1de876913b6) (w 0x20dc41f885311ce 0x514029805b1102 0x18fc31e86410282 0x1c9c1ff84ad11d2)) (q (w 0x2404364876f0ec2 0x167a029c2a90eee 0xe8434181030216 0xf641ef43bd92da) (w 0x214c41f851306ea 0xf6423a83bc87b3 0x1384029846506b2 0x20fc3ba877307fe))) (q (q (w 0x1b243b787610e4e 0x1ddc2b282a91202 0x12b41ff877280a7 0x1dd2029c0530c7a) (w 0x11243b383df88e2 0xaa4029876913b7 0x279623889e280a7 0x214c4f3c9570b15)) (q (w 0xffc25689e98c7a 0x15943ba87730ada 0x1db415489db0ed2 0x1d9a029c77700a6) (w 0x1dd44edc471089e 0x14e15480530eca 0x22e41ca8141086d 0x112c3b441418c12)))))) (q (q (q (q (q (w 0x113c3b389450ba6 0x228429242a9894a 0xaa44ed8428894b 0x177414142a98ada) (w 0x14b411f85130a2a 0x211433886810a4a 0x17762b686970d36 0x151418782ab0eb9)) (q (w 0x1a4425e833d0b56 0x253411f823d10c2 0x14b413b82830476 0x1ca43b886570ce2) (w 0x8dc19e42838ab2 0x8ec17f88610eba 0x8de17c87290ee2 0xbec415856705c1))) (q (q (w 0x1a0411b88a305ca 0x176c2f482830d1a 0x1c9c28985150b46 0x1db42ee856d0d56) (w 0x273a11bc7610ede 0x8dc141c58b0aca 0x11d423887670bba 0xffc270842908ca)) (q (w 0x256c2ac82a90eca 0x6743b787610eda 0x1c2c09f81430352 0x14c0d286ed0342) (w 0x15b43b989010d92 0xa0a11bc7770eea 0xb1c3af428390a6 0xbe419e83150652)))) (q (q (q (w 0x9dc293858103ee 0x10e429483730a66 0x238c338843705d2 0x1a7c34c869b129e) (w 0x11243b485650b16 0x21c00e42a98ada 0x115c2ce83bd0b5e 0x10dc21c84a706ea)) (q (w 0x1a6434e88e31112 0x73c2b2858b0d2e 0x132c3b28769069e 0x12d422784490992) (w 0xaa427d85030a02 0x6743b787610e4e 0x51c0a181a50352 0x14c0d0870b027e))) (q (q (w 0x1dd42b689010d92 0x1ddc3b9823712ae 0xffc2278764803b 0x174a00ec773003a) (w 0x14e42c540878aca 0x18f444088530846 0xffc4e842a98c7e 0x21c3b482a9094e)) (q (w 0x255c2b684710ab6 0x7414186848553 0x8dc4ab82a90ece 0x1ddc3ba87730ada) (w 0x1b24029813f0286 0x22643b9401d9202 0x11cc1b9844b0eca 0x2ec3768447034a))))) (q (q (q (q (w 0x18cc3b680b701c6 0xc3415a86b103d6 0x1d9c00e85a70916 0x14e48086c913a6) (w 0x17c4ee8941125d 0x1aac02c87650802 0x11cc0da83730896 0x1bb40ca819b088e)) (q (w 0x2dc07180b90176 0x8de4e98767018e 0x57405282270109 0x4242d785bf0292) (w 0x104405a859d0b9a 0x108421184af0776 0x222c444817702ea 0x1a2c34785bd0b86))) (q (q (w 0x15b42ad85830d22 0x1bb43ba81a508e6 0x4c35880f305f2 0x14c43082370c66) (w 0x1dbc3b087270ee2 0x125c247848b0e52 0x126438587bd0ebe 0x31c00e85a70eee)) (q (w 0x240436489d30ece 0x6d43d6833c80a7 0x10144d38908810b 0x1dd43b9856d0ab6) (w 0x218404286ab014b 0x126438587290ee2 0x117c004415d803a 0x63c04d83c1090a)))) (q (q (q (w 0x21405480b104ae 0x29435581b5051a 0x1bb40d2847302ba 0x210c079802f004e) (w 0xa6c15782b10c66 0x153c2a985550532 0x1dc44e9876700a6 0x122c48086c90e52)) (q (w 0x743bb84990e16 0x170c0aa81748013 0x26434880cf032e 0xb3419886df0dda) (w 0x1ca43b882f9061e 0x7a40424053836a 0x156c02940a5857a 0x69423c84490ece))) (q (q (w 0x18cc052830f0dda 0x240436482990536 0x1dd400485a70916 0x126438587710e52) (w 0x2a2029c01d0eee 0x18cc052c0230052 0xcdc04c81990252 0xadc15c82cd0662)) (q (w 0x1ca43b881b500a6 0x126438585a70916 0x14e004801d0eee 0x255c45183170b19) (w 0x16143b685030a02 0x18f442288530d02 0x96423c84af0c7e 0xbe418782cd0dda)))))))) (q (q (q (q (q (q (w 0x1dbc3b087270ee2 0x159c24b848f0e52 0x126438587bd0ebe 0x24220aac56d003a) (w 0x1db44ad855913ca 0xaf414d863303de 0x15b42028155056e 0x169c3bb87750ee6)) (q (w 0x1aac0d48009003a 0x2648086c900a6 0x160c2c6831b021d 0x1404422885312ae) (w 0x18fc31e895b0a06 0x6a420284af1212 0x123c3b787610e4e 0x1d7c2b38493092e))) (q (q (w 0x240436485a70f7a 0x7424c870b07be 0x1dd42ad87770ada 0x255c2c640538ee6) (w 0x242431e895b10a6 0x1ef43af8567095e 0x1dd42ad856d07be 0x4bc0da8199062a)) (q (w 0x14c35580970b4e 0x243bb84990e16 0x20ca087c01d0916 0x155420582b513c2) (w 0x234054803f088e 0x1b240d281430dda 0x1dd42b683df1202 0x66443083330662)))) (q (q (q (w 0x25c2d3812f036a 0x122c00480530d56 0x1ddc24c870b0ee2 0x1d920aac729003a) (w 0x43c1ff89d900d2 0x6d40cc833302aa 0x1dcc02986ab012e 0x1264385812f0916)) (q (w 0x742d380090eee 0x2600e85a713c6 0xca43bb84990e15 0x1554028844680a7) (w 0x43e09882d105aa 0x1ddc2d384990e16 0x1d7416d875f00a6 0x122c48086c90012))) (q (q (w 0x17c4394009803a 0x14e3008394803b 0x243a0aac71f0849 0x243b5415d85f2) (w 0x5d61aa84208013 0x12340bbc41310ad 0x43421d418f88ca 0x89e25a855683d3)) (q (w 0x8de238855b1271 0x257212bc41d08a9 0xa0e15e82b70536 0xaa607b830f085a) (w 0xabe24a819f10ad 0x54a174c1e50579 0x1eca0d8c1b100ee 0x112c3d54395889a))))) (q (q (q (q (w 0x156448843bb87fe 0xfbc28d43df8f76 0x104626d84d70412 0x149222bc36d0999) (w 0xea4488445f9072 0xd043dd84e1071e 0x1ac11143a9867e 0x151625a84cc890b)) (q (w 0x1f1a2a7c2550a1d 0x1eac3dd84e107be 0x1ebc288844f13ba 0x20dc34e82370b16) (w 0x10d431488b91102 0x1e4c2b483430682 0x1f2c2b687b70926 0x9343b043df8f8e))) (q (q (w 0xe444af84b5009e 0x188416d86070ef6 0x156c11b86cf0752 0x1eac22487af089a) (w 0x1e4c19f87bf0682 0x112c1ef87b30f6e 0x1edc1dd83df0f66 0x14d219fc3df0f66)) (q (w 0xcfc3e343a990fa 0x1254255433f8f86 0xf7e10182208777 0x8822cec20105a5) (w 0x79c26645a78402 0x8dc3e345af896a 0x220422887b70f5e 0x3c415c42378c52)))) (q (q (q (w 0x170e2a982d28b7f 0xd0c1a088f90f95 0x8de1ca82370f6e 0xe560f280e10571) (w 0x18ea2edc42b0999 0x224a2eec0e101de 0x18ea04bc387012e 0x146a2f4c0df01d2)) (q (w 0xa6415a46ab84ce 0xa1444d46df83ca 0x7b40cf890c8ddb 0xc6c451470b88e6) (w 0x15b44254761862e 0x7c23b2c55b08e2 0x12d4443476d8062 0x11c42b689908ee3))) (q (q (w 0x32c06c859e8f27 0x1ece23888168f57 0x1efe2b68301119d 0x1f2e20081a30959) (w 0x156c2388675137d 0xffc20685650926 0x114439b873f0e76 0x7140e18453089a)) (q (w 0x22e441748178ada 0x10342b284930a92 0xb3a41cc1c50386 0xdcc21b48438402) (w 0xadc05b83b090fb 0x6f447248938ad6 0xa5c02388930e9a 0x1ba4444897e808f)))))) (q (q (q (q (q (w 0x1cec4e680f70d3a 0x127c2b681a11072 0x4cc2ac873f0e86 0x2dc0f583b10e8e) (w 0x8e42b582b7056a 0xc8c3ac82cd0e0e 0xb3c18a83270652 0xa5c3a681bd008e)) (q (w 0x2672023c0ff0eaa 0x1d3416643b1864e 0x224e0de804704d2 0x1cec23c820b1309) (w 0x2224346897d0afe 0x126445d86590cae 0x1d0c27e84e30342 0xb4c10087270ea2))) (q (q (w 0x15b41948707056e 0x7ac3a385590eb2 0x6f441383230472 0xad43a6804704d2) (w 0x11e3aa82971126 0x12f20dec4710e75 0x205c3a8474d89fa 0x1d543ac80470d8a)) (q (w 0x16942bf40478e86 0x16963a384fd1176 0x882449c355097d 0x191244cc1e30042) (w 0x223421c4645840e 0x226e16e86c4911b 0x1a9a04bc067012d 0x22860ce81b5123e)))) (q (q (q (w 0x1d62467c267109d 0x2396023872f0ace 0x1b1247cc3c506d9 0x13ec42f4901889a) (w 0x217e2c1857f05f2 0xba442d80c71251 0x245c0d286e9061e 0x79442f868f1112)) (q (w 0x18743a382dd0e4e 0x1cec2ad84710ea2 0x112c22486c50e6e 0x11c39781bf089a) (w 0x24263aa87590ada 0x16963a385590b49 0x1852484c9090e85 0x7140e1855b081a))) (q (q (w 0x67449686e8921b 0x12b4230847905f2 0x15b424985a50b02 0x15444cb873b0eb2) (w 0xffc29285111382 0x1d0c484873f0716 0x19bc32c8889096e 0x12f432b868d106e)) (q (w 0x15640df81c509fa 0x15b43ac490f8eaa 0x1cec238857f1223 0x1a344878737089e) (w 0x156427e84bd0cae 0x1d0c3aa81c5037e 0x31c1a789ae9273 0x19d24a0c423083e))))) (q (q (q (q (w 0x10344a0861b1222 0x7140e1855b08e2 0x1d54484873f11ca 0x24e43a381e50e86) (w 0x1ba410182a89283 0x102c0d284610a4e 0x10e425684a706e6 0x1a7447188890282)) (q (w 0x15b424989e70d32 0x113c39b875907fe 0x4343a1875511ca 0x11c39789090e7e) (w 0x250439d84510d8a 0x226a0a0c9390e8e 0x15b4486873b08a2 0x11c39786970eb2))) (q (q (w 0x242439f88e50eaa 0x162a0a0c1410e4e 0x226e2b682a98926 0x50447289398eb2) (w 0x1d54484873f0e86 0x113c0de85a48283 0x243c3ac87370ada 0x50428889dd0e8e)) (q (w 0x1cea0a0c7430eaa 0x138441c8737089e 0x1ba20dec56d0ab2 0x1a9c23c828f0c5e) (w 0x79445089a310be 0x14cc39387070e6e 0xb7418a831d089e 0x2224163873b0872)))) (q (w 0x253c422890d11c6 0x1a7c34b86990d3a 0x4340de874713ce 0x70c0e088170d8a) (w 0x50447280470e5e 0x1cfc24987550ada 0x1d443ac87431212 0x8f)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048942596),(4,1376296),(8,702641815212294172),(14,99136086640974748669124625),(30,15167725703),(33,113260906135695),(35,1482787),(40,13356032097),(41,15200585535083281694728),(44,131401304367238),(56,38386973855493775927328800),(57,62871559003799854209179781),(64,2535603292888472296343974051029009),(66,70729171056982811749900433),(67,314471832295657678928018063380),(69,99136086627470547662479430),(75,7932861147453374734471),(80,4624919292049842839252729330409556),(81,125355601207437),(82,6493997095854940471429),(83,2576168112700828905866535981408297),(90,2150145892881844370974053398265860),(96,100067639189659),(98,968373436358566035),(135,8191322747112812437601),(155,1031448573777313925),(170,2353026940507877405000005461770260),(171,17613853160286055090968586459025743899),(172,3137893),(174,100617461145637),(178,66497856775239681491239059),(180,67101286662874168734933134),(182,544759509646406076895413289100),(186,12544240884268099248148),(187,292183169190877666690411528214),(192,125909249663140),(195,129359674934286682879205468),(199,37783285731457754636484630),(216,6235715653377287422097),(237,10773132750418941878276),(244,103367511400510442147602457),(246,12544222866021097578525),(248,810742502202318980),(249,1026915284316102788),(250,1026919682631049348),(255,100616656642183),(262,819750800968704134),(268,130857051938942),(275,137454323122354),(278,14352044302795457003554),(283,1253443),(290,128452353101016640017170444),(294,8634107675067700027528),(299,117661167190101),(302,14093884494344268161071),(303,71937838568131166416920721),(305,100617461874836),(308,100617462079638),(314,13134604256868827963428),(321,887312492832915590),(336,107598678076773038304157764),(337,309520072655024990792576434236),(340,115457101795695841518559319),(343,292183169117068167445876023318),(353,124826276897696021939372087),(358,1053946228801650850),(372,1031427680908943508),(374,38388006895679902000398389),(375,2535588435190296797492960519856188),(377,16040648878),(378,124258908332187),(386,14314948152665208881180),(389,8633927506343123763357),(396,115457101795695840444506143),(415,1491011),(419,887298196832829572),(420,896305396087570564),(421,950348591616016516),(422,124804368744580),(429,15385147562958699274317),(431,2028429149014349121198275170451460),(432,1053968222054351044),(433,1031448573777617060),(437,62870636653085369849487502),(438,954875284611965060),(439,1026932878649892996),(440,1026937276964839556),(444,1468216364308684806),(445,1468220762757849094),(446,116562125709464),(452,963883583378350214),(458,8449424035159406223507),(464,15053020595190753755202),(466,923326993851793540),(468,38387453493361538668937248),(469,932334193106534532),(471,14130714927699528908848),(472,100617260753065),(477,12986944727638752886815),(478,31240913386210107012429784649009799789119212298244),(489,12618144956902162473030),(490,855784546461016217),(492,1022576860013884418400430186569),(494,846776247359185044),(495,92919739515015),(498,16040730798),(500,4612235505416387600413),(515,963859941059395735),(520,124259780837511),(525,981902380739747986),(528,1531274456545656852),(531,99509896257557),(532,309521886338974382107604516944),(539,1540282755446259734),(542,2576175540341175249067532026814493),(546,10330847735215691055112),(555,69219342056134121580953732),(556,126941712488478997090025498),(557,122609909481627),(559,13171484235866900856912),(578,792726454291079303),(579,62871116277438485686788232),(580,309521886338974382107604000793),(592,12544348966810663952413),(594,14130714927699797540944),(601,222108060508226),(611,1032496701269499159556171407428),(617,2576175540341064627155384631164976),(633,130305819484296),(636,16846110906),(644,13429734148748914294828),(645,13429788191944442740780),(646,1032479775865302696979031826500),(647,15906472108),(651,1648379043718479918),(653,16040706222),(659,15369552038),(666,1720444884026638398),(669,12544308438262644121620),(674,15369535652),(675,963857191877664901),(676,129359564235807841105625138),(678,116558500905044),(679,15906472125),(693,103366375415941),(699,99517748977817),(712,117110270763165),(713,115154464449364470646194244),(714,14351864145614343290884),(715,6715326459403781218327),(716,12581147876616525348872),(717,114852565098911132782338093),(718,100617260703894),(719,15089733908562725355524),(720,29319919505397767626555414),(721,14499618272979467206722),(722,68913383953553574272401443),(723,100616656683144),(724,1126024165952250003),(725,3547445),(726,819708464871432246),(727,125907236102277),(730,3252501),(732,92367432900633),(733,2892057),(734,3547417),(735,959366238378950809),(736,3318043),(737,124806852034710),(738,3547423),(739,3350817),(740,3350821),(741,3547433),(742,14794766178158820032578),(743,309521886228262385869476298788),(744,14610298719827390726178),(745,292188911588520833979833827348),(746,15089914065743839068194),(747,14942340130748496445506),(748,37783433323428041827393568),(749,1031448573777313941),(750,7822234722908043788372),(751,3416373),(752,1053946228331790493),(753,1026930671908069381),(754,4686035998005518393373),(755,2352987320683521356116354364768264),(756,7822126636516986896468),(758,1032479775865302696979031826468),(762,80273342496875),(763,3252551),(764,309520072655047512638869700640),(765,2150183033198643116711202311913476),(766,3252585),(770,12544240880419607183380),(771,3481929),(772,3514697),(773,126035018123768025208995866),(774,129661795582611912733114394),(775,38388006841633956014825497),(776,218259769811010),(777,224307083763778),(778,126035018231867610875183154),(779,127243944051482240049889330),(780,114852565098911132782731356),(782,37783101282031965672382500),(783,29319661241973535297241117),(785,3514709),(787,125906363760775),(789,110512731136135),(793,756685010740740136),(794,1026900988382969956),(795,900800198816596040),(796,12654934849062871531528),(797,954843394345042004),(802,130857253134511),(803,80273342496892),(805,80273342496894),(806,80273342496880),(807,963850593599782998),(809,99517749108884),(810,3449189),(811,3481957),(813,819735405523927094),(815,15200626083974682902576),(816,2271899778577775274351287710793772),(819,684627416702812184),(820,14093884498192089145375),(824,3481969),(825,80273342496864),(826,124826092412252981700476978),(827,810728206269186100),(828,657604719426961424),(829,1053946778691666070),(830,881448370804924729786653646889),(831,7268841412844082880644),(832,14020088513050473963580),(833,65969876167093161302309371872576454660),(835,103065538357668497993728060),(836,1026930674659663941),(841,115154464449364470646194212),(842,6752319063033396625460),(852,128452648465125391567962148),(853,16040706225),(856,103366241173637),(872,564567155771003225575670390932),(879,1031427681311695017),(885,12148039708),(886,1053944579265732770),(889,126035128867289459990429732),(900,711649014467035166),(901,29319919496391666742583325),(904,968374536138596406),(911,103065206253218178899132484),(922,102762421323924269040902169),(934,881451091183207301929778298916),(944,21103644591356310488466181658901839906),(945,99136086640987943144554504),(946,38388006945224996063715360),(950,887308094182588581),(952,125907370434729),(958,287231408701640696420439924761),(965,855787294636114065),(969,314474553264276597673174933536),(970,968382781602914387),(977,314474552120465855868293079069),(981,123615801299355078483943430),(982,1053944579265675409),(984,819743646491574288),(985,126035128903314407644758076),(986,100617260621974),(988,118209782366367),(990,118209782390943),(991,114852638899398225428914205),(992,12987079838376621940768),(994,105011816611870),(996,2576153251072795848445747727147033),(997,12986944728737324982289),(998,115457101777677044089806879),(1004,810733700538114069),(1012,62870636594536924620849285),(1019,124255954919495),(1030,99516809453716),(1037,15167963207),(1039,104465887019183),(1043,104465887043734),(1044,846776247090651269),(1045,14093884498194169839678),(1046,14093884498192558907423),(1047,12618104422856248696854),(1048,7674638256168252850309),(1049,37783433354950489835978772),(1050,1720444882952806462),(1051,3416421),(1053,75564874335441879278280861),(1054,689133764974985270),(1055,3383639),(1056,4686035992510107934751),(1057,104465887019177),(1058,3416445),(1059,1715924790516776992),(1060,13023964333070359429180),(1061,309521886338974382107604516896),(1062,846777347072065695),(1063,15973376166),(1064,855784546662260883),(1065,3383679),(1066,3137917),(1067,292183169190877664491052728342),(1068,2535603292889062655211326757535792),(1069,124807187701924),(1070,2535603292889062664220725840937040),(1072,1053947327709200543),(1073,110512998875188),(1074,98961684234292),(1075,116558500888648),(1076,10268344392),(1077,110511119826968),(1078,5637734424),(1079,10268442696),(1080,6443040792),(1081,99136086640974748669059080),(1082,124806717800596),(1083,88520954478622),(1084,2892119),(1085,3137889),(1086,1540340480276619286),(1087,107598678058756989319151652),(1088,3416405),(1089,2892117),(1090,292183169190877664491053039648),(1091,124258102993065),(1092,3514721),(1093,3449173),(1094,945889557857612060775072587798),(1095,6715317452202982998039),(1096,66497856775238581375606917),(1097,881448370657337264749968695332),(1098,725166411693146140),(1099,57429843203460139597349006),(1100,815244452427899013),(1101,115457101809206640400670807),(1102,98966314745908),(1103,2576175539736601708340870654853168),(1105,2150158270771006118241827568320546),(1106,103366241001619),(1107,117110606307475),(1108,100617260548231),(1109,510092958781867370335249203336),(1110,103366375415956),(1111,10268360776),(1112,2924885),(1113,67102393539577835217404049),(1114,130855172759721),(1115,841846379396338558637980663828),(1116,3514711),(1117,13135108664975164244003),(1118,725165861937872926),(1119,11342733448),(1120,14905446625006743552034),(1121,96768365756551),(1122,99517413531784),(1123,96218610188424),(1124,14093884498192089202719),(1125,1031423832416747653),(1126,131403921899695),(1127,98418170388646),(1128,2576175541550174941234547688718396),(1129,14130737436900431904790),(1130,103365838430368),(1131,684626311486185496),(1132,79173159100457),(1133,38388006895682650443800607),(1134,64684874009295898050478222),(1135,277332120402534598015944507438),(1136,309521886338924839761984585760),(1137,3449175),(1139,3449161),(1140,257520848090832965900827885576),(1141,257520848017045989606123896840),(1142,8633900483645847994530),(1143,8634107675069847797893),(1144,1026930674525446213),(1145,6494006103054195196039),(1146,100617461989524),(1147,314471832406338143370275766292),(1148,1067469673342738564),(1149,2793801),(1150,12581147876616525365316),(1151,116561655562327),(1152,14428692504),(1153,104465887043719),(1154,8191210140077483212833),(1155,314473646569853338256736239648),(1157,100617260753055),(1158,126035128930347550415429667),(1160,8389615651),(1161,12617996332616766767159),(1162,1026920778988101686),(1163,12987016787981905764384),(1164,309521886338924840862301519904),(1165,12987070831176964505632),(1166,14020097521898996146236),(1167,12987016787982039646225),(1168,100064014278681),(1169,12544240884268099321929),(1170,114856365533520330727522364),(1171,3121493),(1172,567044848352607465658708041748),(1173,14647012050793696116740),(1174,4624934147632914851794182187778205),(1175,227806659853984634505198206984),(1176,1711436585663029340),(1177,99135643779503741924089881),(1178,67102393593621030745907350),(1179,1026930674592751688),(1180,115457027990700749251862563),(1181,968374535333118076),(1182,8412616117598292582454),(1183,462803294968600701273789431991982708801540),(1185,103915996545052),(1187,12986944728738600034329),(1188,103366375415972),(1189,1720444884563615838),(1191,3547447),(1192,7708197100478817945883887129886780),(1193,99135754568059523376398344),(1194,8633913990596103823522),(1195,15368839265),(1196,1026919679476473908),(1198,108312969494662),(1200,7859128208856238309500),(1201,107598936367221066481573956),(1202,125351372595241),(1203,1837530228068040750),(1204,855787295105867921),(1205,12544308438262912557124),(1206,14610298737421724516418),(1207,309521885896220999690805190733),(1208,1000293939048353528887267131426),(1209,8412562074958963245224),(1210,314474553190431072933779046432),(1211,314474553190431071832119705631),(1212,487779811128841541318787465224),(1213,2109620691987628867296612329979912),(1216,12617949347),(1217,15348127970173423058976),(1219,314474553190480614179082043472),(1220,126034796825896133218549828),(1221,14020088509751603462235),(1222,1017922379652071558),(1223,287231409033736142291944603668),(1224,314473646569911886701293961248),(1225,14093884498194169970782),(1226,68916557090809215412502669),(1227,37783101282034714451451940),(1228,107599010100150317097787465),(1229,6653437518338606477285825278672921),(1231,12544240884268098854917),(1232,981902380739747991),(1233,12986944728737324933137),(1234,100617462005910),(1236,37782510954692559136620573),(1237,314474552489441283485173473333),(1238,111225344855152483302244369),(1240,68915450241121649538793604),(1241,8412530547011919970436),(1242,62870636653085369849487496),(1243,309054892208587513470924364779689657658346083675635746),(1244,14093884494345812033598),(1245,855780697834782877),(1246,130854635888806),(1248,15973761121),(1249,15167512673),(1250,15167963247),(1251,5903665252851260727429),(1252,15839568068),(1253,15369535597),(1254,14093884498192559169598),(1256,118208774864936),(1258,125907370434695),(1259,100617260621959),(1262,15973785697),(1263,115457101795695841719861327),(1267,115460864954007075964067934),(1268,106696152761801014447448158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1538428,get4 s1538428 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1538428 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14ea0a0c4510e75 0xf1427941bd88e2 0x1b7a0e0c4cb099a 0xfac1c44307860e) (w 0x54a317c4d90a77 0x129a353c12300d6 0x1ba62d286df93d2 0x277433885110a49)) (q (w 0x15f445d89e70d36 0x11c395855d0dd2 0x25e421647078926 0x11840638143028a) (w 0x6fc38386e90556 0x185420588370bbe 0x714023872b0aba 0x51624983ff0386))) (q (q (w 0xe24355803d0445 0x12d4100877107d6 0x514270874713ba 0x1d643a8838b085e) (w 0x11c39582df0e4e 0x113c39b41458e86 0x504362873b028a 0x51416d872e828b)) (q (w 0x11c39581410d8a 0x70e0d083ba828b 0xe220a2c9110289 0xb6c19041c58406) (w 0x11d40d085cd0be2 0x20ac256851308ca 0x15b4249889b0dd2 0x1d2c399822b0452)))) (q (q (q (w 0x1a5c31f80470e56 0x1d0c1ff81410d8a 0x1cec0a2844f0e6e 0x1caa0a0c7590ea2) (w 0x24e2114c04705be 0x13843a389dd0a22 0x51434b87430ea2 0x1cec22787370282)) (q (w 0x129c29085a48283 0x15b4249889b13ce 0x50423886970c7e 0x24320a2c7430eb2) (w 0x1d440a081451222 0x51614e82ce8283 0x18520a0c1410ea9 0x15943ac422b8ae6))) (q (q (w 0x112439f41418282 0xc9c16a43bb8282 0x221c4e0844305e6 0x265c3a384b50402) (w 0x112c3a187370eaa 0x1d440a0873f037e 0xb6c39782290e4e 0x11c39583bb0e76)) (q (w 0x11e0a0873f1202 0x155a0a0c04f072d 0xbd4060816309f2 0x58e11b86ce8183) (w 0x18420dfc3450965 0xd143094229868a 0xbd607885dc846f 0x1f3204bc12f012d))))) (q (q (q (q (w 0x158433e412f8ace 0xd6e23d835a8777 0x1efa0f4c56903d1 0xedc4b744b38aba) (w 0x173624989aa8b4b 0x25422eec1a50ef9 0x12741ec45df8ab2 0x12762b2888c87b3)) (q (w 0xe522f8c1a50f91 0x159444d43958536 0x10f62ae843c8c23 0xe821ecc3f707b1) (w 0x1742309c46308de 0x90c13082e50452 0x24c42bf89cd0b16 0x22e442286150d3a))) (q (q (w 0xa54088882f0c52 0x11c206855b0ace 0x98417285d08453 0x15fc4e6858b0486) (w 0x22e4422869d1262 0xddc08b843b0c52 0xcfc2d985b50b2a 0xa560238567057e)) (q (w 0x273412182e512e1 0x211434e89310afe 0x16d602386291172 0x252c2bf82430ba1) (w 0x185433a86970d0a 0x159c16282e50636 0x5c430645d1808e 0x24c415383a101b6)))) (q (q (q (w 0x1a5c34e88450c2a 0xdd411b85d10b1e 0x42cf85b5086a 0xcfc08b810d1256) (w 0x11c14a8567057e 0x11640b8815a852b 0x197428485130bae 0x90c172831b045a)) (q (w 0x24c42bf89cd0b16 0x16d4422869d0b82 0x20bc31488b911c6 0xafc19f8229052a) (w 0x2104206855b0ace 0x11c1a8835706aa 0x167c11b867482b7 0x27341bb8111058a))) (q (q (w 0x20fc42984350872 0x11c2b382bf067e 0x160c0ad84228453 0xd5c11486850c36) (w 0x56e206855b06aa 0x19ac11b84fd0a2d 0xc6c12185490baa 0x160c1ba82c505ca)) (q (w 0x27342c5894b0afe 0x214c34784350872 0x107c30d8623107e 0x10342ad856702b6) (w 0x166420f415b808e 0xd7a114c40d06aa 0x16f42224295808e 0x10943d5861286bf)))))) (q (q (q (q (q (w 0x111602385631246 0x11661ff84fd0bf1 0x13f448b86f30c7d 0xd4c27f84ba8a13) (w 0x5aa27fc5430a66 0x5ae0cc819b035a 0x11c2ca85b301b5 0x3c44d885be81b7)) (q (w 0x152623c897681e3 0x166624c84950ff9 0x166438b84930e49 0x1a940d386e68b33) (w 0x67c0d186a28b6b 0x10043ed45b58b6a 0x21e441745bf880a 0x277a2e0c471094e))) (q (q (w 0x14d22e8c53f0a72 0x17fc1bc43af875e 0x18362a8842c8bf3 0xede25683b70955) (w 0x16520abc04702ad 0x11c05a4595808e 0x167e023859e816b 0x233ec0471255)) (q (w 0x11c4604001808e 0x175602385d48d47 0x1a0a116c0470459 0x11c49f4683808e) (w 0x1b1602388a28d4b 0xef2367c047136d 0x11c3b043bd808e 0x11e02387aa8dd3)))) (q (q (q (w 0x1c1e22484510dad 0x1b52393c44d0ff5 0x1faa395c7e1089a 0x62a397c6e108a2) (w 0x1a8a01bc189006e 0x1c1c39540018002 0x1cae42782d28313 0x1362399c44d0f35)) (q (w 0x1e5a39bc4b50402 0xffc1d7473b88a6 0x14ae1ff852a875f 0xe430a82a701b5) (w 0x6c0b984b90166 0x160c2bf8435105e 0x21144718423083e 0x184434b86991102))) (q (q (w 0x10340b1856d0f26 0x2ce2b284930abe 0xe3a06dc59f0741 0x1cfe1fa84b986ea) (w 0x87a3a1c5050d89 0x1bda3a3c2230046 0x156417740cd819a 0x1d2e0e4895485df)) (q (w 0x1d46101838709b5 0xb5416881f911d9 0x1d661a880da8eab 0xbda3b0c1d3132d) (w 0xe2217bc54b0aa6 0x17dc1bc477d807e 0x124c0ad47ab92da 0x220420f415b8ada))))) (q (q (q (q (w 0x1f2628186c48f7f 0xdb22fcc59f0bf1 0x1db426447cd805e 0x44421c476d8996) (w 0x124022816a902f 0x2e41a4400b8016 0xa5c07840b9805e 0x13dc27a89c081e3)) (q (w 0x13de08f82d489eb 0x6c241cc297059d 0x200a42fc0df0232 0x14416a44f589ea) (w 0xb9436248038652 0x223624984a690f3 0x249c491489b87fe 0x7c2451c57f1143))) (q (q (w 0x11a44b548bb805a 0x8b432e48c186aa 0x7541ae84be8cbb 0xd76031839683ab) (w 0x2396081810b0b3d 0x23b62b882fb0b01 0x12ba480c479128d 0xd5443f490988de)) (q (w 0x3cc071863490ff 0xa5614a841e921b 0x17fc1d088c106f1 0x149440a43798b3e) (w 0x243e0d787188bff 0x2446075830f0da1 0x24ae1ab837501b5 0x1c0c488c1b71221)))) (q (q (q (w 0x24fe10584da9273 0xc8c19381c90471 0x250627a82d105a6 0x354235847d01b5) (w 0xf441eb852488d7 0x11f61a883a087af 0xe8218cc5750631 0xde411b45738ae6)) (q (w 0xb942c749458b3e 0x175c0df49478aea 0x11a44b641bf86ea 0x11f420f494d88f6) (w 0x72c0e482ce88fb 0xddc02a839292a3 0x255609186468727 0x8e2235c0c908d5))) (q (q (w 0x13d4430423989ea 0x23be27a88ee90c3 0x93233dc4f50cf5 0x13d4185424d89ea) (w 0xd8627a83608617 0x1782166c4f50599 0x13d43d645e189ea 0x21627a80848f5b)) (q (w 0x1d52376c4f50dd9 0x13d43a5475589ea 0x1d2e08c864689eb 0x22b24adc8770db1) (w 0x1ea4382895f861e 0x25be0db86fa92d7 0x1bea4b8c12d05a9 0x25e636c87851222))))))) (q (q (q (q (q (q (w 0x1c02116c22d0609 0x243c37d4305835e 0x25f61878704921f 0xb324bfc04f0bcd) (w 0x1bb419e498583f2 0xa640d7899d90c2 0xaf415b870503ba 0x269e3ad80c7019e)) (q (w 0x1b3244ac1b31129 0x1aca4d5c77901a6 0x34c3c249af80ee 0xddc21d49b18db2) (w 0x72c0e382b8936f 0x1b0406b86ca937f 0x45c4db49cf8fb2 0x130e27e84c2936f))) (q (q (w 0xb4a4e9c1e50a89 0x19ca203c1c9080e 0x25224ecc0df01d2 0xcb411c49db83ca) (w 0xa2c4dd432d865e 0x277e0ee89489377 0x27860fd809d0099 0x19da305c56f0c15)) (q (w 0x1e9a33bc59d053e 0xec10e495592aa 0x278e1918238843b 0x221a4f2c2970b39) (w 0xe824f4c59d0aa6 0x1f041db88e507a2 0x124c09d80d1095a 0x1040ca40d18682)))) (q (q (q (w 0x5844ce4197832e 0x584430819682c3 0xede2a982ce832f 0xa2c1e8c16102f9) (w 0xa3c04948e5867a 0xf440bc833d0796 0x11f2049c16110c2 0xb1a1e5c46b0b3e)) (q (w 0x1bb411243d183ee 0x54a183c1e5060e 0xf2a235c06b023a 0x13da064c0d50192) (w 0x278a06ac3290402 0x86c19e43cb864e 0xd5c3ac421b857a 0x49c096867288fb))) (q (q (w 0x1d6628a858c89ef 0x8aa4cec0750c6d 0xbcc39b422b846e 0x2340fa49e38ee2) (w 0xcb449a823893d7 0x36433e894c926b 0x27b6212841f0196 0x8aa11bc2370c29)) (q (w 0xd5c1aa847d0b3e 0x11fc18086868457 0x23d439644a18942 0x18bc26d4687838e) (w 0x27be17984d88c5f 0x27c638280cf0dc9 0x27ce37d80cf0db1 0x222441780d10869))))) (q (q (q (q (w 0x3462b2840d1172 0x78c38c84f71281 0x124c24f88f50ca6 0x25da4fac297018e) (w 0x191c0088473033e 0x48c08d86730e12 0xbe447a81e3023e 0xb3a008c297056e)) (q (w 0xa5c4e68315130a 0x1b8c067894292ef 0x22e434e801112ee 0x257c13180ff105e) (w 0x1a1c14b89f5056e 0x1e12008c565018e 0x10c3a349778926 0x22405480b107ce))) (q (q (w 0x18f43e586ad051e 0x20bc03a870d107e 0x6dc07f8695023e 0x54c03a86768087) (w 0x114c3bf87850086 0x25dc2b281b70d4e 0x984121822c8087 0x264c2c1857f05ca)) (q (w 0x90e2b684711056 0x344347869d0f1e 0x25dc02186cb0f0a 0x10e2b280c702de) (w 0x322040c2f90101 0xe41ba88810c16 0x221442b863f02e2 0x1c340cf84ab1232)))) (q (q (q (w 0x11cc3bd856d01aa 0x1dfc3c7840d0aca 0x273c4bb878508a6 0x4600880430dde) (w 0xadc021c3b10599 0x1e4406380c9852e 0x4606386870022 0xcbc196830b13bd)) (q (w 0x99410e813481ab 0xc2c0fc82cf01aa 0xcb442140d5852e 0x38c15980d482e3) (w 0x876096864a81ab 0x1152132c14b01f5 0xb962688225073a 0x4d2197c1dd0795))) (q (q (w 0x10bc1e5890302e2 0x3544a481dd052e 0x35607180eb085e 0x9a4185832f1291) (w 0x257c37580d5104e 0xa5c02140d582de 0x10c2b582648087 0x32620e80c9016e)) (q (w 0x3244a883311301 0xbca064c0d513ca 0x213c44380d584e2 0x4d6169855305aa) (w 0x188c429868f0485 0x1e3c23884230c36 0x1e442b289770f0a 0x174a0b7c40d02de)))))) (q (q (q (q (q (w 0x1e14249817188e6 0x1594100813501fe 0x3240b786ef0f22 0x276c40840118022) (w 0x157c2ad87570086 0x46008855b0f1e 0x1a742c181730485 0x215c31488b9108a)) (q (w 0x124c23885d3105e 0x24a021c56d081a 0x326187882907ba 0x3220b7c1fb0445) (w 0xdd4029417381d6 0x22842c1405387b2 0x90e14d899c83f7 0x15bc2b885070e85))) (q (q (w 0xc2c0fd82ef04b2 0x99607582bd05f2 0x1e9448a89630c31 0x188c32b868f096e) (w 0x1e7423889230c42 0x10343d38797127a 0x2032134c4b70022 0x11c40ad432f81d6)) (q (w 0xbe42e7880482b7 0x1c642358673114a 0x15b4075815b117a 0xf760f181cf1082) (w 0xf7438981ad02e5 0x26fc1348841065e 0x180c39f417381d6 0x202423887b304ca)))) (q (q (q (w 0xaf417c840d06aa 0xcfc3ef80eb137e 0x265c41142658022 0x9940e787df1012) (w 0x1864402417382e6 0x11fc49186230d1e 0x15b4206815b0df6 0x11ac121815284cb)) (q (w 0x24dc41942438572 0x103412183dd818e 0xf9e0d9856d096e 0x54c35980810435) (w 0x21841ee81b30362 0x3fc1f381c703ba 0x1c4c23984930086 0x210413286f50fa6))) (q (q (w 0x15a425b840d0ada 0x1ac03b86788103 0x5c1148401044a 0x8e40ed82490026) (w 0x1b141d082590b92 0x15c42838505097e 0x7ec177853d0ade 0xae417c82990536)) (q (w 0xcfc10789bf057a 0x248c31086570022 0x131c301873f081a 0xf7a00bc35508e2) (w 0x186432681db80d6 0x7ee49186230d1e 0x54411082030c99 0x7ec29e84bb09fa))))) (q (q (q (q (w 0x195c00b80e101de 0x11c420689230c42 0x1874411401786aa 0x20242388017039e) (w 0x9a40b980810fbe 0x1d40358646802f 0x13d437682230103 0x7742bb82990536)) (q (w 0x20820b9c757065e 0x209423981fb9136 0x11cc49188810c7e 0x1f7440381730e06) (w 0xa8a00bc40d002e 0x132c238834f09f6 0x21d417c879d099a 0x10343cf81e505d2))) (q (q (w 0x1d4126417381d6 0xe5423588750ce6 0x1ffc45e871903ca 0x6b4121421b81d6) (w 0x1f5438980ff03ca 0x210410d815b0086 0x143a0d6c56901d6 0x1334265821b878a)) (q (w 0xaf443a83131026 0x794409422181d6 0x440b981ad0442 0x95410d4173802e) (w 0xba443a84cd0996 0x76c32d41ad83ca 0x7941ca81ad01de 0x56c409421b8f3e)))) (q (q (q (w 0x6b4110c7d50ffe 0x90e47c84ca8453 0x24a4112833710b5 0x1bec339847f00d6) (w 0x278416642498ada 0xdcc0e6885b00d6 0x24a431b871301fe 0x11c40ad804311ee)) (q (w 0x15a42b688410492 0x1ac0ed864a80d7 0x31c07080ef0442 0x5c0b9821b0452) (w 0x794110406b8022 0x5c008821b00d6 0x3bc1ef864680d7 0x7941ca8081035a))) (q (q (w 0x5c03581739022 0x156c2af8172802f 0x248a00bc453002e 0xa1c10f406b9106) (w 0x157c0aa417383fa 0x5c20e88fe82ab 0x132c01788f8835b 0xb144e641db899a)) (q (w 0x186434288530cea 0x10344e084b10dc2 0x15b4249855f0ad2 0x10c23880b30a22) (w 0x157c00886cd0ad2 0x5c36c86e30db6 0x86e03683de8167 0x2ce00b80b30dc9)))))))) (q (q (q (q (q (q (q (w 0xf941d18371073d 0xe0426e82670d56 0x88603682030c56 0x8a641980d10d1d) (w 0x10343d289150c32 0x15b4238855b0f3e 0x9263d3879d0926 0xaf414c81dd0471)) (q (w 0x9a61858265856e 0x33c4f9890f0191 0xa1e38c8745018e 0x20a407182210ce5) (w 0x1bec487830f0192 0x201427e883308fe 0x15b44208719050e 0x107440387ff0e8a))) (q (q (w 0x156c0214287881a 0x1b40b740438aca 0x9a414d82850c8e 0x250c38182b71052) (w 0x1b606380cf137e 0x20a445282210c8d 0x174c23989430e06 0x10c408855f00da)) (q (w 0x92408682870926 0x5c008841d0aca 0x1ea400bc0b3035a 0x884325416f8022) (w 0x1c141878829114a 0xa1e0d088568493 0xc3c4d385990e4a 0x33c206842f0e0a)))) (q (q (q (w 0x1b4086856908e2 0xd41fe87aa80db 0x6942f384af1046 0x18fc1c5841d0492) (w 0x123424884231102 0x7a42b4810d0ba6 0x11c4211861b107e 0x6b400b880900da)) (q (w 0x2cc2ad8011067e 0x5c412840d02de 0x1b61ce824c802f 0x1f22059c4b513a6) (w 0x2cc0d6416f8a02 0x56c3c84017802e 0x1dfc00887790f0a 0xf431740b3802e))) (q (q (w 0x5c059878e835b 0x7f428d84d68167 0x107a124c62f0712 0x14f40c3424d8e3e) (w 0x156c20f824d0c46 0x114c059418789fa 0xa1e24a82868167 0x4343c280430f21)) (q (w 0x1de43c780b30d96 0x1cfa008c011002e 0x18e200bc3d90c02 0x10e2b489b706ee) (w 0x1362059c36d06c1 0x216c0ed41c5838a 0xd54126429985d2 0xddc0658944849b))))) (q (q (q (q (w 0x10ec21284bb07ae 0x20fc44586550ce2 0x764342868b0d1a 0xd542b185cf0d02) (w 0x103427e82ef08f6 0xf5c1bb837883b3 0x20fc311866f0876 0x3643288659106e)) (q (w 0x14f40aa84bb0196 0xd54177847b03b2 0x55627e8563081a 0x1d2a0ecc2db0f49) (w 0x80409a42a3823a 0x79c1b284d0826b 0xb16100862e8573 0x22a174c32d0ea9))) (q (q (w 0x114c3ee42ef8c06 0x191a197c3ff0627 0x1a5a1b8c127025a 0x8044de43798f7e) (w 0x23244c983150a22 0x127c41788b90d3a 0x47c38c88090aca 0x5f21cac13501fe)) (q (w 0x65a0c6c8e5031a 0x6320cbc28b066e 0x61c0aa846105f2 0x3fc008840d06aa) (w 0x79c25a81c082ab 0x27640aa87ff0383 0x4e40b183e90df6 0x15b440285690e8a)))) (q (q (q (w 0x464339807510ee 0x20244208719023a 0x21c400883950f3a 0x23ec4f641558272) (w 0x158c206804310e6 0xd841d182488087 0xd3c1aa87ff096a 0x1ae420180530086)) (q (w 0x54c0d8846b009e 0x1c6409c8163085e 0x2024402838b1082 0x11420840438022) (w 0x65c0b082f7112e 0xa2c37683370666 0x27640a882030446 0x21dc38c87450086))) (q (q (w 0x15b41f486fb1082 0xe540aa879d1012 0x10e09c88710022 0xc6418f85130d89) (w 0x1a742cd88c90b16 0x22e423d8469108a 0x127c41785d30c52 0x5462b680d30ac6)) (q (w 0xa2c19b816102fd 0x5861c5845482ab 0x1d1a0bfc42f083a 0x65e19b85e103f2) (w 0x63419e802702a9 0x243c2308027832e 0x158c25088330df6 0x1c6427b83290e8a)))))) (q (q (q (q (q (w 0x13f415c87fe82ab 0x1c6427b815509f6 0x63616d879c82ab 0x5440bf87d302aa) (w 0x202440285650ada 0x3fc3db89b10db2 0x10c00882a5081a 0x5fe180860e82ab)) (q (w 0xba20a8c10702a1 0x634124c3291376 0x54437d8719121e 0x2024402856502fe) (w 0x5543db87450db2 0x201c008840d0086 0x1ce14780728087 0x27b20a8c355030d))) (q (q (w 0x1234219847d11fa 0x5562b1840d0922 0x1aec0bfc28f0fd1 0x68c1f980750e02) (w 0x1c8432680d7033a 0x46c2e988570b82 0x103407f811f0246 0x124c09a84710ac6)) (q (w 0x63600886e11046 0x101436980730d41 0x273c0ce83f307fe 0x124c2e988570b82) (w 0x47c09386670dca 0x3fc238840d03fe 0x1acc03a817e80e7 0x46c22986f50c6e)))) (q (q (q (w 0x147c2bf417f8246 0x1b9415cc56d0c22 0x1014422869d02fe 0x22e40ce83f307fe) (w 0x215c2e080d70c52 0x1cc2cc85d3105e 0xa94206842f01fe 0x26ba039c4710ac6)) (q (w 0x17e20bfc15308a6 0x44c03887930a26 0x114c0bf87130346 0x20ca089c471081a) (w 0x10342b686110a3e 0x1cc09a42f788e2 0x1ce0218011031a 0x6363d285cd1045))) (q (q (w 0x204c0c384530d11 0x46432580750382 0x10bc2498599023a 0x1f7a0c3c471081a) (w 0x114c422869d0572 0x170431488b907fe 0x3fc2388187105e 0x1b342e686e4830f)) (q (w 0x6342b181870573 0x61e008804300e6 0x1d402c81690c95 0x54c0d8846b0e0a) (w 0xaaa02cc0c701ae 0x6fc0e786750af2 0x149427d85010996 0x16ac41f86710876))))) (q (q (q (q (w 0x108c312861b0c42 0x277425a851100b2 0x10341ff81511026 0x16623880110ac6) (w 0x164088811702a9 0xa4c22987df07fe 0x12342cc87a90366 0x44217848b0926)) (q (w 0xffc202817e80b3 0x215c2e080c7033a 0x1d6238840d0ba6 0x277442985110c21) (w 0x54444d879f0c7a 0x556238840d02b6 0x140427e88810529 0x16fc25384290c7e))) (q (q (w 0x158c06380d902fe 0x129a0b4c45308e2 0x2204429863f05ee 0x11c420684230c36) (w 0x1cec08b816882ff 0x5a6065840d0366 0x44c0db888f1129 0x32c06b80d902d2)) (q (w 0x15b40aa817f018e 0x272a03ac56300ea 0x107c06bc525069e 0x277444086710a22) (w 0x129c409863f0c86 0x114c3ef83ff02a2 0x158c206805900ea 0xae402184710022)))) (q (q (q (w 0x44039818d030e 0x1af202cc1630086 0x226c3e584611122 0x3a422981970fba) (w 0x46c08f89550e46 0x124c4108757057e 0xd42224073836e 0x204400b8763071e)) (q (w 0x18a4440840d11e2 0xffc1c5862d0c0e 0x2040e08646802f 0x4ba03ac11d0232) (w 0x5c03a872312ae 0x22e434e88210022 0x1c0c03983130f4e 0x20fc440863d03da))) (q (q (w 0x103407f882f0c52 0x124c37181630022 0x1ce0218059104a 0x97428585750cb9) (w 0x14ac292858b0482 0x277444d851108de 0x19c431e869d096e 0x18b441f88b9002e)) (q (w 0x6aa00bc3ff0926 0x18fc3b184ad00ae 0x109431088810c0e 0x24ac2e380470b3e) (w 0x11cc23784630c26 0xffc0b18563081a 0x8ac20f405786ea 0x15c253863f1102))))))) (q (q (q (q (q (q (w 0x26dc088811506ea 0xffc00b882f086a 0x124c0b18563081a 0x4d43d383130526) (w 0x209441086e300e6 0x15e021801100b2 0x3fc08682490f49 0x12cc2e983050e02)) (q (w 0x1d4c41187210926 0x11c421186230d1e 0x1662b1840d01a6 0x12ba039c49302fd) (w 0xb9203ac1a9080a 0x150440982ab039e 0x16242c184fb09fa 0xafc3e2833d05f2))) (q (q (w 0x1afc14781b51242 0x164039872500ea 0x16ac31f868f0386 0x108c31288810c46) (w 0x1034217841d08e2 0x16606981390ac6 0x49c0d780270c8d 0x9e3ab81ff0652)) (q (w 0x2c425b89eb0449 0x1af42fd828f0372 0x13c00c83f307f2 0x6840a484ad123e) (w 0x109401387230a8e 0x16f4440863d0e06 0x1184239846f08c6 0x18c4314883f002e)))) (q (q (q (w 0x10bc07f882f0ba6 0x4e42b182a5081a 0x124c41087c701a6 0x4402b8059104a) (w 0x6bc12440178086 0x5e00b81348033 0x5c013c2db0f4d 0x10c008805700b2)) (q (w 0x1bb41998144802f 0x179c0d0872480af 0x192c372812701a6 0x1d1c027803b107a) (w 0x80407f80570446 0x11c43ad87a9026a 0x5c2b28569104a 0x442b1840d0086))) (q (q (w 0x108c44184a6802f 0x1660d3861e8087 0x88a040c74703e9 0x44610088870736) (w 0x184a089c38909bd 0x68c48f4119808e 0x54603c8224823b 0x149208cc119083d)) (q (w 0x5a61ec81558cda 0x15a408a88d3025d 0xb64004412f8926 0x1ae03584a682ff) (w 0x22c41dd418788c2 0x65e29d898c831b 0x260a0d3c2df0011 0x6c624a8881080a))))) (q (q (q (q (w 0x7061b281ef0999 0x1a7425385210b15 0x70e41f88b90c7a 0x8ae45f86ed0445) (w 0x129a120c3650b5d 0x26d41e542498c7e 0x27bc26d425d8666 0xae61948950852b)) (q (w 0x9d214cc1e50531 0x133a0acc94b02b2 0x144c32f42d9849e 0x2242172c3f707b2) (w 0x117420d42f781d2 0x9cc08940c38186 0x17a204ec09f013a 0x138427f409f81da))) (q (q (w 0x2d61a180b481db 0x752089c3410bf1 0x15742cd41d58abe 0xc4e2af88c0860b) (w 0x130a0e5c1cb080d 0x156430c43198ab2 0x9a64df8268863f 0x99208ec4990239)) (q (w 0xd043d542659302 0x6fe1a281be872b 0x2720b7c4eb02dd 0xfdc029409d84d6) (w 0x9ae2af86a480a7 0x24a1a2c4e10a11 0x15943674093835e 0x6fe27781be87bb)))) (q (q (q (w 0xa1a064c1af0191 0x156422c4287820e 0xf9e1aa860487bf 0xebe2498957075d) (w 0x44a1fcc4e1002d 0x22cc49a41138a26 0x824293432d865a 0x14641c444038702)) (q (w 0x10462a982d0880f 0x278a219c3810691 0x3d40c1444584e2 0xf8c05744598112) (w 0x221a04dc09b0332 0x12721f1c2c50092 0x137441f88530a22 0x168425683730c7a))) (q (q (w 0x79c09b445d8926 0xd244434463896a 0x111439b446b869a 0x104c076896c888b) (w 0x72a076c4390d06 0xedc26f41cb8572 0x20d41b98511062a 0x214c21c8437093a)) (q (w 0x3940b242b9907e 0xd601a839482cb 0x136a1cac04905a9 0x138c3ea43b7880e) (w 0x165a203c9650fb6 0x16cc06e446f821a 0x205a06ec1630b2a 0xfc40264415882a)))))) (q (q (q (q (q (w 0x259a026c38509be 0xf2c33d43858baa 0x12762aa82ce88fb 0x26c0c8845b0331) (w 0x77415a409b8132 0x36e1ac80da8323 0x1ea415ac2db0dc9 0x128614786be88b7)) (q (w 0x12ee26788bb0859 0x25225fc6510979 0x11dc25740958b62 0xd041a1843488ef) (w 0xd0e10582ce8683 0x11da21ac9810e59 0x26540c143fd87fa 0xf40584477925a))) (q (q (w 0x1741ac87628163 0x162c130851680bb 0x3b61ba80ec8987 0x131e27584ed0bfd) (w 0x1e44267c0f70191 0x1346392875b0e0a 0x1e2a10ec1270439 0x132226fc6bf0f8a)) (q (w 0x102620483c1077e 0x51611583230289 0x25a216cc2d90975 0x3b421b44bb851e) (w 0x13be100883881db 0x2416e817f0d95 0x13841aa850c89ef 0x20541ff84c689ff)))) (q (q (q (w 0x202c22284ee898f 0x205427384e10ede 0x17d2284c44b0fae 0x21d2285c12b0266) (w 0x110c26d81e31132 0xa5c2ce82010a16 0x1bfc2a488188a1b 0x9d2290c2f9061e)) (q (w 0x202c34b84e5106e 0x250418a81eb0a6a 0x252428581cf104e 0x68424c85210d62) (w 0x14343b787bd0e3a 0xa5c276844b0fae 0x131c3eb450d8fea 0x1a6c33885090896))) (q (q (w 0x142c41383150b1a 0x131e27684f10ad6 0x11e44c988550b09 0x1c7437f88190932) (w 0x13c427587bd061e 0x14bc26382f909da 0x200436e87f50a1a 0x13c60d38788898f)) (q (w 0x2062284c13113d1 0x142e22487e70eca 0x142438e81a10932 0x62278c4eb09e2) (w 0x4c440145098262 0x148624c850d8e3a 0x13ae29084eb0a15 0x13c427581a10a19))))) (q (q (q (q (w 0x113436e8801098e 0x131e3d087f5103a 0x69423c83011231 0x135c025820c89d7) (w 0x18435a404b89b2 0x1d1c03e8222841b 0x1614298858889e3 0x125c28985348a17)) (q (w 0x148625a84d68a1b 0xadc1e5881f0599 0x14ae14b873d0ca6 0x14ac0a588a905e9) (w 0x17943f642f5852e 0x1f8c17a87810fde 0x14be3da87148a57 0x82c04f86f70a56))) (q (q (w 0x2154308452b85a6 0x270428887ed0966 0x1f8c2a982f50f02 0x14ee29581390312) (w 0x154c39580d509b5 0x27c10582d50a56 0x52c3f7853b0dee 0x3562f08182813f)) (q (w 0x117419e82070521 0xa40d183cb0b4e 0xbdc0c186b50122 0x104c4b6414b8e7a) (w 0x20fc1ec84390d06 0x226c214863d0a02 0xbde1ff856d0aca 0xb3c2a983b7109d)))) (q (q (q (w 0x52c19885e1040e 0xffc37b82f708c2 0x114c0a6814f0bca 0x1cf43f387af10da) (w 0x1f8407f809f0272 0x49408f85990e2a 0x46c31d80130fde 0x1e043f6855d0246)) (q (w 0x170c01e401385ea 0x244046807f0416 0x6dc2f081530306 0x4d404f845308fa) (w 0x1caa048c73d0026 0x8bc103867b04e2 0x1f944ab8992813f 0x10a431e84fd10a6))) (q (q (w 0x118443683ff1136 0x4c04f81390122 0x1e042ae84930aca 0x2463f7856d05ea) (w 0x214c20889c31325 0x12cc21e8685062a 0xbd43c080910dee 0x1fbc24985650026)) (q (w 0x1fac3f1854d0fda 0x4c21781608027 0x52e01284f28123 0x136a0a6c2cd04c9) (w 0x3ea0b0c1c9039a 0x196a07dc8f5061e 0x34003800f0e22 0x724006862e85eb))))))))) (q (q (q (q (q (q (q (q (w 0x71c1b142f7839a 0x71c0c04331839a 0x132c2878363839a 0x214c4e28534876f) (w 0x199c0d084ad0c7a 0xffc0e681c905ea 0x1c243ad8499062a 0x1c32d89510652)) (q (w 0xe2c17b800f001a 0x10bc1c582f685eb 0x71c11883b68823 0x13fc1244231839a) (w 0x8c43a4424988e2 0x18fc422850b09fa 0x1d5c17c8479094e 0xffc39686eb086a))) (q (q (w 0xedc16d82f4876f 0xbd422686c685eb 0x3c00384110c9e 0xffc12442f5801a) (w 0x1d04249875a8493 0x22a17ac2f50892 0x15b4301885d0fee 0x1d5c23884ff09fa)) (q (w 0x13841ff81cd0392 0x1c00786350abe 0x1d6c17a873d001a 0x11944c5408b8462) (w 0xede29e86a885eb 0x2522208c4530d8d 0xb74396865b01f6 0x1c0078633034e)))) (q (q (q (w 0x3ee09c81c7001a 0x4416d81cb0cb5 0x113c3a0873d01f6 0x34003800f0896) (w 0x1ce420881390e9e 0xe6c45f40fb8116 0x18d4271872909b6 0x22c39c80fb0462)) (q (w 0x7240068007001e 0xcb2006c745039a 0x9b428d408b8262 0xada07dc4db09ae) (w 0x3ea0e4c297059a 0x341d58349069a 0x18ec30e86348397 0x112c22483610c6e))) (q (q (w 0xe943238347069a 0x51c25741cd801a 0x13fc301863f0ec6 0xd5427083ff08e2) (w 0x20cc1db8620828f 0x156c45142318846 0xffc27f82ee865b 0x7c4011839e85df)) (q (w 0xd8426482530782 0x14f4298824c873f 0xe962bf824d8a7e 0x107a1dbc4711049) (w 0x157c440883710fe 0x104622887ee8783 0xc0c23684810d89 0x11e41a2443585fa))))) (q (q (q (q (w 0x1d6c10e82e889e7 0x1e441e584ee85d3 0x88a277c7a90eb6 0x11e4382450b851e) (w 0x14ae412830f068a 0x13460d081a509a1 0x2024295c52b1045 0x19c46145318fbe)) (q (w 0x204c0e785308a77 0x142a298c44f03ca 0x229c32580670406 0x19e0f186bf0a62) (w 0x142e15b88cf04c9 0x12bc298c4791049 0x52438285bd0c92 0x142c2a0c0c701ee))) (q (q (w 0x100408685408a17 0x142c111454180be 0x192c2a981fd007a 0x14ac45382b704ca) (w 0x19c200805f0a82 0x1ff4277810d09a2 0x113c22487df1012 0x7940f181dd1026)) (q (w 0x1b943c887ef039e 0x73c29540678822 0x277446681c88803 0x1f7c15684011026) (w 0x1ea4159875b089e 0xab640486e50b72 0xab440481a512f9 0xb743d442ad8dca)))) (q (q (q (w 0xb4a200c20b0567 0x1ddc20082b3043a 0x39c07c82b10c96 0xadc14b82b28803) (w 0x1b9420087770567 0x3dc16e896a8803 0x14c425444ef8e0a 0x31c0a485bd0c92)) (q (w 0x68403184ef0566 0x208c1ff8777020e 0x100439285991012 0x11243ef88090ffa) (w 0x19c15686e5089e 0x19e3f787910822 0xab622881a70dc9 0xace24883f50b41))) (q (q (w 0x1d6c10b805708b5 0xd161a287de842f 0x116a200c4490ff9 0x10460d7833d0652) (w 0xba40fc80230445 0x93c2f082db0f52 0x1b943ad82170822 0x204c227834483f3)) (q (w 0x208c0e782e903ce 0xa7c3da42179012 0x85c0ef821d0c96 0x11e416d87a903fe) (w 0x202437281f90e0a 0x87404c80a483f3 0x1ea426f80190bc2 0x1afc14781850eb6)))))) (q (q (q (q (q (w 0x2642f084ba814b 0xa40ef80a910c2 0x292014c28f0046 0x6940d4870505b6) (w 0x209440481f9033a 0x19c15684510dca 0x13843a640998fde 0x1dc444388130962)) (q (w 0x18fc1b9883708b6 0x41c24a84ad0b42 0xffc37281a10aba 0x1f7c41288230802) (w 0x2643928809089e 0x1fbc03382ad08a2 0x2ac35f4067839e 0x296430833c8133))) (q (q (w 0x61605b80bd02f1 0x77e25a82190a41 0x231a0fcc49312e9 0x3ec28d80510efa) (w 0x215418f41ff87de 0xcb210bc56d105a 0x14f44c44219849a 0x1564292885d0cde)) (q (w 0x126410b421d89fa 0x27c179872a842f 0x14e420f42ad8886 0x102c090844685d3) (w 0x51c19683730d96 0x48623884fd05de 0x132c26683c50295 0x1d441a5414783ce)))) (q (q (q (w 0x52e39685510832 0x6540bd812901f9 0x17ac17082bf0182 0xf1c37785d7035e) (w 0x21842ee83b30786 0x13240f0834f06da 0x1cb43c4877b0996 0x1b2c2ad820f0716)) (q (w 0x1c343c0814b089a 0x125c24987830932 0x1e341ff848b091e 0x65207ec78f0f0a) (w 0xcc06081cd0252 0x94c05a88610116 0x108c1a88357039e 0x1ab437784211252))) (q (q (w 0x1d40ce81a50286 0x1a3c4458889095e 0x3f427d857f0d16 0x1b2c2ad872d0f12) (w 0x4843c3814b089a 0x1c343c084710ada 0x125c24987830932 0x1e143c683ff0916)) (q (w 0x1e1c25a81470f1e 0x1e3c2b687810242 0x1264386848b0f1a 0x11243c284930f06) (w 0x22e3c284930f06 0x25740c183370449 0xc002802b004a 0x1de4161815481fb))))) (q (q (q (q (w 0x2704162840b0a22 0x11243c1860d085a 0x892090c78f0ada 0x944ae80fd0676) (w 0x11e437780f50242 0x13f43c0842908c2 0xe2c27085590492 0x1e341ff878f0ada)) (q (w 0x3f600180050f0a 0x3f43c384b5028d 0xd3c17489e681fb 0x18f44e4888110a6) (w 0x129c3c384fb0c7e 0x11c42ad82490852 0x4861ff878f0ada 0x214c18f89e70f0d))) (q (q (w 0x226c31f863d108a 0x4a62b2878f0ada 0xd6402d84e1072d 0x239c4f383bd0f0e) (w 0x190441f885307b2 0x15b43c4877b0c7a 0x119423a856507fe 0x18ba02dc78f0252)) (q (w 0x13d40b9836f098a 0xc4418485e1011e 0x57c0b2842d02f6 0x14ec0e5841701ca) (w 0x684356870d051e 0x16c25689a3033a 0x4a423084790dde 0x112422887830d96)))) (q (q (q (w 0xe2c39681210f02 0x22c07e83ff0f1e 0x22e3c887850f1a 0x265c126821110b1) (w 0x15641ff84e708e2 0x81c12f40fd89fa 0xb8c3d680850bc2 0x18442c785110642)) (q (w 0x52e19485650ada 0x238c473805d01d9 0x52c34b8699106e 0x1dec3c38959014e) (w 0x139c2b6872d0f12 0x4a423c86ef0aca 0x1c343bc878f0f1a 0xd3c27d82d88297))) (q (q (w 0x1d8c292833d0816 0x239c33882770872 0x1a6434d84d311c6 0x27744f384b50a22) (w 0x17bc38683290296 0x1ab40ce81a1027e 0x14c4d184ad0b46 0x13dc031805b0ef2)) (q (w 0x15b43c4877b0d96 0x15941ff875d09ce 0x1e04232847508c2 0x1e443c6812908e2) (w 0x1e04228878f0f0a 0x1e143c7812908e2 0x1e0202dc78d0f22 0x16c3c181210892))))))) (q (q (q (q (q (q (w 0x16e3c2878d0f22 0x13dc3bc8329021d 0x1e0c24c870d0916 0x1e143c8805b0926) (w 0x16c2498783089a 0x16e3c2808b0f22 0x22e249855b010d 0x215a087c05b10c9)) (q (w 0x103404581218286 0x15943c7810f08e2 0x16c3c2889d0d96 0x156c206898e821f) (w 0x4f4431812988e2 0x1b2c3c7810f027e 0x16c3bf8785113a 0x4f62258782821f))) (q (q (w 0x43e02d877f021e 0x1e1408784930279 0x16e3c8805b0efe 0x11c4087c849094d) (w 0x13ec3b6413d8ab6 0x14b209fc85d045e 0x164a0a1c4e704fa 0xe8c07d414b8a86)) (q (w 0x30606180c082ab 0x57e24c81a10959 0x5ee2aa82cb088d 0x163a0cac1a9123d) (w 0xfd425341cd8986 0x12d43a841e1892e 0x11c4206828683cf 0x9844a383208423)))) (q (q (q (w 0x17cc2b6858f1326 0x17840be425f8bae 0x20dc42285de84fb 0xb16138851a850f) (w 0xb6601583c706d9 0xd5427e82a107cd 0xbd2150c8371102 0x41433e42e18ab2)) (q (w 0xe0449f41018202 0x132c12a8948820b 0xbd625a82e983d6 0x81c322827105ad) (w 0xc2617388ac85af 0x2ec18480bf104d 0xbc442888ac817f 0x12d405f855705d6))) (q (q (w 0xba411c40bf852e 0x2fc00784b5040e 0xa5c05b82d285d3 0x95415d42eb85d2) (w 0x8e212ac1eb0996 0x13641758255119a 0x12d400780bf05d2 0x76c465400f852e)) (q (w 0xd0a05fc1ef0382 0x1d5c17a86470796 0x12d414b80bf001e 0x76c08283468577) (w 0x7ac12a84cd005e 0x7ae0078297096a 0x3ea12ac2970c4d 0x12d412a83490756))))) (q (q (q (q (w 0xa5c25a80bf001e 0x360068752817f 0xcc417b40bf817e 0x133409b834684ab) (w 0x82c1a481ef026f 0x3c25a84d909ae 0x1932174c0bf04aa 0xbc60f782eb8396)) (q (w 0xb5c1794137826e 0x4dc10584db0092 0x9540078297096a 0x4da05fc2e9017e) (w 0x4de00684b5001e 0x132a12ac387127d 0x257416bc3690a1e 0x1332174c4b5068e))) (q (q (w 0x5840f582e905e2 0x2fc12a8137001e 0xb5c2664161896a 0x3c0f5834903de) (w 0x58425a8255026e 0xd8c22b400f817e 0xdfc0078007038e 0x2fc12a813702c2)) (q (w 0xeb428d4007896a 0x48c454400f89f2 0x38c07982ea817f 0xf341e389c881e7) (w 0xbcc11a84f88247 0xe8c1d384a2826f 0xadc14d81ca82c3 0x264a0f5c2bd03de)))) (q (q (q (w 0x64216bc9cd04c2 0x15a420a4191861a 0xbc62ae88ec85d3 0xe1217ac55f1125) (w 0x139402e42f789da 0xace1ba82b280bb 0x13aa184c3550781 0x3dc23b43218aba)) (q (w 0xcc62af83a4865b 0x8c215cc5650571 0xd0407642318ab6 0x97e4a5825e81db) (w 0x90614f824105d5 0x90a19dc3cb1085 0x90e25a89d303ca 0x19ac1d0849b0399))) (q (q (w 0xc741d441cd8ae6 0xfec48443418932 0x13a40e884c0868b 0x22342d283fb076a) (w 0x19942d185fd08ea 0xbdc28b85070cc6 0x1a3c444868b0caa 0x214c16b86110ada)) (q (w 0x14cc24985650d0a 0x12f20e8c4130a86 0x1a2c32a852d047a 0x150c299868d0ce2) (w 0xbde1e582ce847b 0x201a18fc56d063d 0xd1e09c895b1082 0x5421a4c3650999)))))) (q (q (q (q (q (w 0x27244084151851e 0xd5e3da87228697 0x3ea1b1c40d07cd 0x41c1ab437f8712) (w 0x231427a435781fe 0xab43be43818446 0x1bb411583eb0222 0x154c14e884f110e)) (q (w 0x101422e43858402 0x1ec35e86e30352 0x24ec3ee87fb00f2 0x2044115874709c2) (w 0x278c191828b01fe 0xec4421833b0b3a 0x20844128201070a 0x1c0a03dc8070eae))) (q (q (w 0x138c410417182e2 0x139c410428b9022 0xa2e15d828a8647 0x1e3a15dc3710f69) (w 0x1b8c20e828b05be 0x1e9c19187dd08a6 0x5fc3c7428b8eea 0xdc616e86e28647)) (q (w 0x139c1d2c7dd08a6 0xa2e3ba828b1042 0x9c41c4804911b9 0x27617983eb013a) (w 0x26341d180030165 0x9f21d8c4b501f6 0xe8c1d685190906 0x1184239893884fb)))) (q (q (q (w 0x1ae1ff806a8767 0x20843ba840d074a 0x201c41284931022 0xe941d98370874b) (w 0xc8e1918775100e 0x1c8c1d2c1b30139 0x114c412812f0762 0xafc206841d085e)) (q (w 0xc8c4ee8511096a 0xc8e3ba8371100e 0xdc606380eb116d 0x1af423981b103d9) (w 0x6cc0dd87030e46 0x201c206819d036e 0x6e40ca86bc8363 0x11cc41f87030c7a))) (q (q (w 0xa5c1ab8857105e 0x10340ce82df0f1e 0x159419187a70eea 0x201c41088250926) (w 0x240c034825c8377 0x250c3ee88ad01e6 0x11cc1f983ff0e06 0x10343ab8857095a)) (q (w 0x20bc41f863d1042 0x15ac15d4069900e 0x6940d089430e46 0x18f40ca86bd00d2) (w 0xa5c1ab882f107e 0x208424985650f1e 0x1dd40dd82df100e 0x1a641283230f4e))))) (q (q (q (q (w 0x81404d806f0c8d 0x18fc44d87dc8137 0x11cc0f6888108a6 0x21404d85e10e06) (w 0x1034217832905aa 0x1eb414f8825100e 0x1d5c19187a7053a 0x13428d89c0810b)) (q (w 0x191c032809f0416 0x1c8c3858703138e 0x10342a9829f010a 0x209424983230f4e) (w 0xd2a026c8071042 0xf243ee806b0786 0x114c0b384610906 0x191c06f81790306))) (q (q (w 0x271c046831111e6 0x1c8c146870b0e06 0x1343da894105a6 0xc8c3d3840d083a) (w 0x201c41088250926 0x54c229807e809b 0x60a032c00501be 0x15141888811030e)) (q (w 0x8c00f87dd08fa 0x3a40a98453004a 0x201c249840d0eae 0x8e0328646803f) (w 0x1c8c47881a311d1 0xb5418a8329075e 0x1dd43ee80610416 0x124c19187a70516)))) (q (q (q (w 0x1962298807080a 0xc8c3d3801f0045 0x7e40386bd080a 0x19400f80590e05) (w 0x13435e88d9080a 0x201c41088250eea 0xeb41d388aa803f 0x11840c1816d066e)) (q (w 0x22422987dd1136 0x47407486bd00de 0x20fc385863d0e06 0x46c4aa882f0e46) (w 0x103400f80ff023e 0x124c2b283230f4e 0x7e4038821104a 0xdc2011c32907a9))) (q (q (w 0x220442983151372 0x18fc31e882704c6 0x67c15784ab01fe 0x1c0c23980230e46) (w 0x10343c782970aee 0x201c41284930aca 0x8c0d8801e8047 0x1e9c41080690dc6)) (q (w 0x206400b401f8646 0x4642124023803e 0x114c3ee83d9071a 0x20fc489882f022e) (w 0x12b431f863d1102 0x1e9c2b488250926 0x10343e3881900f6 0x8c2b1801f100e)))))))) (q (q (q (q (q (q (w 0x1b8c403832f0dc6 0x7ec41240239042 0x11cc0f688810c7e 0x1b8c22987dd081a) (w 0x14ec323404d900e 0xa3c3ab885f0052 0x255c0974029803e 0x1ec27087a71022)) (q (w 0x103440c8017104a 0xa4391801f100e 0xa600f828f044a 0x30415183f10325) (w 0x51c0ff809d01f6 0x138440889dd096a 0x10bc40c801700f6 0x1f7400f8807083a))) (q (q (w 0x1dc01440599042 0x16439181a30d7a 0x7c22987dd033a 0xa943718821100e) (w 0x8e02687030046 0x8c00f807b004d 0x8e00f8819002e 0x9e25a81470485)) (q (w 0x20843ee84e11022 0x38c06381708053 0x18ac0fe81cb029a 0x89440881e30abe) (w 0x1e414783070446 0x20fc31e81950d7a 0x114c371810d105e 0x159424988210052)))) (q (q (q (w 0x1d5c03d88250f4e 0x443c78807083a 0x4640c801f0046 0x7e22887ed0e4e) (w 0x69a011c1d50169 0x26640114029841e 0x512011c4e50a86 0x124c16b404d8402)) (q (w 0x1964a3822c80b3 0xc7a034c37512a5 0x13fc31f406b924e 0xeb4241406f922e) (w 0x103420f40778746 0x107c1c6891280f7 0x18fc31e8881107e 0xd1203fc40d094e))) (q (q (w 0x15fa042c35b0c7e 0x22623a84a70772 0x185204dc5030285 0x1d6205ac2c10862) (w 0x1b82060c6c50dd2 0xb3206fc701019e 0x114c3e840e3890e 0x534453896081d3)) (q (w 0x80c0fe8757059a 0x46e07389608233 0xa5c08ec327103d 0x724105811a825f) (w 0x16da08dc757025e 0x1f7403181490572 0x194c24980c7089e 0x69408d82f7104a))))) (q (q (q (q (w 0x1dd43ab8357100e 0x1c0c14b801f0dc6 0x1fea08dc7a70b22 0x1b8c16e811b0892) (w 0xaf208dc01f0eea 0xdba097c85b0bb6 0x19820a1c42d089e 0x16341ed86c50eb2)) (q (w 0x174437441459056 0x11141674167906a 0x114c3ed416d8402 0x26cc07082ea82e3) (w 0x166418a890681c3 0x11e40998903025a 0x3e438082eb034a 0x4b6411856d01ee))) (q (q (w 0x22c063895f01bd 0x1fac411801108e2 0x1c82045c8050ff2 0x37e07f81070f6a) (w 0x113c37087f90116 0x5c43ed82970896 0x1fec00887ec82f3 0x124c0908086830f)) (q (w 0x10342ad84711046 0x1fe42b4810d0022 0x486370844b100a 0x1faa0c9c44b0ff1) (w 0x1f6c3d28121089e 0x4860b8805b02f2 0x5e6238899f04d5 0x4840b881a70dc1)))) (q (q (q (w 0x1fe428487208363 0x6ee00684930932 0x1fac06981290325 0x21c3fc41d5889e) (w 0x1c8400c80ff0262 0x11c40dd81d50342 0x3422787eb01a6 0x208441181d90aba)) (q (w 0x11e40fc81928033 0x6438081a50602 0x208c410855d0362 0x5c43ed86e1100a) (w 0x15b446840198242 0x1ba2090c55d010f 0x41c2974131892e 0x124c094410781fe))) (q (q (w 0x98401c80008253 0x36448382ff05f6 0x7e43c988570196 0x4a42b280710ada) (w 0x11c420685630926 0x215c29f89068003 0x4ac17540718926 0x1f6406641298266)) (q (w 0xbc436240cd80b6 0x4ce00f86e28257 0x5c623884790ded 0x1fca0c9c0671291) (w 0xffc1248043081a 0x13840c6404388e2 0x1dac1b184fd06aa 0x6363e987f10ffe)))))) (q (q (q (q (q (w 0x2dc010803b08d5 0x1e7c3a48135009a 0x2dc21983e28043 0x6c625a81350ee2) (w 0x144111839b0ef9 0xe8c4e080fb0d56 0xb40d883610f3a 0x842a284b5038e)) (q (w 0x15740de87990856 0x1e6c06381e500b6 0x156c0de40218f4e 0x842a2842b0f32) (w 0x255c15486971102 0x1e743d4856d0aca 0x12dc3cd80c70f4e 0x132c1b3850e8043))) (q (q (w 0xb60f884b50a8a 0xf9428d83f106d5 0x7bc3b64051845e 0xd84287836d0996) (w 0x8bc10483890746 0x12d402584d909ae 0x274c03682428363 0x18443d4406d896a)) (q (w 0x1e6c0de861b10a6 0x156c229844b1356 0x24bc22689aa8377 0xdcc115804f0efa) (w 0x146c07d823503fa 0x1e943cb83ff08e2 0x6ec1b683a3069e 0x1e744e0851100da)))) (q (q (q (w 0x12d43cc81470f4e 0x12bc2218904838f 0x9cc444870f0f36 0x1a3c24584990926) (w 0x10a428d80fb058a 0x15b427d83a30afe 0x71c3d489c906c2 0x1b40dd879707fe)) (q (w 0x156c23881470f4a 0x270428887a70f32 0x17820ddc4b50f3a 0x144049862f04da) (w 0x1c3c378828f0a76 0x57c48086af0f62 0xffc34e8889032a 0x843d286110926))) (q (q (w 0x14443d387310f52 0x118c25a879d1382 0x113c3cb84510d9a 0x860dd84490f36) (w 0x6740d081990e1d 0xbcc47582c504e6 0xdcc1be84410886 0x1e941d883ff09ce)) (q (w 0x112425a879d1382 0x1b34225879700c6 0x146010875f089a 0x1e642ad80d10379) (w 0x1e5c229844f0d9a 0x1a7444088891136 0x1e9430884930d2e 0x1443cd87a10f52))))) (q (q (q (q (w 0x1e744e085110f4e 0x35c3b14051896a 0x270428883ff09ce 0x19c43d28093896a) (w 0x184434c869b11ce 0x1e5c3cd80630f52 0x114422784490d9a 0x1e9c02884710f32)) (q (w 0x12d43ce89c10a22 0x2752010c0210ebe 0x1b52028c20b072a 0xf8c09a40d18026) (w 0x12d400785a881af 0x1c0168233045e 0x656287876c805b 0x8043b882ad01ad))) (q (q (w 0x135415641bb896a 0xa7c20c8226838f 0x75625a825512ba 0x16a0ecc3790c21) (w 0x19c404941ed834e 0x7e634c869b11ce 0xeaa0fdc00703d9 0xe8c4ea88ef005a)) (q (w 0x3425a851b05e6 0x1460288388805b 0x81c28c82710a4e 0xb6224844f005a) (w 0x820ffc8530c21 0xe140b641fb83f6 0x12642144205801a 0x11c42b683ff09f6)))) (q (w 0x1b9436984cb0d86 0x7543dc81890dc2 0x1574217844d0896 0x3c1b0805b0266) (w 0x146c1d181950466 0x27044668007040a 0x1d5896a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2576175536713696768907899732140064),(3,15369429173),(4,1376296),(5,549711271242537766876087525511),(6,163),(7,138004749828270),(8,8322211925),(9,116560514719828),(11,761166618121920597),(12,917576),(14,99136086640974748669124625),(15,1253500),(16,15369420854),(17,59153181376103029644788629439710044166),(19,1031440876323643561),(20,3557105689),(22,1076486219318616232),(26,32039854985043498058178569),(27,86441664369572614550798343),(30,15167725703),(33,37887338625045356674744180405577523220),(35,15089819494550180372486),(37,1071980968343355560),(38,12282306696),(40,69218899307252555697340599),(41,38387564205347329960124424),(43,824256049930616994),(44,115457101809206639528173615),(45,1474612),(46,99136086627477144262221829),(50,63473212956935285967132795003677802524),(51,11073994836),(52,99135754568063921825587208),(53,12581251484149651120220),(54,1031440875048476804),(55,309519165702428384635390599200),(56,314472436869247950683319304214),(57,314474553190503132176749076500),(58,12987016787981905371153),(59,14832795855),(61,12544308438262644121668),(63,19275935832078444355217203416237940791),(64,68915413338628502156787877),(66,37782658542155949306093600),(67,314474553264303625318252920892),(68,940940819941250617650820399181),(69,64685353593128161509244950),(72,954863732155646025),(73,911223009280366027766162071560),(74,14610172612438741082118),(75,968366839288701063),(76,62870636513462784875282448),(77,111225787599515054718165033),(78,72241656614175694682063007),(79,12282355862),(80,4624919292049842839252729330409556),(81,125355601207437),(82,6936768499818081550495),(83,2576168112700828905866535981408297),(88,68311983446482716623732871),(89,8449626715836684763268),(90,8458066897759923964230337445683223),(92,7342691439533838475398),(95,100617260572807),(96,34894767854672817329213016283139944084915628728364),(97,117661972979867),(98,968373436358566035),(100,6678482552090996744340),(102,954862087518232597),(104,116560514154520),(106,66497340275413366634348684),(107,1017931176953176233),(109,17614319690372888063773096886073966598),(110,25388475337673277540712452),(111,6752310033289857671191),(112,68915450241121648733372548),(113,515040184766146011380633968776),(116,117658012532808),(118,484618917385840316845448570179328858570756),(120,68916630855267512113897604),(121,99516339626118),(125,15168291014),(126,37783101282034714451451945),(128,14647012049144898576388),(130,124258304319623),(131,64079820749594892020424727),(135,309521886338924840862301683772),(136,1017924028986687657),(137,314470926228392185669124931588),(140,959366237774995580),(141,117110136438908),(142,12282380463),(144,314474553264267588822505062453),(145,15369609357),(148,118209782145156),(149,517249969098023311461261407400700556984364),(150,289950986378533192012078164625134518542361),(151,1031441425274151076),(152,21103644608692609489748739391427633196),(153,1015832),(154,12282306710),(155,138004750090439),(158,37783433305411993446514748),(159,20920262413538366430443056732585726244383909183568),(160,12101681162682389569604),(161,68916889244808478203216004),(162,285857938298936282707408083334315654616395251412582444),(163,125909249368197),(165,115154464449364470646071364),(166,815247201408401556),(168,110512261333137),(170,15168282822),(171,2150128559605231334346751075393563),(172,314472437570291788827159412772),(173,38388006895679902000422967),(174,100617461145637),(175,12987079838375883300889),(176,14967029965),(177,548888),(178,66498779238544706425299091),(179,519972560441801814625563555334750055358508),(180,2576145827362085644327847054663753),(181,4503234731298638596562915014361230),(182,125906363760809),(183,309519165997544756919495245870),(184,954848891298914397),(185,96218610172049),(186,12544240884268099248148),(187,292183169190877666690411528214),(188,56494725384533198341711880284211937286),(189,8191322751510859112615),(191,11274739765),(192,125909249663140),(194,6936696433976968110220),(195,14363033724),(196,5772050456),(198,37887338810752079046000128282295967764),(199,37783285731457754636484630),(200,99517749108905),(201,846777347407331412),(202,8449626711437027410088),(203,72241656614175693541277830),(211,11274723353),(214,1017931176953036937),(216,71939535839743076782751912),(221,125907504652457),(222,102763306875732796166021140),(223,30226798351064124178899015),(224,1031448572972146821),(225,6957180967699092880815805615030364),(226,71939425159275335990698153),(227,131406069555383),(228,824258249289384084),(229,80273342496881),(230,67798375979971741878909431214751973442),(232,4248464844533938871690730510955652381642604602),(234,8449577160296119410712),(236,21104030021521334094481285867094294596),(237,8449626715836416032917),(239,15973785726),(240,12987079838376689000521),(243,125908511170695),(244,12617964804669589348377),(245,8449455562004655816817),(246,12080971801),(248,810742502202318980),(249,1026915284316102788),(250,1026919682631049348),(252,115763096345846591558852616),(253,125905356111897),(255,15237582630763625193559),(258,15369429161),(262,7822068051783578886153),(264,37783285731455555479003161),(267,314474553079768624539298619423),(268,309517654655852345189689081929),(269,110512261333127),(270,309519166034501308107826266180),(272,8412670171244819177604),(275,137454323122354),(276,34803424006423688812462394098544323674262718791705),(277,102265924141192),(280,2535568626940742411793932958859284),(283,1032565307699144883961235914802),(284,102266259734690),(286,943344466074829032560735682605),(288,8449514109901403922566),(290,128452353101016640017170444),(292,37783101282034715055530057),(294,37178453918299661143810121),(299,117661167190101),(303,4259615217133325848005234090235629674240065566),(305,100617461874836),(306,846776247426293908),(308,815247201408360596),(314,13134604256868827963428),(318,591799419484533064374896771220),(321,887312492832915590),(323,126035128867289459990233148),(330,15168028838),(332,8449563658843757912233),(336,8458074324795586113269525281054740),(345,3579060206902842753046),(346,83571339878453),(348,124828343131208803425116182),(353,124826276897696021939372087),(354,16040706239),(358,103915996954786),(363,115457101809206639326847023),(364,116561655931021),(368,14020088505353087230043),(370,38387564205347329960124464),(372,1540282755446136851),(373,9798992004),(374,38388006895679902000398389),(375,37783101282034714451451974),(376,1711436585125765173),(377,16040648878),(378,107598235323386772274618404),(386,14020088513050473570349),(388,126034354072506568654004260),(389,851279847053607069),(393,12544348975607361216585),(396,107599010140684363212816420),(399,14020097521898996146268),(400,37783433305411991298613273),(406,4624934147632545862865663305187485),(408,940872212773717115899065573449),(413,824256599887782050),(415,1491011),(416,38387453493353840409575455),(417,104465887019143),(419,48664909515185314478071863),(420,1031448572972007557),(422,124804368744580),(430,99135754491495030840434713),(431,15975551421770813849608),(432,125909249654980),(445,1468220762757849094),(447,1017931177355968646),(448,837769048305770632),(452,963883583378350214),(457,99135754523020228232028167),(463,567044849717995330573849395365),(464,15053020595190753755202),(466,72241656614175694682054809),(468,38387453493361538668937248),(472,8449563658844429009064),(475,69275742871637),(477,107598382910851808959569961),(485,105015642783906),(488,93697912764113224611545110),(489,12618144956902162473030),(491,13577312604388730724423),(492,15237582624165011775561),(494,4605276765716465124106420426129301742576713772),(495,309519165702428384634585186336),(498,16040730798),(500,4612235505416387600413),(508,51081285320315832667643977),(510,12987016787980898795549),(513,125907571695751),(515,125357748199465),(516,1031448573509222600),(525,981902380739747986),(531,99509896257557),(532,309521886338974382107604516944),(538,309517049787010571166800003101),(539,1540282755446259734),(542,314474553264218049226603929629),(556,66498779238544706290983045),(557,100065759707189),(558,50175107423898830956134422),(559,13171484235866900856912),(565,6752269528384962347140),(567,819741999438700567),(574,100616857993366),(578,792726454291079303),(580,309521886338974382107604000793),(590,116011228913830),(592,97318121488400),(594,14130714927699797540944),(601,14020097521897922011165),(604,99135754523024077261185092),(605,855787294636105873),(607,124523639551377846750167076),(611,7181353014),(615,7859128219852428533917),(616,64381535461482800234111001),(617,2576175540341064627155384631164976),(632,60452784995845011189923974),(633,309519165702428374186741465117),(635,98967322034231),(636,16846110906),(639,126035128889805808591347785),(646,14093884491595690663998),(653,16040706222),(659,15369552038),(666,1720444884026638398),(669,96768365830279),(674,15369535652),(679,15906472125),(693,103366375415941),(712,117110270763165),(716,117658348167263),(718,100617260703894),(719,1842008532686258180),(723,100616656683144),(725,3547445),(726,819708464871432246),(730,711654512695975969),(732,92367432900633),(733,2892057),(734,3547417),(735,109957673000977),(738,3547423),(739,3350817),(741,3547433),(744,14093884491595489370191),(745,292188911588520833979833827348),(746,1842030525603495980),(747,14942340130748496445506),(748,37783433323428041827393568),(750,35062427820024499074736153),(751,940942028867007175288410374204),(752,103915527094429),(753,1026930671908069381),(755,2352987320683521356116354364768264),(758,1032479775865302696979031826468),(760,314471832406347149468475039769),(763,3252551),(771,3481929),(772,3514697),(776,14093884498193632993367),(779,127243944051482240049889330),(785,3514709),(789,110512731136135),(797,954843394345042004),(802,130857253134511),(809,99517749108884),(810,3449189),(811,3481957),(819,684627416702812184),(820,14093884498192089145375),(824,3481969),(826,124826092412252981700476978),(831,7268841412844082880644),(832,14020088513050473963580),(841,115154464449364470646194212),(849,1819512527466643500),(853,16040706225),(856,103366241173637),(866,262470492037476332793191841836),(872,564567155771003225575670390932),(879,567014925889013962453879062608),(884,2576128490155799620174094440783916),(886,102266461036706),(889,126035128867289459990429732),(899,14294892568),(917,130854165987478),(919,7516880920),(921,100065826488374),(922,102762421323924269040902169),(925,100065826373686),(927,99135754568063921825587268),(931,96768366002309),(936,124259243729031),(944,309519165702428380786294431785),(946,38388006945224996063715360),(958,963883583378350217),(969,314474553264276597673174933536),(970,968382781602914387),(977,314474552120465855868293079069),(982,102266460979345),(986,100617260621974),(988,118209782366367),(990,118209782390943),(992,12987079838376621940768),(998,954875284611965077),(1030,99516809453716),(1037,15167963207),(1043,104465887043734),(1044,846776247090651269),(1045,14093884498194169839678),(1046,14093884498192558907423),(1047,12618104422856248696854),(1048,7674638256168252850309),(1049,37783433354950489835978772),(1050,1720444882952806462),(1051,3416421),(1053,75564874335441879278280861),(1055,3383639),(1056,4686035992510107934751),(1057,104465887019177),(1058,3416445),(1059,1715924790516776992),(1061,309521886338974382107604516896),(1062,846777347072065695),(1063,15973376166),(1065,3383679),(1067,292183169190877664491052728342),(1069,124807187701924),(1070,2535603292889062664220725840937040),(1072,105014904504479),(1075,116558500888648),(1076,10268344392),(1077,110511119826968),(1078,5637734424),(1079,10268442696),(1080,6443040792),(1084,2150158270771006118244577354039340),(1085,3137889),(1086,1540340480276619286),(1088,3416405),(1089,2892117),(1091,124258102993065),(1092,3514721),(1093,3449173),(1094,12987079838376689066064),(1101,106390158108042179981795401),(1103,2576175539736601708340870654853168),(1106,103366241001619),(1107,117110606307475),(1108,100617260548231),(1111,10268360776),(1114,130855172759721),(1116,3514711),(1124,14093884498192089202719),(1126,131403921899695),(1130,103365838430368),(1131,684626311486185496),(1133,38388006895682650443800607),(1135,277332120402534598015944507438),(1136,309521886338924839761984585760),(1137,3449175),(1139,3449161),(1140,257520848090832965900827885576),(1146,100617461989524),(1153,104465887043719),(1155,314473646569853338256736239648),(1157,100617260753055),(1158,8412530535465772695652),(1159,88517128732700),(1160,8412706189046654935193),(1163,12987016787981905764384),(1165,12987070831176964505632),(1166,14020097521898996146236),(1169,12544240884268099321929),(1170,114856365533520330727522364),(1171,3121493),(1176,1711436585663029340),(1177,99135643779503741924089881),(1179,1026930674592751688),(1188,103366375415972),(1190,119688268305299409180672066),(1191,3547447),(1207,88520954478620),(1208,855784545655709831),(1209,8412562074958963245224),(1212,68916889042083812607229976),(1213,2109620691987628867296612329979912),(1215,2778977345597823223246314973347860),(1219,314474553190480614179082043472),(1222,1017922379652071558),(1224,314473646569911886701293961248),(1227,37783101282034714451451940),(1229,6653437518338606477285825278672921),(1232,981902380739747991),(1234,100617462005910),(1236,37782510954692559136620573),(1237,6715425574331791884309),(1238,111225344855152483302244369),(1241,8412530547011919970436),(1248,15973761121),(1252,15839568068),(1254,14093884498192559169598),(1256,118208774864936),(1259,100617260621959),(1260,707149264137011296),(1262,15973785697),(1272,702645113209921557)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1538428 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b9436b85b50001 0x9f4057886d0dba 0xccc1c58453073a 0xb443da80b3066a) (w 0x268406180050176 0x3c2ab81d50836 0xfc40ca83610466 0x146c1f283a3075a)) (q (w 0x34003805b119a 0x12d44e08205005a 0xe7a000c13302c6 0xbb41b2834906e6) (w 0x41437286d70cce 0x1c02d84b508a6 0xc1bf40058266 0xd8412981f10746))) (q (q (w 0x3e25a89c90a8a 0x16643b289a90e09 0x54c0b5819d036e 0xfc426d82cb0592) (w 0x146c17983ad07de 0x654265822f09f6 0xda4018802f004a 0x12d44e0800700b6)) (q (w 0x9614e829f040a 0x19fc1d1809f0a35 0x115400780250166 0xb40068007000a) (w 0x4cc25a89c1040a 0x5ea002c001053e 0x71c26d80fb07de 0x7ec00080d1000a)))) (q (q (q (w 0x12d44e08205005a 0x120c06a40018042 0xe8c1d685190f9a 0x14407d400585b2) (w 0x3425a8005058a 0xe2403b8182800b 0x135c2f0820b13b2 0x25bc002864509b2)) (q (w 0x1fc416c83e90df6 0x11442268013001e 0x12d443886d90716 0x15b4006800700b6) (w 0x16c0d388071012 0x60108001000e 0x6ec0b681050481 0x625a80210002))) (q (q (w 0x136408883eb0d55 0x15a002c201110e 0xcea003c201001a 0x3340a4400f801a) (w 0x16f442985350dca 0x5c425586490c7a 0x1bea009c5990b6a 0x1fc440487190f46)) (q (w 0x16c0c380130fc6 0x93c0ee8335030a 0xd34093800f04a2 0x88c315804f00f2) (w 0x14440038747043e 0x3fc229844f0402 0x210c18a844b026a 0x3a009c0050aa6))))) (q (q (q (q (w 0xe6c2d38223048e 0x142a98013116a 0x110c06b40058402 0xb3c16a8553110e) (w 0xcd4056400f8402 0xb9c132401384a2 0x2dc009823903ea 0x88c01d807d08d6)) (q (w 0x340038747043e 0xb141f883e50402 0xbcc44385530b3a 0x4002800f04e2) (w 0x960a7804c8043 0x221c2a9859d0042 0x14007827105e6 0x13c4009833a8043))) (q (q (w 0x340128007043e 0xfb41f0800f0402 0x12400284430712 0x8445a872b109e) (w 0x50411240058402 0x227c0e7860304ee 0x265c1aa847109fe 0x1e5c3cc84e107fe)) (q (w 0x156427e844b0892 0x11c40e1882e800f 0x124c2b2856d002e 0x6840fe845c801f) (w 0x133c07b870f029a 0xffc21484790de2 0x114422786cd0f2e 0x1e6c249800f0f32)))) (q (q (q (w 0x343d4856d000e 0x1e7c2ac84fd0f42 0x1e943ce87a70002 0x1643514007800a) (w 0x2114429830505e2 0x12b42eb863f0c7a 0x124c2b2856d0566 0x5940e5401387fe)) (q (w 0x2040b9402188b2 0x8418885e103fa 0x86006828f0a76 0x6a40d086af0e1e) (w 0x119423a8013033a 0xffc378842908c2 0x113c36687970642 0x13f43d0833f08a2))) (q (q (w 0x1e94000879f0ab2 0x1e9c2b6800700b6 0x143d4879d0926 0x4c00787988027) (w 0x1e9c3ce87a50f42 0x5d2009c0050f52 0x1e5c4d5847100d6 0x1124225844d0f32)) (q (w 0x1e7c3d480130f36 0x1e9c3ce87a50002 0xcc2003c007000a 0x138410c4013924e) (w 0x11c4206802589fa 0x11343cc87970f36 0x23a2016c45108a6 0x17c0d4805301b6)))))) (q (q (q (q (q (w 0x133c0d780210d5e 0x11e423284750de2 0x15b4249842908c2 0x11bc08584550f52) (w 0xcfc006842f0206 0x1c2ac84fd0f42 0xe2c3d3802d0d9a 0xffc000879f09c2)) (q (w 0x86002879d0f4a 0x92401283730f29 0x1e64017c47105de 0x1e7c010879b0892) (w 0x1e943ce87a70002 0x8600380ff000a 0x15b43b2813b1065 0x10342d687a908e2))) (q (q (w 0x113c22587990f36 0xb436680210f2e 0x1e7c3d384fd000e 0x143ce87a50002) (w 0x1e7c07e879c800b 0x862388024800f 0x8a2003c0070ebd 0x1ea42b6831f0926)) (q (w 0x11c4225879b081a 0x13f400387970f3a 0x1e9400287a10f4e 0x1cea003c0010f3e) (w 0x442068471004a 0x1e943ce80010f3e 0x1b3439980070d9a 0x11443cc4007800e)))) (q (q (q (w 0x97c2ef402d800e 0x68441b884510a6 0xd7447486030c02 0x10a423a846500c6) (w 0x7b2018c5590ada 0xd3c378842d01ee 0x10a4018846108f2 0x1594249856d00a6)) (q (w 0x18c1ff84e3067e 0x1ea42ac84fd0ebe 0x129430840318f3e 0x27043d48511009b) (w 0x1544000879f09fa 0x11243cd87a70062 0x1e741ff802d0d9a 0x1e94002875f09c6))) (q (q (w 0x113c3cb80010f3e 0x1cd2003c0070f32 0x4e27e847f0026 0x15ac45289d705d5) (w 0xa5c006890b0616 0x18a42388308805b 0x1cbc2b2882f0266 0x1dcc203880f1046)) (q (w 0x1f6c07f88f5039e 0x4943fc849508a6 0x98c08f8721100a 0xa5c05f80e101de) (w 0x17c43f540318dc2 0x3cc175870101ce 0x4a441388a9062a 0x340e482cd0ad6))))) (q (q (q (q (w 0xa5c3dc87210932 0xbac07387eb0abe 0xb342b581291152 0x343fc811d0392) (w 0xc414b8805101e 0x4b445440519046 0x39c07c882105d6 0x37c08e808b0392)) (q (w 0x4e414b8805001a 0x1442b2842f0062 0x124c41140319046 0x10740d3872e80a3) (w 0xb5c2ea81cc80af 0x14142c1882305f6 0xeec29b853d0a0e 0x1cfc32b868f05ea))) (q (q (w 0x180c34b86210c46 0x13941aa83091246 0x20543e1801900a2 0x11c420681d30ac2) (w 0x203c41080570fd6 0xc402d8773100a 0x1460008005000e 0x1fe4014844d0dc1)) (q (w 0x1c018805b00a2 0xc600287730002 0x22028c47100dd 0xbc3714057800a) (w 0x11340c486db0da6 0x10bc01880010896 0x841aa814a805f 0x11c422586d30662)))) (q (q (q (w 0x16636d855909fa 0x1b6c271842f0312 0x401781250dc6 0xbe02b8031000e) (w 0x252035c7bd03d9 0x62c01b81010502 0x55c0a48037842a 0xd4c2de85cb0b8a)) (q (w 0x192428a851306b2 0x73c37b83a911d2 0x31c079849902be 0xc540fb87ef1292) (w 0x269418686531152 0x8ec0f68297104e 0xffc3d7800d08fa 0x112422587cf00c6))) (q (q (w 0x101c3f287150342 0x1be03584490896 0x7b203bc82703d9 0x18c4bd407d852e) (w 0x194c07986f507fe 0x12642f881a700b6 0x2060d0855f080e 0x2043ef80511049)) (q (w 0x1dc18a807d1152 0x3423e844b0342 0x131c02b802f00de 0x140038031085e) (w 0x22a407940518002 0x16c37382970ca6 0xffc01483550bba 0x112c2af80510e26))))))) (q (q (q (q (q (q (w 0x1bc035800d08fa 0x10bc2638057005e 0x400280070062 0x14540ab80368053) (w 0x14340e781490dfa 0x2524063890d0752 0x194c454831503ee 0xa5c41389a5061a)) (q (w 0x18c24c87bb0476 0x17142e585bd0342 0x57c31e88530c92 0x204c22587d507fe) (w 0x23a42f1835103da 0x12641ff80630342 0xa440987d50e36 0xc4002806b00de))) (q (q (w 0x101c017842f098e 0x11f402b80010896 0xb32014c007001a 0xde14b856b023a) (w 0xbc014812903da 0xa60038005001a 0x2340e580bd08f9 0x6e40c1817d08b2)) (q (w 0x14600281a6805f 0x44a02bc8690da5 0xf4c308882f0072 0x1f7c01cc4930aca) (w 0x18a434b80cb01b2 0x13f423885ed0462 0x15c20e840d030e 0x101c3ea81d30fa2)))) (q (q (q (w 0x175c289816880af 0x10a4351847508ca 0xffc2b2856d014e 0x61c22886e280d7) (w 0x1a4362406f8052 0x26c29682790426 0x9d417082f108ea 0x211437988e70ce2)) (q (w 0x18fc3208643106e 0x13f42b081d307fe 0x1de22880d080d3 0xa402b806f01fa) (w 0x1c02880010062 0x206194897080fb 0x48411d82fb00d5 0x159424983150796))) (q (q (w 0xbe4346891c80d7 0xac18c81830cae 0x92c148402b869e 0x178419e84590306) (w 0x1b92045c0f5001a 0x81c24e842d0056 0x11e436080f50116 0xae372888d08c2)) (q (w 0x11e436181af0d81 0x67425684af092a 0x23c1df80b08117 0x50c21681cb0f5a) (w 0x154c2aa829f053a 0xd0c2f0802e811b 0x136a017c08d023a 0xd0c16a85530092))))) (q (q (q (q (w 0xbc07281cb0416 0x214c12f891c805f 0xb94337866d108a 0x1a8446b81a3135a) (w 0x11d423286c1005e 0xac256846108f2 0x1ac2498565111a 0x1f436e808b0dca)) (q (w 0x3f427e80d100d2 0x58c203800d00de 0x15840e9805707fe 0x1c018802900a2) (w 0x1fea015c001000a 0xac38380d10ec2 0x1c014805100ae 0x18fa015c0310002))) (q (q (w 0xa9c44d8047046e 0x10c238813d06ee 0x15741ff840d05da 0x15b43f985650926) (w 0x204c36d816300ee 0x14402b802b1022 0xa401880070002 0x114c0d386da8057)) (q (w 0x32c06c8038805f 0x17b411886290d2e 0x10e27e840d08e2 0x10c024c1a701a1) (w 0xe2c0c381d309c6 0xa4015802f089e 0x400280070062 0x114c0d386d68087)))) (q (q (q (w 0x146014802b000a 0x114c37240438086 0x1034238823101a6 0x14402181d309c6) (w 0xc4015802f09fa 0x113c0248001000a 0x61c00280070056 0x24014802b089e)) (q (w 0x174076402b800a 0x238c37e86f50dfe 0x1a6423c86010ca2 0x3fc41589070572) (w 0x82c48188a9062a 0x72c24985650ada 0x26cc16680e70326 0xdc08e85910236))) (q (q (w 0x34227841d052e 0x213405485b4805f 0x91c454803b0082 0x25cc4a481cb0146) (w 0x16444d982cd01ce 0x67414b8037023a 0x24006802f0077 0x5242dd815e805f)) (q (w 0x22a404080ff0e2e 0x39c03181cb0416 0x3c44d986d7018e 0x1ff41ff803b006e) (w 0x34227802f0fa2 0x1a4a017c009052e 0x11c4419831f0a86 0x73c0c3856d09fa)))))) (q (q (q (q (q (w 0x26cc16680c71292 0x138c14b8037023a 0x1ff43f987e10abe 0x1062ad80728077) (w 0x204c27184fd0461 0x10e20684710082 0x1a74492847900c9 0x18a445c88450de6)) (q (w 0x1263f284fd0fce 0x1744492808910f1 0x214c444868d106a 0x12f432886590cae) (w 0x12421c85430826 0x124c2b2856d014e 0x41c271855909fa 0x1f943f387af0fde))) (q (q (w 0x73c0c3804301a2 0x31c4b989490476 0xdc08e89b3059a 0xa5c006802f0076) (w 0xa4015805b0012 0xc400380050002 0xa5c05f80e08053 0x11fc20688328057)) (q (w 0x3cc07386fb0122 0x31c3ff84fd0396 0xc641ac80ec805f 0x1a5c34c883711c6) (w 0x3fc38c88c9093e 0x240c4548081062a 0x20043ff802f0416 0x72401b856d0aca)))) (q (q (q (w 0x4741668949039e 0x12fa017c00d052e 0x127c18a84b107ba 0x3cc38c8903020a) (w 0x11a423d86fb005a 0x1f8c206883308fe 0x73c01787d3089e 0x31c4b989490476)) (q (w 0x15b408e81c9059a 0x342ac84fd1012 0x1ffc27188010f6e 0x201c3f882970ed6) (w 0xc640ae8586805b 0x188431186570d1e 0x1bec23f824d0e6a 0xac45486d901e6))) (q (q (w 0x1dac27181291366 0x13f41aa855f052e 0x1f8c40380370ffe 0xb422587d30892) (w 0xfdc25c402b801a 0xc4c023847b0742 0x6342068393083e 0x1824311844d0fe2)) (q (w 0xe2c1aa83190cb2 0x74c27188010f6e 0x21bc3ff876b0ac2 0x1b62016c02b00b6) (w 0x16c016802f834e 0x1f8a016c8070056 0xc4016803788a2 0xa40008005000e))))) (q (q (q (q (w 0x1c015805b005e 0x40148031000a 0x156c2ac87e48003 0xe5c02a8022800b) (w 0xd5427286070cae 0x88c0d2897e800f 0x5344f8870503fa 0x156c206875b0192)) (q (w 0x1b9408683b70022 0x220c0de40238002 0x99435f80c700ea 0x156c19b828f050a) (w 0xd2014c3b70022 0x18fc2f381e907fa 0x123424881a5107e 0x174c382861b1102))) (q (q (w 0x207406380f3037a 0x442ad840d0ad2 0xa4011810d076e 0x4410887250032) (w 0xe2c37280010ad2 0x208a011c4531012 0x1b94011862b0052 0x114c40482b500b6)) (q (w 0x27407d40238002 0x51c05981b30746 0x1fc25a81df0b32 0x208c01083ff1026) (w 0x202422a83b7002e 0x207400080230fbe 0x442ad840d083a 0xbe445240238ffa)))) (q (q (q (w 0xd3c25a83608053 0x1034491841f1026 0xec2015c0110ab6 0x67425a81df013a) (w 0x129c25788130b32 0xafc41183ff0042 0x1034008841d0002 0xedc22987df0046)) (q (w 0x262016c7fd1012 0x48c20486ab04e6 0xfac179877d00c2 0x77c1d880930056) (w 0x22044738671096a 0x18fc32086431026 0x1f7c1db802d0042 0x415f84531012))) (q (q (w 0x1ff42068011083a 0xae41180230eee 0x401582dd0dc9 0x116a011c0230eee) (w 0x8c00082bf089a 0xb622680228057 0xec41c380f303d5 0x1b9416e8000805f)) (q (w 0x73c42d4031805a 0x204c0e589970ea2 0x208c14c8829114a 0x8c20e8825061e) (w 0xac02d88090fbe 0x16e2018c0310eee 0x16c20e8001004e 0xae01686e50056)))))))) (q (q (q (q (q (q (q (w 0x220431f89171045 0x11cc01588130e6a 0x1b940188705034a 0x112c3ef8809005a) (w 0x113c3f740238046 0x1144372402b8046 0x8c3f7800105ba 0x17c2508224805b)) (q (w 0xad40004031809e 0xd601187ef08a2 0xee0fe8285043d 0x10ac01a805b029a) (w 0x19c3ad802d0eee 0x2032016c0230fde 0x11243f7403581ee 0x16e400040438046))) (q (q (w 0x8c3f784510dca 0x19241af82bc808f 0x11e41ef891705f2 0x16c26880350e0a) (w 0x2094018882305b6 0x2024372810d008e 0x204c02187fd08a2 0xac3ef802d0a8a)) (q (w 0x401187ef00ce 0xd9c2a7812e8047 0xae25a84cb0a8a 0x51c036402d83ca) (w 0xddc21b4031896a 0x15bc0874035822e 0x2d41e8404388ca 0xdd40df85270dd2)))) (q (q (q (w 0x37400a839106e6 0xaac259803505d2 0x16ac42288e311ce 0x1a7c34b8699129e) (w 0x14441a781cf0b16 0x12d44ee89c90996 0x140c27e85010db6 0x15a415f833f09f6)) (q (w 0x4149856d0dba 0x15741ff84930086 0x20c13f8244802b 0x171c2cf81ab03ae) (w 0xba41d086e9095a 0x20fc1ec8889006a 0x1a34347847908ea 0x1604214831d0d0a))) (q (q (w 0xcfc02180150242 0x1b740008569057e 0x15741ff856d0926 0xcf413b8528802b) (w 0xf6428981af0cda 0xc5418e86e90d86 0xd636e82bf067e 0x1b6c19e82c513b9)) (q (w 0x149429484e104ee 0xffc01183cf0a26 0x6ac08a82c68087 0x1454294827b04b6) (w 0x10c1d086c50b8e 0x19c4444808b095a 0x1a7c34d869d129e 0x119423a8035139a))))) (q (q (q (q (w 0x15a415f833f0852 0x15b424986dd0002 0xd636083ff0046 0x13f42be86df0db5) (w 0xbfc17d8301006a 0xa4c2ae801505f2 0x15b424980010ad2 0x21b200ac3ff0046)) (q (w 0x2204444889b00f6 0xd3c2c586970d3a 0x1b6c4ee89c90a22 0x13ec27e857d0af6) (w 0x15b424980010ad2 0x107c00d8038806b 0x20fc429888b05d2 0x15fc00dc6850d16))) (q (q (w 0x10342ad84710082 0x4369844f0daa 0xe6011856d0926 0x8aa021c1e5025d) (w 0x7f43338553007a 0x9a441482b7046a 0x10a423c86c101ee 0x229c02186db0ab2)) (q (w 0xffc36a801500b6 0xbe401a803902b6 0x8c2b684930002 0x1b0426786c2806b) (w 0x10a40438479063a 0x15b42ac83ff09fa 0x8c09986e10926 0x15a422786d30d8e)))) (q (q (q (w 0x1b6400084490dae 0xb436d40438daa 0x1b5a021c6d50086 0x113c3698449002a) (w 0x1b8c37086d50db2 0x2ca00ac04300b6 0x51c229809d02aa 0x4aa021c4b513ba)) (q (w 0x8f40b34047860a 0x11c34288530cea 0x145428989c10962 0x119423a804d0a22) (w 0xcfc1ff84e10852 0x15a42ae8293057e 0x13f4249856d0002 0x10c3f2804790ce))) (q (q (w 0x16c0db87e70e5e 0x1b543f187e10046 0x1f9c02340498fda 0x8c02d87e30fda) (w 0x14643e8526808f 0x1443f280470e5d 0x253c47182c703ee 0x45418e869f0d32)) (q (w 0x124c0248715105a 0x1fb43f085690046 0x16c14986d50fc6 0x121431d40498002) (w 0x229441481fd050a 0x124075830f04d2 0x282024c6d5089a 0x1fb42298031000a)))))) (q (q (q (q (q (w 0x7840e840518fc6 0x12c443680470c2e 0x14444ee89c10fca 0x1a3c42988890c22) (w 0x12cc18b86850d16 0x16c149855d087a 0x8c2b6849300a2 0xafc19f87e10ad2)) (q (w 0x5c437b87e70002 0x1b543f187ed0092 0x1b8a023c6d5089a 0x1b5c36c86e1006a) (w 0x11c2288449002a 0x1a1428f81fe802b 0xe401a8583027a 0x15b4249815b0032))) (q (q (w 0x156c00086d70046 0x5420e818708e2 0x11c42ad801a806b 0x56c2498041081a) (w 0x223443d86108037 0x15fc00b85230a3a 0x8c2b6801b1262 0x54238855b0002)) (q (w 0xc7c270814a802f 0x1fcc010835509fa 0x236c38b81b30086 0x401180e907fe) (w 0x10740c384710ab6 0x5420e8187002e 0x56c3fc4017806a 0x400b80190046)))) (q (q (q (w 0x5e00a841d030e 0x1ffc437880107f1 0xd636c8805002a 0x1c6407d809d0389) (w 0x2cc42083470746 0xd425a814708a6 0x61c00080230db2 0x5c3f88015083a)) (q (w 0x1b6c2708058802f 0x1b4c36c86e3002a 0xd637080170896 0x9cc27881b50331) (w 0x1b0c221844109aa 0x3ec28d86ab058a 0x2cc01183a311b6 0x12d40f389dd028e))) (q (q (w 0x437083ff006a 0x5436c8471083a 0x5c22586d30dc6 0x16a00ac017089a) (w 0x113436c401782fe 0x118423f8978806b 0x12dc402817f004a 0x1fc420680150002)) (q (w 0x1c6201cc871006a 0xec41a38841013a 0x1ffc25a81b10046 0x415f84530072) (w 0xd43f8841d002a 0xdc36c40358db2 0xa1a01ac807006a 0x236a01bc4fd06aa))))) (q (q (q (q (w 0x1f543f283ff08e2 0x24440b84039901e 0x67c483404188c2 0x10e2b38499063a) (w 0xcc41ed80070d19 0xd541248021043a 0xffc273847109fa 0x236c1d28716800f)) (q (w 0x12d44ee80230762 0x1fe41ff80070fe6 0x1da42298001057e 0x1f8423887f5002a) (w 0x8601a8451089a 0x1cbc023c15b0045 0x12601080350002 0x11e01a80470001))) (q (q (w 0x1fbc028c493130d 0x10402387e509fa 0x11440028021002a 0xd400f804907fe) (w 0x5e00a8001002e 0x1aac20480ab0419 0x48c3b3872f03f2 0x56c30883eb008a)) (q (w 0xf401183b10166 0x277428881970006 0xafc0108017096a 0x113401a80150002) (w 0x5e2288453003e 0x1c4c16282350015 0xfac17983a702c2 0x8c1d880b31082)))) (q (q (q (w 0x12d44ee81970006 0x113400a8001057e 0x6c18f4003806a 0x1f54011800b88e2) (w 0x21a400c88af0006 0x42298451002e 0x7e2001c01f006a 0x124c30884d30426)) (q (w 0x44ee85110ad2 0xc36484e707fe 0x1b840118035002a 0x200bc0030dc6) (w 0x7e001801509ee 0x1b0c24a811501d9 0x17429688d7036a 0x20dc41f88e70ce2))) (q (q (w 0x18fc31e86410c86 0x13942b486dd0116 0x8637084fd07fe 0x11e4360830f0659) (w 0x144011404188c2 0xffc27e80210082 0x1b8c2ac801f0dc2 0x436a80170db6)) (q (w 0xe2c00180150d92 0xc2178257006a 0x1c0c440178716 0x1b7400a86c90dc2) (w 0x1b8c0018017006a 0x112401740078006 0x8600082bf061e 0x15b4238813f05e5))))))) (q (q (q (q (q (q (w 0x144425a86e30762 0x16c36a85630dc2 0xc00a8001057e 0x1c1c011803513ba) (w 0x5c36b838b0042 0x1b2437084e707fe 0xc00386db002a 0x2e41414021806a)) (q (w 0x13ec0cc89c90672 0x1b0c16282730336 0xbcc221844110ba 0x156c46d8383070e) (w 0x1b8c1d880230ada 0x1c1c36a801f08e6 0x277428880210d82 0xffc27380070db6))) (q (q (w 0xd400082bf0dc2 0xe2c36380150d92 0x1e00180170dae 0x2724288834f03b1) (w 0x15fc36d84fb13ba 0x4206801b0016 0x8c2b680070032 0xc37184710ab6)) (q (w 0x112c36b400b806a 0xc00386d30016 0xc00386d310d6 0x11fc06788328007) (w 0x2e16e8768800f 0x24dc37a85590911 0xb743b540158faa 0xc7c0a58024802f)))) (q (q (q (w 0xe3a00dc4fd0abe 0x19bc30183f707ae 0x13e411a804a803f 0xa6c1d38227026e) (w 0xec425a82eb0166 0x22010c001057e 0xc000800985ba 0xbe25a8180804b)) (q (w 0x5ca01ac03100b5 0x3cc175826903c6 0xc62020c0c5012e 0x20dc01b82a1084e) (w 0xde27083550abe 0x11600684cf002d 0x9a421b81fd1035 0xb7434c876b11c6))) (q (q (w 0x11438c849f0cd2 0x4001810d0046 0xc3c15b8553100e 0x16a022c05b01ee) (w 0x80c175402d805a 0x53414a80f901ce 0xb3442d8047801a 0x30201dc00d0076)) (q (w 0xc7c181848108da 0x214c1ec868d0d02 0xb8c25e86510cae 0xcfc02382390962) (w 0x15b42b4800d057e 0x11e27e84e10ab2 0x15b43408435063d 0x12f425881ac8093))))) (q (q (q (q (w 0x14c024868b0caa 0x7f41428381009e 0x774023823504b2 0x138427e803b039e) (w 0x1dac01687ff0ab2 0x1bec403802305ba 0xcfc22787d3008a 0x20040018001057e)) (q (w 0x116217805b100a 0x216c358828503e5 0x235413384d9109e 0x1bec487830f067a) (w 0x201425b84fd000e 0xcac117856d081a 0x4401188410e32 0xc02280010fc6))) (q (q (w 0xa437d404780b6 0x13ec42280070b02 0xbac21d89c90c52 0x26340e083730732) (w 0x1ffc25a80350806 0x4342b482bf008e 0x15b42ad840d0002 0xc09c84550046)) (q (w 0x1143f1801100b6 0xd400b4029885e 0xc02280010ffe 0x1bb42a5883a806b) (w 0x18ac14a82b10666 0x9a407982030436 0x13f400386fb002e 0x1c6401482cd006a)))) (q (q (q (w 0x1034011856d1082 0x1143f184550022 0xc09c8001085e 0x1e02d8805001a) (w 0x9a4147853b01e5 0x3cc019837a8023 0x443b586d11266 0x253435c85f70372)) (q (w 0x180c00f8461003a 0x8c27e80370036 0x415f833f100e 0xd5425b88010006) (w 0x1f4c27084490fc6 0x201400387f10896 0xbaa008c05b061e 0x2bc41884dd007e))) (q (q (w 0xcf41f9826f04e2 0x6e4144899b11aa 0x744a686b90bee 0xdc00d8603003e) (w 0x44403802309fa 0xafc19f830f114a 0xd5440080030002 0x1f4c27084490fc6)) (q (w 0x201400387f10896 0x4c403401180b6 0xc00886fb09c2 0x1f4c22487e3100a) (w 0x4600387f10896 0xbc265854f0579 0xe1c01081ef03b6 0x12d401383b1087e)))))) (q (q (q (q (q (w 0x112422580110ffe 0x415f80070fe2 0x138400d400780b6 0x1c8c008c47106aa) (w 0x10435a40138e42 0x6940d487150dee 0x117c25e40178342 0x216c26e81cf0a22)) (q (w 0x80c3a883870962 0xc3c452882905d6 0x5c4423831e8037 0x156427e80170036) (w 0x1f943f683ff09c2 0x216c4e040178fd6 0x1634430851103ba 0x141c17c86e90976))) (q (q (w 0x1a3c3e0857f0b06 0x188c35d88530c7e 0xfd4009861b1102 0x10c39a80850b7e) (w 0x205438081a50bba 0xcfc2b684710022 0xe2c0038003057e 0x16c0118567001a)) (q (w 0x461aa855f0002 0x208438183ff0bb9 0xc2af83550022 0x4c40b34011800e) (w 0x108c2bf840f028a 0xbf4440884510a6 0xd4431f863d0606 0x33c2ee891b11c2)))) (q (q (q (w 0x142b68471034a 0x203c40886fd07fe 0xafc19f80111016 0xc400b80010ace) (w 0x8c1c5813908aa 0x46001805b000e 0x218419e883b0dd9 0xe438d401b835e)) (q (w 0xffc410401d9022 0x68424c83410f26 0x144400d801d0026 0x152c2a984dd0322) (w 0xbac1018751070e 0x4418788a51052 0x4e422a8031002e 0x341c580070006))) (q (q (w 0x402d80230ace 0x154c01e83808023 0xadc1758235050a 0xc3c07b88a5029a) (w 0x4e01d81e3001a 0x4c37c81a509e5 0x1fe43fd87f3039e 0x44224802d0076)) (q (w 0x16c0038003004a 0x14b411f891c8023 0xb0c337868d02ce 0x194441b865710a6) (w 0x11944e084b1097a 0x134214851108ea 0xffc27084fd02b2 0x42b482bf067e))))) (q (q (q (q (w 0x15642b680070926 0x264418d88de802f 0x63c15985d900e2 0x205438081a508f2) (w 0xafc19f856d002e 0x4c000810d0ad2 0xec0e780230926 0x4e4008842f08aa)) (q (w 0x16c1c580070006 0xffc0d2845c802f 0x7641081190e06 0xc6c18b816f0851) (w 0x63c15980710a66 0xffc0d2847910ae 0x15b400b880f0dfa 0xb40098493003a))) (q (q (w 0x16c15f833f0046 0x1154000810d0ad2 0xc09c8011085e 0x4004838b000e) (w 0x119c0bb40098006 0xac0184011891a 0x274200bc05b03ca 0xc000800b05ba)) (q (w 0x112c3ee400b8012 0x2400c401d830e 0x113c00786f68033 0x72a007c6f50dfe) (w 0x4c41484550442 0xc09c830f114a 0x5ba009c05b0032 0x264418b831b0a26)))) (q (q (q (w 0x11e400280711096 0x3c22781a50022 0x124c2b68013002a 0x4340128023002e) (w 0xafc19f842f0ad2 0x6400480030002 0x774052400f800e 0x1e414781b501c6)) (q (w 0x12bc35b83f302a2 0x1a3c38b888900ea 0x1be418f81a50086 0xc000844b0fe6) (w 0x15b400b800f001a 0x4600c800700b6 0xe0407183250975 0x52414781b5009e))) (q (q (w 0x12bc08486b307e6 0x222c444817900ea 0x1a44345868f0b7a 0x15fc24b80cf0e26) (w 0x543e781a50086 0x1f5c37a89370faa 0x400281710022 0x5c00680090006)) (q (w 0x64003805b0ada 0x113c22487d0800b 0x6c10b87128023 0x11c42a585530322) (w 0x72c3ea87cf0ea2 0x229400988290896 0x1c0008005061e 0x240078011001a))))))))) (q (w 0x8c00c801700b6 0x1f72002c00f0016 0x24002801d089e 0x1800105b6) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h64 h96 h115 h116 h122 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u115 Z3027 115) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u124 (R (R (R (R Z3100 u92 92) u116 116) u122 122) u123 123) 124)
  have u108 := (R u124 (R (R (R (R Z3102 u92 92) u116 116) u122 122) u123 123) 124)
  have u127 := (R u128 (R u124 (R u96 Z3297 96) 124) 128)
  have u126 := (R u128 (R u124 (R u96 Z3303 96) 124) 128)
  have u120 := (R u128 (R u124 (R u96 Z3308 96) 124) 128)
  have u112 := (R u128 (R u124 (R u96 Z3309 96) 124) 128)
  have u5 := Z3893
  have u69 := Z3894
  have u44 := (R u108 Z2223 108)
  have good : Claims4 f s1538428 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4135 u112 112),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u115 Z971 115),Z2029,Z3652⟩,⟨Z191,Z1201,Z2349,Z3866⟩,⟨Z513,Z1519,Z2767,(R Z3957 u120 120)⟩,⟨Z722,(R u115 Z1801 115),(R Z3180 u64 64),Z4039⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4163 u120 120) u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1039 u92 92) u116 116),(R Z2139 u44 44),Z3712⟩,⟨(R Z349 u69 69),(R u121 Z1280 121),Z2408,Z3895⟩,⟨Z545,(R Z1574 u32 32),Z2865,(R Z3977 u120 120)⟩,⟨Z784,(R u37 (R Z1888 u5 5) 37),Z3328,Z4059⟩⟩,⟨⟨(R u65 Z125 65),(R u21 Z1080 21),(R u108 Z2201 108),Z3760⟩,⟨(R u65 Z449 65),(R u28 Z1344 28),Z2566,Z3918⟩,⟨(R u28 Z573 28),(R u37 (R u1 Z1672 1) 37),(R u57 Z2925 57),Z3998⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1934 101),Z3447,Z4093⟩⟩,⟨⟨Z160,(R u21 Z1144 21),Z2329,Z3816⟩,⟨Z488,(R (R (R u28 Z1416 28) u32 32) u60 60),Z2659,(R Z3936 u120 120)⟩,⟨Z647,Z1737,(R u57 Z2955 57),Z4020⟩,⟨Z922,(R u101 Z1985 101),Z3566,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4140 u112 112) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u115 Z981 115),(R (R Z2058 u112 112) u120 120),Z3658⟩,⟨Z284,(R u96 Z1216 96),(R (R Z2381 u112 112) u126 126),Z3875⟩,⟨Z520,(R u96 Z1529 96),Z2776,Z3962⟩,⟨Z747,Z1813,(R Z3184 u64 64),Z4044⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1049 21),(R u108 Z2145 108),Z3718⟩,⟨Z400,(R u28 Z1300 28),(R Z2457 u44 44),Z3899⟩,⟨Z551,(R u96 Z1585 96),(R Z2883 u64 64),Z3982⟩,⟨Z795,(R u101 Z1892 101),Z3335,(R Z4064 u127 127)⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1104 85),(R u124 (R u108 Z2252 108) 124),Z3764⟩,⟨Z466,Z1378,(R (R Z2588 u116 116) u122 122),Z3922⟩,⟨(R Z587 u44 44),(R u101 (R u65 Z1698 65) 101),(R u57 Z2929 57),Z4002⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1939 101),Z3496,(R Z4100 u126 126)⟩⟩,⟨⟨Z174,(R u85 Z1166 85),Z2335,Z3824⟩,⟨Z496,(R u85 Z1481 85),(R (R Z2672 u51 51) u60 60),Z3941⟩,⟨Z656,Z1757,(R u57 Z3015 57),Z4024⟩,⟨Z926,(R u101 Z1995 101),Z3582,Z4119⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4146 u126 126),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u28 Z1000 28),(R u57 Z2074 57),Z3666⟩,⟨Z290,(R Z1231 u120 120),Z2387,Z3879⟩,⟨Z528,(R u96 Z1540 96),Z2806,Z3968⟩,⟨Z771,(R Z1840 u44 44),(R Z3235 u64 64),(R Z4049 u127 127)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1061 85),Z2185,Z3724⟩,⟨Z405,Z1322,Z2488,Z3905⟩,⟨Z557,(R u128 (R u96 Z1636 96) 128),(R u57 Z2915 57),Z3986⟩,⟨Z808,(R u101 (R Z1904 u69 69) 101),Z3385,Z4082⟩⟩,⟨⟨Z149,(R u85 Z1108 85),(R u124 (R u108 Z2265 108) 124),Z3775⟩,⟨Z474,(R (R Z1390 u92 92) u123 123),(R (R Z2593 u116 116) u122 122),Z3927⟩,⟨(R u108 Z606 108),Z1723,(R u121 Z2942 121),(R Z4009 u120 120)⟩,⟨Z896,(R u37 Z1959 37),Z3521,Z4104⟩⟩,⟨⟨Z179,(R u85 Z1170 85),Z2341,Z3829⟩,⟨Z501,(R u85 Z1488 85),(R u37 (R u21 Z2720 21) 37),Z3945⟩,⟨Z677,Z1763,(R u57 Z3112 57),Z4029⟩,⟨Z930,(R u101 Z2000 101),Z3610,(R Z4124 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4158 u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1018,(R u121 Z2106 121),Z3694⟩,⟨Z334,(R u121 Z1268 121),Z2392,Z3883⟩,⟨Z539,Z1569,(R u115 Z2851 115),(R Z3972 u112 112)⟩,⟨Z775,(R u108 Z1846 108),Z3321,Z4054⟩⟩,⟨⟨(R u1 Z103 1),(R u85 (R Z1075 u69 69) 85),(R Z2193 u44 44),Z3752⟩,⟨(R u65 Z437 65),(R (R Z1338 u92 92) u122 122),Z2547,(R Z3909 u112 112)⟩,⟨Z565,(R u128 (R u96 Z1648 96) 128),(R u57 Z2921 57),Z3994⟩,⟨(R u96 Z817 96),(R u37 Z1908 37),Z3433,(R Z4086 u112 112)⟩⟩,⟨⟨Z155,Z1129,Z2299,Z3782⟩,⟨Z479,(R u28 Z1396 28),(R (R (R u115 Z2642 115) u116 116) u123 123),(R Z3931 u112 112)⟩,⟨Z622,Z1728,(R u57 Z2951 57),(R Z4015 u127 127)⟩,⟨Z903,(R u37 Z1971 37),Z3545,Z4109⟩⟩,⟨⟨Z186,Z1189,Z2345,Z3837⟩,⟨Z505,Z1500,(R u101 (R u85 Z2746 85) 101),Z3951⟩,⟨Z718,(R Z1788 u51 51),Z3167,Z4034⟩,⟨Z967,Z2019,Z3632,(R Z4129 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4136 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u115 Z972 115),Z2030,Z3653⟩,⟨Z259,(R Z1203 u32 32),(R (R Z2376 u112 112) u126 126),Z3868⟩,⟨Z516,Z1520,Z2768,(R Z3959 u126 126)⟩,⟨Z723,(R u115 Z1808 115),(R Z3181 u64 64),Z4040⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4164 u120 120) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1040 u92 92) u116 116),(R Z2140 u44 44),Z3713⟩,⟨(R Z352 u69 69),Z1282,(R (R Z2429 u112 112) u127 127),Z3896⟩,⟨Z546,(R u96 Z1580 96),Z2871,(R Z3979 u126 126)⟩,⟨Z786,(R u101 Z1889 101),Z3330,Z4060⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1085 21),(R u108 Z2205 108),Z3761⟩,⟨(R u65 Z450 65),(R u28 Z1347 28),Z2567,Z3919⟩,⟨(R u28 Z577 28),(R u37 (R u1 Z1677 1) 37),(R u57 Z2926 57),(R Z3999 u112 112)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1936 101),Z3458,(R Z4095 u120 120)⟩⟩,⟨⟨Z161,(R u85 Z1156 85),Z2330,Z3820⟩,⟨Z491,Z1447,Z2660,(R Z3938 u126 126)⟩,⟨Z648,Z1752,(R u57 Z2956 57),Z4021⟩,⟨Z923,(R u101 Z1986 101),Z3570,(R Z4115 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4142,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u115 Z982 115),Z2064,Z3661⟩,⟨Z285,(R u96 Z1219 96),Z2382,Z3876⟩,⟨Z521,Z1532,Z2778,Z3963⟩,⟨Z748,Z1818,(R Z3232 u64 64),Z4045⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1053 21),(R u108 Z2158 108),Z3719⟩,⟨Z402,Z1313,(R (R Z2458 u44 44) u64 64),Z3900⟩,⟨Z554,(R u96 Z1587 96),(R Z2884 u64 64),Z3983⟩,⟨(R Z798 u32 32),(R u101 Z1894 101),Z3339,Z4079⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1105 85),(R u124 (R u108 Z2257 108) 124),Z3769⟩,⟨Z469,Z1381,(R (R Z2589 u116 116) u122 122),Z3923⟩,⟨(R u108 Z595 108),(R u101 (R u65 Z1703 65) 101),(R u121 Z2939 121),Z4005⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1940 101),Z3515,(R Z4101 u127 127)⟩⟩,⟨⟨Z175,(R u85 Z1167 85),Z2336,Z3825⟩,⟨Z497,(R u85 Z1482 85),(R u37 (R u21 Z2710 21) 37),Z3942⟩,⟨(R Z669 u69 69),Z1758,Z3105,(R Z4025 u112 112)⟩,⟨Z927,(R u101 Z1996 101),Z3586,(R Z4120 u120 120)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4147 u127 127),Z35,Z35⟩,(R u28 Z1006 28),(R u57 Z2076 57),Z3668⟩,⟨(R Z296 u69 69),(R u57 Z1239 57),Z2388,Z3880⟩,⟨Z530,Z1543,Z2814,Z3969⟩,⟨Z772,(R Z1842 u44 44),(R Z3236 u64 64),Z4051⟩⟩,⟨⟨Z88,(R u85 Z1062 85),Z2188,Z3735⟩,⟨(R u1 Z408 1),Z1331,(R Z2511 u51 51),Z3906⟩,⟨Z558,(R u128 (R u96 Z1641 96) 128),(R u57 Z2917 57),Z3989⟩,⟨(R u96 Z809 96),Z1905,Z3412,Z4083⟩⟩,⟨⟨Z150,(R u85 Z1109 85),(R u124 (R u108 Z2269 108) 124),Z3776⟩,⟨Z475,(R (R Z1391 u92 92) u123 123),(R u115 Z2636 115),Z3928⟩,⟨(R Z612 u92 92),Z1724,(R u121 Z2943 121),(R Z4010 u120 120)⟩,⟨Z898,(R u37 Z1960 37),Z3524,(R Z4105 u112 112)⟩⟩,⟨⟨Z180,(R u85 Z1171 85),Z2342,Z3830⟩,⟨Z502,(R u85 Z1490 85),(R u101 (R u85 Z2736 85) 101),Z3948⟩,⟨Z683,Z1765,(R u57 Z3117 57),(R Z4030 u120 120)⟩,⟨Z932,Z2011,Z3611,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4159 u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1027,Z2112,Z3707⟩,⟨Z335,(R u121 Z1271 121),Z2394,Z3884⟩,⟨Z541,Z1571,(R (R Z2856 u120 120) u127 127),Z3973⟩,⟨Z776,(R u108 Z1853 108),Z3322,Z4055⟩⟩,⟨⟨(R u65 Z116 65),Z1076,(R Z2194 u44 44),Z3756⟩,⟨(R u65 Z441 65),(R Z1339 u122 122),Z2562,(R Z3914 u120 120)⟩,⟨Z566,(R u128 (R u96 Z1652 96) 128),(R u57 Z2922 57),Z3995⟩,⟨(R u96 Z820 96),(R u37 Z1912 37),Z3434,Z4087⟩⟩,⟨⟨Z156,(R u21 Z1130 21),(R u101 Z2317 101),Z3795⟩,⟨Z480,(R u28 Z1397 28),(R (R (R u115 Z2644 115) u116 116) u123 123),Z3932⟩,⟨(R Z639 u5 5),Z1729,(R u57 Z2952 57),(R Z4016 u127 127)⟩,⟨Z904,(R u37 Z1972 37),Z3546,(R Z4110 u120 120)⟩⟩,⟨⟨Z187,Z1192,Z2346,Z3840⟩,⟨Z507,Z1507,Z2753,(R Z3952 u112 112)⟩,⟨Z719,(R Z1791 u51 51),Z3176,Z4036⟩,⟨Z968,Z2022,Z3635,(R Z4131 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4137 u112 112) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,Z979,Z2031,Z3654⟩,⟨(R Z270 u5 5),(R u96 Z1213 96),(R (R Z2378 u112 112) u126 126),Z3873⟩,⟨Z517,(R Z1521 u32 32),Z2770,(R Z3960 u127 127)⟩,⟨Z724,(R u115 Z1810 115),(R Z3182 u64 64),(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4167 u126 126) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1041 u92 92) u116 116),(R Z2141 u44 44),Z3715⟩,⟨Z366,Z1288,Z2450,Z3897⟩,⟨Z548,(R u96 Z1582 96),(R Z2880 u64 64),(R Z3980 u127 127)⟩,⟨Z790,(R u101 Z1890 101),Z3331,(R Z4061 u120 120)⟩⟩,⟨⟨(R u65 Z127 65),Z1102,Z2214,Z3762⟩,⟨Z455,Z1353,Z2577,Z3920⟩,⟨(R u28 Z579 28),(R u37 (R u1 Z1678 1) 37),(R u57 Z2927 57),(R Z4000 u112 112)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1937 101),Z3467,(R Z4096 u120 120)⟩⟩,⟨⟨Z172,(R u85 Z1157 85),Z2332,Z3821⟩,⟨Z492,(R u21 Z1449 21),Z2663,(R Z3939 u127 127)⟩,⟨Z650,Z1754,(R u57 Z3011 57),Z4022⟩,⟨Z924,(R u101 Z1987 101),Z3572,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4143,(R u65 Z26 65),(R u65 Z26 65)⟩,Z983,(R u57 Z2067 57),Z3663⟩,⟨Z287,(R u96 Z1222 96),Z2383,Z3877⟩,⟨Z522,(R u96 Z1537 96),Z2798,Z3964⟩,⟨Z762,Z1821,(R Z3233 u64 64),(R Z4046 u120 120)⟩⟩,⟨⟨(R u65 Z69 65),(R u21 (R Z1059 u5 5) 21),(R Z2168 u122 122),Z3721⟩,⟨Z403,Z1319,(R (R Z2460 u44 44) u64 64),Z3901⟩,⟨Z555,Z1591,(R Z2885 u64 64),Z3984⟩,⟨Z804,(R u101 Z1895 101),Z3341,Z4080⟩⟩,⟨⟨Z139,(R u85 Z1106 85),(R u124 (R u108 Z2259 108) 124),Z3773⟩,⟨Z471,Z1384,(R (R Z2591 u116 116) u122 122),Z3924⟩,⟨(R u108 Z598 108),(R u101 (R u65 Z1704 65) 101),(R u121 Z2940 121),Z4006⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1941 101),Z3517,(R Z4102 u127 127)⟩⟩,⟨⟨Z177,(R u85 Z1168 85),Z2339,Z3826⟩,⟨Z498,(R u85 Z1484 85),(R u37 (R u21 Z2716 21) 37),Z3943⟩,⟨(R Z670 u69 69),Z1760,(R u57 Z3106 57),Z4026⟩,⟨Z928,(R u101 Z1997 101),Z3598,(R Z4122 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4154 u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1012,(R u57 Z2080 57),Z3670⟩,⟨(R Z323 u5 5),(R u57 Z1251 57),Z2389,Z3881⟩,⟨Z531,Z1553,Z2815,Z3970⟩,⟨Z773,(R Z1843 u44 44),Z3317,Z4052⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1066 85),(R Z2191 u44 44),Z3737⟩,⟨(R u1 Z421 1),(R (R Z1336 u92 92) u122 122),(R u121 (R u115 Z2516 115) 121),Z3907⟩,⟨Z560,(R u128 (R u96 Z1642 96) 128),(R u57 Z2919 57),Z3990⟩,⟨(R u96 Z811 96),(R u37 Z1906 37),Z3415,Z4084⟩⟩,⟨⟨Z151,(R u85 Z1111 85),(R (R u108 Z2271 108) u112 112),Z3778⟩,⟨Z477,(R (R Z1392 u92 92) u123 123),(R u115 Z2639 115),Z3929⟩,⟨Z618,Z1726,(R u121 Z2944 121),(R Z4013 u126 126)⟩,⟨Z899,(R u37 Z1961 37),Z3525,Z4106⟩⟩,⟨⟨Z181,Z1180,Z2343,Z3833⟩,⟨Z503,(R u85 Z1493 85),(R u101 (R u85 Z2742 85) 101),Z3949⟩,⟨Z694,Z1770,(R u57 Z3118 57),(R Z4032 u126 126)⟩,⟨Z934,Z2016,Z3613,Z4127⟩⟩⟩,⟨⟨⟨⟨Z61,(R Z4160 u127 127),Z61,Z61⟩,(R Z1036 u92 92),Z2117,Z3708⟩,⟨Z343,(R u121 Z1274 121),Z2399,Z3885⟩,⟨Z543,Z1572,Z2860,Z3975⟩,⟨Z777,(R u108 Z1859 108),Z3325,(R Z4056 u112 112)⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1077 21),(R Z2195 u44 44),Z3758⟩,⟨(R u65 Z443 65),(R (R Z1340 u92 92) u122 122),Z2563,(R Z3916 u126 126)⟩,⟨(R u28 Z568 28),(R u96 (R Z1653 u92 92) 96),(R u57 Z2923 57),Z3996⟩,⟨Z830,(R u37 Z1913 37),Z3439,Z4088⟩⟩,⟨⟨Z157,(R u21 Z1131 21),(R u101 Z2320 101),Z3810⟩,⟨Z481,(R u28 Z1402 28),(R (R (R u115 Z2645 115) u116 116) u123 123),Z3934⟩,⟨(R Z644 u5 5),Z1732,(R u57 Z2953 57),Z4017⟩,⟨Z920,(R u37 Z1974 37),Z3551,(R Z4112 u126 126)⟩⟩,⟨⟨Z189,Z1195,Z2347,Z3854⟩,⟨Z509,Z1510,Z2764,Z3953⟩,⟨Z720,(R u115 Z1797 115),Z3178,Z4037⟩,⟨(R u115 Z969 115),Z2025,Z3645,(R Z4132 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4139 u112 112) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u115 Z980 115),Z2034,Z3656⟩,⟨(R Z271 u5 5),Z1214,(R (R Z2379 u112 112) u126 126),Z3874⟩,⟨Z519,(R u96 Z1527 96),Z2771,Z3961⟩,⟨Z730,(R u115 Z1811 115),Z3183,Z4042⟩⟩,⟨⟨(R u65 Z66 65),(R u21 Z1046 21),(R Z2143 u44 44),Z3716⟩,⟨Z370,Z1294,(R (R Z2456 u44 44) u64 64),Z3898⟩,⟨Z550,(R u96 Z1584 96),(R Z2881 u64 64),Z3981⟩,⟨Z792,(R u101 Z1891 101),Z3333,(R Z4063 u126 126)⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1103 85),(R Z2222 u123 123),Z3763⟩,⟨Z459,Z1367,Z2586,Z3921⟩,⟨(R u28 Z582 28),(R u101 (R u65 Z1692 65) 101),(R u57 Z2928 57),Z4001⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1938 101),Z3475,(R Z4099 u126 126)⟩⟩,⟨⟨Z173,(R u85 Z1159 85),Z2333,Z3823⟩,⟨Z495,(R u85 Z1475 85),Z2666,Z3940⟩,⟨Z651,Z1755,(R u57 Z3012 57),Z4023⟩,⟨Z925,(R u101 Z1988 101),Z3579,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4144 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,Z989,(R u57 Z2070 57),Z3665⟩,⟨Z288,(R u96 Z1225 96),Z2385,Z3878⟩,⟨Z525,(R u96 Z1538 96),(R (R Z2803 u120 120) u126 126),Z3965⟩,⟨Z764,(R Z1839 u44 44),(R Z3234 u64 64),(R Z4048 u126 126)⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1060 85),Z2170,Z3722⟩,⟨Z404,Z1320,(R (R Z2461 u44 44) u64 64),Z3902⟩,⟨Z556,Z1596,(R u57 Z2914 57),Z3985⟩,⟨(R u96 Z806 96),(R u101 Z1896 101),Z3372,Z4081⟩⟩,⟨⟨Z141,(R u85 Z1107 85),(R u124 (R u108 Z2263 108) 124),Z3774⟩,⟨Z472,(R (R Z1389 u92 92) u123 123),(R Z2592 u122 122),Z3926⟩,⟨(R u108 Z600 108),Z1712,(R u121 Z2941 121),Z4007⟩,⟨Z883,Z1958,Z3519,Z4103⟩⟩,⟨⟨Z178,(R u85 Z1169 85),Z2340,Z3827⟩,⟨Z499,(R u85 Z1487 85),(R u37 (R u21 Z2719 21) 37),Z3944⟩,⟨Z671,Z1761,(R u57 Z3111 57),Z4028⟩,⟨Z929,(R u101 Z1998 101),Z3608,(R Z4123 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4155 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1016,(R u121 Z2100 121),Z3680⟩,⟨Z331,(R u121 Z1265 121),Z2390,Z3882⟩,⟨Z532,Z1566,(R Z2829 u51 51),Z3971⟩,⟨Z774,(R Z1844 u44 44),Z3318,Z4053⟩⟩,⟨⟨(R u1 Z99 1),(R u85 Z1069 85),(R Z2192 u44 44),Z3739⟩,⟨(R u65 Z434 65),(R (R Z1337 u92 92) u122 122),Z2541,Z3908⟩,⟨Z562,(R u128 (R u96 Z1647 96) 128),(R u57 Z2920 57),Z3993⟩,⟨(R u96 Z815 96),(R u37 Z1907 37),Z3432,(R Z4085 u112 112)⟩⟩,⟨⟨Z154,Z1128,(R u37 Z2281 37),Z3780⟩,⟨Z478,(R Z1393 u123 123),(R (R (R u115 Z2641 115) u116 116) u123 123),Z3930⟩,⟨Z621,Z1727,(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z4014 u126 126)⟩,⟨Z900,(R u37 Z1970 37),Z3531,Z4108⟩⟩,⟨⟨Z184,Z1182,Z2344,Z3835⟩,⟨Z504,Z1496,(R u101 (R u85 Z2745 85) 101),Z3950⟩,⟨Z697,Z1774,(R (R Z3155 u126 126) u127 127),(R Z4033 u127 127)⟩,⟨Z936,Z2017,Z3620,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z4161 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1037 u92 92) u116 116),(R Z2138 u44 44),Z3710⟩,⟨Z346,(R u121 Z1277 121),Z2401,Z3886⟩,⟨Z544,Z1573,Z2862,Z3976⟩,⟨Z781,(R Z1867 u116 116),Z3327,Z4057⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1078 21),(R u108 Z2198 108),Z3759⟩,⟨(R u65 Z447 65),Z1341,Z2565,(R Z3917 u127 127)⟩,⟨(R u28 Z571 28),(R u37 (R u1 Z1666 1) 37),(R u57 Z2924 57),Z3997⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1932 101),Z3446,Z4092⟩⟩,⟨⟨Z159,(R u21 Z1133 21),Z2325,Z3811⟩,⟨Z486,(R u28 Z1408 28),(R (R u115 Z2646 115) u123 123),Z3935⟩,⟨Z645,Z1735,(R u57 Z2954 57),Z4018⟩,⟨Z921,Z1983,Z3564,(R Z4113 u127 127)⟩⟩,⟨⟨Z190,Z1198,Z2348,Z3861⟩,⟨Z512,Z1518,Z2765,Z3955⟩,⟨Z721,(R u115 Z1799 115),(R Z3179 u64 64),Z4038⟩,⟨Z970,Z2028,Z3651,(R Z4133 u112 112)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
