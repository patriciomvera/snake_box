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
private def s1524031 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 14362632278) (lf 155655) (lf 155655)) (lf 15906218125) (lf 62127843418185) (lf 141304358756543)) (node (node (lf 1543675923) (lf 15772155968) (lf 1543675923) (lf 1543675923)) (lf 4362526773) (lf 14564384921) (lf 3506485)) (node (node (lf 972865490711134344) (lf 17046683760) (lf 972865490711134344) (lf 972865490711134344)) (lf 69823216705591) (lf 53332690051105) (lf 3391845)) (node (lf 88521223381137) (lf 47834058006599) (lf 13577312605488510795824) (lf 105563317338136))) (node (node (node (lf 13221568645) (lf 12885426216) (lf 13221568645) (lf 13221568645)) (lf 1450033) (lf 14698602707) (lf 1157564759124213952)) (node (node (lf 1237015) (lf 917571) (lf 1237015) (lf 1237015)) (lf 4228341787) (lf 68725718605909) (lf 3375425)) (node (lf 103914654638221) (lf 140200551866551) (lf 13060772240729089523746) (lf 3359091)) (node (lf 417827) (lf 12101424440460528091144) (lf 2056403) (lf 10469310492))) (node (node (node (lf 13356032135) (lf 13087703092) (lf 13356032135) (lf 13356032135)) (lf 3691405331) (lf 120960776315076) (lf 3293453)) (node (node (lf 118207768879251) (lf 123159530176596) (lf 118207768879251) (lf 118207768879251)) (lf 68723839311917) (lf 121510330736797) (lf 3195211)) (node (lf 105014031999119) (lf 141300197744817) (lf 1007723) (lf 3408255)) (node (lf 100617059360903) (lf 7315497029) (lf 2097368) (lf 10603487262))) (node (node (node (lf 86321394720901) (lf 117659958689846) (lf 86321394720901) (lf 86321394720901)) (lf 12617949362) (lf 999917328870719638) (lf 3326241)) (node (node (lf 7896026205551489900690) (lf 15772418144) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 139101174472885) (lf 69825364418591) (lf 3490135)) (node (lf 35736342732825) (lf 1630403) (lf 110016824868412175078228012) (lf 9664266256)) (node (lf 1532067) (lf 5302181903) (lf 14020088513050138345532) (lf 139648580960286)))) (node (node (node (node (lf 1335429) (lf 1335396) (lf 1335429) (lf 1335429)) (lf 3154436111) (lf 62127843385361) (lf 1153061708313116862)) (node (node (lf 15944596496403) (lf 589891) (lf 15944596496403) (lf 15944596496403)) (lf 4362526745) (lf 1008925627905638552) (lf 3522871)) (node (lf 50029859676187) (lf 69823216607263) (lf 12986944728738600452128) (lf 3178861)) (node (lf 123705863938193) (lf 14430101703) (lf 1007733) (lf 116558433779736))) (node (node (node (lf 882795696314450053) (lf 14227767336) (lf 882795696314450053) (lf 882795696314450053)) (lf 35737416572945) (lf 102762974726248130400632900) (lf 3227907)) (node (node (lf 47830836387863) (lf 17046683715) (lf 47830836387863) (lf 47830836387863)) (lf 16845873339) (lf 68725987057741) (lf 3547567)) (node (lf 990895282853224602) (lf 140200551833759) (lf 13134604253569890156580) (lf 3449251)) (node (lf 1466531) (lf 12175328519692063703106) (lf 1728691) (lf 10469531676))) (node (node (node (lf 40134925950983) (lf 123157382692916) (lf 40134925950983) (lf 40134925950983)) (lf 12550856883) (lf 103367511432038939215151174) (lf 3178773)) (node (node (lf 100615582834823) (lf 14227996756) (lf 100615582834823) (lf 100615582834823)) (lf 68723570745373) (lf 8265136760400524181660) (lf 3391821)) (node (lf 8191210140627843104910) (lf 141300197630113) (lf 2056427) (lf 3539327)) (node (lf 2751782949) (lf 14832771277) (lf 8389615675) (lf 100066161770526))) (node (node (node (lf 87420906365063) (lf 15772074038) (lf 87420906365063) (lf 87420906365063)) (lf 1499191) (lf 48934106603545) (lf 3457321)) (node (node (lf 2214797335) (lf 876644) (lf 2214797335) (lf 2214797335)) (lf 103915996946589) (lf 123710025162911) (lf 3490139)) (node (lf 53328528744465) (lf 46734412161093) (lf 69826572574767) (lf 9664495632)) (node (lf 3288703013) (lf 14027448519) (lf 1153060609606910172) (lf 12080930868)))) (node (node (node (node (lf 1335443) (lf 917539) (lf 1335443) (lf 1335443)) (lf 12819243183) (lf 5839167571) (lf 141304359002305)) (node (node (lf 15944596496389) (lf 14362001475) (lf 15944596496389) (lf 15944596496389)) (lf 3557105689) (lf 14832853203) (lf 3326265)) (node (lf 981886983952621714) (lf 140200686117051) (lf 123710025179297) (lf 3309935)) (node (lf 123708011454617) (lf 44535120453701) (lf 974931) (lf 10201423896))) (node (node (node (lf 10134560903) (lf 876584) (lf 10134560903) (lf 10134560903)) (lf 91880723694654925561987088) (lf 102762974726246480931749908) (lf 3326211)) (node (node (lf 47830836371475) (lf 15033172040) (lf 47830836371475) (lf 47830836371475)) (lf 1548349) (lf 123709890978005) (lf 3342663)) (node (lf 34636831121431) (lf 9371806279240076607646) (lf 1958087) (lf 3391869)) (node (lf 55528088969221) (lf 1925325) (lf 8389566517) (lf 117658213859356))) (node (node (node (lf 40133852274697) (lf 12080513076) (lf 40133852274697) (lf 40133852274697)) (lf 3557187605) (lf 103367511432038939215052822) (lf 3375385)) (node (node (lf 118208171532435) (lf 14362116182) (lf 118208171532435) (lf 118208171532435)) (lf 106115557187765) (lf 69825498701915) (lf 3424597)) (node (lf 35736342749213) (lf 1153027620231053472) (lf 62129722662957) (lf 9663963152)) (node (lf 10920688686960707141640) (lf 15906611405) (lf 16980598971) (lf 10603790366))) (node (node (node (lf 26939175837705) (lf 12885450816) (lf 26939175837705) (lf 26939175837705)) (lf 105015642841255) (lf 53332287332425) (lf 3244331)) (node (node (lf 2214797321) (lf 17046683748) (lf 2214797321) (lf 2214797321)) (lf 7084401006900703232156) (lf 140202699579551) (lf 3440993)) (node (lf 88521357631641) (lf 55530236715013) (lf 17114718415) (lf 139647641436176)) (node (lf 11879686309) (lf 13893165199) (lf 1153060608667254972) (lf 12886237248)))) (node (node (node (node (lf 1409359877) (lf 17046683683) (lf 1409359877) (lf 1409359877)) (lf 16040452263) (lf 5839151123) (lf 17249050849)) (node (node (lf 46732801187861) (lf 819267) (lf 46732801187861) (lf 46732801187861)) (lf 1405158271601672216) (lf 1810525) (lf 3211583)) (node (lf 51129237069845) (lf 106115691307167) (lf 141302345474209) (lf 3441009)) (node (lf 8265006124671624773776) (lf 48933703852101) (lf 811059) (lf 139648178307096))) (node (node (node (lf 11208351879) (lf 17046683688) (lf 11208351879) (lf 11208351879)) (lf 97318457409680) (lf 990910679573217476) (lf 3482023)) (node (node (lf 47832446984199) (lf 917576) (lf 47832446984199) (lf 47832446984199)) (lf 68723570860061) (lf 123709890928845) (lf 3457353)) (node (lf 122606352326807) (lf 11806208975238779502624) (lf 1925227) (lf 3506557)) (node (lf 94569074278532) (lf 1794243) (lf 8523800663) (lf 15771861020))) (node (node (node (lf 84122371432581) (lf 12214362166) (lf 84122371432581) (lf 84122371432581)) (lf 3557072917) (lf 999917878962176198) (lf 3293467)) (node (node (lf 118209782210711) (lf 138552827412566) (lf 118209782210711) (lf 118209782210711)) (lf 139100906021045) (lf 69825498701903) (lf 3359063)) (node (lf 35736342749201) (lf 581699) (lf 68726792429645) (lf 100065222246416)) (node (lf 1532077) (lf 5436465223) (lf 68726792364093) (lf 10604019742))) (node (node (node (lf 7674638247921714299016) (lf 117660629778496) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 104465887019174) (lf 14564384981) (lf 3211569)) (node (node (lf 87971199107208) (lf 16913358972) (lf 87971199107208) (lf 87971199107208)) (lf 69823350956087) (lf 9371954918371161129118) (lf 3539297)) (node (lf 123705863954585) (lf 117111747289221) (lf 62129856946257) (lf 10939990040)) (node (lf 12684992677) (lf 1712209) (lf 14093884496544902398014) (lf 1335368))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15033172003) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1433647) (lf 62128917192781) (lf 1153061709118554334)) (node (node (lf 1812111379) (lf 12885819456) (lf 1812111379) (lf 1812111379)) (lf 3691421737) (lf 15101272277) (lf 3522869)) (node (node (lf 118757994471560) (lf 139654889193596) (lf 118757994471560) (lf 118757994471560)) (lf 69823216705567) (lf 12986944728738600517712) (lf 3424613)) (node (lf 106113677893785) (lf 47833655336967) (lf 1657386792661942320) (lf 10201096216))) (node (node (node (lf 11074117765) (lf 548904) (lf 11074117765) (lf 11074117765)) (lf 62125695688745) (lf 14430134419) (lf 3162371)) (node (node (lf 30238247673875) (lf 1597552) (lf 30238247673875) (lf 30238247673875)) (lf 12819341499) (lf 53332555767885) (lf 3408193)) (node (lf 121508719763613) (lf 140200551866527) (lf 55531981545509) (lf 3391859)) (node (lf 811043) (lf 12101460469257547055112) (lf 2056371) (lf 98966515908636))) (node (node (node (lf 1122313) (lf 12080185396) (lf 1122313) (lf 1122313)) (lf 12282405043) (lf 1761367) (lf 3244303)) (node (node (lf 87421443301511) (lf 14227898452) (lf 87421443301511) (lf 87421443301511)) (lf 68723839311901) (lf 139103053717661) (lf 3244363)) (node (lf 122606218043535) (lf 141300197744801) (lf 1941739) (lf 3441023)) (node (lf 12282355879) (lf 7315628109) (lf 2056315) (lf 10940039198))) (node (node (node (lf 95118293082253) (lf 123157516910646) (lf 95118293082253) (lf 95118293082253)) (lf 12148162724) (lf 1777753) (lf 3309863)) (node (node (lf 7896026205551422750854) (lf 15033303136) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106115557073053) (lf 123710025195735) (lf 3539287)) (node (lf 53328528777241) (lf 1728707) (lf 130307833036972) (lf 116557896908816)) (node (lf 1925307) (lf 7449862223) (lf 114852565098911132447113276) (lf 327715)))) (node (node (node (node (lf 1597573) (lf 1925155) (lf 1597573) (lf 1597573)) (lf 7449600047) (lf 62128917192721) (lf 1148555359906676926)) (node (node (lf 46730922074131) (lf 1597512) (lf 46730922074131) (lf 46730922074131)) (lf 3691323417) (lf 6241869907) (lf 3211577)) (node (lf 50029725442067) (lf 96111964126363120197550110) (lf 12986944728738332016672) (lf 3309933)) (node (lf 123708011454621) (lf 118211393151111) (lf 958547) (lf 117657945423896))) (node (node (node (lf 1105927) (lf 14362001448) (lf 1105927) (lf 1105927)) (lf 62126769446953) (lf 102762089264516544363790356) (lf 3252619)) (node (node (lf 30238247673863) (lf 17047249022) (lf 30238247673863) (lf 30238247673863)) (lf 12819325107) (lf 68725987057693) (lf 3227973)) (node (lf 8117414157133615939724) (lf 140200551768223) (lf 13134604257418382180388) (lf 3187075)) (node (lf 1859747) (lf 1695949) (lf 137454121795762) (lf 13087506460))) (node (node (node (lf 40133852209157) (lf 12080414772) (lf 40133852209157) (lf 40133852209157)) (lf 12282388627) (lf 103366625961301253300994070) (lf 3227925)) (node (node (lf 118207768879239) (lf 138552693194836) (lf 118207768879239) (lf 118207768879239)) (lf 95507501207548606221221916) (lf 9298167940976811278492) (lf 3359055)) (node (lf 8191210140627843072142) (lf 869299194305052832) (lf 1941613) (lf 83572547584016)) (node (lf 3288670245) (lf 14832738501) (lf 8523833435) (lf 105563719991326))) (node (node (node (lf 96217938927759) (lf 12214730806) (lf 96217938927759) (lf 96217938927759)) (lf 4228309015) (lf 53332287348809) (lf 3522857)) (node (node (lf 1677910025) (lf 1925220) (lf 1677910025) (lf 1677910025)) (lf 139100905971885) (lf 140202833862815) (lf 3318163)) (node (lf 53330676293657) (lf 55530505183301) (lf 69826438094895) (lf 15771762704)) (node (lf 4094042157) (lf 14966989007) (lf 1153060609606910140) (lf 12214255651)))) (node (node (node (node (lf 1597587) (lf 1335408) (lf 1597587) (lf 1597587)) (lf 16040468655) (lf 6107603027) (lf 17249067233)) (node (node (lf 46731190542357) (lf 14362894422) (lf 46731190542357) (lf 46731190542357)) (lf 4362412057) (lf 16846135515) (lf 3178813)) (node (lf 1286173) (lf 106115691372719) (lf 141302345490593) (lf 3342703)) (node (lf 123708011454609) (lf 48933166964805) (lf 1007715) (lf 15771828248))) (node (node (node (lf 11208302727) (lf 1925160) (lf 11208302727) (lf 11208302727)) (lf 106114751783057) (lf 102762974726248130400518164) (lf 3350935)) (node (node (lf 47832446984211) (lf 819272) (lf 47832446984211) (lf 47832446984211)) (lf 35738222026781) (lf 139103053766869) (lf 3375433)) (node (lf 86441664369572614550798358) (lf 1581121) (lf 1958055) (lf 3416479)) (node (lf 55528894341157) (lf 1695939) (lf 7852564565) (lf 123155772080156))) (node (node (node (lf 40134926016521) (lf 138550545711156) (lf 40134926016521) (lf 40134926016521)) (lf 33538661834773) (lf 103367511432038389123694614) (lf 3408153)) (node (node (lf 118209782145171) (lf 14362173526) (lf 118209782145171) (lf 118209782145171)) (lf 106115557187741) (lf 53332690001999) (lf 3473749)) (node (lf 53328528793629) (lf 1153027620096835744) (lf 68727060930637) (lf 10939924496)) (node (lf 10994736881380318609442) (lf 14832738445) (lf 17114816699) (lf 116558836432926))) (node (node (node (lf 82209907429036952849072136) (lf 13087801408) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 105015642841239) (lf 53332287332377) (lf 3260715)) (node (node (lf 84628054144109948558278664) (lf 917611) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 9298023808194401632412) (lf 140202699514015) (lf 3473761)) (node (lf 106113677910173) (lf 55531042086981) (lf 17114718383) (lf 85772107743256)) (node (lf 12685025453) (lf 16040845519) (lf 2089087) (lf 1597475)))) (node (node (node (node (lf 4630683653) (lf 17046986878) (lf 4630683653) (lf 4630683653)) (lf 12819226767) (lf 14430150867) (lf 17249050817)) (node (node (lf 46732801122309) (lf 1597540) (lf 46732801122309) (lf 46732801122309)) (lf 1531963) (lf 53332555817045) (lf 3244351)) (node (lf 85837127537679366701088780) (lf 140200686117039) (lf 9445746397716005191888) (lf 3457393)) (node (lf 1335331) (lf 48933703852041) (lf 679987) (lf 86871887822876))) (node (node (node (lf 13355835527) (lf 100067638165556) (lf 13355835527) (lf 13355835527)) (lf 1466419) (lf 120960776315090) (lf 3514795)) (node (node (lf 84022336846697872777953286) (lf 16912449608) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 35738221977629) (lf 123709890928797) (lf 3490121)) (node (lf 122608365609119) (lf 106115691421873) (lf 893035) (lf 3539325)) (node (lf 98967120789636) (lf 1925339) (lf 8523800631) (lf 10469900316))) (node (node (node (lf 79174032212100) (lf 13087719478) (lf 79174032212100) (lf 79174032212100)) (lf 93091568025196665124454420) (lf 999917878962176150) (lf 3522845)) (node (node (lf 118209782145159) (lf 139652339056726) (lf 118209782145159) (lf 118209782145159)) (lf 139100906021021) (lf 69825498701855) (lf 3408215)) (node (lf 53328528793617) (lf 680003) (lf 68726792429613) (lf 105562780467216)) (node (lf 1925293) (lf 7449747535) (lf 14020088513050675347548) (lf 15771877406))) (node (node (node (lf 7674638256168252850316) (lf 123158187999296) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 104465887019158) (lf 119311441764505) (lf 3326257)) (node (node (lf 972865490711134344) (lf 17046683755) (lf 972865490711134344) (lf 972865490711134344)) (lf 35738356146207) (lf 9371950412022486253726) (lf 3228003)) (node (lf 106113677910161) (lf 112163408068740) (lf 62129856716849) (lf 10200875032)) (node (lf 11611185293) (lf 53331750412361) (lf 14093884496544365527102) (lf 14227767331))))) (node (node (node (node (node (lf 1106053) (lf 15033720928) (lf 1106053) (lf 1106053)) (lf 4228259887) (lf 62128917192777) (lf 1153061709118554302)) (node (node (lf 12013723795) (lf 138551351017536) (lf 12013723795) (lf 12013723795)) (lf 3691421721) (lf 14564368537) (lf 3408183)) (node (lf 1269787) (lf 69823216672815) (lf 106389051217826615441096736) (lf 3457381)) (node (lf 123705863938201) (lf 12027628456416746422278) (lf 1657386792527724592) (lf 13087473688))) (node (node (node (lf 13221601413) (lf 1597480) (lf 13221601413) (lf 13221601413)) (lf 62125695672361) (lf 8043744303020015894674) (lf 3187075)) (node (node (lf 47830433718291) (lf 16912449603) (lf 47830433718291) (lf 47830433718291)) (lf 12685107379) (lf 68725987057749) (lf 3506497)) (node (lf 121508719730829) (lf 105015642808479) (lf 13134604257418382426180) (lf 3506547)) (node (lf 1351843) (lf 12101460473106039095304) (lf 1859795) (lf 100066027552796))) (node (node (node (lf 13745036271623) (lf 116560312827956) (lf 13745036271623) (lf 13745036271623)) (lf 12550840499) (lf 47834326425623) (lf 3293455)) (node (node (lf 100615985504407) (lf 14227955796) (lf 100615985504407) (lf 100615985504407)) (lf 68723570810925) (lf 139103053652125) (lf 3293515)) (node (lf 122608365592719) (lf 141300197728433) (lf 1958123) (lf 3473791)) (node (lf 12282290311) (lf 100344827939109294114897932) (lf 8523849851) (lf 10603528222))) (node (node (node (lf 918828892453707908) (lf 12214632502) (lf 918828892453707908) (lf 918828892453707908)) (lf 103366241173668) (lf 53332287348821) (lf 3375401)) (node (node (lf 1253401) (lf 138553498501216) (lf 1253401) (lf 1253401)) (lf 139101174472877) (lf 123710025162959) (lf 3359067)) (node (lf 53328528777233) (lf 1859779) (lf 1957999) (lf 117657408552976)) (node (lf 1053944579064430754) (lf 7449731087) (lf 14020088509751603462204) (lf 1335336)))) (node (node (node (node (lf 1335431) (lf 1335403) (lf 1335431) (lf 1335431)) (lf 7449468943) (lf 123159329751244) (lf 17249067261)) (node (node (lf 29139004465171) (lf 14227767363) (lf 29139004465171) (lf 29139004465171)) (lf 4362510377) (lf 104576584825608357357961242) (lf 3227961)) (node (lf 10404224882845128286226) (lf 106115691405495) (lf 12986944727638820388896) (lf 3211631)) (node (lf 106113677861009) (lf 14430036103) (lf 1007735) (lf 123155503644696))) (node (node (node (lf 2617368583) (lf 15033172008) (lf 2617368583) (lf 2617368583)) (lf 62125695639569) (lf 102762974726248130400632852) (lf 3260675)) (node (node (lf 47830433718279) (lf 14227767368) (lf 47830433718279) (lf 47830433718279)) (lf 12819325083) (lf 68725718556749) (lf 3211591)) (node (lf 990895282853224588) (lf 7084410014100092207262) (lf 1859783) (lf 3219847)) (node (lf 1351717) (lf 1679555) (lf 8389566565) (lf 10469572636))) (node (node (node (lf 40134925950981) (lf 12080472116) (lf 40134925950981) (lf 40134925950981)) (lf 6863008549520194945170) (lf 103367511432038939215151126) (lf 3277077)) (node (node (lf 118209782161559) (lf 139652204838996) (lf 118209782161559) (lf 118209782161559)) (lf 95509714830349899919622172) (lf 1826911) (lf 3375445)) (node (lf 1318945) (lf 1153027620231151792) (lf 68727060930661) (lf 85771570872336)) (node (lf 2751766537) (lf 15906480325) (lf 8523833403) (lf 10603749406))) (node (node (node (lf 113810124972175) (lf 138550679928886) (lf 113810124972175) (lf 113810124972175)) (lf 34638307680279) (lf 53332287348761) (lf 3162411)) (node (node (lf 2214797333) (lf 917604) (lf 2214797333) (lf 2214797333)) (lf 139100905971869) (lf 140202699612375) (lf 3375457)) (node (lf 53330676293649) (lf 55531042054213) (lf 13503521126143666798638) (lf 9664593936)) (node (lf 7315234853) (lf 16040730831) (lf 1153060609606779068) (lf 12215148598)))) (node (node (node (node (lf 873787397950718084) (lf 16912449571) (lf 873787397950718084) (lf 873787397950718084)) (lf 12819226791) (lf 5704933395) (lf 17249067201)) (node (node (lf 46732801155093) (lf 15033172035) (lf 46732801155093) (lf 46732801155093)) (lf 1405158271735988264) (lf 14832853147) (lf 3277117)) (node (lf 15944730714125) (lf 106115691372703) (lf 123709890961569) (lf 3375473)) (node (lf 8264866511433774596240) (lf 40136939708425) (lf 1007699) (lf 10201464856))) (node (node (node (lf 13355786375) (lf 917544) (lf 13355786375) (lf 13355786375)) (lf 106114751766673) (lf 121510330785989) (lf 3416479)) (node (node (lf 47830836371463) (lf 876616) (lf 47830836371463) (lf 47830836371463)) (lf 33539064504349) (lf 121510733455517) (lf 3408201)) (node (lf 86441664369572614550765582) (lf 4362592289) (lf 1630375) (lf 3441021)) (node (lf 99517413499013) (lf 1794255) (lf 7852564533) (lf 10469802012))) (node (node (node (lf 40134926082057) (lf 139650057355316) (lf 40134926082057) (lf 40134926082057)) (lf 4094074917) (lf 122610110881943) (lf 3473689)) (node (node (lf 100615985488007) (lf 15772336214) (lf 100615985488007) (lf 100615985488007)) (lf 139101174472891) (lf 69825498701911) (lf 3490133)) (node (lf 35736342749209) (lf 1597507) (lf 68727060930605) (lf 9664004112)) (node (lf 1433773) (lf 15906480269) (lf 9372081034554964132026) (lf 117658348077086))) (node (node (node (lf 6493974569610265067656) (lf 12885491776) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 100617327796375) (lf 48933972287513) (lf 3309867)) (node (node (lf 88520954929289) (lf 1925232) (lf 88520954929289) (lf 88520954929289)) (lf 1564735) (lf 9371954918371161194702) (lf 3490145)) (node (lf 88521357598865) (lf 55531042021381) (lf 140203773255855) (lf 86871619387416)) (node (lf 11879686285) (lf 14966972559) (lf 69826438225983) (lf 1335363)))) (node (node (node (node (lf 9463472261) (lf 12080021544) (lf 9463472261) (lf 9463472261)) (lf 16040583343) (lf 14698586323) (lf 141304224555201)) (node (node (lf 83417800140907063963435012) (lf 1925187) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 4228358203) (lf 68725987057755) (lf 3309887)) (node (lf 85837127663781805736280084) (lf 140200686117023) (lf 9445746397716005191840) (lf 3482023)) (node (lf 303139) (lf 12101460473106039095364) (lf 111830139851395718072385586) (lf 10469269532))) (node (node (node (lf 11208417415) (lf 105565196386356) (lf 11208417415) (lf 11208417415)) (lf 3691421747) (lf 118761551708356) (lf 3547567)) (node (node (lf 87421443301523) (lf 17046683720) (lf 87421443301523) (lf 87421443301523)) (lf 68723839311925) (lf 139103322218653) (lf 3539273)) (node (lf 105014032031895) (lf 141300197744829) (lf 909419) (lf 3359103)) (node (lf 1368103) (lf 1053962173398220994) (lf 7986667575) (lf 138548935098396))) (node (node (node (lf 1155085) (lf 12214403126) (lf 1155085) (lf 1155085)) (lf 103915996995749) (lf 972895731106496662) (lf 3440927)) (node (node (lf 6715326495144419672198) (lf 15033204832) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106115557138605) (lf 69825364451415) (lf 3424599)) (node (lf 53330676293663) (lf 811075) (lf 110016382146554406048989228) (lf 9664225296)) (node (lf 1532079) (lf 6375989319) (lf 14020088513050675347516) (lf 10604118046))) (node (node (node (lf 7674638256168252850312) (lf 12885721152) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 100617260679318) (lf 15101272279) (lf 3424565)) (node (node (lf 118757994471574) (lf 17047576702) (lf 118757994471574) (lf 118757994471574)) (lf 69823350956079) (lf 1843297) (lf 3342691)) (node (lf 123705863954577) (lf 116561454579844) (lf 1657386792662171728) (lf 98966247473176)) (node (lf 15906218149) (lf 62127843434569) (lf 14093884494345342271550) (lf 14228414548))))) (node (node (node (node (node (lf 1204357) (lf 819235) (lf 1204357) (lf 1204357)) (lf 3288719375) (lf 53331750363153) (lf 1153061709118423230)) (node (node (lf 14161207443) (lf 139650862661696) (lf 14161207443) (lf 14161207443)) (lf 4362526761) (lf 15101272217) (lf 3506487)) (node (lf 32437673631771) (lf 69823216672799) (lf 12986944728738600517664) (lf 3506533)) (node (lf 106113677893777) (lf 12027664488512300269574) (lf 974965) (lf 10201137176))) (node (node (node (lf 13221798021) (lf 589864) (lf 13221798021) (lf 13221798021)) (lf 62126769446957) (lf 1744981) (lf 3195139)) (node (node (lf 30238650343447) (lf 16913031292) (lf 30238650343447) (lf 30238650343447)) (lf 12685107355) (lf 53332555767837) (lf 3522881)) (node (lf 990879889489084556) (lf 140200551833775) (lf 13134604257418382426148) (lf 3252619)) (node (lf 1368227) (lf 12101460473106039078920) (lf 1859763) (lf 105563585773596))) (node (node (node (lf 40133852209159) (lf 117659824472116) (lf 40133852209159) (lf 40133852209159)) (lf 12148170899) (lf 52232641372183) (lf 3522833)) (node (node (lf 118208171548823) (lf 15772319828) (lf 118208171548823) (lf 118208171548823)) (lf 68723570810909) (lf 9298167940976811344076) (lf 3342667)) (node (lf 7010483411371519295630) (lf 141300197728417) (lf 1925347) (lf 3506559)) (node (lf 819750800901554310) (lf 14027432133) (lf 8389615707) (lf 98966650126366))) (node (node (node (lf 9961593105864873598982) (lf 12214689846) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 12617949348) (lf 48934106603593) (lf 3408169)) (node (node (lf 1677910037) (lf 139653010145376) (lf 1677910037) (lf 1677910037)) (lf 139101174472861) (lf 140202833862871) (lf 3440987)) (node (lf 53330676293661) (lf 1613893) (lf 69826572574799) (lf 123154966773776)) (node (lf 1417261) (lf 100949364644900102929432590) (lf 141304224522429) (lf 12080021539)))) (node (node (node (node (lf 1597575) (lf 1925283) (lf 1597575) (lf 1597575)) (lf 11879702695) (lf 1728595) (lf 141304359002337)) (node (node (lf 46732801122323) (lf 14228676692) (lf 46732801122323) (lf 46732801122323)) (lf 4362510361) (lf 14967087323) (lf 3309881)) (node (lf 981886983818403986) (lf 106115691405471) (lf 141302345490653) (lf 3285391)) (node (lf 123705863905425) (lf 963883583311200390) (lf 974947) (lf 10201366552))) (node (node (node (lf 4764917767) (lf 819240) (lf 4764917767) (lf 4764917767)) (lf 62126769446929) (lf 102762974708232082422267924) (lf 3293443)) (node (node (lf 47832447000599) (lf 14362001480) (lf 47832447000599) (lf 47832447000599)) (lf 16845889723) (lf 68725718556701) (lf 3227975)) (node (lf 1302559) (lf 9371810785588751483038) (lf 1859751) (lf 3375485)) (node (lf 55528894308389) (lf 1794253) (lf 8389566549) (lf 116558702215196))) (node (node (node (lf 22541666230281) (lf 15772057652) (lf 22541666230281) (lf 22541666230281)) (lf 1482805) (lf 103367511405016791359471638) (lf 3211543)) (node (node (lf 100615985488019) (lf 123159664394326) (lf 100615985488019) (lf 100615985488019)) (lf 95509714816837451367415836) (lf 53332690034775) (lf 3391829)) (node (lf 18144022470681) (lf 1153027620231151776) (lf 62129722662989) (lf 86871082516496)) (node (lf 3288670217) (lf 13758931085) (lf 17114833147) (lf 13087522846))) (node (node (node (lf 927837191354310790) (lf 139650191573046) (lf 927837191354310790) (lf 927837191354310790)) (lf 93696104730988573316399126) (lf 48934106505241) (lf 3195179)) (node (node (lf 1677893641) (lf 16912449636) (lf 1677893641) (lf 1677893641)) (lf 139100905906333) (lf 140202699579599) (lf 3408225)) (node (lf 87045020344130017658339344) (lf 46734143692805) (lf 13503584176538449985582) (lf 138548129792016)) (node (lf 7315365933) (lf 14966972615) (lf 1139548160517701820) (lf 12885426211)))) (node (node (node (node (lf 1089541) (lf 16912769148) (lf 1089541) (lf 1089541)) (lf 11745419407) (lf 6107619411) (lf 141304358772929)) (node (node (lf 29139004465157) (lf 15033983072) (lf 29139004465157) (lf 29139004465157)) (lf 1405158271735889944) (lf 14967070875) (lf 3326269)) (node (lf 33537051025429) (lf 140200686117047) (lf 141302345474257) (lf 3408241)) (node (lf 8265006124671624773784) (lf 44535120453641) (lf 811091) (lf 138548666662936))) (node (node (node (lf 10134610055) (lf 16912449576) (lf 10134610055) (lf 10134610055)) (lf 105564995961004) (lf 121510599237829) (lf 3449251)) (node (node (lf 47832447049751) (lf 1925192) (lf 47832447049751) (lf 47832447049751)) (lf 68723570860085) (lf 139103053766813) (lf 3424585)) (node (lf 105014166282391) (lf 4362477601) (lf 130857051930790) (lf 3473789)) (node (lf 98967590576290) (lf 1925327) (lf 7852433461) (lf 10469859356))) (node (node (node (lf 84122371432583) (lf 105565330604086) (lf 84122371432583) (lf 84122371432583)) (lf 4094074901) (lf 122609976533143) (lf 3522841)) (node (node (lf 118208171532423) (lf 14362214486) (lf 118208171532423) (lf 118208171532423)) (lf 103916399665309) (lf 53332690001951) (lf 3539285)) (node (lf 53328528793625) (lf 565315) (lf 62129722466349) (lf 98965710602256)) (node (lf 1417379) (lf 1695823) (lf 2072701) (lf 123155906297886))) (node (node (node (lf 7674566190327676371080) (lf 116561118134336) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 105015642742935) (lf 53332287234073) (lf 3326251)) (node (node (lf 119307817394327) (lf 16912449643) (lf 119307817394327) (lf 119307817394327)) (lf 69823350956091) (lf 8265145767599913156766) (lf 3514795)) (node (lf 106113677910169) (lf 97926681079912863791333380) (lf 1144045712696787118) (lf 10200834072)) (node (lf 15906250925) (lf 8781650092566125265038) (lf 14093884496544902529118) (lf 589859)))) (node (node (node (node (lf 11074084997) (lf 12214255656) (lf 11074084997) (lf 11074084997)) (lf 8781505959783715618958) (lf 14295916691) (lf 17248821441)) (node (node (lf 83418980840616371454885892) (lf 1925315) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 8254890043) (lf 53332555816989) (lf 3350935)) (node (lf 85837127663781805736230924) (lf 105015911309471) (lf 1859683) (lf 3506545)) (node (lf 319523) (lf 99135164195684672269221896) (lf 2056419) (lf 10940022812))) (node (node (node (lf 13355901063) (lf 12080144436) (lf 13355901063) (lf 13355901063)) (lf 3557187603) (lf 120960574963908) (lf 3383707)) (node (node (lf 100615582834835) (lf 117661971955796) (lf 100615582834835) (lf 100615582834835)) (lf 35738221912093) (lf 139103053717709) (lf 3162443)) (node (lf 122606218076311) (lf 106115691323553) (lf 876643) (lf 3383707)) (node (lf 10846928735012479320070) (lf 6241755205) (lf 2105561) (lf 139648446742556))) (node (node (node (lf 9887797121270329483268) (lf 116560447045686) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 103366241173668) (lf 999917878962077846) (lf 3522847)) (node (node (lf 7895918115861830975622) (lf 15033262176) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106115557138589) (lf 69825364418639) (lf 3473751)) (node (lf 18143888220177) (lf 1614019) (lf 110016824881924623630434348) (lf 13087408144)) (node (lf 1925295) (lf 7449731143) (lf 14020088513050675216444) (lf 138549069316126))) (node (node (node (lf 7674638256168252833928) (lf 12885778496) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 104465886920854) (lf 123709622509721) (lf 3473717)) (node (node (lf 118757524684936) (lf 16912449648) (lf 118757524684936) (lf 118757524684936)) (lf 69823350956063) (lf 53332690051153) (lf 3375461)) (node (lf 123708011454623) (lf 1630279) (lf 1657386792662171696) (lf 100065759117336)) (node (lf 15906349229) (lf 62128917192783) (lf 141304358985951) (lf 14362001443))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x241602b80590029 0x17e2483c24304f5 0x16ec18389098b8a 0x2436208844c9217) (w 0x1b4c2ed85950851 0x1c1431b86390e6a 0x15341b6852b0e06 0xc4418d81e48c73)) (q (w 0x16442ca85f88623 0x24463998700921f 0x8b42c2852b0e2e 0x16442254913835e) (w 0x135c236844b88a2 0x245616f826088a3 0x1b6248bc4ef08b1 0x246e35989198e7e))) (q (q (w 0x1cc248ec4db1215 0x2486377891f8e66 0x249628389238bb6 0x180a493c5590952) (w 0xa9c08849298b42 0x10ea153c127025a 0x17a2495c5e90b42 0x119c216492d8b9e)) (q (w 0x31c22d492f8822 0x24ce39f873c9263 0x177c2fc89358e5e 0x24de2e285b909c2) (w 0x24e605e80c30029 0x176c49dc91f0e2d 0x2a4228493d8afa 0x1e04308892c88a3)))) (q (q (q (w 0x24b249fc7990f2e 0x214c42a89418c1a 0x186c30c887a9287 0x239430f8884928b) (w 0xc640f24947928a 0x12144564949861e 0x22c24a6c7871297 0x17b24a7c787090e)) (q (w 0x1b324a8c5cf0c22 0x1a8a4a9c6d90e7e 0x183444249558e66 0x186c44349578c2a) (w 0x17b24acc9571206 0xb844a8495b8b9e 0x257e39f86ec92bb 0x1c842ce49618e7a))) (q (q (w 0x1c7436f463f8c7e 0x258e194827e8e43 0x9ea4b2c5970a51 0x1ccc36749678652) (w 0x10ac4b5c6ef12d3 0x25b620884650a0a 0x11244afc95f0db1 0x1bd637b86f492df)) (q (w 0x1a9619c850b0d4a 0x25c6443896710ad 0x17da4b9c7290da1 0x25de22489758b2a) (w 0x256a4bcc5cf0bd5 0x193c05d495b8c1e 0x193e0c180f88177 0x14a24bdc73f0e29))))) (q (q (q (q (w 0x1ccc38b497d8b26 0x2606376850a92ff 0xea433a86eb0d89 0xf944bb498383a6) (w 0xb842f643e587c2 0x10ac2c5843292ef 0x5dc18e83508857 0x74c3198676930b)) (q (w 0x142c4b5842e8cef 0x10ea4c3c4650822 0xc740a549898836 0x263617685ec9317) (w 0x24c24c7c5d103c9 0x130c21d493189e2 0x264e12182609323 0x1a024cac1f103c9))) (q (q (w 0x22ba4cbc6d50dee 0x1c7436949998902 0x14a4217899b8e0a 0x267e4b5850c933b) (w 0x7924d0c2ed04c1 0x166c21843218642 0x267c219459b84b6 0x268e37b86d48867)) (q (w 0x26960c2818310f5 0x9f24d3c5cb0bf1 0x12642f649a98b52 0x19d633a81d29357) (w 0x262a4bdc97b0e79 0x11324c5c17f09d6 0x30400a49ad921e 0x60c08149af8196)))) (q (q (q (w 0x1f0c3e780149363 0x31c06580c10f87 0x224c49c87d48f9f 0x261a3e7c7cf1002) (w 0x9f43f649b389ae 0x1fb24dac1a70352 0x26824dbc9af019a 0x2fc00a49a18486)) (q (w 0x22ac43789b98192 0x60c17383529377 0x26fe3948734937b 0x16124e0c1650a11) (w 0x11c446549c38e2e 0x11c442249c59176 0x24d42ee49c79086 0x2174238885e9393))) (q (q (w 0x1e1c23887889397 0x21dc30a88cc939b 0x209c2388828939f 0x25564aa873093a3) (w 0x1cea4e9c49709e9 0x1b724eac5df0c7a 0x27663a189d78e52 0x1bc44edc7290d6d)) (q (w 0x142c4efc3a513bb 0x278e2e7860293c3 0x18a24f2c0530e95 0x17542d549e78e4e) (w 0xb6417581e493d3 0x1b0a4f6c26113d7 0x279e1d4800313ce 0x140a4f7c6f50a15)))))) (q (q (q (q (q (w 0x1cc42ef49f19246 0x24842ef49f38c6a 0x98a4fbc50d13eb 0xa1c3bd49f9836a) (w 0x27f62c9852693f7 0x11224ffc24304c5 0x280e2dc8a0189aa 0x281636787330d69)) (q (w 0xb6e16d82ef03c9 0x17e2503c1af0a51 0x136c2858a0992c2 0x18cc3184a0b85fe) (w 0x10a42cb85248c63 0x18ce31a86cf0e02 0x792506c2c30671 0x98c130831f03f2))) (q (q (w 0x140a507c243120e 0x136c508c7470dea 0x1bdc3704a13923a 0xbd42e185f8942b) (w 0x286612481e4942f 0x16dc25380990859 0x28762e285de9437 0x141a50fc9210a19)) (q (w 0xdb443a496f92de 0x25ac2834a2190fa 0x18dc39a85da9447 0x289621686d18da2) (w 0x289e432854d10d5 0x10b2514c4050a19 0x27d42834a2b8822 0x28be4af8506945b)))) (q (q (q (w 0x1772518c5d303c9 0x1bdc35d4a3392aa 0x28d631e86568d77 0xd4c1a882e31291) (w 0x102c2854a3782e6 0x28ee1b684289473 0x1cd251ec0930f45 0x16542164a3f92e6)) (q (w 0x1cd436a8a418bbe 0x19f434086370c76 0x18ac31480028c6f 0x18ae2d786368c53) (w 0x16e421689531401 0x83c1a646378822 0x153445c463b842a 0x103c22d467d9166))) (q (q (w 0xdb44254a01899a 0x19dc3894a439086 0x21941b6885c948b 0x70c50c827a948f) (w 0xdb44174a19834e 0x92415785aa9493 0x70c0d381e51432 0x292e121884e855f)) (q (w 0x1a22335c63d0cd5 0x91c00a46898c7a 0x212c2a68850949b 0x29462a68834949f) (w 0x10141d24a53905e 0x1a0a52bc05514ab 0x277428646838c7a 0x296e144883a94b3))))) (q (q (q (q (w 0x74a52ec4050739 0xbd430546718ce2 0x298651f842c94bf 0xea2531c5930a49) (w 0xb440f246c38d86 0x299e0d6826694cb 0xb5c0f24a698a52 0x22043d382d785d2)) (q (w 0x10a42ca85de85d3 0x18d631a86cf0e62 0x1bcc535c71d0e35 0x1434537c58514db) (w 0x14344ee839c94e3 0x29a2539c40506da 0xdb41ce4a698b2e 0x29de48886b494eb))) (q (q (w 0x98253cc29310e9 0x1c7435c4a7b83f2 0x28f604a8a3c94fb 0x1d8253fca05085d) (w 0x4b2540c4050816 0xa4c40f4a8380c2 0x103403f4a8590ae 0x5ac0b187a6950f)) (q (w 0x2a2e24d89e69513 0x10a2546c9690ca5 0x188c0014a8f8946 0xb5c13046238c4a) (w 0x241a548c2430c4b 0x28c2549c0a105ea 0x70c5484a318a92 0xa2c4104a95834e)))) (q (q (q (w 0x20e2144ca850512 0x2a5441e4a858516 0x208444087a70522 0x207454a87a0952f) (w 0x2a5c14782931066 0x13545178a02952f 0x18f631e86d6945f 0x280a54cc5cf0c09)) (q (w 0x2a43e44a9b8822 0x2a7e20d845a953b 0x71c4f6c24313d9 0x8400a4aa1834e) (w 0x2a9601380149547 0x116a4eac9d50d4d 0x142a553c0a1099a 0x20e2554c44b12be))) (q (q (w 0x1f12555c82b09aa 0x20e2556c7c9050e 0x2ac64378aaf850e 0x20ac559c28d10f1) (w 0x21dc1468828956b 0x1bdc383852a956f 0x2aee02c80769573 0x1a9255ec281103d)) (q (w 0x107c4c84abf85fe 0x2b0e14188569583 0x1044253899f1435 0x2b1e0a68102958b) (w 0x28b2315c62b04b5 0x2b262d882c702a6 0x2912565c54d0bb5 0x82c2ce856d0346))))))) (q (q (q (q (q (q (w 0x15e415b825307b6 0x17dc484853b03de 0x1c942ed85df0a06 0x1bdc39786ed0e86) (w 0x1b74370873f0e52 0x104454d86370db2 0x12942e285b10b72 0x23542428a9e87b7)) (q (w 0x12642ed4637918e 0x13541ed46e18882 0x29164af850287b7 0x2aea566c04301f1) (w 0x1b6c2274acf80c2 0x2b4e143883a95a3 0xbca532c2dd14c9 0x21c2124ad583f2))) (q (q (w 0x171425589f0884b 0x1ebc26a84050a9a 0x22b446188cd1192 0x25ec2bf4ad7917e) (w 0x2b662b482230bee 0x149456dc3670881 0x10f256ec5930932 0x1cfc37f4adf8836)) (q (w 0x138417f85f895c3 0x2b96062827a95c7 0x12bc4978a3f0bbd 0x2b9e2d882c70132) (w 0x2ba606689a501f9 0x1f1a10bc21700dd 0x284054827f062a 0x8d415281e495d7)))) (q (q (q (w 0xd441a782790466 0x2bbe532826095db 0x10942d54af18486 0x15241dd8547113e) (w 0x4400680de884b 0x120c2128af115e7 0xc5418985c108fa 0x2992578c2430c3e)) (q (w 0x2bd61a8834f0466 0x62c07980930f49 0x12bc4974af7829a 0x8d4188492f8126) (w 0x170257cc34f06a6 0x2a7457b4afb88fa 0x18f44974a9d82fe 0x62c54e87a50cae))) (q (q (w 0x97a31ec5af08de 0x17ac2d1865783e2 0x10241d24a9d83ee 0x1ccc3ac886b0d6a) (w 0x2bde1a886cf0466 0x260a57ec4af0859 0x1cf2083c1070212 0x25ec2c14ae195c2)) (q (w 0x2a3654680f295ff 0x90c580caf104f1 0x2c1624185c09607 0x15443a4b078c3e) (w 0x7540ec832e9613 0x20f44ff82889617 0x98c12380e0961b 0xc4c0f24b0f93fe))))) (q (q (q (q (w 0x1d5c0c58aed061a 0xe9c2178409147a 0x1b6439f86b30d9a 0x243452185b300aa) (w 0x214442288430822 0x2c3c427883b1096 0x187c2e084630906 0xa2c14880e5161a)) (q (w 0x37a588c0a10886 0x382589c007000a 0x7e413082470486 0x2c4c57981bb0372) (w 0xb8c031812c81c3 0x28f424c87570316 0xe9c21784290812 0x1b6439f86b30d9a))) (q (q (w 0x243452185b300aa 0x120c42288430822 0x187c42585c108c6 0xa445868b0f10a2) (w 0x39422180e10142 0x4bc57980e11622 0x13842dc80e50886 0x2c562b981e49623)) (q (w 0x9e42d182490c0a 0x213c41d8855062e 0x2bcc5868b0f0c3e 0x2c4c57981b901ca) (w 0x194c0794b1781ca 0x7cc1a746538e66 0x168c303851106a2 0x21542e0831704f2)))) (q (q (q (w 0x2c34587861f1076 0x4bc5888b1701c2 0x110c145829101ca 0x1f1c58187ca9623) (w 0x7cc11c4b038f92 0x2c5e1a8834f0426 0x20f430f817f15da 0x169c1218537109e)) (q (w 0xe9a576c2790352 0x1b3c20487330d6a 0x16cc02a892f0eb2 0x291c43687a50466) (w 0xb7c532885f10ba 0xd3c231848305c2 0x187c0bf85c106a2 0xa24434886510d6))) (q (q (w 0xa4457687ed1076 0x28141d34aed8516 0x99a58cc42f140b 0xb741a98b1b83e2) (w 0x187c58fc949163b 0x1fb441d828910d2 0x2892590c28b0522 0x2c8e257854d0b8a)) (q (w 0x220400a89f903c9 0xc9443987f1107a 0x33c06a8273063e 0x2bb409b8b21062a) (w 0xa441458b111606 0x5fc590427381ca 0x90c41e4b038512 0x2bb4581831504fa)))))) (q (q (q (q (q (w 0x4a2576c29104e6 0x28f424c818b05c6 0x1cfc366842f0852 0x104452185b30db2) (w 0xed4422890d0222 0x11bc24185b909c2 0x7942e088550aee 0x87430f83171086)) (q (w 0x20f4575884b0f8e 0x90c1248537109e 0x9f40d485a70496 0x2a34217411184fe) (w 0x14544ad886c8aef 0x2c6c1a9895b8c7a 0x8740f28a650662 0x1fb42d382ab0a6e))) (q (q (w 0x24c2bb4b1190d2 0x2c441a74577829e 0x1e940c582df122a 0x10442d980550aee) (w 0x120c42f885d148e 0x187c05485c108c6 0x20ec14488650f92 0xa441398aed0222)) (q (w 0x187c57d41118516 0x2bb6144886104e7 0x90c580cb0104f9 0x187c57d88471623) (w 0x26fe4df87029643 0xac4592c52b0bba 0x20f45868261035a 0x2b7c43b4b278b5a)))) (q (q (q (w 0x2c9c0138b299442 0x542e2854d161a 0x36c0698885110e 0x2bec13e89450c26) (w 0x220c43c824308fa 0x21cc3f8883d10fa 0x2bb407284fd1642 0x444590c2910516)) (q (w 0x20f413988468223 0x1c7432a80f29657 0x1ec4334814f0126 0x9840d682df03a2) (w 0x28407287d5161e 0xd3c1078a648cab 0x9dc32a817f06a2 0x235412181a7037a))) (q (q (w 0x15424188bf08c6 0x187c57d85c1115e 0x241c10a8aee8cab 0x187c57d88d50caa) (w 0x74232ac243034e 0x2c240e84b0f8cd6 0x177439887330cce 0x6b443e85ad0a9a)) (q (w 0x264c1588b09961a 0x221444388830b8a 0x21e457d89450c26 0xa4427e8b2b0caa) (w 0x1172596c111037a 0x2892597c0d30846 0x254c2164b31895e 0x13c3b04953921a))))) (q (q (q (q (w 0x16bc4974b3380aa 0xb8447c8a64925f 0x90c4978261166b 0x2cdc3dc8aee966f) (w 0x744334871d0da6 0x90c48a81bd00aa 0x69c0e189ff035a 0x19a445b8aee8cd3)) (q (w 0x19a60d381c30486 0x70c33488c715dd 0x17042418243034e 0x28f459846698c3e) (w 0x15342d984111663 0x120c428884b108a 0x214c2e285c108c6 0x79417182e50f46))) (q (q (w 0x187c18b830d10aa 0xb8c3d14b37909e 0x16cc208857703ca 0x211402a836d0552) (w 0x120c42185ab1096 0x69c2e0852f08c6 0x79259cc84f0c3e 0x2ce259dc2d305c6)) (q (w 0x39409780df010e 0x181a59cc0a10886 0x16cc5984b3d89d6 0x212c422854d081e) (w 0x118c24188510b56 0x21542e285c10a5e 0xaa416a8853167a 0x5fc1a881f303ca)))) (q (q (q (w 0x187c13d8b390f8e 0x213c59d87a3166e 0x2c8a598c669034e 0x21542d98411147a) (w 0x1814425884510a6 0x118c241885105ca 0x9d42e082af0a66 0x2cc42d185a70b52)) (q (w 0x71459b8b3b0f46 0x19a4427861f034e 0x28d407942758522 0x9d60e18274855f) (w 0xe9c11a84090ead 0x1cfc0c586b306a6 0x24342bb86d90f46 0x1541b685b30822))) (q (q (w 0x2144421884b108a 0x13842e084630906 0x21540f280a90b72 0xc5418b830d0f8e) (w 0x15da591c84f0c3e 0x21141b685b30822 0x118c24188431096 0x1d5c02780a90b82)) (q (w 0x5fc0c987a30f8e 0x18ec591834f0316 0xa4430f866904ea 0x16cc217404f834e) (w 0x2ce643e8a211663 0x20f259fc9710f95 0x444596804f1326 0x70c0f24b418522)))))))) (q (q (q (q (q (q (q (w 0x69c5a1c2d905d6 0x29842ef4b459102 0x2a5c257809314c3 0x2d1444285af0b8a) (w 0xac4148804f107a 0x29825a2c4690822 0x29862d785c5095e 0x2a5c53089eb1109)) (q (w 0xac444081a70386 0x2840548b3e968f 0x13ac1948608967f 0x28842d985770f96) (w 0x2cfc54b853310fa 0x221c309887500aa 0x20f4121828b168a 0x11a42088291009e))) (q (q (w 0xa440de8b08968b 0x221444388830b8a 0x120c2e089450c26 0x2d041588b4510ee) (w 0x44427e8b2d009e 0x29860498a609613 0xb8416f886d0f4a 0x6e412f4b2d8562)) (q (w 0xcc25a0c1d9048a 0x2c6c1a64b459606 0x145a081e5168a 0x1044596863b038e) (w 0x1704231848310be 0x2bb443481a70be6 0xa2430f82911076 0x62c1a94b458516)))) (q (q (q (w 0x2a42bb8b1b0f4a 0x262c2d981e50f92 0xe44328a471682 0x18ec0e38005007a) (w 0x10442318869034e 0x187c2e0848310be 0x85431e83508c77 0xb84532886d041e)) (q (w 0x217c42e80550c76 0x2d1443785c10906 0xa244348aed0c3e 0x4440d38b091076) (w 0x2bda088c28b0522 0x217c02a892f0c7a 0x1704231848310ba 0x299443687a50636))) (q (q (w 0x21bc30f82e105be 0x1fb441d886915da 0x18ee1bf828b0522 0x39458082750ca9) (w 0x37a13ac63b0486 0x168c125803f167a 0x110c027827904fe 0x215430f83171656)) (q (w 0xa44072863b04ea 0xfc00a42758222 0x9e413f8b130496 0xd3c221804f02fe) (w 0x215430f83171656 0xd8414880e50fd2 0x195231dc2750222 0x19560728b110cd2))))) (q (q (q (q (w 0x2c6c188463b8c76 0x1544ad834f06a6 0x1704241885d10be 0x21a4576886f0c3e) (w 0x9d431d87ed1076 0x113a13ac28b0522 0x2a431dc6b90e42 0x2c0c52387c90746)) (q (w 0x217442f80550822 0xdfc2e084630906 0x16e41458aed0c3e 0x21b2334c28b15da) (w 0x168c28a863d0bda 0x10445968261069e 0x120c42e885f00aa 0x187c33485c108c6))) (q (q (w 0xa2c148883b15da 0xfc020827c8c7b 0x9d432a863c8cd3 0x18ec1d146558222) (w 0x212c422836d0822 0x13c237848315d6 0x18f41bf8b2b0b82 0x195430f811104ea)) (q (w 0x2c8a027c0550522 0x18ee18987e9166e 0x2cac42185b9009d 0x13e14882750caa) (w 0xa8c0fc832503c9 0x394586826101c2 0x9f413c88810fe2 0x110c144883d0486)))) (q (q (q (w 0x14d413acb210522 0x1c62027c111009e 0x1c542c141118e52 0x40c00f82628c7b) (w 0x1ae6270890a8cab 0x1c860bc86551271 0x26416384af0b35 0xd4c1898b3a8b37)) (q (w 0x28fc2f1495b86a2 0x1ca4381498b8862 0x2bae4cd85248e07 0x112257bc54b0bd5) (w 0x119c2174b018dbe 0x26d2581c4111486 0xa0c42a49b5819a 0xa0c4254b0990de))) (q (q (w 0x12bc49b4b1b90ca 0x15342ee4b21858e 0x15941bf85369647 0x7442c083a1037a) (w 0x9e21d0c0530812 0x160618b86050a66 0x2c961b6854d1649 0x236448184e10fbd)) (q (w 0x25fe4bf8584965b 0x256a55ccab90da9 0x178a59bc1e5046a 0x166a59ec52b137e) (w 0x9f22cdc6d30cfe 0x19fe066845d0a6a 0x11340de80a104f9 0x1ca433286dd03a2)))))) (q (q (q (q (q (w 0x199639e87430e7e 0x17024bdc97b0b09 0x2d162438b418c3e 0x1d6a5a4c4870b81) (w 0x2fc48288750812 0x1fc4439810301fa 0x2d3638e87049697 0x28843d3852b0b36)) (q (w 0x19fc20d887715d2 0x3f2574c87d0b62 0x16a422d8b4f8a26 0x2ba627e80cd15d2) (w 0x1e9c573843b156d 0x3f45a8c1850a32 0x13f44a288850b8a 0x184c4438875090e))) (q (q (w 0x2d4e2d48b451692 0x10f4489836d10ed 0x2d2c48280210eb6 0x2d443f888730206) (w 0x16a41258b531372 0x17143f88873090e 0x15342d88613110e 0x13f45a48945110a)) (q (w 0x2ada5a8cb4510ea 0x1c741b687370dc2 0x16143ad871b1226 0x40c5a589050042) (w 0x15342d887f110e6 0x244c56d8ab68dc3 0x1e9c3ad8ae70812 0x1b840c2818f0a32)))) (q (q (q (w 0x1fc443980bf1372 0x2ada370c54d0b62 0x16c57380210882 0x6140c785190f4e) (w 0x71443a80fd01fe 0x21e45a886e104fa 0x6bc2a6887515d2 0x221c2e2848710fa)) (q (w 0x2d244a288850c26 0x2b52370cb4509fa 0x244e13182610546 0x90c483827d152a) (w 0x1cc4204897e952b 0xac40c785dd0eb6 0x2a544dc89930caa 0x16b42a685c510ea))) (q (q (w 0x20f444288870486 0x2d2437089450c26 0x22043f8887309fa 0x2d14243887d1106) (w 0x26bc0c786548dc3 0x1ae420488790eb6 0x1f2c38b87410b0a 0x25fe43987f10e42)) (q (w 0x17744d7c2b104c1 0x25fc3998731152b 0x25fe2e2854d0b5a 0x21dc5108a670a55) (w 0x177424c82b10876 0x16b438087310bb6 0x24140814ad590fa 0x10243ad818f15d3))))) (q (q (q (q (w 0x2b5439987170b0a 0x21cc4bf85a9048e 0x21f42a688750fe2 0x2414080497f8b8a) (w 0x1614204875b031e 0x91c56a87330e2e 0x21d43f888730b52 0x3f256ac87d0a9a)) (q (w 0x1cdc54a4b4b831e 0x10242c2871b0e3a 0x25fc56a8b4b0eb6 0x221c2d6854d0b8a) (w 0x21d44a28613110a 0x215c141883d0b82 0x2d1443e88830dc2 0x1ada370c4fd090e))) (q (q (w 0x10241d385850222 0xac4533411180a6 0x1c0435bc5dd0a56 0x1c5c38e87330e6e) (w 0x1ada38dc5b30e36 0x1ade2d987010e62 0x25244bfc20f06a1 0x2522533c2dd14ca)) (q (w 0x2a561a78353046a 0x8cc10fc06b043d 0xb745328a671292 0x2a4c2264a67952a) (w 0x1ae4270877f0bf2 0x1b6c3a08a670eea 0x15fc2b286b70e66 0x1de42e285b90e36)))) (q (q (q (w 0x1ade2a684110f26 0xc44532823506a5 0x1e6438dcaf50636 0x4443a581930d6e) (w 0x15341b687930ef2 0x1c6e0c9871a8d6f 0x982549c2df04cd 0x2d2e2f68ad58b46)) (q (w 0x14aa5a8c4290932 0x9840d685a315ee 0x7dc1a94af784ce 0x17b41e885150ac6) (w 0x1c1c57b4b538bd6 0x2d4457bc6d50dee 0x1adc3cb82e116a3 0x10443c7836d0b66))) (q (q (w 0x253c3c587950f12 0x170457d84630906 0x17e235bc61f09fa 0x1ccc3ba874109c2) (w 0xd3c36782f5062a 0x118c24c85150852 0x2d562dc85b30822 0x1dcc1a78313166d)) (q (w 0x10bc3a580990326 0x1ad438b86d30742 0x1c14399871d0cce 0x17c42a5852b0e02) (w 0x17442e7879916aa 0x1de45a9859f0b86 0x10443ca84630f26 0x1e3c0d785b306da))))))) (q (q (q (q (q (q (w 0x7d415681e496ab 0x4b4094834f0422 0x1dcc24c818b12b6 0x1c74369859b0852) (w 0x1e5c2a6852b0e0a 0xdb42d981af16aa 0x1e543c484110f1e 0x118c241894f0f16)) (q (w 0x1de427e85c115f6 0x1adc3be861f0f26 0x1adc3be82830efe 0xab6340825a8253) (w 0x1b5450386f70b32 0x26438e84290e0a 0x6bc1b6859b095e 0x1c160e182788d03))) (q (q (w 0x9e43a585a70741 0x8cc33386b50e2e 0x2cec399833b0386 0x1dcc380818b12b6) (w 0x1de42a686810a56 0x6bc2d982b10f26 0x1bdc15643a186da 0x10bc13c86d50476)) (q (w 0x79404c83130386 0xb9417382d50ee6 0x6bc1b683a10f2e 0x1e24208878f0b66) (w 0x118c241894f0f16 0xac43ca85c115f6 0x1df4141877f0252 0x1e4c3c0861f0d6e)))) (q (q (q (w 0x13c27e86e10ef2 0x11040438aa48253 0xc340f240878876 0xe864ec890c855b) (w 0x99a35bc31704f1 0xee44f446d5803e 0x10f2380c36306ca 0x1c762d482471546)) (q (w 0x85413b803d038d 0x2656108899493d3 0x2dc27083a10d71 0x9144ca43a18b7a) (w 0x1ae61a9826104ce 0x2a8e06688931371 0x176c49dc93b0b09 0x98436a8a4c954b))) (q (q (w 0x2d5615889c8949b 0x2522368c6d10851 0x10241d341b5836a 0xd44109860496af) (w 0x18c40014b598622 0x2d6e2e28aa48c63 0x9e25aec053074d 0x9f25afc31312fe)) (q (w 0x8b43b84b61838a 0x3045744b639202 0x2d9e2dc8ae296cb 0x24da5b4c2a3065d) (w 0xc9c190493785fe 0x2dae0ee82f28643 0x10bc21481190265 0x1cfc39486cd0cba))))) (q (q (q (q (w 0xdb422686d90dba 0x4662d9841108ce 0x181432ec21904f1 0x9f236cc5cf064e) (w 0x1b761218907042a 0x98a394c90716d2 0x140714a7b94f6 0x14640434b69800e)) (q (w 0x9825b6c65504c6 0x90c07e81790e52 0x19540c7875a96df 0x1b8444189b9045a) (w 0x2dc61218b4510e6 0x2dce11582290ed9 0x22ec46582ff0231 0x1ef459687df11de))) (q (q (w 0x18e2596c5b90886 0x1f443ee87d908ce 0x19925bac5af126e 0x13845b3846700a6) (w 0x12bc3cd874d0f5a 0x17145b985b916ea 0x2d9c204897a8ccb 0x23243b188ad0a9a)) (q (w 0x171433288c30fa6 0x2db42078b73165a 0x14bc0dc85ab0016 0xbcc15482a304f2) (w 0x184c0a68185031e 0x32406280a10c32 0xac44ff81ad14f6 0x16aa297c24304c2)))) (q (q (q (w 0xd8c1b287010552 0x14bc32a89b9113e 0x1864309824304c2 0x22f402981d08553) (w 0x1cc40de87330cce 0x12bc15185e504f2 0x15343df82f30ee2 0x6140c781ad0b5a)) (q (w 0x27fc15888f1119a 0x2db44fc86550456 0x240c4dd89011326 0x3245b882a91156) (w 0x184c1218269168a 0x2d145b785c10c32 0x28ca154c5c10c26 0x53419c85ad0a9a))) (q (q (w 0x171411582b111a2 0x235c4c9865505fe 0x2dc43ea88d911b6 0x90c06280cd1546) (w 0xaa42e086190c26 0x17045a2861316de 0x98c53d81b88553 0x19960c786550a5f)) (q (w 0x63c332824715d1 0x1b84441822d0eb6 0x24da332cb4510e6 0x14ba380c4af0586) (w 0xa1c42d872116d2 0x14be22182a90cca 0x21ac5138a470221 0x217442f846710ba)))))) (q (q (q (q (q (w 0x40c482871d0eb2 0x216c0028b6902f2 0x2832390c2470886 0x61439f87a50d42) (w 0x2d9c081873d029a 0x54556803105fe 0x171442d87211272 0x184c437861910da)) (q (w 0xaa4143886b0456 0x14bc12386650b82 0x17744aa83388a5f 0x289c0a682b10b5a) (w 0x1a8632a826110ca 0xb0c25789d50671 0x16bc0a681850f4a 0x1cc451385dc8e43))) (q (q (w 0x56419c86a30e66 0x2d9452687590562 0x32c2d787210206 0x1464081473d90b6) (w 0x1cf442f871d0876 0x2ab417f86a10b52 0x218406580c7136e 0x21b42e2885b0a5e)) (q (w 0x8ac309886f0c32 0x1704154828710d6 0x1aa4353452f8cca 0x1d24353c3390d43) (w 0xbfc5b382c30e3b 0x5e40c28aad0f4a 0x1cf607e85c5029a 0xbfc20d872110bd)))) (q (q (q (w 0x5e42898aad08b6 0xbfc19c45138b8a 0x218428980fc8e43 0x21ac115852f0e7a) (w 0x1994143886f10da 0x170415486130c32 0x70c17a82788553 0x14be107827e8a27)) (q (w 0x241a332c4090b09 0x54408c473d8642 0x2b8c4ec844c8e93 0x24162dc85c509c2) (w 0x1ca249cc1f1046d 0x90c13086dd141e 0xaa624382a892ab 0x25ee3a5822d0f29))) (q (q (w 0x2d1a4dbc317120d 0x11a42088a970126 0x38403683f69377 0x145c1de85350a66) (w 0x21c25c84b10a1e 0x21cc01e89bb10ee 0x170430988871102 0x110c3c0824f161a)) (q (w 0x79419280e087ef 0x110c1fb82790546 0x1e041278b0d1102 0x2c9a1fbc24314f6) (w 0x9c43e854d1652 0x21e406d80d3002a 0x90c1278b0d07ee 0x171444188730f02))))) (q (q (q (q (w 0x184c4438619110a 0x220c116875b0b82 0x90c13082a90252 0x24c2088b4687ef) (w 0x12c613a82ed0f4e 0x298417481c304e9 0xaa43c084b1110a 0x120c43b841108c6)) (q (w 0xac41fb847d10f2 0x90c36c89ea85d3 0x12c6518860487ef 0x90c53d81c30a66) (w 0x14cc30444b98c26 0x9d44f484b88a1f 0x98213ac2a90f02 0x90c13a888705d2))) (q (q (w 0x2322174cb4104eb 0x299225cc763045a 0x120c21289bb8386 0xaa41748b1108fa) (w 0xd32174c2750486 0x884174861f15e2 0x9d613a82a90252 0x2552174c41114c1)) (q (w 0x109613a88810be6 0x1e9a4eaca8d125d 0x28842d985771522 0x2cfc43b841110fa) (w 0x170443c84630906 0x25c430987cb15f6 0x220436e8425110e 0xaa409481cf0f02)))) (q (q (q (w 0x109613a824304d2 0x53c04980a91519 0x231c45b87db125e 0x2cd43c987b911aa) (w 0x1d822bbc2df14ca 0x9824b8c8b9045a 0x118c24183150aee 0x2d0457d89070dba)) (q (w 0x90c13a84250c3e 0x9d61548129039e 0xd42212c2890f01 0x1e622bbc17f1292) (w 0x1e244bd871b0742 0x1e5c2e084630906 0xb742bb877505c2 0x2bec3c582210f26))) (q (q (w 0x64c4bd49d98c3e 0x1dfc4ec835313f3 0x194a4ecc61f0442 0x1f2436780a9029e) (w 0x1e942bb8093125e 0xb8416f82dd10da 0x8b4435414f90d2 0x53c1a981930eb2)) (q (w 0x118c241885f10ba 0x2bb430f82210b82 0x9d421289d90516 0x53e1548129039e) (w 0xa4c154822b0f29 0x1d243c74275829e 0x24143cb82ed0ee6 0xbfc27087290142))))))))) (q (q (q (q (q (q (q (q (w 0x104419985f30b72 0xc9c38244258eea 0x12bc3b982d70aef 0x90c3c9878f0c72) (w 0x9e2329c7890b5e 0x6b44ff46cf807a 0xfdc3cb86530e93 0x1e4c3ca84250f32)) (q (w 0x1e2427e894f08c6 0xa1c3bf85c10906 0x1096154814f0526 0x27ac329c3250e09) (w 0x2c92497c2430f26 0x28363c789d98b5e 0x143c13c4a278b8a 0x1dfc3cc832909d6))) (q (q (w 0x24bc513879689d7 0x29ec0f2450f8562 0x13ac3a4850e925f 0x120c3c48795084a) (w 0x90c2e084fd129e 0xa4c15482870efe 0x35400a4425829e 0x109413044eb819e)) (q (w 0xaa4143877f0486 0x2432212c14f0526 0x3844ff450f88ce 0x98422183330e52) (w 0x6b450640e18486 0xac42e2877f13fe 0xe443998ad0941b 0x287459e8aa50e62)))) (q (q (q (w 0x12642d6854d081e 0x9c043878f087a 0x28406a84eb13fe 0xe462e285b90f0a) (w 0x13ae3c9833312a9 0x2a921c8c7490721 0x16b42a68b3d0732 0x6b4043878f0932)) (q (w 0x13ac06a839113fe 0xac450687890906 0x1e642e2877f0f0a 0x1e543c380e104c2) (w 0x109430986190f2e 0xaa4143877f0486 0x21e13a814f0526 0x2762070c1510671))) (q (q (w 0x9c4ff42758e92 0x9d43c4841b087a 0x36c06980150f1e 0x1e1419982b10e52) (w 0x11f44c987990b8a 0x1e5430c87970c26 0x14d422f427595f6 0x9d406c84e904fa)) (q (w 0x21c3c5847d0f0e 0xa4c143877f0486 0x98a043c2a9029e 0x21c0a7c1a9034a) (w 0x9d61098a30810f 0xaa617282d503c9 0x2bf21c8c1f70bd5 0x2a621ccc5b70132))))) (q (q (q (q (w 0x1812212c2a90426 0x14bc1a844eb8b46 0x10444a9452f8626 0x254e2d88b208e93) (w 0x40c506c0210879 0x28ce2998604944f 0x1d6c526c22d1105 0x2b8a530c28d0dc2)) (q (w 0x16e417f85c50e3a 0x214c42a8b730586 0x298441e87c70f46 0x6445a486130c32) (w 0x5340bc8185031e 0x17144ec471d810e 0x197e354865e93b3 0x3f24e4c9c91211))) (q (q (w 0x2d9c3e38a61818a 0x744dc4a8d8e82 0x1e8c07e8103025a 0x176c15882c30932) (w 0x2a3439987310bba 0x171442085ad0a9a 0x214c42a88511096 0x1c742438087107a)) (q (w 0x2d2430c86130c3e 0x21cc05f8ae88e63 0x220c116875b01fa 0x187c398828d0dc2) (w 0x1b86243871d1692 0x116c38ec5351351 0x334243873188be 0x26e60668afb169e)))) (q (q (q (w 0x1b842438087108e 0x2a344dc8ab4951b 0x121c5a086e1090e 0x26e655c84288dc3) (w 0xa1c2438b411079 0x2a3604386e11076 0x1b841468b4510ad 0x2142370ca8d0506)) (q (w 0x13c0c98757045a 0x2a360438293107a 0xa2c41d863b06a1 0x20f430f804f0442) (w 0x21c370877d0526 0x21c370877d151a 0x1b843be82931656 0x27e4094404f810e))) (q (q (w 0x13c148828d0f02 0x254c3cb463b8dc2 0x1dcc3cc87750552 0xbd418b83150626) (w 0x18ec1a8835312b6 0x1e2409482210f26 0x187c141877f160a 0x1b84148828d0f02)) (q (w 0x2bec3c54129809e 0xa443c0861f0252 0x13e370804f051a 0xa443f88b450ef1) (w 0x21c02787e9051a 0x21e2e28ae2809f 0x90c094c0c512cd 0x79419186068c77)))))) (q (q (q (q (q (w 0x150c2f543239462 0xd3c13086b90b46 0xdb447746b985c2 0x138448446e19176) (w 0x8c0fd81b892a7 0xe601c821683f7 0x7ea10bc1a713d1 0x6a412641fb834a)) (q (w 0x17562a485d4849b 0xdea1c7c361071d 0xd7c1be437b86be 0x71e0d381c686fb) (w 0x6e22b1c5430ac5 0x6940dd41b9834a 0x6de0d281b68377 0x26524f4c47b15bd))) (q (q (w 0x14ec2b04995834a 0x157e29d855e8ac3 0x6fa2aec53b0ab9 0xd5c1bb41bf833e) (w 0xe1e1ac838686ef 0x15ba1c2c3590709 0x14f42b6456f8a7a 0x148629f85208adb)) (q (w 0x2b3a4fcc4651535 0x16d45034a8d8302 0x295e23b8a569523 0x21a54bc5af15f9) (w 0x16bc2cd40878b72 0x2a6e1758a9c8b37 0x2b124a9c5b912a5 0x185c38d4a9d88ca)))) (q (q (q (w 0xba623482e88e37 0x249a54ac17b1529 0x16b431c49278b5a 0xf9626f83e48c73) (w 0xf6a539c47114e5 0x12ac56443db88ca 0x28962d78a249547 0x442556c5ad1679)) (q (w 0xd142124111845a 0x299e0bd8a66884b 0x1a02507c6dd141d 0x61c59b46818b62) (w 0x2b1630e8b529573 0xa317c62f0005 0x18b400146278c4e 0x18b633681d28007))) (q (q (w 0x74a336c66f03a5 0x1afc1d441d38ce6 0x19ce36083a88cdf 0xea235fc6c50751) (w 0x1b241e243a98d8e 0xf9e36583e6878b 0x1232360c6e50919 0x1b9c24646c58dd2)) (q (w 0x1b1e37d8520891b 0x1672290c6fd0a41 0x1c942ce46c98e46 0xf9e39f83e68b3b) (w 0xf12360c73f0d81 0x1ccc36443c58e66 0x1b1637b86c48d93 0x191a32dc6a90cb5))))) (q (q (q (q (w 0x1cac31646478d52 0x19be395866e8c5b 0x19b2313c72d0c4d 0x1cb4339466d8e5a) (w 0x192e393864a8ce7 0x1aaa346c7270d19 0x1c9c35746a98e4e 0x1abe39386c68d57)) (q (w 0x74a001c70f0005 0x1bac32041d38e1e 0x191637586448c83 0x18ba32cc6eb0cb1) (w 0x1bac35f462f8dd6 0x1a5e34f86968d7f 0x19ea330c69f0cc1 0x1a7c348467b8d3e))) (q (q (w 0x1a7e44f80148d23 0x521d9c3b30029 0xd7c00a436386c6 0x1b1e3f9801486bf) (w 0x521aac3550029 0xd9400a436186c2 0xeb61d6801486cb 0x521dcc3b90029)) (q (w 0x226c00a46cb904a 0x1b9e44580148dcb 0x52374c88f0029 0x229c00a46eb90e6) (w 0x1bee45580148def 0x5237ec8a30029 0x216c00a470f9126 0x1c963c280148e47)))) (q (q (q (w 0x52393c8970029 0x1d7c00a472b9082 0x563d580148e5b 0xef2009c0130779) (w 0x3c1de400b8016 0xef6407869e801f 0xd5234fc19b0d8d 0x6ac1b243558fea)) (q (w 0x14860d1852086cb 0x1b2a357c1a30d5d 0x202437246c78fca 0x1b963fc86e68d97) (w 0x1baa374c7fd0dd1 0x205c37b46eb8fe2 0x1bee40d86fa8def 0x1c3a37ec8130df9))) (q (q (w 0x1fb4391470f9002 0x1c963bc87248e47 0x1caa393c8050e4d 0x1d4c396472b8fd2) (w 0x563cf80148e5b 0xf92399ca1904fd 0x57450543e58b72 0x109619d84248e7f)) (q (w 0x1baa340c2c70d01 0x14aa3a9c0c9017e 0x7c0dc475f835e 0xd7a3c2c26314f6) (w 0x2c8a3d5c0c9017e 0x2da407f47f38b5a 0x7fc2f648258042 0x168442dc5631083))))))) (q (q (q (q (q (q (w 0xbcc1304873879a 0x222e2d185d314f6 0x1992447c32104f5 0xcb2332c22f0a9a) (w 0x173c4f18607043a 0x10641c186289127 0x22f244bc44d0896 0x1e8a44dc8f106da)) (q (w 0x17a244fc2bd0586 0x107c1af485b90b6 0x1fca451c4410876 0x244448f85e515ba) (w 0x16b4332854d0e2e 0x32405f86c6914f 0x32405f872a9157 0x18240f982749417))) (q (q (w 0xd4413ac34f0c0e 0x2d342934a19863a 0x109418d83509593 0x8d41564acf8552) (w 0xab61a9834f0466 0xaa4119831306a1 0x2b3c1a74ad1855a 0x28a623b8a2895bb)) (q (w 0x86c03a4ae382d6 0x7ec0964ae98422 0x164c2ed4aed84ce 0x16b4488891f0a4e) (w 0x105420989e695e3 0x279e049842a882b 0x10ca57ec405074d 0xe9a586c4a70126)))) (q (q (q (w 0x29a42144a5994b2 0x7f42b14a698b66 0x25a44888a689623 0x2c861e88b1094d3) (w 0x263a591c4cd08c1 0x263e2f885ed03ee 0x181a592c4790b81 0x9141304b278b9e)) (q (w 0x8d411981e49653 0x2cae021807e846b 0x269a051c0a30c51 0x100c1d44b2d89a2) (w 0x172c36043ff87fe 0x2cf62d0845c966f 0x1d6443487ed0469 0x2cfe59482348fdb))) (q (q (w 0x158635f870b0ac1 0x142c25184d90751 0x141a1ffc3ff0a1a 0x126c2688b2d12c2) (w 0x2d1e18a827a8e17 0x2d3e1218b4981b2 0x141a5a9c49b0851 0x10b25b2c49b09a2)) (q (w 0x1bb44b48933121e 0xffa5b6c5070dde 0x74c34a43ff96ca 0xc7459341d3859e) (w 0x1932167c61109e2 0x9c1bd40038006 0xc1c26d85fc89e3 0x1a561e885ec8c9b))))) (q (q (q (q (w 0x2c00780130dd5 0x1734251898296cb 0x17f42fc85030ace 0xdb41d34b6f965a) (w 0x3c37d4b7180aa 0x2c9a5b9c8fd0016 0x100c2864b758c22 0xc0e18185f88807)) (q (w 0x6740d18527100d 0x28e05580a296ef 0x2264452854d0a49 0x1fca055c35706ba) (w 0x1a4c1654b798b8a 0x2bc214fc29f0c5a 0x18a2165c54d094a 0x150414f408b8116))) (q (q (w 0xdea14fc5e50bb6 0x4b421f83cf004a 0x1a4e2a085da879f 0x2dee15c85c90bbd) (w 0x2df623b840514e1 0x2dfe1ad83570851 0x157a5c0c61112f1 0x19be29d866f0e12)) (q (w 0x149a10fc325043d 0x23f45a14b838a7e 0x19ec1d44b43834e 0x1a4e29d86928cf7) (w 0x1052001c003013d 0x2dfc216842b06e6 0xb8416f87bc813f 0x2e1e1708992970b)))) (q (q (q (w 0x2e262a0853d0bed 0x81610282070269 0x1772103c53b1705 0x17725c1c55b03d6) (w 0xfec1d24b8b94c6 0x2e3e0408002971b 0xe9a5c8c02706bd 0x3c3654b93880e)) (q (w 0x2cd25cac00b0026 0x10fa59ac2e1102e 0xbd42fc4b978836 0x2e460d28b909733) (w 0x2d925cdc4cd08bd 0xdfc5cd4b659102 0x14ec29f85249737 0x10f41e584ca973b))) (q (q (w 0x2e8659481e4973f 0x4c005800f0e1d 0x27741d34ba391aa 0x14325d2c50b13bb) (w 0x104c21449df93be 0x2e864f58ba0974f 0x17ee2fe858d0bf5 0x14922fec2df1325)) (q (w 0xc1433a4ba9937e 0x2eb61e5837a9757 0x1c5d7c43b087a 0x1f7c26d89029763) (w 0x2ed62e28a2c9767 0xdea394c7291325 0x10ec21e83cb0016 0x136426886be976f)))))) (q (q (q (q (q (w 0x136426886c29773 0x129c0498b6c89a3 0x2d4e2098b529777 0x2dce47e801316e5) (w 0x2ef620d84790875 0x10f25dfc60d12f1 0x2c9a5e0c9ff1722 0x12643194bc38c1a)) (q (w 0x173c5df85ed0a96 0x2f1e2a68584978b 0x10325e4c36d1749 0x4dc03b4bcb87d2) (w 0x87453241378282 0x5ec54a8a6715ea 0x299e25285068283 0x2f362a4860311f9))) (q (q (w 0x2f3e0d481a504bd 0x18225e6c5451799 0xb7453283110ae6 0x168c32b81e497a3) (w 0x1824303834d0ae6 0xe3422e4bd197a2 0x17aa5eac0d717a7 0x14125ebc5a31642)) (q (w 0x27742814bd98dde 0x29a4158863493bb 0x12942a6863297b7 0x17144f84bdd8b66) (w 0x2f86488852497bf 0x1d825e2c5b31789 0x1fe445b87d10282 0x1e7c16f8bce97c7)))) (q (q (q (w 0x1614536850897cb 0x2fa62e385da97cf 0x16aa114c2291499 0x2cbc22c83650bfe) (w 0x29364b5842c8bff 0x1a545df4b2f8a0e 0x2fae21183628d2b 0x258628389610bed)) (q (w 0x264a5f6c5c50bed 0x9925f7c60d07ee 0x24e2132c1fb0b52 0x7ec03f807700d6) (w 0x1fe252863880ef 0x2e4a196c32d0c15 0xf742854b9380a2 0x262441443dd873a))) (q (q (w 0xf761fd83dc97e3 0x16b41b585590a49 0x2fd65bf888c97e7 0x10a21e6c3cd06f5) (w 0x22225fbc7071346 0x2fe61ac8357073a 0x17725edc5ad17b5 0x2fee41b8821057a)) (q (w 0xfc1f78457071d 0x2ff624085c088af 0x2ffe4b48a490851 0x3006208890d0db6) (w 0x142a601c4d70f89 0x2082602c169080e 0xc6618c8325157a 0x170255ec6190b81))))) (q (q (q (q (w 0x2c741884c078c26 0x15942bf4c098c2e 0x13842dc81189817 0x303e01986c6981b) (w 0x2af2608c24304f9 0xc5c56e4c13890e 0x305606680fc95bb 0x2bec41c87011055)) (q (w 0x20dc24385af180e 0x1e840bc87c51826 0x1c060c88821030a 0x1c063808b051051) (w 0x1a8c48f87f3105d 0x171417f822f0672 0x1a8e3098839106a 0x1d5441082c30e02))) (q (q (w 0x63c0c887c50f42 0x20dc0a68179030a 0x2143c241859826 0x20ba042c0310d8e) (w 0x24ec2ee47018a9a 0x20d4204822f0e02 0xac421e88290b5e 0x1b5401085a90eaa)) (q (w 0x20e42e2865500b2 0x121c40e8c070206 0x207407e8103010a 0x22ac07e4085890e) (w 0x1a8c2e0493b890e 0x121c02c875502b2 0x1a8e2a68b8a82b3 0x3143e281590205)))) (q (q (q (w 0xaf440f893b01fa 0x209c24380850502 0x2160c28c13106e 0x5662c985971315) (w 0x2160428b451041 0x165438389a30861 0x16b40ac85e30a4a 0x6161258c0e82b3)) (q (w 0x1702218c487180d 0x186c2e045e38c2a 0x20da4c5c8371277 0x178c30688210cca) (w 0x20bc41a85b91072 0x1bcc48c8a6b089a 0x103c24c85030dda 0x110426b846b080e))) (q (q (w 0x17044138755087a 0x20ac02c80210f8a 0x40c60a88ab018a 0x27c2607c0fd0142) (w 0x16c42e2870108d6 0x20dc41a882b1556 0x186c203841b0932 0x17043aa843d0882)) (q (w 0x40c02c8021104e 0x10ea380c5e31072 0x107c5d74c17975a 0xa0441087010d8e) (w 0x3f40188c0f103e 0x1c06042882d0206 0x102c2ef89210a11 0x20d42d885c5058e)))))))) (q (q (q (q (q (q (q (w 0x20e43d08755106e 0x178c0c1818d0c36 0xcc07f4921829a 0x306e4558c1984fa) (w 0x24843d084ab106d 0x208460ec1830c36 0x1b1c60d881f0502 0x2ebc2d4841f0b82)) (q (w 0x306e3808085105a 0x259c07f818512c5 0x2084140881f1156 0x135c55587c50bc6) (w 0x6162218085105a 0x116c06580c10d8d 0x13340c2882b0836 0x178c41041859836))) (q (q (w 0x207c26d82811072 0x116c06380cd0f8a 0x1334042882d0836 0x3fc2d48a0c9837) (w 0xa0440f80c512ce 0x135c2f187c51042 0x20b460d882b1556 0x1a8a60dc185010a)) (q (w 0x1132351c5b5057a 0x20e42dc8b670b2a 0x20d435188370c1a 0x244448f89191266) (w 0x141c41086ef0dda 0x3143e285c11242 0x307e050846b029a 0x209414081771041)))) (q (q (q (w 0x3fc4178c1f103e 0xd9c0108499104e 0x214416843d0876 0x110c60d81850e02) (w 0x16e43068838983f 0x2464351844d106e 0x1bbc3768911123e 0x20d423584050a16)) (q (w 0x209c07f882f0142 0x1e82351c3670042 0x153415d88370986 0x101c1178be70d4a) (w 0x209c3aa883508d6 0x3fc13d805905ea 0x1a8c22084990b52 0x2fea610c40f0b82))) (q (q (w 0x20d430688370a9a 0x11342c685b91072 0x1bbc376891f1232 0x16d4416846b0a0e) (w 0x308e4af844c97f7 0x2fec4134c258a0e 0x110424c8c210142 0x103c2e088210d46)) (q (w 0x207c417882d029a 0x1c0404288210502 0x307460f8c1b030a 0x1c04042882d0b82) (w 0x33440f46a39836 0x8441080ff0502 0x106c24c843d1242 0x1a8c4158b25177a))))) (q (q (q (q (w 0x21441681851836 0x2f2c03c41858e02 0xebc03282110d47 0x13e45858199065e) (w 0x92413f86010276 0x19a41c580410076 0x26a201dc45d08b6 0x106c01d4041838a)) (q (w 0x20ac066845a8077 0x2a8a1c5c4cd09ae 0x1d02380c4db0b8a 0xb1c48485c513e6) (w 0x165451649f38956 0x25a42db8399058e 0x2a8e25285070dde 0x20ac26b8a610f89))) (q (q (w 0x103c1c54bfb982a 0x5dc3d087c50732 0x20aa5fdcbfb0306 0x184456e4c039806) (w 0x306e3088a9895bb 0x1d5460ec0590205 0x22ac06287c502b6 0x534455c0fd029a)) (q (w 0x11942dc8c24983f 0x3344158aab0822 0x2fea610c8390142 0x3f4377892112d2) (w 0x20d4418882307fe 0x129461088390b82 0x24825fdcc1f0bc6 0x20ac60a845b099a)))) (q (q (q (w 0x9ec2d48bfb08ca 0x307c25285c11842 0xa5c348898b0bc6 0x20a4042882d01ca) (w 0x24861998269030a 0x16dc516825716d9 0x1d525fdc5c5094a 0x1e845fd8ab902b6)) (q (w 0x1f9441989d10e02 0xc4c17a81851052 0xc543e284db061a 0x214416893b106e) (w 0x305649083171072 0x61441488ab17f5 0xc543e284db05ea 0x214416893b106e))) (q (q (w 0x30541a183171072 0x21441689d11242 0x129c5b648ab830a 0x2a2a490c7a10132) (w 0x261c214808f0946 0xe0c4b4882f06da 0x142c55486ef0702 0x16dc41888230fc6)) (q (w 0x26ca4c3c4650822 0x16dc4c3809b06de 0x26ce2028834930f 0xe043614987930e) (w 0x10a41cf84a30936 0x25a44ed882f06da 0x101c28586ef0de2 0x18a402181810eaa)))))) (q (q (q (q (q (w 0x26c07e80ff0f42 0x20c441187e30132 0xe7e20884710b6e 0x11c4545ca49085d) (w 0x26cc2854b6d8822 0x2db44b486ef17f7 0x28405a80b1073e 0xe7e23885b7130e)) (q (w 0x29024c3c47117f5 0x29062db84a5057a 0x20e417f890f1515 0x290441b85c10c1a) (w 0x247c4b484710b6e 0x261c37689330dde 0x1c8441c4a4182ba 0x170441a860d045e))) (q (q (w 0x18d652486348e43 0x1d543908837094a 0x95c07e87a10302 0x1bbc3508a410132) (w 0x20ac06689870df2 0x20a42db8471073e 0x214416815d030a 0x17921cfc8ab1042)) (q (w 0x1bbc48f872194a2 0xe7c41348ab8a0e 0x3344d4845c873f 0x33438e845e930f) (w 0x133426b838b1056 0xe2e042882d073e 0x2b941cfc13b01f9 0x14d422f845d0b52)))) (q (q (q (w 0xe7c22d471d818a 0x31438e89a904fe 0x1c760b880fc873f 0x16dc0a681711241) (w 0x2a7420388269243 0x5c40ba87a10eaa 0xe7c4158a61029a 0x214416838b0f8a)) (q (w 0x2aaa1c5c1851052 0x9ac2fc439f8bc6 0x16f448c8933089a 0x177c12b842c84d7) (w 0x9ac12bc72f0d9a 0x10442db84a50b8a 0x20e44c58a4188ca 0xa04410839f0bc6))) (q (q (w 0x6144148085105a 0xe7e1c5881f1056 0x884528c40b0b09 0x20cc57c83530eaa) (w 0x2d6459d4a8b8fca 0x31c07e4b5985c6 0x2db25fdc18316db 0x24743e28c1582ee)) (q (w 0xb1c2ef872f1266 0x171441484a50b6e 0x20dc2e086151072 0x2fec3e24c1f9276) (w 0x209c4e884051426 0x307c3d08829094a 0x170430a8839106a 0x20841cf893b106e))))) (q (q (q (q (w 0x6141c5881f0502 0x24520c2c085105a 0xc436a86c7048e 0x60c4d882df01fa) (w 0xe7e1b688268717 0x133426b845b1055 0x102c5e4882697f7 0x16a44e88bfb106a)) (q (w 0x10c3c287c50eaa 0x3fc0a681710302 0x2074042882d01fa 0x2fee414882f030a) (w 0x307e01886d50d8d 0x149c104855103a5 0x197c488826f026a 0x142c37c86ef0d12))) (q (q (w 0x1cfc2c985cd0d4a 0x136c4e882f90b76 0x1d54117840b029a 0x40c0b881810f8a) (w 0x183441a8839183e 0x6b411d82470b82 0xbb440f826704c2 0x20c43f188371342)) (q (w 0x20741c588210226 0x4d605088290b66 0x74e117840b14e1 0x1a2625288350a9a) (w 0x1e1402c82470d8d 0x307e0c081030062 0xe2c410816d0d11 0x2074414813513a2)))) (q (q (q (w 0x20bc5fd8c1f0eaa 0x61440e8085105a 0x30c02c86c6826b 0x5d407e8103017a) (w 0x5d406181008717 0x26cc286468980ae 0x20e4202873e97f7 0x16442ca860d106a)) (q (w 0x25a45ed8429106e 0x27441b68bfb0dde 0x2f6e41485b3104e 0x20bc0b384a717fa) (w 0x61440e81350f42 0x2fee4148085105a 0x1bbc4b4839f0851 0x104423284d70a0e))) (q (q (w 0x59c2538bfb1056 0x4d43d0882f0b66 0x2fee4148085105a 0x1d545fd838b0f89) (w 0x160c536850c97f7 0x20a42d9882e983f 0x309e2d487849843 0x11741bf8a73104d)) (q (w 0x3fc41787850b52 0xe7c4174c29818e 0x30a441584110852 0x102c28686ef12d2) (w 0x20a4253883513a2 0x1e84042882d02ce 0x2fec0c2881d026a 0x2f6c417439f9842))))))) (q (q (q (q (q (w 0x20741cf87c50b82 0x59c41484a7030a 0x4d43d08085105a 0x1f141c58754873f) (w 0x20da5edc15302ca 0x2fee15882e1143a 0x19c45dc856912c1 0x177c2ed82c90aa6)) (q (w 0xffc377891f16f6 0x264a5bdc5c5094e 0x16ec48f881f17f6 0x1f8c1ff8b7b0dde) (w 0x16bc25388311046 0x178c41c8bdb106a 0x262c410882913a2 0xa6434786910d1a))) (q (q (w 0x4d43d0839f1042 0x2074042882d01ca 0x12646124135830a 0x12fc2784299881e) (w 0x99c2d4843d0876 0x61440e813504c2 0xffe01381b8873f 0x10ec22085a904c6)) (q (w 0xe7c175c5e705d6 0x61440e81350b82 0x13c64538834873f 0x2da41c58755104e) (w 0x20bc3c281b901fe 0x29ec20d82b1106e 0x229e40e85a904c6 0xed4037840d00f1)))) (q (q (q (w 0xbcc26581d503e6 0x31c09182450332 0x9407f810304c6 0xdec0028021004e) (w 0x262e21d843d0796 0x1d524e8c9bf0bc9 0xdec412838b09e2 0xf2c417898b104e)) (q (w 0xac4453843d0876 0x20dc0c2881d010a 0xe2e09a8821073e 0x10f421d80271759) (w 0x98413385a909e3 0x207409a838b114f 0x24e403c438b830a 0x2b9413c81990072))) (q (q (w 0xf241e981dd0f0a 0x132c17989130756 0x10f4220841d0246 0x9844168c0f07fe) (w 0xe2c1218a7b04c6 0x61440e8135010a 0xc4363438b873e 0xd1c07e86550206)) (q (w 0xe7e2d4841f04c2 0x98c49cca7b0371 0x2eb601881029317 0xd1c1334bb981fa) (w 0x2f6e01080270206 0x10f421d83cb06f6 0x207409a838b073e 0x16546124135830a))))) (q (w 0x4d609a85c0830b 0x1f121c5ca1f0bc9 0x20ac55584d70c76 0x287e17387a0873f) (w 0xf7c2b485cd1305 0x24cc22485fb0bf2 0xc0f9232 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1703885830509216145507382959587332),(5,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(28,113260906135695),(29,23477868027129555896144761539579971186864231080068),(32,116010758881415),(39,1843241),(59,62871226912866931670392968),(63,309519165702428382436367343652),(66,15100747816),(67,14093884498192089227295),(69,982950083301382103002163232772),(79,3791284592382776944835789979695616435442204676),(81,119988322814686348131360772),(85,1603420013594550339),(93,118476722705714804257079302),(112,96716463925156081685487645),(131,17613853160286055090968586459025743899),(136,34156139297190099395354641),(140,160630060596891669320068071977207424327702),(148,1148518522240098457),(154,14496768040),(155,62871189992352237745176712),(160,77379886400857008009109649),(167,1482915),(172,7707625167042179892444456842395668),(194,2495028564418346339810553052266518),(218,579414276103825852920654717061),(219,12081004709),(220,11544076420),(221,12080947332),(223,1324087980348203014),(227,100067236438150),(233,279807093454708266963164200977),(253,1351821),(258,86441664311034065799340054),(259,1603345246199783460),(267,12819161239),(271,71937838568131166416920721),(276,105556404936721),(282,8633945523490613641361),(294,837769598330101906),(299,8356662278590827116985832690040885),(306,116011094679693),(309,1022576860345925812277427716151),(313,15101255873),(314,633902377326338801278846779552),(324,12886392857),(332,4482934968770488364536959594659862),(335,517249969260287540654578205189242106429468),(339,66498963579883554308505740),(340,9335106449725394895010),(342,633896029395852146353091379345),(343,130869466744369514490789896),(357,126035128889805808591347748),(359,1148557007630377119),(363,8633927506343123763357),(365,9335106447525364908189),(372,38388006850642804537008153),(373,9482765983353985802421),(385,115457101795695840444506143),(392,9408893426020367302818),(396,860283746765938728),(400,9408893424920318804130),(401,633902377769191254640641196191),(406,5172633490890096134476556827738270),(426,80273342496835),(431,887298196832829572),(432,896305396087570564),(433,950348591616016516),(434,124804368744580),(443,11953940561512800755716),(445,13691822212),(446,14228693124),(450,1468216364308684806),(451,1468220762757849094),(453,2535588435190149223542019976560672),(455,117661570228358),(456,9445872513896586551469),(460,102763306749625409194074141),(463,64684283672949290246594600),(464,38388006855147505353941023),(468,15053020595190753755202),(470,923326993851793540),(473,932334193106534532),(476,986377388634980484),(478,129202415255684),(482,126034501605920164077404172),(486,15906414724),(487,8117526774614171320477),(493,38388006895679902000398389),(494,871608923153180823623779778592),(498,115465033918149040544538639),(499,124825649582289029129879566),(507,633902378470221580884208165026),(511,13221855397),(513,106389641527147773028835360),(522,2150145892881844370974053398265860),(530,77078356106882335282438306),(533,12544200349672429617172),(536,17114603673),(537,2352999702199755993894608833871892),(549,12617996333166656798742),(552,12618009843414641926169),(555,14966907031),(582,126941712488478997090025498),(600,77380661366775035649687714),(604,954842291477291049),(616,119688342092277903713206338),(629,1153061708312854707),(632,118761551708325),(647,103367511432038389325045782),(649,100617260752959),(656,224307083763778),(663,9445602261084432236694),(686,13429734148748914294828),(687,13429788193594314162220),(688,2515288693821595319438654726225964),(689,15906472108),(694,1648379043718479918),(695,1648386740299874350),(699,140200014921903),(704,9445881521096176885938),(717,128150748948012475185659933),(718,129359564235807841105625138),(746,1144052860663316666),(753,17114529985),(765,1720444884026638398),(766,106115154485405),(767,42706621913894438075605797736637579396),(785,14351864145614343290884),(786,8633891475896837357725),(787,14499438098204019703812),(788,14647012050793696116740),(789,20771540421460900840649393269991833620),(790,14352044302795457003554),(791,14942159955973048942596),(792,15089733908562725355524),(793,1032477055597727607579004805188),(794,8458074324794811277952038543523880),(795,8670969597883472068692),(796,309519165702405864438230491172),(797,1148518522441425049),(798,1855545176266244144),(799,124826092412252981700476978),(800,3318029),(802,3318031),(803,3547409),(805,3252501),(806,115457101777677044089806879),(807,869281050014171272),(809,100617260753055),(810,7969808689242353901701),(811,846776247694794925),(812,3318043),(813,3547421),(814,1076464776828567727),(815,3547423),(816,3350817),(818,111225787599526599590420497),(820,109413689344135),(821,3547433),(822,14499618255385133416482),(823,307042983687519092713074475052),(824,14610298719827390726178),(825,14499618272979467206722),(826,14905446625006743552034),(827,15089914065743839068194),(829,11252991316006586122306),(830,8389501000),(831,7969961829223414251673),(832,2535551290943898797158613677056029),(833,3547445),(836,972864940955279495),(838,3252537),(840,3350841),(841,1711436585663029340),(842,9445881522749269713084),(843,3350845),(847,80273342496803),(848,3547457),(849,554658800159247563837660037256),(850,1967626490880917485956264448360480),(851,15975173135897138167840),(852,3252549),(853,3252551),(855,218259769811010),(859,1148524020133937318),(860,9445872482560035274912),(861,3514697),(863,14942340130748496445506),(864,124826092304153396034289690),(865,14610298737421724516418),(866,129661795582611912733114394),(867,80273342496808),(868,126035018231867610875183154),(869,80273342496868),(871,855784546460950663),(872,2535603292888878115704199061323844),(874,103366240837765),(876,9445881522744773197999),(878,100617462079638),(880,138546787295301),(882,80273342496840),(883,729663412976517192),(884,954843394345042004),(885,864771401797632064),(890,3514721),(891,1134987379439861884),(893,1143994578694602878),(894,80273342496880),(896,38388006895680449608409117),(897,3449189),(898,104465887019183),(901,314472436869243447634991497248),(903,963850593599782998),(909,77077655090075137136148625),(910,972864941223780502),(912,114852565071881287271677992),(913,819735405523927094),(914,684627416702812184),(915,1008886589873487968),(916,9371810781190369296534),(917,810728206269186100),(918,657604719426961424),(920,999917878961954966),(921,1053946778691666070),(926,77077654900917355112841366),(927,314473646569853334957396074527),(932,2393611563733162676467502080507924),(937,7084373967159050666048),(943,107598678076771386821877801),(962,12148162697),(981,7268841412844082880644),(993,711649014467035166),(999,689133764974657566),(1014,7121280982050014674960),(1017,14020088513050473963580),(1042,65289890352962715876794501),(1056,9445872513899875238061),(1069,1153060609606779084),(1081,9445872506751908733125),(1093,9408974522699564359836),(1095,77077654900915705845399702),(1097,633902378470167539338148495518),(1099,540425225560827177691266369660657860788228),(1101,139646433140805),(1103,810733703222796349),(1105,8117540287060575830148),(1107,118761551528117),(1109,20771540443746541963065898890791551008),(1154,314474552157368362210888507414),(1155,104465887043734),(1156,14093884498194169839678),(1157,14093884498192558907423),(1158,103367511432038939215175702),(1159,1720444882952806462),(1160,3416421),(1161,9298023809293577765020),(1162,106115020243101),(1163,9408812373322977894598),(1164,3383639),(1165,2810185),(1166,14093884498192760234015),(1167,3416445),(1168,219168265807023731121990781709251120635944),(1169,13023964333070359560284),(1170,2535603292888878138225496202870816),(1171,309521885785522518650746675232),(1172,1153061708313116883),(1173,9445872506202152960213),(1174,1153061709319864540),(1175,8633913995544510185634),(1176,9408812373322977501337),(1177,3383679),(1178,3137917),(1179,314474553190408551085539557407),(1180,99517749043332),(1181,16980312257),(1182,309521886338996907253506474064),(1183,71334740609271974425264152),(1184,140204713017564),(1185,8707854093673433104436),(1186,141304223498304),(1187,141295566454848),(1188,8633945526239057166495),(1189,119307279958088),(1190,119302649348120),(1191,119303454654488),(1192,1148557007965921468),(1193,14093884498192089202719),(1194,76775423486547194581106838),(1195,141304357945408),(1196,141295700901952),(1197,633896029395829624506663829661),(1198,1148557007965921461),(1199,2892119),(1200,2576168112700718175857000131002400),(1201,1148518521434792086),(1202,13134604253568883523620),(1203,1148518522240098454),(1204,3416405),(1205,2892117),(1206,1967626492090101650069814245589012),(1207,2393564522011669832017055712854048),(1208,79169669439529),(1209,3449173),(1210,14093884494345342271571),(1211,9445872513898734166197),(1212,1153061709319864508),(1213,684626311486185496),(1214,13134635787013820284964),(1215,9445602264932722991264),(1216,15200554017583478210592),(1217,2150158270771006118241827568320546),(1218,9445881489758954447001),(1219,7969961822626344386713),(1220,120960776331477),(1221,12148162692),(1222,9445872513898734067869),(1223,633901773306272447823716139170),(1224,1139529467276443805),(1225,12617965749),(1226,1053947328648847525),(1227,2793781),(1228,119307279974472),(1229,2924885),(1230,2353009607533459006359851300585492),(1231,12581116358017210253344),(1232,139100503318685),(1233,3514709),(1234,725165861937872960),(1235,14093884494344268505150),(1236,116010759012502),(1237,1153060609606516829),(1238,7748727257969557929808502066757654),(1239,12148162621),(1240,972883632921452680),(1241,53331750363176),(1242,968374536138596406),(1243,1148524020133961878),(1244,2353026939600850953859710535106596),(1245,70729281741949205642272930),(1246,9445872482559699689625),(1247,3121509),(1248,106389051217826614903808017),(1249,1873559574641508400),(1250,1135023662652203097),(1251,954862083559333940),(1252,2576175541550174941234547688718396),(1253,954863183070961718),(1254,954846690396545048),(1255,1157541660923166784),(1256,13171538282360964087868),(1257,9371954918370892693659),(1258,170155806733202973194740017329525317861384),(1259,3449175),(1260,314474553079768617940953825316),(1261,3449161),(1262,240188780772721987431166410760),(1263,240188176162202194881391362056),(1264,240188780625112002195978715144),(1265,1153061709319880926),(1266,5608458756888971116553),(1267,102762089264516543423946777),(1268,118211795779737),(1269,9335106447525834768546),(1270,9335106444227299885218),(1271,15827743316089602965536),(1272,2535603292888878138225496202870864),(1273,2576175540341175249067532026814493),(1274,13023964333070359429180),(1275,2535603292888472287334577115463712),(1276,12618144956902162473030),(1277,83567246237720),(1278,13134635787014290317348),(1279,12282405028),(1280,972895727079120979),(1281,103367843486943064869191750),(1282,12581075819022487420936),(1283,107598678045244540162842665),(1284,13023973340269748404286),(1285,6752319063033396625460),(1286,972894631594369157),(1287,8633900484744554209430),(1288,14130642861308592717904),(1289,314474552489432276835339001887),(1290,3514711),(1291,14094442980832451674206),(1292,77380661294719090073796767),(1293,102762273731957281459183645),(1294,14020097521899197399100),(1295,1139516821280718876),(1296,105558821085248),(1297,12581116359116990382112),(1298,309521886043754414385807376404),(1299,7969952822022615801989),(1300,106389641527147772021833753),(1301,102762974726248130534875156),(1302,2535603292888472296343975930331168),(1303,314466089824209518745889587232),(1304,1148555905367113890),(1305,1153061709118161063),(1306,3547417),(1307,77379886400854259230040221),(1308,106389641527148872540094481),(1309,841834289289484093616735010889),(1310,810733700538114069),(1311,3121493),(1312,314474552489441283485173473333),(1313,98961751318580),(1314,12654903335411828588624),(1315,100061262946358),(1316,46734143692840),(1317,129204898652212),(1318,106691983639995675218427924),(1319,98964436000820),(1320,13577312604388260708369),(1321,8389500968),(1322,99136086609457797950652424),(1323,99136086609449551411879961),(1324,240188176162202194881257144328),(1325,819754092590432281),(1326,99136086609457797950652484),(1327,1148555359906676799),(1328,972878135564689561),(1329,13134635787014290317380),(1330,8633945525140149616802),(1331,106390084249006641569767456),(1332,1032498818955705305665744052292),(1333,3481969),(1334,3023201),(1335,1589832798117167152),(1336,279807093454708266964170965024),(1337,279804977834523939713378205728),(1338,99135643847065983477424198),(1339,2924873),(1340,105557948440601),(1341,12148162733),(1342,3481929),(1343,99438428704291852191825940),(1344,79172421296209),(1345,8117414157133615865989),(1346,139646432895001),(1347,554659404806624820135881441416),(1348,864776896871931929),(1349,61149680734372422624240411110284206120),(1350,7674552683927042113669),(1351,841834289141892124979080306756),(1352,13134536697924198768681),(1353,106115020128413),(1354,77379886400860856299806865),(1355,102763306749625409193877524),(1356,1153061709319880894),(1357,1153060604975915181),(1358,29319661241973535297241117),(1359,999917878962200726),(1360,9335106443127318438022),(1361,309514329740854972839673200669),(1362,309521886338996906152921006128),(1363,972895731105652759),(1364,240188780625143531241661005846),(1365,1144031959606616104),(1366,309521886043794948980335935524),(1367,139646432976951),(1368,139650191573057),(1369,963875879145349161),(1370,117660629778485),(1371,116561118134325),(1372,5192876272810746995954826945470609),(1373,62870046267194771252543621),(1374,16980386008),(1375,21103462059576420399833892246081765407),(1376,1139529467276009619),(1377,864791188308664361),(1378,76473782516628172502999228),(1379,118757524570145),(1380,15680254939590300549156),(1381,114852565098911132782731356),(1382,87971199107081),(1383,633902378470221583083633918112),(1384,633901773306150847883991318673),(1385,819754092590432297),(1386,16845865141),(1387,5152261941743162817180333897351252),(1388,314473646569925403547489656873),(1389,120960776314949),(1390,77078356106882334879662240),(1391,118761685950660),(1392,3137893),(1393,106389641527147772022104089),(1394,855784546461016217),(1395,37783433260371048564957213),(1396,7047444454062500708488),(1397,12581201935207095877700),(1398,990895284262535325),(1399,8633945520741901779106),(1400,15385147566807594008612),(1401,963859941059395735),(1402,633896029395861152452834492561),(1403,844352487379983961288950456388),(1404,633902377769060657947357741201),(1405,17181712599),(1406,99136086609457797950636040),(1407,1724940787072499760),(1408,128150490734138837296627782),(1409,841853632655977730246607011860),(1410,17181712597),(1411,15101239489),(1412,1144014372990861353),(1413,1144019871287582878),(1414,2352999700990719471290939779293209),(1415,15975096563157124284424),(1416,15906472101),(1417,963857191877664901),(1418,9408915966558156980386),(1419,9445809432165856051344),(1420,2352977417163207289273328651632648),(1421,100067638542377),(1422,1153027619627049120),(1423,633896029395865656052461863071),(1424,15906611365),(1425,968389381894357087),(1426,17181630677),(1427,1153061709319749822),(1428,12617998517),(1429,7674638256168252833801),(1430,14093884494344469831742),(1431,2352999702804366491168061698342932),(1432,102762421305909871135719444),(1433,79167588868105),(1434,869298644079460476),(1435,124826276771594133129805850),(1436,102765778613331286274080788),(1437,8633945525139679756445),(1438,1130522268155822230),(1439,70729281737444506234798225),(1440,15101264065),(1441,76776124449311196661997694),(1442,15101075609),(1443,869295345343127702),(1444,968380035039117471),(1445,1153060607593250997),(1446,3481957),(1447,968380035039142047),(1448,42540427780267194750279166962969493572),(1449,102762974748767778006278212),(1450,14131057209518754529388),(1451,99136086568917154631131144),(1452,5192928283521360843910157176144029),(1453,314474553190503138224398532656),(1454,99135164195684672134782993),(1455,9445602261084633686176),(1456,100617260548231),(1457,1143993478645424169),(1458,981897982156210240),(1459,14093884496542821785631),(1460,963870386419851397),(1461,9298023808193663434908),(1462,972895727750733977),(1463,19184980752106697886311087351585909644388511967101295580774434),(1464,812119194395164536647058792473),(1465,1144034165945630846),(1466,1148557008100139198),(1467,195720855257123),(1468,14020097521898996146236),(1469,20490943003412310788429307174529298574124978180267765657763869),(1470,279807093454708258715686141977),(1471,12544308438262711230531),(1472,1148557009039663292),(1473,114852565098911131976998957),(1474,869298644079050780),(1475,139101174423733),(1476,1720444884563615838),(1477,940942028867043206284452593724),(1478,99135496273110094796341256),(1479,1703885830509216145508482672541700),(1480,108312969494662),(1481,99135496273106795925544977),(1482,1053962173398220900),(1483,120960709206212),(1484,14094172729670101811294),(1485,972895727079120967),(1486,1603345246199783492),(1487,623989487800172861842882445468),(1488,9335106443127318479010),(1489,981902380337037398),(1490,240188780625112002195844497416),(1491,102762974726249779869425732),(1492,14056941461103860006980),(1493,1000293939048353528887267131426),(1494,972865490711142535),(1495,118761551708292),(1496,118761551708307),(1497,9372080983420290474079),(1498,2576175539736011349473519827648544),(1499,8634058129976388632782),(1500,118757994471559),(1501,21103847432788343701251629107351101465),(1502,14765711573),(1503,140204713017532),(1504,65289853518021914912768134),(1505,140204712902846),(1506,8458398707101216581152920247640132),(1507,13577366650332836921392),(1508,2048763558749443847342714987479048),(1509,123159329734855),(1510,140753260757118),(1511,12617949347),(1512,5192928278685214843594422814679202),(1513,972895731106103431),(1514,972895731106177159),(1515,9445872497953667965093),(1516,125731864331660682236395552),(1517,77681453790995008613195909),(1518,1032479775865289183980522479684),(1519,2576175539736417191355040100188240),(1520,15385107034410947723332),(1521,9445602259978007330832),(1522,106115020120092),(1523,279807093454717276362448961568),(1524,14020088509751603462235),(1525,968389929234120836),(1526,14093884498194169970782),(1527,9408979016952738914466),(1528,990910679706402856),(1529,13134644785966536564809),(1530,12544740797021346791491),(1531,107900909459610304393134148),(1532,180325813190723),(1533,940892767501369896002552299560),(1534,17181630617),(1535,1032477055007373246576449888296),(1536,19608465930102068645621777046943629334),(1537,963857188186218536),(1538,106389051217824415410757649),(1539,17114603736),(1540,631420150497895528918162882720),(1541,1657456062096048176),(1542,21103543171882767503887609989498642454),(1543,2531777676972748910353812396277695066994422363388094283810),(1544,100617462005910),(1545,16980385945),(1546,972895729965326489),(1547,972894631594860676),(1548,7969817696441138856071),(1549,1148557009173881022),(1550,972865490711093381),(1551,279807697917618074278758318112),(1553,106692057435979169445593110),(1554,2393564522011669832017055712542742),(1555,14161453193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1524031,get4 s1524031 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1524031 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc4c30d898f12b5 0xb9c0c187e51066 0x30a630d834e9843 0x308617381831842) (w 0x30a617381831851 0x19b42dc85cd0bf1 0xa5c240868b1056 0x1bb449985fb0ad2)) (q (w 0x20e426d81e70a06 0xc3418b87c503ca 0x30a417a83150626 0x1f8c4198c210932) (w 0x118c07287e51062 0x10141348333026a 0x19b6042882d104e 0x25a450d8b871039))) (q (q (w 0x1bb4499890f0dde 0x118c20281530a16 0xbd418a87c509b6 0x20a2610c3171072) (w 0x30866108c29890a 0x140c2668b271555 0x207450d89690dde 0x186c4158411170e)) (q (w 0x121441484a70902 0x118c33687a11842 0x20b44138405026a 0x1334303466d810a) (w 0x1bbc41c85030c2a 0x2b9c4b485c30b8a 0xe6620884ab0732 0x20bc0a982b11155)))) (q (q (q (w 0xe7c57287c51326 0x118c1cc881d0486 0x16bc240882b0956 0x2dea1ccc4851052) (w 0x1f1441c81530b72 0x16bc1cc8315062e 0x20a434786910d1a 0x120424282971056)) (q (w 0x39441888230fc6 0x9a4199813508c6 0x19b441b8827080a 0x1b0a14bc085105a) (w 0x2ffc3774399912e 0x10442d784a50a06 0x258c1078b3a873f 0x1f144ad834f018a))) (q (q (w 0x2aac26b8615062e 0x12144158829073e 0xa5c3d081830902 0x20cc202866d106e) (w 0x118c042882d0fca 0x83e41a8827026a 0xc7430a82751309 0x20ac26b87c502ee)) (q (w 0x1334042882d0fca 0x2aaa13ac1350902 0x21441682750902 0x19403d4275826a) (w 0x43c1d583eb000e 0x52c0a3849709ea 0xa5e119894900d6 0x16bc135872f17f5))))) (q (q (q (q (w 0x121441588290822 0x207c09a84630902 0x1e842558275041e 0x1714042882d05be) (w 0xe7a24bc2e1106e 0x20a457a8755080e 0x120424286151056 0xc4423187e51066)) (q (w 0xb7441b84971072 0x20b43f2883305c2 0x9d44138135010a 0xe7e4d9839e892f) (w 0x18541cf8acf106d 0x141227ac7e51066 0xa5c3aa840702ca 0x28405b86ef0f8a))) (q (q (w 0x26450d874912d2 0xb5417387a1094e 0x290441b82e50552 0x10442db84f51072) (w 0x121441588290b7a 0x20cc24b881d0902 0x118c042882d0fca 0x83c40f8827026a)) (q (w 0x2643a4429784ea 0x20a405b85b7094e 0x20b424084851056 0x207c09a8463010a) (w 0x60c3d08275041e 0x143a24bc1770f8a 0x12144158829016e 0x120441544f58902)))) (q (q (q (w 0x13d2346c5bd0cdb 0x12ac28286ed1232 0x125c40e82e1106e 0x1e843aa87c5080e) (w 0x5340c1818d02ee 0x118c042882d052e 0x207c3468275104e 0xd3a14bc135041e)) (q (w 0x2dc3e28177063a 0x20ac41485af1802 0x118c30a8481090a 0x56c3e244f58d1a) (w 0xd3c57c831d0eaa 0x14160a687e51066 0x16cc1b68af70851 0x20ac4148411105e))) (q (q (w 0x20dc3088481090a 0x209c09a846309ea 0xa5c13a820f103e 0x101c2a68b5a89eb) (w 0x1d5441a88370442 0x5dc0a086b906a6 0x246428780b70f8a 0x16cc1b684290d9a)) (q (w 0x1a3e20887e51066 0x20ba348c9190a1d 0x121441588290d1e 0x1a3413a84630902) (w 0x20e409a820f103e 0x20b4413829709ea 0xe7c41444f5810a 0x118c24084851056)))))) (q (q (q (q (q (w 0x1a3e30d8837073f 0x209c042882d09ea 0xf3227ac13504ea 0x16a42f7843f004e) (w 0x99c1e6c2610b46 0x1a3c4134a419052 0x129c48a87a08d1f 0x12642f68a410b46)) (q (w 0xd4c12289949483 0x60c1338261069e 0x290441b84ab0f42 0x20b441984f50d1e) (w 0xa5c09a8275010a 0x2141cf882c89eb 0xe7e09a8275104e 0x20e42e18a110bf1))) (q (q (w 0x7940fb8bbf0bd6 0x186c3f2898f0932 0x1bb4281468f9066 0x2dc522844c9423) (w 0x1264347830f0f8a 0xd4c17a8211131e 0x20dc30d89b3069e 0x20ac4148411073e)) (q (w 0x207424b8481090a 0x9d4346829709ea 0x1f94419820f103e 0x4d42318085105a) (w 0x2b341d3420f904e 0x20bc41a836d080a 0x275c4ed850f0142 0x20e42dc85f90e86)))) (q (q (q (w 0x18ca13ac5c30b9e 0x1bbc41785b306da 0xc3e4d98502852f 0x4d42318085105a) (w 0x152c24c8297104e 0x20a413a85eb0bda 0x20b424084851056 0x209c09a8463010a)) (q (w 0xa5c187439f85ea 0x17ac2f6854b0932 0x1f14572881e852f 0x9d441c82ff05f2) (w 0x20a414b85a30b9e 0x20b424084851056 0x209c09a8463010a 0x9d61cf820f1042))) (q (q (w 0x173c41c8921065d 0x85417a82970ba2 0x98413d827d103a 0xe7e1908a98861f) (w 0xa5e18785a3052d 0x20bc2d9836d1371 0x17ac2f6854b0932 0x98413385a3035a)) (q (w 0xa5c40f8281103a 0x121441588290822 0x20b413a80f70902 0x209c09a8463010a) (w 0x1c5a13ac20f1042 0x15f42d9836d0c66 0x159441a8405105e 0x17b4301854b0932))))) (q (q (q (q (w 0x2aac41485cf177e 0x13342318481090a 0x4d4042882d04ea 0x103c5914275904e) (w 0xc3e0b38a9c852f 0x125e21782590a51 0x1f1448c815d1301 0x13d605080c5089a)) (q (w 0x16cc4b48911092d 0x4d42df8274892f 0x57426b850a84eb 0x1a362d98a3a8c07) (w 0x18343e2832b0c0d 0x133455584d70b9e 0x15cc302468f8886 0x20e439f87c49243))) (q (q (w 0x13d43998327064a 0x125c40f858f0b26 0xbbc40e868f0502 0x129c3d082ed05b6) (w 0x25a4417836d0d1a 0x9d423187e51066 0x10141078821026a 0x125e042882d104e)) (q (w 0xa0440f80c50e65 0xb6c177881d0632 0x140c25387a105da 0x1f1413a87e51066) (w 0x101424b86ef0c06 0x118c1078821104e 0xc66042882d026a 0xb6c40e830f0f41)))) (q (q (q (w 0x101418c868f13d6 0x209c41687e51066 0x21413a820f1042 0x9d609a8c29106a) (w 0x4d413a84111851 0x113213ac1350cda 0x16407c430f9232 0x25a4346882e8633)) (q (w 0xcdc5e3882e892f 0x118c37787170a1a 0x20a441a8405094a 0x208413a8837090a) (w 0x2144168827041e 0x209c2318497026a 0x1294240882b0822 0x20b409a84851052))) (q (q (w 0x21613a8837010a 0x189209ac5b91211 0x141c25587a10aee 0x5ac3f2883308da) (w 0x207419982890486 0x1bbc042877b051e 0x9d624c8bf0841f 0x209a19bc47314cd)) (q (w 0x125e042877b08ee 0x33c06a8b91087d 0x2d9c22687c5081e 0x83c41c85b90b8a) (w 0x2ef436e882b0142 0x12ac3d0862513fe 0x20a424b85070932 0x1b6c3778741066e))))))) (q (q (q (q (q (q (w 0x90c0b587e51066 0xa3c40e83330512 0x1972107c0850ef6 0x16b4417421d843a) (w 0x13d632987c4866f 0x1b740508243120a 0x19b61ff843e8cbb 0x103c32e468f93fe)) (q (w 0x189453d88390d1e 0xa2412188330fca 0x2ef4415846d0666 0x207424c84ab0f42) (w 0x1976042877b051e 0x4fc09c8023024d 0x107c30580df0d8e 0x9e40e0866d0b42))) (q (q (w 0x29ec4ff865d064e 0x87424c8bbd0dba 0x1f9425587a10c4a 0xa3c40e82431066) (w 0x2143bd83330512 0xac419b8a1c827f 0xccc144824304c2 0x2143bd828f103a)) (q (w 0xa2412185771072 0x1dec147881d0666 0x4fc107891f010a 0x20bc2d687208cbb) (w 0x1f9431287a10586 0x27fa336c8330486 0x1974336468f9272 0x2074107891f027e)))) (q (q (q (w 0x1dec1998289051e 0x1d43aa413f810a 0x22ac417407180e2 0xa2412182610562) (w 0x11cc147881d0666 0x4fc41484a50b5e 0x4fe042877b02d6 0x84419c819700e1)) (q (w 0xccc17a83250436 0x47c382805d0086 0x1a8451a865b01e6 0x11cc04985070df2) (w 0x26843d0816b09fa 0x27ac36e80a10562 0x20dc419824304c2 0xccc14487e5027e))) (q (q (w 0x2143bd828f103a 0x2c942f38bbc80bb 0x47e013898a80e3 0x16e4612840f087e) (w 0x20ac2f3860d1072 0x13d20cbc26100e2 0x16e4612859516ce 0x24cc0cb83f71072)) (q (w 0x2844ff85070dda 0x1f9441989eb0dba 0x90c13080711056 0x20a4038882b08da) (w 0x4fc41b816b00ba 0xccc144824304c2 0x2143bd828f103a 0x107c32980de80bb))))) (q (q (q (q (w 0x29ec4ff83ff087e 0x1f9441989eb0dba 0xa24121826100e2 0x1dec147881d0666) (w 0x12642538829010a 0xa244d087a100ba 0x1dec147881d0666 0x17609f8837010a)) (q (w 0x4fe12186cf120d 0x90c02e80050d1d 0xa3c40e83330512 0xc3a02ec0850ef6) (w 0x142c39f86ed0b2a 0x1e40ca41978b72 0xb94173842500ca 0xebc247840d12a2))) (q (q (w 0x2c4c27b80370062 0x19609c845501be 0x84c0fb82350471 0x1f944198c1b069a) (w 0xc440fe8266832b 0x20cc1228195041f 0x279a0cac2e10fca 0x16f41cc430f86da)) (q (w 0x2e4c40f838106e2 0x1d5418b80a908a2 0x5cc0c3834d0f8a 0x29ac2c28a8b0442) (w 0x1bc4379891913b6 0x1534202850b0dda 0x208c3f18505106a 0x1274042877b1062)))) (q (q (q (w 0x1e84592882b0952 0x20a402e88210956 0x13ac35b4451894a 0x207c275c1c30ae6) (w 0x2cec188881d050a 0x20cc22882e305be 0x1e84042877b0fca 0x209c02e88210956)) (q (w 0x114602e88210c2a 0x14141a6822116f9 0x20d42a684eb1676 0x2074142881f062e) (w 0x2143bd87e51066 0x17441088270c2a 0x1534202858489eb 0x19761a688350442))) (q (q (w 0x10142c28205053d 0x29c41a85ad0a9a 0xc7418887c503ce 0x29ac2fe881f0cba) (w 0x1bbc379865f123e 0xb7c28285070df2 0x185441384f5049e 0x1dec3f287e31066)) (q (w 0x114402e8821010a 0x2c9441442058226 0x113408b882b152e 0x207c3e280a70266) (w 0x1dec17a8317063a 0x302c30240a7810a 0x1654053834d0442 0x176c2f285c30b1a)))))) (q (q (q (q (q (w 0x17441088350a9a 0x25a437c865f0b5a 0x1bb448c86ef123e 0x58c28386f314d6) (w 0x2143bd82050f42 0xac439040a788a2 0x1bbc48f85ad014e 0x1e840b185070c2a)) (q (w 0x1144042877b040a 0x28da053c05d1042 0x1e84102c2d3046a 0x58c28287c50eaa) (w 0x1f94419815702d2 0x20ba14fc0850ef6 0x118c2f140a7814e 0x1b64125806485a7))) (q (q (w 0x8642ba881f04fe 0xd4460d8b27050a 0xb842128311103a 0x1f9441982e50552) (w 0x184449d80850ef6 0x1594110857e80cb 0x10963088c1b069a 0xa1440e819504bd)) (q (w 0xc5c188881f03fa 0x1f944198835084a 0x152c30880850ef6 0x126428386f314d6) (w 0x13f40328bbf12a2 0x29c41b8611053e 0x19602e882105a6 0x2492053ca090a0d)))) (q (q (q (w 0x19441c85c514a6 0x3bc4ee4195866e 0xe6219bc36d0856 0xdc41b58381082e) (w 0x39c1d389df184a 0x276c376891901de 0xc2a1ccc5070de2 0x1b044b0820b0542)) (q (w 0x1a6c36185cb165a 0x2b41c084450c52 0x277c05780a9014a 0x24cc37c8a3501e6) (w 0xa862dc85070dda 0xa8407583950895 0x1bb448c837106d6 0xa862dc83990a0e))) (q (q (w 0x105c292854f0d85 0x309444b858b0b2e 0xe74075804b0702 0x20ac2dc82a113ba) (w 0x101419b8829164a 0x186c4178827106a 0x24644ed8195106e 0x1bb437889691222)) (q (w 0x208c3f185070dde 0x2084042877b1062 0x656032883900ba 0x122c29283c30d85) (w 0x225c1c0858b0b2e 0x2c92150c5b9089a 0x20a441b83378c36 0x9d21ccc4a30952))))) (q (q (q (q (w 0x17da13ac42708f2 0x165420a83c38ace 0x20a42d9842f0b22 0xa84415839904ea) (w 0x246449989db073a 0x11c02589691222 0x1bb437880eb01de 0x10142858ba50dde)) (q (w 0x1dec41888230fc6 0x20e402e8821010a 0x11e41a819500ca 0x225c05280ad0c61) (w 0xd32150c6c30752 0x1ccc2f8839983ee 0x1e8417a80a105ce 0x122c24f8b2d089a))) (q (q (w 0x10962dc84991066 0x159c1c083e507cd 0x207a1f2c9331232 0x122c41b826b084a) (w 0xf9415085cb093a 0x142c37689191266 0x20ac2dc8835080a 0x20c441187e3164a)) (q (w 0x17441080850ef6 0x6541df80651072 0x11c1b6882906e2 0x24641f282a084d7) (w 0x142c41586ed0b72 0x10e424e84050836 0x186c2df8837106a 0xdb41b8882904d6)))) (q (q (q (w 0x1f8c0238367077e 0x2143bd88311046 0x19441c805d1042 0x11e41781950932) (w 0x6560c3823506a5 0x8c2023c047104d 0x7ac2b385690cf6 0x29ac3f9857d0b0a)) (q (w 0x17143a08745123e 0xb7c12d881c84d7 0x149c1a586830b32 0x7ac0f489490e76) (w 0x88411881e71706 0x20cc5a68a6b0b0a 0x7a62d688210fca 0x252440e8b3f0695))) (q (q (w 0x1f9441981e7058a 0x16ec14a41eb8562 0x260c14e82b71212 0x7a439b87f303d6) (w 0x15a433986790d16 0x1d5441087e30ace 0x20c4417826b0b8a 0x9d441541e99046)) (q (w 0x9ac0f485f70b72 0x127425484a51052 0x16b4413840513e2 0x20c4411882f14a6) (w 0x1f140768169029a 0x11c0b187a102ae 0x20d4042877b092e 0x208430d88370b8a)))))))) (q (q (q (q (q (q (q (w 0x196032883900ba 0x1940f4c2051529 0x5a43aa81630f42 0x125c02381570f8a) (w 0x20cc3f280850ef6 0x2cea023c05d1042 0xc741a786090426 0x29ea02eca3702e6)) (q (w 0xa3c40e80658486 0x1dec0f5c8210512 0x8745184205810a 0x81419086090c0e) (w 0x11c26687e51066 0x2084147881d0486 0x876042877b0512 0x28c4118c5330c15))) (q (q (w 0x9e402384cd0fca 0x207414483290486 0x2143bd8821051e 0xca413c81c3040a) (w 0xa24147881d0486 0x816042877b1042 0x98437782b10c69 0x5ac25285af1452)) (q (w 0x183441b88350486 0xa244138477043a 0x1dec410828f103a 0x47c131421d810a) (w 0x20a423c841b087a 0xa3c40e8243043a 0x2143bd82891042 0x8143e284d71056)))) (q (q (q (w 0x3644aa411f808e 0x20e455584db0f8a 0xa24147881d023e 0x1dec3f288331042) (w 0x27a08fc047010a 0x14402283770b66 0x134435480a301e6 0xd2a022c47309b2)) (q (w 0x47204fc17b046a 0x24c0a4865b020a 0x2fec3d0806b0e76 0xac416f8a65067a) (w 0x28e0bd87e51066 0x6d613381b5013d 0x2ef441485af0145 0x12ac0a4810f092a))) (q (q (w 0xcf43d0806b02c6 0x1b1c0da82df14ca 0x2143bd8245048e 0x20dc0bd8aab099a) (w 0x20cc3f281410c36 0x11c41c84db0f8a 0x8c03a40a3823e 0x52c06886c7003e)) (q (w 0x299419e834500d6 0x504051826104c6 0x13343f2883302f6 0x136c3e28aab023e) (w 0x209a051c0471072 0x248c042877b1452 0x12945de8828821f 0x294c2d6810f0932))))) (q (q (q (q (w 0x20dc41a85c5105e 0x2aac41c811f0c36 0x28c3aa8169008e 0x2d2a0a4c0850ef6) (w 0x12942538837170a 0x292452c41b58932 0x209c2038051036a 0x170459284631052)) (q (w 0x28c3aa81690292 0x11c042877b1556 0x174c5e840a3823e 0x135c3e2831d0c0e) (w 0x1f944198b251056 0x81630a8149899a 0x3be52c80ef0865 0x2143bd836d1366))) (q (q (w 0x47c30a829f05a6 0x20a4413882f0b66 0x81608f8047040a 0x174601421d8146) (w 0x12ac41487a1164a 0x12644ae8837094a 0x20cc0518615043a 0x47c02384cd0fca)) (q (w 0x18540a4804680bb 0x257441b40a3823e 0x20a41028499094a 0x6d2051c11f0146) (w 0x52625288370c36 0x25a4268808b0089 0x1bbc1b78369146a 0x1442868a590df2)))) (q (q (q (w 0x1d544138169080e 0x20cc30d80458282 0x1f9441888230fc6 0x2d3c40f805d0056) (w 0x2143bd84731556 0x20e426d87c50292 0x22e08f80470146 0x208c3f188330089)) (q (w 0x17401587e51062 0x11cc5558b4f103e 0x1f140a480850ef6 0x11c051883909b6) (w 0x294c087402b823e 0x2143bd8169008b 0x28c41c85c50292 0x20d404588370b5e))) (q (q (w 0x524022410f823e 0x22c41b85af0b8a 0x28c41c811f106a 0x103c5298a24808b) (w 0x18c03a803508c2 0x11cc0b180ed0f42 0x17140a480850ef6 0xac1a0808b106e)) (q (w 0x35c0bd814b1292 0x43c3aa80691556 0x20cc08f84cd00ba 0x28c41c84db0f8a) (w 0xae02287e5008e 0x20a4022c479153d 0x136c3e280d70056 0x17405188391556)))))) (q (q (q (q (q (w 0x181a015c047099a 0x136c3e2405d8c2a 0x1a618b83151072 0x1d62d185330d6d) (w 0x22e30a86070c12 0x9fc2d4853508c1 0x136c3e280d904f6 0x1a404588391556)) (q (w 0xac40e8285103e 0x11c26680850ef6 0x2c1c416402b823e 0xba43bd40478056) (w 0x187c57d882b010a 0x207a034c02b105a 0x3cc05080af136e 0x1d54413815f00a2))) (q (q (w 0x28d403488390e36 0x16bc208842d0dae 0x20a423484af0126 0x187c57d882b008e) (w 0xb7c17087a1106e 0x1dec3f288330562 0x11e015882d010a 0xd3428882130c11)) (q (w 0x1a630b831b069e 0x22e2d186571461 0x181c188833f1639 0x1a404586171066) (w 0x11c015882d180e 0x30241a740698fca 0x20cc30b80470a22 0x22e015882d0fca)))) (q (q (q (w 0x1e84057809313a9 0xc5c0a6818b103e 0x20b430b834d06a6 0x2143bd84690056) (w 0x28c04580688147 0x20cc38d875500a2 0x1dec0238c070fca 0x1a6015882d010a)) (q (w 0x1a441b85cf1589 0x20ac60388271066 0x20b430b804715f6 0x120c41440698056) (w 0xac4168c0700d2 0xcc40bf835280d3 0x22e0ea81d91536 0x1e84028809301e5))) (q (q (w 0x5340c9818b0eaa 0xac41680850ef6 0x1b8c51a86b90147 0x25243e284e10a1e) (w 0x11c3f288330116 0x20e42dc882708c6 0x20ac057826900d2 0xac416861f15f6)) (q (w 0x1a42045c0850ef6 0x28c3e2865109c2 0x16e4015882d02fe 0x1a41d088388147) (w 0x20bc1b68b18821f 0x2c7c3e2411f8812 0xd3c0458837021e 0x1f9441980af0146))))) (q (q (q (q (w 0x118c02380850ef6 0x187c57d882b104e 0x1a441c802b105a 0x1a44c9881e80d3) (w 0x20b2023c829008e 0x11c034c02b1682 0xac582882c808f 0x1acc1d24047808e)) (q (w 0x20b430f80468117 0x2bac21740478056 0x14ac12a8b8a8147 0x1b4c4d18b4d0e72) (w 0x16dc1b6854d085e 0x10444138463012a 0x2c14414847d1056 0x20b430f8069106a))) (q (q (w 0x1dec023881d0056 0x2b42034c82f010a 0x14408f410f8326 0x20d4208810f0eaa) (w 0x118c23e88271056 0x2540348837157a 0x187c58288290b6e 0x11c40e8285103e)) (q (w 0x2143bd87e51066 0x113a023c02b105a 0x172c60740699232 0xe9c22384010bf2) (w 0x29f40f385b90746 0x1b4c0f288391266 0xbd418f83290d9a 0x241c36e87c5085e)))) (q (q (q (w 0x28405480e701d6 0x20c441187e31066 0x20ac20884630fca 0xdb42d9883515f6) (w 0x20742e08827105e 0x20b45828829051e 0x11c41082890056 0x7aa075c0850ef6)) (q (w 0x47e042877b008e 0x46441b89a10f41 0x1f140aa84e1120a 0x20e40f285b9064a) (w 0x47c4c983210546 0x118c3f2883305ea 0x20a457d882b0822 0x20b42e08827160a))) (q (q (w 0x2074144882f0056 0x1dec0238821051e 0x2a82075c0eb010a 0x9e40e1813f1066) (w 0xa3c40e824301d6 0x1dec02382891042 0x264c40e411f810a 0x11c1448821051e)) (q (w 0x5620a4c0850ef6 0x24c2578a97147e 0x52415882d70f42 0x70c08f88370a9a) (w 0x20bc1b680eb04f2 0x20a42088827106a 0x1704582882b08c6 0x20b43f2883315f6))))))) (q (q (q (q (q (q (w 0xa3c40e82430056 0x1dec02382891042 0x145c22040eb810a 0x27fc3c280771722) (w 0x1f14241817d019e 0x90c1748b671052 0x20dc30988390b8a 0xac41680eb0c32)) (q (w 0x2074144813f120e 0x1dec0238821051e 0x1de0a482b1010a 0x2074144841b1781) (w 0x11c410847d051e 0xac41680850ef6 0x47e23a830e819f 0x34c0678829095e))) (q (q (w 0x19943aa80771056 0x1cdc499897314d6 0x20d43f9872f0e6a 0x20dc30988390b8a) (w 0xac448380eb0c32 0x1f9441982d70f42 0xa2409f88270292 0x11c410828f103a)) (q (w 0xac41680850ef6 0x90c13c81c3105e 0x2084144828f103a 0x1de042877b008e) (w 0x36c22f84e90e51 0x33e121866908fa 0x1dec02381c50511 0x2d544c94149810a)))) (q (q (q (w 0x9f406a87c5010e 0x90c067882b0292 0x1714144828f103a 0x15342d686131072) (w 0x186441b8835105e 0x1dec023882101d6 0x33e015882d010a 0x20cc18f8653125d)) (q (w 0x1dc14482430fca 0x11c410828f103a 0x2ba20a4c0850ef6 0x1b1c0c480610f0a) (w 0xa8c069832f05e6 0x2c2c04389931056 0x19943aa81490f8a 0x1cdc4998a6b104e))) (q (q (w 0x207414482430e5e 0x184c41c8835051e 0x20840758619106e 0x20b4042877b008e) (w 0x33c41780770056 0xa2412189ae80ef 0x11c410828f103a 0x2552067c0850ef6)) (q (w 0x153406785dd00ee 0x20dc2e2882f0b5a 0x184c30c8839106a 0xa24147881d01d6) (w 0xac41680471042 0x1f9441980850ef6 0x11c41b6842a8057 0x1de057844e808f))))) (q (q (q (q (w 0x2dfa042c61f0a39 0x2e42067c4a50b5e 0x3ae1338261048e 0x52604984a70855) (w 0xd641ce84051141 0x22220aaca7d06ae 0xa044384159880a 0x129c0b3850682bf)) (q (w 0x25da0bec46509aa 0x54c612417f8c36 0x64e05b818989ae 0x6d620d847b1261) (w 0x7ae009800b06a9 0x2a62102c2e70be1 0x281a10ec32b0ae6 0x3ea123c35d06ae))) (q (q (w 0x17ea12ac12d003a 0xfbc22e426b8af6 0x121449d427588b6 0xa3e14388228503) (w 0x10f20a4c4730291 0x10ea14ac43b0796 0xe2448b429f973e 0xba6238888885a7)) (q (w 0x2ff2187c18301f9 0xa0c41f43318c2a 0xcfe0278822867b 0xd2e44c85ad0155) (w 0xdde240828b0f05 0xd5c1ac847114b9 0x8ac20289c2877f 0x149441188891222)))) (q (q (q (w 0x16b42a6835d06ae 0x11ac0aa8b0087cf 0x16f41ad83591112 0x2252212c4d502ab) (w 0x2a42212c425067e 0x208c44c83bf14ee 0x10ae1ae83571142 0xd641ce8a770155)) (q (w 0x11b403b443386ae 0x1de2de835b06b2 0x111620d847b1321 0x7aa223c41f0875) (w 0x13940f5c89d001e 0xd2c452445189c6 0x11ac59288908697 0x10141df8bf9111a))) (q (q (w 0x222453e833f112a 0x22344f58bc48917 0xd2c24289e30ae6 0x244426687831152) (w 0x1ad40aa80771406 0x118c1bb8bf91122 0x1fd41ac88990b82 0x21641ab835b113a)) (q (w 0x2224202848b0dbe 0x216419e833f112a 0x8ac2c140779046 0xcf6212885882ab) (w 0xd2a1bbc91b17f1 0x10965fc86b51222 0x1834444840508d6 0xcfc44a833d1152)))))) (q (q (q (q (q (w 0x175c212433d80ee 0x56619f889502b2 0x186c438828f10b1 0x56603b8159114a) (w 0x216403b861b02bd 0x18fc37f80aa851f 0x185445485bb0b8a 0x1dc42c835d06b6)) (q (w 0x22942d8815f114a 0x2ae42c823d051e 0xd2c2a685ad13a1 0x3ac15885e7114a) (w 0x12641e5837b000a 0x223420d843b087a 0x225444c888908e2 0xcf44488077067e))) (q (q (w 0x2ac41f815908c6 0x11ec4c440779142 0x225426b87cc8157 0x57e0648c1882b3) (w 0x5660c7817502b1 0x12642a589411151 0x246434685251406 0x1acc21989691222)) (q (w 0xd641df84050d6a 0x16cc1ae835706b6 0x17020c7c4651132 0x63c444423d8c1a) (w 0x22941f38870831f 0x170444c823d0c2a 0x10141bb8448851f 0x16e426a888908d6)))) (q (q (q (w 0x2234242828f1152 0x63e1ad8359031e 0x2282147c4850b81 0xb6c3d4418f831e) (w 0x129c452854b0bde 0x2fd406785250932 0x22743fa89691222 0xcf6446835d06ae)) (q (w 0xcfe2d4853508b9 0x1dc066827f04f6 0x10ac44443778902 0xefc19e86b4884b) (w 0x222433f88a10b42 0x120403b8271042a 0x226444683770b66 0x20fa19ec18f1122))) (q (q (w 0xcf413e8243084a 0x224403b80cd111a 0x27a4448433d831e 0xba419e4377831e) (w 0x20fa174c377111a 0x1cdc3f982bd12aa 0x21c42e2834b169a 0x301c30f88a91142)) (q (w 0x22743fa80cd0b82 0x304c45284871132 0xcf603b82e9112a 0x1f34062817901f9) (w 0xd2c37f8933010e 0x187c45488a110e2 0x229424385c1180e 0x1dc17488951826))))) (q (q (q (q (w 0x3fa174c33d1122 0xd44c3433d8042 0xebc27c40338066 0xa5424781ea86ef) (w 0x116c22e83ef177a 0x224444680cd0836 0x2254444846b08e2 0x11420f5c07708c6)) (q (w 0x118c20d845b052a 0xfbe03b80cd03d6 0xd521bec33d06f9 0x3341be4425838a) (w 0xfbc174846300ee 0x2234233888887df 0xd2a215c3ef1122 0x3143e6808715c2))) (q (q (w 0xfbc4488c13114a 0x22842318c071152 0x10ac582861f10e2 0x228a043c1eb00ee) (w 0x176c13e8499038a 0x2d3431f87370476 0xd2c2d6854d0dfe 0xd741ad87f51132)) (q (w 0xfbc44885b91142 0x10ac60388a90b8a 0xcf40f58c13114a 0xba42318077010e) (w 0x21c41f38894810f 0x16e445485e3180e 0x176c24c8bbd1122 0x7ae2a685ad0b1a)))) (q (q (q (w 0xdec1aa841f0529 0xf9e1748077038a 0xd6c1ac84d70891 0x10ae22d889087df) (w 0x22543e683ef0c02 0x17144548c070652 0x9fc13e823b0c7e 0x1cdc0f583e71352)) (q (w 0xd2c37f8b4d1232 0xd6c242833d051e 0x21c174807706ba 0x228444c85ad0bae) (w 0x8ee1cc897883d7 0xba419e824b0849 0x10aa1ccc48500ee 0x102c35284cd09aa))) (q (q (w 0x2c2c344875d045e 0x59c1cc827f05ea 0x20fc1aa87a90576 0x16a4121824b1322) (w 0x2254174833d010e 0x21c411e88a91826 0x1dc24288a11276 0xf9a117c1eb114a)) (q (w 0x1214174833d090a 0xcc01d81008733 0xce413586028067 0x285435086ed0e8e) (w 0x224450186e31232 0xc943e684db0066 0xd540f282bb02ce 0x92c11787a9107e))))))))) (q (q (q (q (q (q (q (q (w 0x264417a82430492 0xe644d4827f04fa 0x225445488711142 0x8f449d828f067a) (w 0x1fd41ac84851826 0xba403b835b113a 0xce0f588a5010e 0xe8c0ac80530eb9)) (q (w 0x1c1c48c86bb0896 0x16d441182470dfe 0x12144ff8103107e 0x2e4401088991112) (w 0x32405f87ab1122 0xd6401980a1019a 0xba403b83570fea 0x121c28d4033810e))) (q (q (w 0x126427f88950c26 0x16e426684291152 0xd64227844b0b0e 0x2234043835706b6) (w 0xba201dc3f90066 0x22820acc03306fa 0x121c0f5c895077e 0x2fe401d80a102b2)) (q (w 0x223404386bb1346 0x228201dc8890066 0x2254043cc130696 0xee01d8707031e) (w 0xcc446808703d5 0x1b7c53e86db1222 0xdf201dc8890076 0xec44880cd0902)))) (q (q (q (w 0xce03b803305d2 0x1ba201dc60109f1 0x231c007800b0026 0x116c1c68bea810f) (w 0x54c511415988be 0x1e9a0c7c4a71436 0x17144b041eb85da 0x26c318422f894a)) (q (w 0x4c3924247811e 0x9ae3c9800b001e 0x17a40ff82a303c9 0x168c5af41ff8bda) (w 0x129431f8a108577 0x10442dc84d50b5e 0x1fdc3ff87fb080a 0x6842318481090a))) (q (q (w 0x28b2174c5c50346 0x200a1a5c4ab0586 0x1c43ff4355957a 0x1fdc238846b0ff6) (w 0x118c55e88031326 0x1ffc60687f686af 0x2af42418afb0ff6 0x101c3fb437d8c32)) (q (w 0x1e1401180790ea2 0x1a7c0cb83f913fe 0x33406480bf0ffe 0x200c26d82930eee) (w 0x26843ce815106fa 0x20643f18357100e 0xc9c3f780a10f82 0x1b74192821b0422))))) (q (q (q (q (w 0x27b417a82430626 0x2a8210dc19b1016 0xa4c3f143578386 0x9e409f835686fb) (w 0x86e10d880b0486 0x26ea1abc40513bd 0xdf43f7880b0336 0x2bba1ccc24304c2)) (q (w 0x66c1cc82790626 0xdf43f782431016 0x204431c880686fb 0x1fec1ccc7f7094a) (w 0x6742e0828f08c6 0xdf43bb821b102a 0x16b42a68526877f 0x180c3778911100e))) (q (q (w 0x10140d1819d08d6 0x33453d873c87cf 0x1ddc121880b0336 0xf9c3fb43ef86fa) (w 0x1fbc40883ef0ffe 0x86c40a83bf0c2a 0xdf43bb863b0f82 0xefc2188802877f)) (q (w 0x1f8a1dfc37d0eee 0x121421e43e7809e 0x1e7425585da87df 0x18845a689150e6e) (w 0x16b42a685c116ee 0x200c408880705d2 0xefc40c85c507ce 0x86c40a837d0eee)))) (q (q (q (w 0x26fc2ed421b8486 0xba6403854d16ee 0x14a21bec0cd08b9 0x68c0ce83bf86da) (w 0x10964ba844c87f3 0x1faa215c5a904c5 0x304c3bb821b0516 0xa2c3f144338fc6)) (q (w 0x122e10d87eb08a3 0xd4c1a78a9b1291 0xb84405819b02ee 0x18141098ba0892b) (w 0xd3440c8a9b0b9e 0x202c0cd82f5060e 0x1fbc24a87c105c2 0x1f8c10d87eb050e))) (q (q (w 0x1fea109c48b0eee 0x28543fb850f051e 0x135c109826f0d0e 0x1fbc24a87c1016e) (w 0x16f42458777050e 0x86c3f581a1033e 0x67e3f184331006 0x1fac5fe828b0eed)) (q (w 0x67c3ff87e30436 0x1fac14387e2833f 0x186c3f782138436 0x11443bb419f833e) (w 0x86c3f5861517fa 0xba2219c2130fde 0x11462e285af094a 0x67c40a84331032)))))) (q (q (q (q (q (w 0x16b4174448b9022 0x12645de4495900e 0x122c3fd8495092f 0x205421988190b8a) (w 0x200a219c811033e 0x84c3f7843304e6 0x1214613843c8427 0xe9c1b3836d0ff6)) (q (w 0x153429387070d76 0x67402188070b5a 0x11ac0cf88150346 0x204420282130ffe) (w 0x86c3f5828b0eee 0x10ce3fb83e71006 0x1fec245c4850205 0x1d441d3818d06da))) (q (q (w 0x1c5c2c2822d039e 0x149c38389110d76 0x68c0ce85ad0a9a 0x205410987ff08d6) (w 0x1ddc4088405033e 0x200c10d87eb0516 0x201c21987f707ce 0x86c14387ea833f)) (q (w 0x67e3f1819f0fde 0x84e2e284d50bed 0x2dda10dc4a51455 0x15f21f3c8070a9a) (w 0x16c41f344338aca 0x1f9a1f3c19f0fce 0x10ea271c19f051a 0x125431f8499081e)))) (q (q (q (w 0x1fbc30a88190b8a 0xf9c3f1828d0dfe 0x16c40d181a1051e 0x1fec242819f0fce) (w 0xa443f143e79022 0x13960cf87e7092b 0xf9e1f384f58eee 0xa0c3f144ff88a2)) (q (w 0x2a8a282c19f0fce 0x200c3e0879d09ae 0x5340c881770306 0x18aa288c19f0fce) (w 0x6841638099095e 0x67c3f385b1033a 0xc5c5ac834e8a2f 0x66c2e185c51032))) (q (q (w 0x18fc12b451b9016 0x16c40d181a10a36 0x145c3ce819f0fce 0x185427f881884af) (w 0x1fac20884a504ae 0xf9c28888110a0a 0x13fe027880284af 0x13fa12bc7e304ae)) (q (w 0xf9c3f1825708ca 0x13fe03f881084af 0x118c24383991005 0xe661f3819d0b82) (w 0x204227fc19d09fd 0x200c309881913b2 0xf9c0ce846709fe 0x1f9c12b87ef057a))))) (q (q (q (q (w 0x201c3fb8399033e 0x8042b1425789ea 0x5bc285420187aa 0xe66251840282df) (w 0x1bfc3fb83f9100d 0x68c0d085c30c7e 0x6860cf87e70b6e 0x1e720d1c99b0d19)) (q (w 0x126404c85ed05ce 0x1c1c4d1868d085e 0x1f9c2db83f906da 0x10440d08807033e) (w 0x6863fb8257102a 0xf563f7828d0fc5 0x6860cf87e70342 0x1fbc1f3c4e30fc5))) (q (q (w 0x20540d0861b07f3 0x11941aa41a184ae 0x68412b881508c6 0xd5649d83f88343) (w 0x20540d087fb090a 0x12543bb41a184ae 0x6860cf87e70342 0xc5c5c084eb0551)) (q (w 0x95e405819b0c22 0x1a54201c1f70ac5 0x173c1548257069a 0xc5c275880b0336) (w 0x20642de87eb0c2a 0x200a0cdc1a10b72 0x121424387fb00fe 0x201c3fb84e50eee)))) (q (q (q (w 0x20640ce85e308c6 0x66c40a81a10b72 0xd520cdc3f91022 0x6760cd87ff08f2) (w 0x171421d849905d1 0xf9c3f785e31032 0x1f9c0ce88150b62 0x11e420d8811033e)) (q (w 0x200a0cec19b0ffe 0x187c40c881508a2 0x1fec40886150c36 0x67c3f383d5033a) (w 0x66c5fe87fe833b 0x6341a9419b833a 0x66e0cd84f4833b 0x1aba019c0330f05))) (q (q (w 0xd74290419f86ba 0x95e2dd864c8343 0x222a174c5b50ebd 0x173c34a43558b9e) (w 0xf5623b8c0486bb 0x158203fc47100fd 0x16cc31943e78a76 0x43e30e810e87f3)) (q (w 0x2e2a228c1631619 0x137c1f244958b5a 0x10962dc842487cb 0x65a26fc1631775) (w 0x107c5d8419789aa 0xd76306835c89c7 0x2dc2109c5b90425 0xc9c27544e588ea))))))) (q (q (q (q (q (q (w 0x1146239845089d7 0xf9227ac5b113e5 0x11cc26f43e587fa 0x126c25183a888e7) (w 0xbb456a898c89bf 0x27943c344ff8986 0x80409645059666 0x67c33842018be2)) (q (w 0x17dc0f7820b053a 0x1d1c34985db026a 0x1b6c50a891f0d92 0x16ec12080b3121a) (w 0x67e0cd84110b5e 0x7bc105829d0ce1 0x1a4c2ed81350bee 0x1b6c50a891f0e8e))) (q (q (w 0x188c1c180b9089e 0x9a403b86490c96 0x2eaa120c19b0b76 0x176c09a81ef053a) (w 0x285448f87470d26 0x19c2288c19b0db6 0x1cbc5c485db03de 0xc14364863f0e82)) (q (w 0x66c2dd826d053a 0x27408b86c48a2f 0x1b2434982530752 0x17e43a08747123e) (w 0x11241c081a10a2e 0x18a431786310a22 0x9a403b80b9015e 0x9060cd82410b76)))) (q (q (q (w 0x1afc24681170219 0x18b4384855d0ace 0x17dc0f7829d060a 0x196434985db026a) (w 0x275c288891f0e8e 0x90448686db142a 0x16ec1348077033e 0x119c1d084110b5e)) (q (w 0x66c1b4836f06da 0x18c40d0863e821b 0x4d41c180b304da 0x24644998449089a) (w 0x66c2dd826900ee 0x177c086842c822f 0xdbc08b872f0d9a 0x104423385af06da))) (q (q (w 0x6842a6856c821b 0x7bc2ce86770e26 0xe04136829d060a 0x17dc5c485db0bbe) (w 0x1ce4224844d026a 0x1b344d189191266 0x16bc2dd810d0852 0x4360cd841108ce)) (q (w 0xdb408bca050851 0x1b420cfc41108ce 0x16bc2c985970a46 0x10bc12384de8483) (w 0x9b60cd85b70d1a 0xc16202854d0715 0x8021d0c8eb1729 0x1f7a246c2e7097a))))) (q (q (q (q (w 0x1e5c43689030c76 0x2bc437744bd90a6 0x1492288c54d1452 0x165c2c5836b0a9e) (w 0x188c324809c8a2f 0x30407e409d8336 0x136c26b88da8a37 0x1f5426a87e08a3b)) (q (w 0x12ac3b7451d8a3a 0xc1c4d645218e9a 0x1fca291c0b709c2 0x151458a455d93fa) (w 0x8d43b045618a6e 0x15d6202840b116e 0x15ee20584071171 0xf0a2c3c60d13c5))) (q (q (w 0xa3a1e1c5950b22 0xd422f458b8c42 0x2bfc2fd459d8062 0xf042a889828c27) (w 0xf060cd85290a4e 0x41a1c2c6b10709 0x66c5b741078336 0x188e0cd86268c2f)) (q (w 0x18c220ac19b0829 0x66c31446278336 0x18ae0cd862e8c53 0x19da317c19b0ce9) (w 0x66c33846318336 0x18b60cd862c8c67 0x260a31ac19b112d 0x66c00146498336)))) (q (q (q (w 0x192e0cd8b8e8007 0xa82326c19b181d 0x66c12342a18336 0x91e24784f68337) (w 0x194623c84850f15 0x195e45f84810f11 0x232232cc28d0055 0x3fa32ec795090a)) (q (w 0x18ac3174665819a 0x20404181328cd3 0x195e32886568107 0x19b645d84070edd) (w 0x19c6437858710d9 0x184a33ac47d1579 0x10142c14677880a 0x2c00787268cf3))) (q (q (w 0xea233dc8e10026 0xe041ce467f8c4e 0x9aa345c3fb0d0f 0x306c5938571091e) (w 0x2e044ae83d10c22 0x1e4c3bc820f05c2 0x2ea107c2e11702 0x77417840bb8c46)) (q (w 0x20404e42f183aa 0x134c26786c2813b 0x188e2dc8b2c87a3 0x99a347c1af00fd) (w 0x1fc33d46918676 0xe3c23c847d118e 0x6e400281c70a6e 0x77c2a281db035a)))))) (q (q (q (q (q (w 0xec41dd83a10a8e 0x23d434888b7076e 0x17ac2e088f91326 0xcec1a085430a92) (w 0x1384054844c8d23 0xc5447e87db0b72 0x24641428869062e 0xdb447546938d9a)) (q (w 0x9ac04a8693085e 0xedc1d88487116e 0x10442db84630776 0x17ac34788f8812b) (w 0xe8447a88b71066 0xeec1db83b10a92 0x25446a46938a86 0x25634988e108fa))) (q (q (w 0xa3c13582911065 0xedc1d88095118e 0x213c19d83410776 0x2561a085c10d22) (w 0x4362e284d50219 0x23f45e6831d09ed 0x17aa19dc3bb076e 0x18121a0c5430a92)) (q (w 0x186c1a046918c2a 0x23e459a83408d27 0x14c587469583be 0x1a7e17384c88d37) (w 0x151c2a4841b0b55 0x19ec23b88b68d53 0xeec1db83b10c3e 0x1ac614588328d5f)))) (q (q (q (w 0x213c4c983450b81 0x20cc35888690522 0x1ee42558aa48d63 0xb7c2e2854d0b5a) (w 0x213c2ba86951326 0x88402782910cf6 0x1a4447e81e3101e 0x23d42a48545012a)) (q (w 0xedc1d883bb0742 0x1ac635885bf1066 0x20cc358828b10d1 0xe1631383848d63) (w 0x78c407857511e9 0xec4358826a8aeb 0x17a2358c3bb076e 0xdea35bc5430a92))) (q (q (w 0x121422081030042 0x27c424c84a5118e 0xe842d6854d0b8a 0x1b161db83b10776) (w 0x1a4c35b84850d3d 0x1b1447c893b0c36 0x2d1433d857509aa 0x23f447a8239031a)) (q (w 0x15142a481db0d22 0xeec1db83b103be 0x18da349c6b1012a 0x136c25287db018e) (w 0x15d43628aa5099a 0x16b42a685c50cf6 0x24ec0c688f9168a 0x23f447a82390742))))) (q (q (q (q (w 0x76c11086910902 0x2540ef85450a92 0xedc1dd8ba30d62 0x113204ac6930762) (w 0x13c01540b38166 0x18de1db838e8aeb 0x76c08180590471 0xa3a349c6b103be)) (q (w 0xd821a4c6b10692 0x203c07e86930182 0x2541a484630d62 0x2d1447043498c6e) (w 0x2541a488c708e2 0x2521a4c6b1116e 0x22dc1c688d508ce 0x2c1c47046378692))) (q (q (w 0x231c04a869388d6 0xe3446a88b70c6e 0x1a4c45b43498692 0x33401e81c68c6f) (w 0x235420d853708ba 0x77c2a284630c6e 0x2541a486b10a8e 0x11c430f88e08693)) (q (w 0x25423188b70b82 0x1f6a04ac349118e 0x133426b860b0652 0x262a1a4c5450a92) (w 0x76c11b46378486 0x213a04ac09503be 0x26a422d41db84ce 0x1a7e12182788d27)))) (q (q (q (w 0x126425286b711f1 0x1ade23185c08d63 0x1322367cbfd0f25 0xeec1d8828f090e) (w 0x1a341208aea8da3 0x1ac4208807f06da 0x2ff414788d5118e 0x1adc47a854d0b5a)) (q (w 0xdc41d34241916e 0x24641f289db0542 0x227429c872f0e6a 0x60c3dc46b18b72) (w 0x13544f886c50956 0x10142a685ad08d6 0x40a38dc5c5116e 0x146c60e83bd00ae))) (q (q (w 0x2ac46343bd831a 0x8b45ad8499094a 0x10ea1dec3bd0ed6 0x295a390c2610b52) (w 0x19241f283810d66 0x1c8442782c5056e 0x231c35887f30562 0x1264252849d0952)) (q (w 0x16e426a8ad913e2 0x15342d6889d0a72 0x14e602a85c5080a 0x10e2358c37f14ad) (w 0xb7c3dc472186f6 0x12945de88c68e4f 0x1c9c1a9473b8932 0x1c9e04a814d02c6)))))))) (q (q (q (q (w 0xcec434828b0d9d 0x23f43488615062e 0x15d441985450a92 0x1b4414887928677) (w 0x17a4173893b109e 0x152447c86950682 0x23aa34ac8330a86 0x1a542ba88e10482)) (q (w 0xc1425587b88483 0x1c9c4c982b105be 0xa44145884f10d2 0x1a542d682410f26) (w 0x22dc47588330d6e 0x9062ba88e111ea 0x20cc38d83bd11a9 0x22dc2ba88e1080a))) (q (q (w 0x15342d685bf0676 0x23ac120861b11f2 0x129418243bd91ea 0x1f6c15888c702ae) (w 0x90c5a789930d52 0x14e4427886911aa 0x1e4c35782910516 0x186c47c85ad077a)) (q (w 0x238419d82410b7e 0x15d447588b711ea 0x135428142419066 0xef6202846b0677) (w 0x14e62928a770739 0x90444082931065 0x13dc52f86a48d2b 0x15142a484430692)))) (q (q (q (w 0xd2627e83bb076e 0xeee46a84810cc9 0x90c15883490f0a 0x21a442789930c76) (w 0x22041158287051a 0x1e4c45b84050482 0xd2641988f50d2a 0x17a40a2812500f5)) (q (w 0x183454c858712f2 0x2542a185450a92 0x40c02c837a80f7 0x129446384850882) (w 0x1a543c983b10932 0xaf40d681da828b 0x5142f28af10562 0x15342c28717123e))) (q (w 0x1ee403d88f90b5a 0x5740b3876b0fb6 0x20cc115814d02da 0xec420682411102) (w 0x22dc20283b709fa 0x7b91ea 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,207993875794555023565875363844),(5,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(21,40),(25,548888),(28,113260906135695),(29,77681749056007523851034782),(32,116010758881415),(34,122060220833942),(35,102762421346446116274118676),(39,1843241),(46,1148555358832697534),(50,12282405037),(52,124825944703176459210506262),(56,139102651064509),(58,1148555909729362103),(59,1491011),(61,1148547104374530081),(63,37783101282034714451451940),(65,86441664369572614550757395),(66,8302034753247350628512),(67,981901280825409620),(69,15200513477489243766792),(74,1925297),(78,163423802254450953630540414980),(79,579414276066963901515499298961),(81,2353026939601072314788595049725972),(83,2576168112700238546999185020272672),(85,120960709206169),(89,846786653651262990050518294547),(93,163424406791147737239764647940),(103,12544348973408136634435),(112,96716463925156081685487645),(117,108314513285254),(119,19275773560420401101984638318273626137),(131,2150128559605231334346751075393563),(134,314474552489432276285918879799),(135,76473192180267822683013265),(136,34156139297190099395354641),(139,2352987321590326626501989864341512),(140,160630060596891669320068071977207424327702),(143,102762421323924269040902169),(148,1148518522240098457),(154,14093884498192559169598),(155,62871189992352237745176712),(159,104465887043719),(160,77379886400857008009109649),(164,12544222866020157857817),(167,1482915),(170,13577312605486631624745),(172,8191327264454925795460),(175,972878136772599943),(183,479165426800156104408773465753170221400080),(190,106390158035979087915786269),(191,1139548159443738805),(194,2495028564418346339810553052266518),(196,2393564521407059343750799619760150),(199,240188780625134525140777033757),(201,2393564521407059343750801230389277),(202,633896029395852148002358796433),(203,2576106206630961632929005114220566),(205,15089819494550180372486),(206,9445602263833278357649),(207,287232617885746262628010369032),(208,27381235811),(209,107900356057288093106585673),(218,1148536116774953113),(219,12081004709),(220,11544076420),(221,12080947332),(223,1324087980348203014),(227,100067236438150),(233,279807093454708266963164200977),(244,77379886400846562447302801),(245,9334917296341484306460),(253,1351821),(255,633901773896631326170330546338),(256,9445872497403911995549),(258,9445872506202152771741),(259,1603345246199783460),(263,9408978994412616089624),(265,14093884498193632993367),(267,12819161239),(269,841837009926003066741935742996),(270,1153061709319364767),(271,71937838568131166416920721),(276,105556404936721),(279,2576175540340953888138649257287712),(280,1148555358832672935),(282,8633945523490613641361),(285,77380661434330680401559725),(286,17114833112),(288,1925313),(291,8265145769249180598430),(294,837769598330101906),(298,544758906216522944908151144581),(299,14093884489946423025695),(306,116011094679693),(309,981897982155882520),(310,31058091870267404045425355146334599523536998932486),(313,15101255873),(314,972895731106570390),(320,139102516682905),(324,12886392857),(327,17181614233),(330,118761551708365),(331,968382781602914387),(332,4482934968770488364536959594659862),(335,76170591758970140204089500),(336,31240913386210107012432263249245265173528812134404),(339,66498963579883554308505740),(340,9335106449725394895010),(342,633896029395852146353091379345),(343,130869466744369514490789896),(349,9445863475360914858144),(357,126035128889805808591347748),(359,1148557007630377119),(361,1148536666665402575),(363,8633927506343123763357),(365,9335106447525364908189),(372,13134568224770857803817),(373,9482765983353985802421),(376,864795044384989340),(385,115457101795695840444506143),(386,20771540473458311942415104560675127328),(391,972883632921452694),(392,9408893426020367302818),(396,720660063086321797),(400,9408893424920318804130),(401,633902377769191254640641196191),(406,5172633490890096134476556827738270),(408,140202162528409),(411,139102651064513),(413,106390158035981836896362576),(414,972885831676248197),(415,972895729025867926),(416,140754468823228),(420,1148547104106020896),(421,2535603292888472296341775363342365),(426,1148555906575147164),(427,279803768724218863351327096840),(430,140204712763580),(431,887298196832829572),(432,896305396087570564),(433,950348591616016516),(434,124804368744580),(443,9371954918370355814558),(445,13691822212),(446,7969961829224420925593),(450,23576710133423741717233668),(451,1468220762757849094),(453,2535588435190149223542019976560672),(455,117661570228358),(456,9445872513896586551469),(460,106389641527145573804253216),(463,633902378470239620021729198242),(464,119860593524836),(468,15053020595190753755202),(470,923326993851793540),(473,932334193106534532),(476,986377388634980484),(477,1058446528014778454),(478,106390158108042179981795401),(479,107598678045244541303857188),(480,3969690555134197860613838579173094094444806180),(481,14093884491595489370191),(482,126034501605920164077404172),(486,9335043410325660934309),(487,8117526774614171320477),(488,119687567288493311217205314),(490,12986944728737324933137),(493,38388006895679902000398389),(494,871608923153180823623779778592),(498,124826276857160326758129737),(499,307042076661112988414421516332),(503,117112082825369),(507,633902378470221580884208165026),(508,126034501646459158531842116),(511,13221855397),(513,15906472113),(522,262468981064678267941168398340),(530,945889557857576023181557948438),(533,14161453220),(536,17114603673),(537,1657456062096048208),(546,1139528917520195737),(547,120960776315027),(549,12617996333166656798742),(552,35062427820024499074736153),(555,14966907031),(569,314471832406347149468475039769),(581,117108727029896),(582,9445872500153026609309),(586,114861087508179586625601596),(587,14430150749),(600,77380661366775035649687714),(604,954842291477291049),(606,76166975773704256911294488),(616,119688342092277903713206338),(623,123314344747336099095494722),(625,14497259667),(626,99135643833552435346219033),(629,1153061705292898479),(632,118761551708325),(634,314474553264218049226603929629),(639,1153060607123431581),(642,83572547723273),(647,103367511432038389325045782),(648,2535581005434293326926520235851801),(649,100617260752959),(651,13134590742770001485897),(653,972895727750684819),(654,1144031963700273247),(656,9297861653862831333392),(657,945889557857612048679974658079),(663,9445602261084432236694),(668,2353026939601072314785845666693188),(686,7708197100478817968404084289929252),(687,13429788193594314162220),(688,77077359820568918949675170),(689,15906472108),(694,1648379043718479918),(695,1648386740299874350),(698,225),(699,140200014921903),(701,6510223377),(704,9445881521096176885938),(707,140204713033950),(709,9372081019710147657881),(717,128150748948012475185659933),(718,999917878961578119),(746,1144052860663316666),(753,17114529985),(765,1720444884026638398),(766,106115154485405),(767,42706621913894438075605797736637579396),(769,106389051190802268360810527),(777,38387564232372776082063408),(779,2341916595716149644325083905222889360887269527234044870700),(785,14093884482799195054142),(786,8633891475896837357725),(787,1842008532686258180),(788,1787965337157812228),(789,1823994134176776196),(790,1751958533056086060),(791,1819512527466643500),(792,1842030525603495980),(793,1783483730447679532),(794,65969876167093161339265914265216925700),(795,12282404996),(796,309519165702405864438230491172),(797,1148518522441425049),(798,1855545176266244144),(799,124826092412252981700476978),(800,3318029),(802,3318031),(803,3547409),(804,262470492037476332793191841836),(805,207993875794555024665588318212),(806,309054892208587513470924364779992073607717573655773228),(807,869281050014171272),(808,119311306506264),(809,100617260753055),(810,7969808689242353901701),(811,119302783664152),(812,532533),(813,3547421),(814,119304528494616),(815,3547423),(816,3350817),(820,262463237744553761983627837444),(821,3547433),(822,1134986279256858705),(823,307042983687519092713074475052),(824,8781650078267037679670),(825,14499618272979467206722),(826,16980386007),(827,314470926191611300160465256496),(828,13577312605487772540976),(829,1008926177124515936),(830,8389501000),(831,262470492037476332790507159556),(832,2535551290943898797158613677056029),(833,3547445),(835,99135164227213718555533380),(836,972864940955279495),(837,99135496273114493245530180),(838,102762421323925919114084425),(839,309519165702428380786294431785),(840,1148555359906439358),(841,8191327264456335212694),(842,1925145),(843,3350845),(845,130868913414113694409064465),(847,104465887043750),(848,3547457),(849,554658800159247563837660037256),(850,1967626490880917485956264448360480),(851,15975173135897138167840),(853,3252551),(856,99139259521501017833545753),(859,2097241),(860,9445872482560035274912),(861,3514697),(863,14942340130748496445506),(864,124826092304153396034289690),(865,14610298737421724516418),(866,39049317940566528062111271069273489488),(867,80273342496808),(868,126035018231867610875183154),(869,80273342496868),(874,103366240837765),(876,9445881522744773197999),(878,100617462079638),(880,138546787295301),(882,80273342496840),(883,729663412976517192),(884,954843394345042004),(885,864771401797632064),(890,3514721),(891,1134987379439861884),(893,1143994578694602878),(894,80273342496880),(896,38388006895680449608409117),(897,3449189),(898,104465887019183),(901,314472436869243447634991497248),(903,963850593599782998),(910,972864941223780502),(912,8117540287063797629060),(913,819735405523927094),(914,684627416702812184),(916,9371810781190369296534),(917,810728206269186100),(918,657604719426961424),(920,999917878961954966),(921,1053946778691666070),(925,1058464118321455197),(926,77077654900917355112841366),(927,314473646569853334957396074527),(932,2393611563733162676467502080507924),(937,7084373967159050666048),(962,12148162697),(993,711649014467035166),(999,689133764974657566),(1014,7121280982050014674960),(1042,65289890352962715876794501),(1056,9445872513899875238061),(1069,1153060609606779084),(1081,9445872506751908733125),(1095,77077654900915705845399702),(1097,633902378470167539338148495518),(1101,139646433140805),(1103,810733703222796349),(1107,118761551528117),(1154,314474552157368362210888507414),(1155,104465887043734),(1156,14093884498194169839678),(1157,14093884498192558907423),(1158,103367511432038939215175702),(1159,1720444882952806462),(1160,3416421),(1161,9298023809293577765020),(1162,106115020243101),(1163,9408812373322977894598),(1164,3383639),(1166,14093884498192760234015),(1167,3416445),(1168,1153061709118161071),(1170,2535603292888878138225496202870816),(1171,309521885785522518650746675232),(1172,1153061708313116883),(1173,9445872506202152960213),(1174,1153061709319864540),(1177,3383679),(1178,3137917),(1179,314474553190408551085539557407),(1181,16980312257),(1182,309521886338996907253506474064),(1183,71334740609271974425264152),(1185,8707854093673433104436),(1186,141304223498304),(1187,141295566454848),(1188,8633945526239057166495),(1189,119307279958088),(1190,119302649348120),(1191,119303454654488),(1192,1148557007965921468),(1193,14093884498192089202719),(1194,76775423486547194581106838),(1195,141304357945408),(1196,141295700901952),(1197,633896029395829624506663829661),(1198,1148557007965921461),(1199,2892119),(1201,1148518521434792086),(1202,13134604253568883523620),(1203,1148518522240098454),(1204,3416405),(1205,2892117),(1206,1967626492090101650069814245589012),(1207,2393564522011669832017055712854048),(1208,79169669439529),(1209,3449173),(1211,9445872513898734166197),(1212,1153061709319864508),(1213,684626311486185496),(1214,13134635787013820284964),(1215,9445602264932722991264),(1218,9445881489758954447001),(1219,7969961822626344386713),(1221,12148162692),(1223,633901773306272447823716139170),(1224,1139529467276443805),(1225,12617965749),(1226,1053947328648847525),(1227,2793781),(1228,119307279974472),(1229,2924885),(1230,2353009607533459006359851300585492),(1231,12581116358017210253344),(1232,139100503318685),(1233,3514709),(1234,725165861937872960),(1235,14093884494344268505150),(1237,1153060609606516829),(1240,972883632921452680),(1242,968374536138596406),(1243,1148524020133961878),(1246,9445872482559699689625),(1248,106389051217826614903808017),(1250,1135023662652203097),(1251,954862083559333940),(1252,2576175541550174941234547688718396),(1253,954863183070961718),(1254,954846690396545048),(1255,1157541660923166784),(1257,9371954918370892693659),(1259,3449175),(1260,314474553079768617940953825316),(1261,3449161),(1262,240188780772721987431166410760),(1264,240188780625112002195978715144),(1265,1153061709319880926),(1268,118211795779737),(1269,9335106447525834768546),(1271,15827743316089602965536),(1272,2535603292888878138225496202870864),(1274,13023964333070359429180),(1275,2535603292888472287334577115463712),(1276,12618144956902162473030),(1277,83567246237720),(1279,12282405028),(1280,972895727079120979),(1281,103367843486943064869191750),(1285,6752319063033396625460),(1286,972894631594369157),(1287,8633900484744554209430),(1289,314474552489432276835339001887),(1291,14094442980832451674206),(1292,77380661294719090073796767),(1293,102762273731957281459183645),(1295,1139516821280718876),(1296,105558821085248),(1298,309521886043754414385807376404),(1299,7969952822022615801989),(1300,106389641527147772021833753),(1302,2535603292888472296343975930331168),(1303,314466089824209518745889587232),(1304,1148555905367113890),(1305,1153061709118161063),(1306,3547417),(1307,77379886400854259230040221),(1308,106389641527148872540094481),(1310,810733700538114069),(1311,3121493),(1313,98961751318580),(1315,100061262946358),(1317,129204898652212),(1318,106691983639995675218427924),(1319,98964436000820),(1320,13577312604388260708369),(1322,99136086609457797950652424),(1323,99136086609449551411879961),(1324,240188176162202194881257144328),(1325,819754092590432281),(1328,972878135564689561),(1329,13134635787014290317380),(1330,8633945525140149616802),(1332,1032498818955705305665744052292),(1333,3481969),(1334,3023201),(1335,1589832798117167152),(1336,279807093454708266964170965024),(1337,279804977834523939713378205728),(1338,99135643847065983477424198),(1340,105557948440601),(1341,12148162733),(1342,3481929),(1343,99438428704291852191825940),(1344,79172421296209),(1345,8117414157133615865989),(1346,139646432895001),(1347,554659404806624820135881441416),(1348,864776896871931929),(1350,7674552683927042113669),(1351,841834289141892124979080306756),(1353,106115020128413),(1354,77379886400860856299806865),(1356,1153061709319880894),(1357,1153060604975915181),(1358,29319661241973535297241117),(1360,9335106443127318438022),(1362,309521886338996906152921006128),(1363,972895731105652759),(1364,240188780625143531241661005846),(1366,309521886043794948980335935524),(1367,139646432976951),(1368,139650191573057),(1369,963875879145349161),(1370,117660629778485),(1371,116561118134325),(1372,5192876272810746995954826945470609),(1373,62870046267194771252543621),(1374,16980386008),(1375,21103462059576420399833892246081765407),(1376,1139529467276009619),(1377,864791188308664361),(1379,118757524570145),(1380,15680254939590300549156),(1381,114852565098911132782731356),(1385,819754092590432297),(1386,16845865141),(1387,5152261941743162817180333897351252),(1388,314473646569925403547489656873),(1389,120960776314949),(1390,77078356106882334879662240),(1391,118761685950660),(1393,106389641527147772022104089),(1394,855784546461016217),(1397,12581201935207095877700),(1398,990895284262535325),(1400,15385147566807594008612),(1401,963859941059395735),(1402,633896029395861152452834492561),(1404,633902377769060657947357741201),(1405,17181712599),(1406,99136086609457797950636040),(1409,841853632655977730246607011860),(1410,17181712597),(1411,15101239489),(1412,1144014372990861353),(1413,1144019871287582878),(1416,15906472101),(1417,963857191877664901),(1419,9445809432165856051344),(1421,100067638542377),(1424,15906611365),(1426,17181630677),(1427,1153061709319749822),(1428,12617998517),(1429,7674638256168252833801),(1430,14093884494344469831742),(1431,2352999702804366491168061698342932),(1432,102762421305909871135719444),(1434,869298644079460476),(1435,124826276771594133129805850),(1436,102765778613331286274080788),(1437,8633945525139679756445),(1438,1130522268155822230),(1441,76776124449311196661997694),(1442,15101075609),(1443,869295345343127702),(1444,968380035039117471),(1445,1153060607593250997),(1446,3481957),(1447,968380035039142047),(1448,42540427780267194750279166962969493572),(1449,102762974748767778006278212),(1451,99136086568917154631131144),(1453,314474553190503138224398532656),(1454,99135164195684672134782993),(1456,100617260548231),(1457,1143993478645424169),(1458,981897982156210240),(1460,963870386419851397),(1461,9298023808193663434908),(1462,972895727750733977),(1465,1144034165945630846),(1466,1148557008100139198),(1468,14020097521898996146236),(1472,1148557009039663292),(1474,869298644079050780),(1476,1720444884563615838),(1478,99135496273110094796341256),(1480,108312969494662),(1483,120960709206212),(1484,14094172729670101811294),(1485,972895727079120967),(1486,1603345246199783492),(1489,981902380337037398),(1490,240188780625112002195844497416),(1491,102762974726249779869425732),(1492,14056941461103860006980),(1494,972865490711142535),(1495,118761551708292),(1497,9372080983420290474079),(1498,2576175539736011349473519827648544),(1499,8634058129976388632782),(1500,118757994471559),(1502,14765711573),(1503,140204713017532),(1505,140204712902846),(1508,2048763558749443847342714987479048),(1509,123159329734855),(1511,12617949347),(1513,972895731106103431),(1514,972895731106177159),(1515,9445872497953667965093),(1516,125731864331660682236395552),(1517,77681453790995008613195909),(1518,1032479775865289183980522479684),(1519,2576175539736417191355040100188240),(1520,15385107034410947723332),(1521,9445602259978007330832),(1522,106115020120092),(1523,279807093454717276362448961568),(1524,14020088509751603462235),(1526,14093884498194169970782),(1527,9408979016952738914466),(1529,13134644785966536564809),(1531,107900909459610304393134148),(1534,17181630617),(1544,100617462005910),(1545,16980385945),(1546,972895729965326489),(1547,972894631594860676),(1549,1148557009173881022),(1550,972865490711093381),(1551,279807697917618074278758318112),(1553,106692057435979169445593110),(1554,2393564522011669832017055712542742)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1524031 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f9c12184cd0659 0x196439d85ab109e 0x23e420d81b50a9a 0x11ac11e88c711aa) (w 0x1ec1a4846308e2 0x78c0ef85450a92 0x2204419822b0a8e 0x23d445b84050482)) (q (w 0x21a203dc6950f26 0x516143828d1496 0x213a03dc07b11d5 0x1f6c0628907051a) (w 0xbd417c82ff10d2 0x1e4c41982411102 0x1a9403d88fd0d2a 0x23d445b84050456))) (q (q (w 0xa3442789930562 0x904440828710d2 0x13541dd41db9066 0x213c121878503b6) (w 0x2204143828d10d2 0x1a543c988330482 0x19220edc07b11fa 0x16aa0f1c5510a9e)) (q (w 0x231c46a841b028a 0x15240ed847108d6 0x20cc12088810a8e 0x29840e34145916e) (w 0x1514344838f0a6e 0x76e2a383b703be 0x4942d98b2b033d 0xd042f488c70932)))) (q (q (q (w 0x23540ed85bf090a 0x103404a85430a92 0x10141db84fd0762 0x1a543c988f5116e) (w 0x1f6c0b6876b029a 0x5140b387b902ba 0x2db204ac2411102 0x1a543c981258902)) (q (w 0x5140ae87db029a 0x23e20edc2411102 0x101447586c5012a 0x1a543c988f5116e) (w 0x235426a8145029a 0x11ac03d88fd03b6 0x1ee45b81db11aa 0x2562ed8a3f0d19))) (q (q (w 0x1ee03d857511c1 0xe1a0a2c49916b5 0x12845d341db8d56 0x18b438441df86da) (w 0x6c41ba85288483 0xaf602a83a68363 0xcb62e482b70bb9 0x18ba1a0c5690c65)) (q (w 0x11021a4c2fd05ee 0xdb453443758042 0xede1b689648763 0x2c9a1ddc17701c5) (w 0xb840f544a18c1e 0xb8430e8b4a83d7 0x151618e8b748a87 0x21522a3c57d11e5))))) (q (q (q (q (w 0x1cf22a4c7c712ce 0x1ec121827d034e 0x1726473824314f6 0x19fa2f4c2df15d9) (w 0x21ba1b7c36f0702 0x1e62307c7bf1342 0x83e3be8797041e 0x1ef42f4c1830bd1)) (q (w 0x18b618b827a8c3b 0xd3a332c97b0b09 0x9ea34ac5ed142e 0x792354c5c31732) (w 0x9f41868313034e 0x18fa355c07b04f6 0x15f22a0c5410a7e 0xc0a1ecc3d907be))) (q (q (w 0x172c1d443038b9a 0x18fe18a834e87bf 0xa762e6829d0bf1 0x1abe3d282e710ad) (w 0x2a641cf83170fe1 0x1fc4190439f80f6 0x18ca362c07b062e 0xdba367c2250446)) (q (w 0x2dd21b7c3690706 0x69c13c46d1862e 0xc5c30347098352 0xe0c02483a28e37) (w 0x1c9e06486f68747 0x20ec41e85cf0e35 0x215441e861110aa 0x6c1b783848e77)))) (q (q (q (w 0xc4603d831086df 0x25220f2c07b03c9 0x1ec399474780f6 0x1d4603d8a0e8e67) (w 0xb6a3aac07b146d 0x1ec16b42db80f6 0x1d7603d8a6485af 0x2a823afc07b1675)) (q (w 0x1ec4ad476b80f6 0x1e0e03d8ab88eef 0xc823c9c07b1329 0x1ec54a432180f6) (w 0xaa603d82a88f3b 0xc8a3d4c07b13d5 0x1ec4aa432380f6 0xfde03d83f68f57))) (q (q (w 0x2bd239ec07b0e79 0x1ec44747b980f6 0x2e03d800a8f83 0x2be2156c07b0559) (w 0x1ec4c747c580f6 0x8d603d82348f9b 0x4a007c07b001d 0x1ec5db401380f6)) (q (w 0x189603d86248fb7 0x2fba0a0c07b0281 0x1ec56e47e380f6 0x27e03d809e8fcf) (w 0x43a0f4c07b03d1 0x1ec0ca410f80f6 0x1ee03d81fe832b 0x1f1c41e854510a9)))))) (q (q (q (q (q (w 0xcc04080ba83ff 0x15bc11185848103 0x6443d945458afa 0x2c39541918306) (w 0x35606a827e8fd7 0x27601980b50139 0x1eca3f7c22b0b09 0x1e34424887b0bd2)) (q (w 0x1fde0ff88528fe7 0x1f2239dc73b10a5 0xc423fdc9a102e2 0xb7c3df47ff85ba) (w 0x4c00787ea9007 0x259c2d186068fd7 0x1ae2403c0c50652 0x15442c2480b97ca))) (q (q (w 0xcac5934227844e 0x5c40ba874c8657 0x1e6c0c0874e8e9b 0x1534295474d8e9a) (w 0x69c579827c8e9f 0xc9418f81e4901f 0x83e1078780863f 0x2c9c54c83f309ed)) (q (w 0x204625b8b64864b 0x604285840b0eb5 0x3c00a4815829a 0x21b240cc00b0026) (w 0xc340f247278e4e 0x20c64d087a69047 0x9e2419c857110a 0x2b544bb484f8b4e)))) (q (q (q (w 0x152c295485985c2 0x208e189882290d3 0x1b22440c2a9069d 0x7f40f241a18342) (w 0x6944ff87e88d93 0x222e53685829113 0x1e6e3cd817d0fad 0x223e3d980930f19)) (q (w 0x90c53d86ab0f55 0x135c40387c69123 0x129c5264807899a 0x244a44bc41102fa) (w 0x243244cc2610f52 0x267a44ec0b709ae 0x22a451c68d080a 0x99a045c3e50702))) (q (q (w 0xcac3d448a985da 0x298c565432b84ce 0x436252810c9157 0x228a45bc2d704cd) (w 0x21ac463c4a702ce 0x21743d2886310ae 0x53c195889291ab 0xb6613382d905c2)) (q (w 0x2efa195c5b316a1 0x14a2449c35d0ac6 0x64a470c5b317ee 0x25ac34641938b7a) (w 0x220c253817d11d7 0x89a47ac4110f76 0x1bfc488864d0e2e 0x23e64b583bc844f))))) (q (q (q (q (w 0x257c50148fd8d1a 0x16cc0514913877a 0x246e176832a8147 0x10a2491c0bd0e55) (w 0xc7402e492f95d6 0xf02498c7c700bb 0x1acc34549398b26 0xb9c41e494187ca)) (q (w 0xdb449749498f46 0x255624485c0925f 0x24c626684d71261 0x1bf2082c1050265) (w 0xe0c33f40bd817a 0x256e35a8a748cff 0xe120b6c16d03a5 0x15e451241d38ace))) (q (q (w 0x129420885c50426 0x25a449986ef0a06 0x1294208842d0d9a 0x102c286457989aa) (w 0x25ac281495f82d2 0x59454e4961885a 0x2fc06486e492cb 0x25ae53f8afc92cf)) (q (w 0x96a4baca6b0b09 0x25de2db899d0b32 0x28e24c0c42f132e 0xe0c1ce498382b6) (w 0xf9438a857c9313 0x29f44c4826c931b 0x104436d86df12d2 0xb6c2f6498986da)))) (q (q (q (w 0x13cc2b88586931f 0x15f4536850a932b 0x20462628810932f 0x20b24cfc2110f99) (w 0xaa4d4c77b1826 0x152c17449ad8506 0x7bc14e82cc935f 0x109c027848883df)) (q (w 0xb36221877b1276 0x3094309802f03a5 0x22e42bd815b12de 0x1f3415684990ec2) (w 0x217418a87f90fa2 0x8841a782f50422 0x1eb417389bd0306 0x140a0e9c4d50b72))) (q (q (w 0x23ae24c857b91d6 0x60c4358201080a 0xef2357c7a50d5e 0x66c4b484df0dde) (w 0x2624501838304da 0xdb420884051282 0x101c029819e84db 0x80415684990eda)) (q (w 0x1eec40982e70306 0x13542db86af04da 0x26404d808f03a6 0x1c2c1b746af8822) (w 0x56c2b38383022e 0x1da4309891300a6 0x80415684050932 0x104440487d911da))))))) (q (q (q (q (q (q (w 0xbd426a85b90066 0x2194173834f062a 0x1ed44de81830442 0x23c0e985b70d5e) (w 0x26b416680990136 0x20d21b7c4110066 0x74c1b7882f04da 0x26b416680330822)) (q (w 0x74e047809b0132 0x1d9c0298409033d 0x80447182ad0932 0x218c46e82e71162) (w 0x26a40c887b3100a 0x16dc04c8c1303a6 0x2cba0e9c9ad059a 0x1f343e8815b0932))) (q (q (w 0xab410883150ec2 0xb9c4de8183069e 0x14bc440436f8ff2 0x1f44050814d062a) (w 0x129c0c78749165e 0x21743fc836f0f5a 0x13542dc85b70822 0x14be0298b5686df)) (q (w 0x672203c40716b9 0x101c35487590fda 0xac42f585a30ba2 0x6bc17489770a96) (w 0x1b3449986d70d06 0x10bc3698b4d14fa 0x67605085b706da 0x129c0a68a1f0d29)))) (q (q (q (w 0x10141de850b0932 0x1bbc226819d106a 0x1b344b489191266 0x16dc208836d085e) (w 0x6761b784d50b72 0x174620888f90859 0x17c43a2854b12e9 0x10142e884990d2a)) (q (w 0x26f40c1822111da 0x13542dc87b505ce 0x129c2e888ec8d53 0x16dc1b7819d0d52) (w 0x1d9c0c682ac833b 0x29f412d82b10a5e 0x1b5c36985990d06 0xdb40d7842f133a))) (q (q (w 0x2374471880510c6 0x6744d48c131162 0xb342db841103a6 0x424360419d935a) (w 0x21f4136888283a7 0xba434b81ee86df 0xf9425384df12ee 0x17443418933169a)) (q (w 0x6bc36b86cd0da6 0x21f45108b391106 0x21ec26a887506de 0x6743c088211826) (w 0xcc2eb84110b72 0x7dc4bc419d8b6e 0xd3c3fc88bd0622 0x1eb417389bd0306))))) (q (q (q (q (w 0x2841e8890c83df 0x14ac07c86290a9e 0x2d342c780430092 0x1b4c470819f1312) (w 0x240434681af080a 0x16dc20888f11136 0x12dc2628b7307ae 0xd3c10887cd0932)) (q (w 0x239c17389bd0306 0x26c41c881b0f7e 0x304c04c81ef011e 0x68e0d182e88423) (w 0x25e44a8854b0932 0xc44490436f86da 0xb9c3cf83d18552 0x224a25bc5cf05ca))) (q (q (w 0x1e842e8c9bd03ee 0x17443da469792f2 0x12dc4bc869706de 0x17460298a54896f) (w 0x7bc20884b70421 0x1c6c42e42118132 0x2544264848f0506 0xf4234bc5cf06ba)) (q (w 0x1fe4609869705ca 0x109c41388bd0b9e 0xab234bc1ef0226 0x96c0c68b090562) (w 0x14c2cc86830ee2 0x10bc4b5899d0dae 0x23c444d8901035e 0x239c40d85b7049e)))) (q (q (q (w 0x304c34b84111072 0x10441b78b1a8d53 0xac2e7871b049e 0xd744a884c9091e) (w 0x6bc4c0436f884e 0xf42357c5b706da 0x1d1617285cf1012 0x1d1435787e507a1)) (q (w 0x44c1b782b105ca 0x173c6098411096e 0x84434b86a906df 0x8460ce8033059a) (w 0x68a166c99b05d1 0x68e43a887d1442 0x173c30283f3164d 0x152c24c81a2896f))) (q (q (w 0x20842e789790bda 0xe7c56141a38822 0x68c17782db0ae6 0x1fc441080990f4e) (w 0x2d344d789788347 0x2ce435786d30562 0x68c43a887d1442 0x6741088821110e)) (q (w 0x2f5c130419d8822 0xb840d1c85904ce 0x1222108c19d1086 0x1ae442c893b0a2a) (w 0x23f2177c7790efa 0x60c100439f8822 0xe7c24c84a70f46 0x68c424884b10a2)))))) (q (q (q (q (q (w 0xcae1b6832a8347 0x23c20d1cc130345 0x10440d188550656 0x212c1cf88508347) (w 0x215442484a71092 0x68c17382e10f46 0x110c21382ef1826 0x1ae428a8b4a8347)) (q (w 0x68c10842ef85c2 0x7f416c41a3833a 0x13243f18893091e 0x2574170897906ba) (w 0x7bc42187f90226 0x7be49d84870be6 0x16f426b80b70231 0x1fdc424884b0f46))) (q (q (w 0xbd424782670e76 0xd4c1a684c9029a 0x224c0fb81fd137a 0x175c4bc835d12a2) (w 0x7bc49d84870be6 0x1fa41e841ef884e 0x83c0f782e505c2 0x175c0d185f30b9e)) (q (w 0x129c3d341a3833a 0x21f4510839f1236 0x21ec43a88830822 0x2dc22641ef9826) (w 0x8744f187cb099a 0x246419587a90ae6 0x16f425384290d9a 0x16cc48d88570f4e)))) (q (q (q (w 0x104443e8a210fc6 0x21d4609887b0fe2 0x1e0441e81ef110e 0x5ba0cec19d0346) (w 0x189c22686ef0162 0x137c4c489690cc2 0x129c0298049009a 0xe7c4b589411672)) (q (w 0x104443e8a2104da 0x16dc2dc84d50066 0x220c41e8875080a 0x25644a2861b1042) (w 0x1d6a0b7c5d7033a 0x5340c08ba500a6 0x129c0f587a715da 0x21f4510839f0932))) (q (q (w 0x21d420284d51042 0x25644a2861b1106 0x186c3c0816f0bae 0x122449d416f833a) (w 0x3942218427033b 0xaa0d1c4fd02de 0xb5411a41ef8522 0xc540bd82ad06a2)) (q (w 0x9b638488808423 0x24c405848d1479 0x62c2a18a3c85ab 0x24ec30d82d50a2a) (w 0x15d4145886285ab 0x29f429742d98056 0x16cc21787570da6 0x212c5218851021e))))) (q (q (q (q (w 0xbba087c7e91086 0xb5408782e1179e 0x43e208861b0b82 0x170440e87e505dd) (w 0xb640ce810f0c36 0x110c21381a303de 0x5ba087c16f01ca 0x109c4aa41a383de)) (q (w 0x15d44aa42d58886 0x5bc0728443084e 0xbbe2d9887c85b3 0x21f42d984731061) (w 0x24c41943d185ea 0x1d24253883088e7 0x208414584730512 0x5bc08781a3107a))) (q (q (w 0x175c4ac84d50b72 0x43c17782d9128a 0x2841e8890685df 0x256426a828905de) (w 0x68c41e82d9128a 0x43e087816f0bae 0x25e41a781f70621 0x5be1738183137a)) (q (w 0x1edc45a809906dd 0x203443f861b02de 0xdb4051416f821e 0x104419588e88147) (w 0x7de243893a8347 0x2e7412885410dfd 0x16e4474836d0146 0x1e440b788b511f6)))) (q (q (q (w 0x14ec20885b703de 0x22d20b7c10f0a7e 0x2134170861b0346 0x43e087887f02de) (w 0x11320b7c1770c7d 0x159c49c41a38142 0xc0c2fd85f90ad2 0x25a42058bd884a3)) (q (w 0x15cc60d42d989ae 0xcae377850285df 0xaa4172831105dd 0x2c00786e485df) (w 0xc54384400f8026 0xdbe149810e8027 0x3ea1e8c5751091 0xc7c3994473818a))) (q (q (w 0x123632c810e863f 0x31418f45159086 0xf942b3863c8a7f 0x16cc581454187fa) (w 0x2a6429989628a87 0x250a2f6c329018a 0x12640e6891110d2 0x180c4518ba50dde)) (q (w 0x16cc2f687c702ba 0x20ec403884b1486 0x13f4202828712aa 0x175c2088443084e) (w 0x21543068851021e 0x1454246881d07a2 0x15441a486168bdb 0x1bbc33c87ef0ad2)))))))) (q (q (q (q (q (q (q (w 0x25a435f893314d6 0x128c24d86cd0da6 0x20fc426839f0a86 0x135411585410b72) (w 0x14fc41d4543880a 0x1aca29fc77d0fd2 0x10c1a48afd0c9a 0x14fc06280f903ce)) (q (w 0x16e441f884d1076 0x27ba29fc77d09aa 0x19e433b871f066a 0x5c429f4335880a) (w 0x13404e453f8efa 0x1f1c0ae8197174a 0x126c3d186bf0a7e 0xe7c2a184a70946))) (q (q (w 0xa1c149884b1486 0x213420884d5080a 0x21441158541107e 0x123440e83d1021e) (w 0x1fba04ec5150bda 0xd6c20a448d94d6 0x1456235868a882b 0xe1205dc0330175)) (q (w 0x16cc0d8438586b2 0x77e2d981de8363 0x1d3a29fc1a9101d 0x16b456545438b5a) (w 0x185e26d89828bdb 0x65a31ec14f0ea1 0x16cc0cf419782ba 0x148e2dc8522833f)))) (q (q (q (w 0x78a31fc465112d 0x53c3d541e38a76 0x19862d9899c8c9b 0x22a345c14f1131) (w 0x11ac489408b87fa 0x1aa640a89a48d2f 0xf02150c46f0541 0x130c1e643c1840e)) (q (w 0x2c121e6c2ed04ce 0x16b418246198c32 0x1aa60c186a8860b 0x1abe48088130fc5) (w 0x1b5c3f086a101c1 0x9e4217865305ea 0x2d0c44d85b30f52 0x90c478881b0f7e))) (q (q (w 0x22243f140e18562 0x264c357822b01c2 0x1f8a070c9a1049e 0x104407088390fca) (w 0x21ba070c09d021e 0x224a217c10f050e 0xbb44548bbf03fa 0x1abe143885c83fb)) (q (w 0x1ae6306804f05a9 0x1b5e19988d510c9 0x1b5a39dc36d1661 0x10c40fec1fd050e) (w 0x10bc08784110d72 0x38604e80e10056 0x18fc217c9a10ee5 0x18fa35cc78f0b66))))) (q (q (q (q (w 0x268445987ad0b66 0x2af4458463f821e 0x38431f836f129e 0xa4c3bf463f813a) (w 0x1d160c081028daf 0xac087863f0d5d 0x1abe47a88e28c7f 0x1e323a4c0c50c99)) (q (w 0x12641cf46b98d72 0xbb43fd886515da 0x23b2176c86b10c6 0x78c05146af8d5e) (w 0x17e42b485930b96 0x1cec36689330bf6 0x1ae635c877e8147 0x1a9453882bf07cd))) (q (q (w 0x15040b384a70e16 0x237447687b5080a 0x291c1b683691342 0xf9e08785b90bae) (w 0x28c0d688a90d5d 0xe042c985cd0cc2 0x246449984490bf2 0xccc208873b0d9a)) (q (w 0x25b2051c10f0b72 0x10143da8167094e 0x219446e88ed1342 0x28e08783e70146) (w 0x138443187490fad 0x23521f3c5f309aa 0x1134050890705da 0x104439d86cd1232)))) (q (q (q (w 0x15d414385b90666 0x198608782ff05ea 0x21943ec824315c9 0xf9c17a82ff0cc2) (w 0xa1c2ba836f0d72 0x1aba330c10f0666 0x28c115886b1342 0xccc35c83e70cc2)) (q (w 0xa1c2ba836f0066 0x38431f802b021e 0x100c1a940a3813a 0x119c45840e18bd6) (w 0x2af41f3c46506df 0xe12051c0a308c6 0x2ca436443858ace 0x1b641fb825f12f2))) (q (q (w 0xa4c3d043f78486 0x100e4d0810f0126 0x16e426a84a71849 0x104420187990ee6) (w 0x5ac3b944039342 0x223c201863f82ce 0xccc14444038142 0x27ec0874661821e)) (q (w 0x11943c646af8efe 0x1984357446988d2 0x100c326466188d2 0x11a408783331342) (w 0x28c234809d0cc2 0x183c46388f08147 0x100e13488bd1202 0x180c3d684050f75)))))) (q (q (q (q (q (w 0x2464376817d0f36 0x147420185b9089a 0x2844d084110886 0x43c199864d018a) (w 0xbfc08c88dc82fb 0x1f5c2dc815109c2 0x5f445888e70f66 0x268432680a1018a)) (q (w 0x28c087809d0666 0xf9c558810e8233 0x1cfc113897c82a3 0x126c25181ad05fe) (w 0xe7c20288a905da 0x291c43585b311aa 0x104442e886710ca 0x16e419980e50066))) (q (q (w 0x5f61f3810f09aa 0xf9c0be8287021d 0x218a0a8c1510056 0x544416817d850e) (w 0xf9c087809d0232 0xfdc0fe40a38146 0x1834232810f0822 0x28c232809d029e)) (q (w 0x16407d41198056 0x20b40be810e81f7 0x27408c88050fc6 0x15d408c836f0146) (w 0x1eb404c8842813b 0x28e06189228133 0x196401582930ef9 0x43e445850a8187)))) (q (q (q (w 0x7fa08cc317096d 0x54626684d509ae 0x5a43e382110ead 0x834033417d82ae) (w 0x1d5c11680730cf2 0x1f1c31482110c86 0x29ac07980a9014a 0x1bcc1b88a350c8e)) (q (w 0x2e941c183810df2 0x20fc23689e10a16 0x5f420280550fd2 0x20f40a8861b1086) (w 0x214442587e91076 0x2122052c0c30522 0x2940f788450c32 0x1e62052c02b013a))) (q (q (w 0x3ce26684d50da2 0x1d2c17381650ee5 0x1de418a8211069e 0xb9c1564151829a) (w 0x54c0ad87730e96 0x1de40a681510eea 0x19c322866282a3 0xb410483e1037e)) (q (w 0x25ec03985d103a2 0x1dd4108874b0a0a 0x5443ca84050ef2 0x130c102402d8efe) (w 0x78c20b8b3680cf 0x16e42b48303020e 0x9ac1eb81190f32 0xcc24c84b3097e))))) (q (q (q (q (w 0x153c2a889330f22 0x1e242a580670ee6 0x127c08e417d813a 0xac4181810703c6) (w 0x17c42dc83e50ad2 0x19c3b9817d127e 0x16142a585510a9e 0x1e4401985d7021e)) (q (w 0x1be432d809d0f12 0x1bcc53586ed1266 0x10143c080f30a16 0xad4320862e82fb) (w 0x41c08d811d00be 0xcc24c84c30ee6 0xbbc4a8405f8f22 0x18ac0588634820f))) (q (q (w 0x16e4181862f0c66 0xdac02f81070f32 0x2e941c1838106e2 0x88c112822d13c2) (w 0x276c016817d039e 0x196c32389191266 0x1be437686f10cd6 0x6bc07981510a16)) (q (w 0x118c3c684050f1e 0x170430c87870f2a 0x1e443c487810c36 0x1df43bd877f0ef2) (w 0x30c04e80a50066 0x173c420892c80bf 0x6a40d3827c814b 0x12cc25f826a81e7)))) (q (q (q (w 0x3cc18f41198232 0x52c1f5807c8237 0x267c1a9406d80da 0xafc317411d869e) (w 0x145c361417d8566 0x6fe2268635082e 0x7f648c84d507ca 0x14fa0ffc3c706f5)) (q (w 0x213c29b40138026 0x243c1bf856505ea 0x24cc226844b084a 0xa1402f420d9232) (w 0x844145881c8423 0x18643c4421180be 0x1df4141877a844f 0x17e108805f057f))) (q (q (w 0x24aa108c4c3131d 0x130c4c8844110e6 0xe941b5867e85db 0x6457e431f874e) (w 0xe0c20c80030036 0x20fc2dc8aa9089a 0x1bc44ed86ed1232 0xe26a84050a16)) (q (w 0x192c40e801b0579 0x1bc44ed8003015a 0x135441f84050a16 0x186c173811c8007) (w 0xc0a6816b107a 0x1fa43d184c31086 0x27442286191092 0x16e40fe884a8007))))))) (q (q (q (q (q (q (w 0x2444073883f109a 0x101428586ef0dda 0xc0b1809109aa 0x27442286191092) (w 0x7bc02f88511086 0x211430c884908da 0x842001c09d03de 0x13da00cc5cf043a)) (q (w 0x1faa056c3ab075e 0x15944cb40e7897e 0x152c1918a99099a 0x175c4a180a500f6) (w 0x101442a85cf0fd2 0x39e25980e6814b 0x21443d18163014a 0x1fa44ca821d0032))) (q (q (w 0x6642a860d1086 0x1fa408380c31079 0xe542a783c4814b 0x454084831f0d86) (w 0xbd431481331096 0x1e8c19280890122 0x29424c84c30966 0x1bbc378865f13b6)) (q (w 0x142c1c183810df2 0x213422184051552 0x21543068843107e 0x1f1c26b81570152) (w 0x2124001846d0032 0x17c04e88450c32 0xe0f7885103de 0x16142c185570681)))) (q (q (q (w 0x6636186cf0802 0x22631480b50c69 0x1992048c4190165 0x19c34a854b030e) (w 0x19e3ca84c305ce 0x105c2e5849f03a5 0x25c04680890032 0xb403383030ee6)) (q (w 0x24cc1f289db14d6 0x1bcc33586471232 0x142c37c86ed0de2 0x30c3c0861b02a2) (w 0xcc13482590ef6 0x13542dc87910efa 0x18643c684050f32 0x1e5402f809d0f12))) (q (q (w 0x26b43bf402d8006 0xc3be802d00bf 0x1e1a016c0030f0e 0x18643c6802d08d6) (w 0xb604e80030f12 0x1de43088119020d 0x23632c878080cf 0x1e243be805f00ce)) (q (w 0xe016809d0006 0x940108473054d 0x17e4118732805b 0x52a033c5a904f1) (w 0x1ac036814713a6 0x1b60f7808c80d7 0x99c2d18b110bd5 0x2365a584bf04c2))))) (q (q (q (q (w 0xd9c174409785c2 0x2ce266844a814b 0x2d61ac835b0891 0x8da083c1eb1291) (w 0x103c0d1411583e6 0x4ce0e282788233 0x2220a3c0c51121 0x4b2044c6350162)) (q (w 0x2bf2058c3cf04ca 0x19220a5c04d06e2 0x15b20d1c223044a 0x620e9c5f70416) (w 0x6fa0f5c3030112 0x14f42a342118702 0x844225421d8a76 0x9662b286128423))) (q (q (w 0x996015828b057d 0x42408583830175 0x172c24f86c1145e 0x1f8a084c4d5082e) (w 0xa4c3bf87990ef2 0xc085c02b050e 0x121417642bf851e 0xa176c4ff0006)) (q (w 0xa1c36b4323851e 0xd0614783258056 0x8ac3d485130d49 0x1e1c3ca8779080a) (w 0xd04121802b0526 0x1704231808d0562 0xbb4147863f09aa 0x1e3215fc2bf0646)))) (q (q (q (w 0xafc4168293051e 0x9c2f38440857f 0x18dc242826304c2 0x218c3c688490486) (w 0x20b414382930cb2 0x9464d382508647 0xbac1a0c485114d 0xc8c15f42eb890a)) (q (w 0x9e40e1876a8647 0xc940018243027e 0x78c3f7413f85ea 0x1bcc4998a6b165a) (w 0x142c2b482b30dda 0x101419a85410d4a 0x16e426a846b0456 0x1e1c3ca878f0ee6))) (q (q (w 0xac149810b0066 0xc1e6863f027e 0x5f41a483388217 0x15442a781090d7e) (w 0x29ac0a587ef03fa 0x1bcc350891113b6 0x1be437786ed0de2 0x16e401981670a16)) (q (w 0x8ac2a0840509aa 0x65c3e3413f88d6 0x1cac19e80a1018a 0x2b0422085a902be) (w 0x4fc3d184c31322 0x101423583350ad2 0x213442184d50456 0x2154428883b1096)))))) (q (q (q (q (q (w 0xac143865905d6 0x42c24280e50c1a 0x3f402c80bc8217 0x2f60ba86890206) (w 0x42e15f810b0645 0x5340a98a610f95 0x308c354417d890a 0x1bac19e802d0142)) (q (w 0x16a4207841d02be 0x130c4c88ac10882 0x74410481e2805b 0x8a402980730b0a) (w 0x1d6c0ba80fc80e7 0x8fc12d82b500e6 0x220c43880bb0102 0x2842da81af01ca))) (q (q (w 0x12418f40738f96 0x4240f580730002 0x276c535814b03fa 0x244448c893307ca) (w 0x1bcc33586830c8e 0x1be437786ed0de2 0xb43d3817d0a16 0xbac41e828310ae)) (q (w 0x21f443880e5090a 0x256426a85b910fe 0x101423588210bae 0x42c30d88751106) (w 0xbd448388568003 0x7f431180a1015e 0x244448c89330542 0x1bbc376836b06e2)))) (q (q (q (w 0x154285808b174a 0xc3c083cd1512 0x135423584050002 0x21f443f88830b72) (w 0x2564410887510e2 0x608585d70c36 0x142c050820d0dd9 0x16e426a86dd0386)) (q (w 0x1f8c04688870f52 0x58c14480970fe2 0x1e9c3c0846b080a 0xc04b88751106) (w 0xa3c00082ed0216 0xa0400140018002 0x44a2887b012e 0xe30c80018216))) (q (q (w 0xb62e683010bf1 0x14940d9836b0c91 0x15a42c981e30782 0x16d42fd8b2d0bf2) (w 0x2061b68bdc80e7 0x23647984050439 0x21204bc4810479 0xb1c51640858316)) (q (w 0x2ee2558304815f 0xf642ee858d037d 0x244448f891914d6 0x1bbc37686f31552) (w 0x1ba430184d7002e 0x31406480bf0fa6 0x16b444688c50142 0x42623584050a9a))))) (q (q (q (q (w 0x25fa085c54d0afd 0x6ac2d5417d842a 0x27442341b38352 0x27404341bf908a) (w 0x16242f240879746 0x159c2fd41eb8bc2 0xfb420641fd89b2 0x139c25042098c16)) (q (w 0x10f424884ca842b 0x16a422c421d8882 0xd841b184588453 0x12945cb86e8847f) (w 0x27442f425b8932 0xc8444842b390c2 0x22fc066890714f6 0x22b215ac2430ffa))) (q (q (w 0x232c0ae88c30212 0x1cf44e787d31192 0x1ff42f981290c1a 0x170415a85751182) (w 0x90c13082b114f6 0x80c09f88ac8213 0x18844d087a90f5e 0x20a41a388771192)) (q (w 0x2fc37486551186 0x57c08488cd1122 0x9a43fe88c504c2 0x15d4460824301ca) (w 0xc82084c5c1056a 0x4fe121827914f6 0x20a43f7854d1185 0x101428586f314d6)))) (q (q (q (w 0x273c46488cb02ba 0x57e26b85f30c1a 0x14cc53d83210961 0x4fc0af82430386) (w 0x90c3fe81290fa6 0x118c15a85751182 0x4fe08480e5129a 0x1d720afc0c50c79)) (q (w 0x65c43b88230e0a 0x29ec13088910142 0x118c15a82430ffa 0x57c3e9813f119a) (w 0x15d446088c9080a 0x4260728109129a 0xf9418180731185 0x1bbc37689111266))) (q (q (w 0x16e446484050a16 0x54c26b88c5111a 0x12e412c853680e7 0xd64648057006a) (w 0x4fe2d182711465 0x211414689cf0b81 0x16020afc8290212 0x7cc0f28a31054a)) (q (w 0xc5c2758351069e 0x1ff407b8ab7032f 0xc5c09f827e8407 0x196443b813f8c5a) (w 0x23340af85bf0406 0x1d8a0afc109108a 0x5340ad80f900b2 0x94418486328407))))))))) (q (q (q (q (q (q (q (q (w 0x246449980890606 0x142c37786ed1222 0x16e4462888d0406 0x80e00b840509aa) (w 0x5dc0b781f306a1 0x71437482030fa6 0x1ff402f81e704fe 0x1ebc01a864e84b3)) (q (w 0x1f4c10180730dd2 0x96417a8271062a 0x6bc2da85a70496 0x20a408488451186) (w 0x195c0af84d508c6 0x121c460840501ca 0x17c0f388ad1192 0x16c07c40358ffa))) (q (q (w 0x1ebc3c1818304b3 0x7143e9820300e6 0x9ec13e8b4705ea 0x7540ec81e7006a) (w 0x23240af87fd00be 0x230c0d785b5115a 0x118c4148109108a 0x121c46080e50cae)) (q (w 0x80e30b8762806b 0x8343d786ed0f06 0x9dc186831300e6 0x42442287fd05ea) (w 0x23242dc8463115a 0x57c24388c109aa 0x1f4c05080e50cae 0x80a039c035018a)))) (q (q (q (w 0x83412486ed046a 0x13542dc87fd04f2 0x1d7c56b88ca8407 0xd3c10181c304da) (w 0x3dc3e9807306a2 0x230401a80a1018a 0x118c24084870cae 0x57c2f980e50ffa)) (q (w 0x211446185b51192 0x1d7c09640358212 0x21dc01a85c080e7 0x12e45378616806b) (w 0x60c08180590ec6 0x1f4c374846b15ae 0x31406480bf117e 0x230c2a685f3019a))) (q (q (w 0x80e45688c9080a 0x12e4136c4ab16b5 0x3f4187818d0f5e 0x23042a684050406) (w 0x16fc30d861f1196 0x23240af8877006a 0x230c2da88ad1052 0x211432c8109108a)) (q (w 0x105c36140358212 0x24641f2844d0c6a 0xef44f886ed0aa6 0x42620285c50b72) (w 0x20a20afc75f069d 0x7bc4224203809e 0xd4221895484e3 0xd4149878884ef))))) (q (q (q (q (w 0x9dc4e782a59052 0x9c2101c2030be6 0x232c2d68ad70bfa 0x13f41528877033a) (w 0x1e2423784431186 0xd320cec203006a 0x13c46041f183e2 0x1faa0cec829033a)) (q (w 0x14da101c4ef09da 0x1b1a0d5c1ab034e 0x26d43914271851a 0x9de00680090022) (w 0x34004801104e1 0xa940a787e8854b 0x2400886eb054b 0x12420a42b5801a))) (q (q (w 0xbb618286ca857f 0x1b1a180c2930d8d 0x15940d5837f14ae 0x1bc449989db0bf6) (w 0x1c940ab850b0dda 0x136c17a840504ee 0x1f0c0eb86c51036 0xa943f88709062a)) (q (w 0x4400680090e46 0x1d0c4eb82108357 0x1cac2da81af04a2 0x12640a9879f0bd2) (w 0x1bfc0a583bd0a16 0x1b1c36586b30dda 0x200400985b9041a 0x136c07980a10356)))) (q (q (q (w 0x1b1418a881b0f86 0x75c391870905ea 0x69c00680090022 0x1fc4202880d0fea) (w 0x10cc29b4013854a 0x98c4d6872a81e7 0x3400481a50352 0x20419541a58022)) (q (w 0x69400941a7894a 0x69620281a68027 0x17541d784930e41 0x106c49d81b30bc6) (w 0x11ac15a86e90e1e 0x44009846308e2 0x260f0800d0012 0x2b22006c49d17d1))) (q (q (w 0x243fc40118b26 0x2402788048013 0x12ec22040098fca 0x69e23e84588027) (w 0x69a0d4c48104d5 0x6ae1b1836109ce 0x6ce2e082430bfd 0x6cc24083010e49)) (q (w 0xd8432c872b06c6 0x11c40d241b38012 0x1c8c14386c6834b 0xc040d441b38366) (w 0x241dc83b3075a 0x31c2ba84f88353 0x6cc1b1836108ba 0xecc1d6830104d6)))))) (q (q (q (q (q (w 0x6ce0d480090772 0xd8c1b081a908b1 0x19ea0d4c1b30012 0x8fc3e7847f09b6) (w 0xecc1b083b908c2 0x6ce2218363075a 0x3343e783070e45 0xd8422e41d78886)) (q (w 0x12040eb800906c6 0x1c8c14586c683af 0x75c39281c303c3 0x10f20e3c1c7041b) (w 0x1d74130427788f2 0x7bc39542a58486 0x8340e382a50603 0xeb41dc81a916ca))) (q (q (w 0x241d981d70e4a 0x75c0f78724838f 0xa2c34f8722841b 0x71c106872b0d8e) (w 0x71e0eb872505ea 0x276c36384e50d95 0x1ba4202850b0de2 0x8fc23184790dca)) (q (w 0x1f0c27c84db02ae 0xee406680d90e4a 0x13f42f980090766 0x1c945a7830083af) (w 0x1174230848109f2 0xd8c1b084fd03ae 0xecc0d48b650be6 0x75e00483ad0772)))) (q (q (q (w 0x2d940eb82730cf5 0xeb41dc83b30352 0x2ff406e41d78012 0x187c23e84e908ba) (w 0x2d941b18361034e 0xeb41dc83b30352 0x1bda06ec1d70012 0xe820d3c9091276)) (q (w 0x1bdc2e2825b0bda 0x69c3a0891f1276 0x71c0d48b6506be 0x19ec0eb87230b76) (w 0xee41d683b301ba 0x75c0f041a78012 0x69e0d384810e4a 0x98417082d10ba9))) (q (q (w 0x2d941b183650b56 0xeb41dc83b30352 0x5cc07041c78012 0x5fe30d817f0992) (w 0x1d1c09e81f50255 0x4ae0b98755069e 0x14404982af0df1 0x1cb400a816912be)) (q (w 0x12942df81410256 0x2840bf86f7098e 0xecc33d86e908c6 0x14600483b9075a) (w 0x54252816305d9 0xac417082df0dee 0x1cac0e385a300a2 0x1c9437286e9050a))))) (q (q (q (q (w 0x6cc3e1846308f2 0x133426d8461047e 0x1c8c06e867b034e 0x2d941b1836103ae) (w 0xeb41dc83b30352 0x2d9200ac5f30012 0xee41d981a90662 0x5437d8009075a)) (q (w 0x2bf4078850c80a3 0x129404086b50dde 0x24e1b68477080a 0x55c4d5847701dd) (w 0x184416782e70f86 0x114437b88190b9e 0x2d941b680930b66 0xeb41dc83b30352))) (q (q (w 0x1c9400a86fb0012 0x146365840500a2 0x3a049c6151649 0x1bec04986e900a2) (w 0xecc0d48b65002a 0x19ec00483ad0772 0xeb41dc83b30356 0x3e00a86fb0012)) (q (w 0x1b4a00ac2910e49 0x462168a250022 0x1b9a028c22d0b09 0x13c36340dd8012) (w 0xfbc0f0872481df 0x18dc004835f06c6 0x4ae2a683a081e3 0x252077c0ef0cf5)))) (q (q (q (w 0x13c33d40958b5e 0x1b2c2088095094a 0x21c37b812b0d8e 0x2e8c07886e908ce) (w 0xee41d683b3001e 0x3ba09ec0dd0012 0x1c1c4d18429094a 0xdb409e85930a4a)) (q (w 0x119c208812b0d96 0x1bdc2d780dd1746 0xeb41dc800f010e 0x3c437480090766) (w 0x1014040895a810f 0x2140f484fa81df 0x187c24384310932 0x18e440c872d04d6))) (q (q (w 0x1a0408882910cf6 0x2d941b6868f035e 0x1bdc365854d04e2 0x2e8c2088467013a) (w 0xee41d683b3001e 0x374043872b0012 0x121400a40858d8e 0x4ac4f884990872)) (q (w 0xc2da86f70b8a 0xd7c37d84d50d96 0x1ba4043872b06c6 0x2e8c23586c7010a) (w 0x15d433d8405001e 0x241dc83ad0766 0xa3c135400f81ba 0xa345b286150522))))))) (q (q (q (q (q (q (w 0x241d683b30772 0x21437480870e56 0x24ba007c00f0d8e 0x562ca85930b12) (w 0x32438740858bb6 0x247c0f540dd817e 0x4ae278826681e3 0x25a448883b70851)) (q (w 0xbac147413d8b66 0xd1c28c862082ff 0x5fc242898b0caa 0x5fe1a0825d051e) (w 0x7e40bf83ff0881 0xfba0bfc4850682 0x23320d3c485182e 0x1efa0bfc85502fe))) (q (q (w 0x256416f85110956 0x1efa0d4c901110e 0x144432984ab0c4a 0x6e448189011626) (w 0x236c473800111e2 0x1e640d68b25160a 0x224445e825d03f2 0xa4c0d440019036)) (q (w 0x23c43cc8839035a 0x2a144378001117a 0x13c47340018f32 0x1efa000c8390002) (w 0x221c0b083ff0026 0x221a009c61f0906 0x5860b581631006 0x58447380131609)))) (q (q (q (w 0x60fc87990002 0x984121828b10dd 0x5fc00087991072 0x1e62000c8cd10aa) (w 0x9c220401383de 0x5fe119875e82c3 0x22f20d4c24f0375 0x6f428486f90d36)) (q (w 0x24045b182790816 0x14745b487710686 0x5340bb818d051e 0x3fc24c85a90836) (w 0x9c0b0843d0206 0x2c1c47381a9003e 0x6a62428839035a 0x4c0d48659110d))) (q (q (w 0x134c1fd8aa88027 0x6ae20d82768353 0x6ce20d802704ed 0x646680130001) (w 0x4e1ce8b9b0a05 0x2e26084b50015 0x11720dcc48501f9 0xed426541bb8182)) (q (w 0x13545da41c78756 0xfac1e487ea83af 0xd9c21e41e1891e 0x1fbc38b89110a4a) (w 0x147c2d2854d0b5a 0x7e624c843a83eb 0x178c4f885c510a9 0x11ac0fa883d03f2))))) (q (q (q (q (w 0x16942a685ad080a 0x83600181be83eb 0x24d42f64233908e 0x20f212dc5c51216) (w 0x2c5c302425d8bc6 0x25600a809484d7 0x9c606580c10e55 0xfc01e8a6b01e5)) (q (w 0x11342a6872b0dbe 0x214c20785a5083e 0xc5d7840508d6 0x28442588511086) (w 0x282c41d85bd090a 0x1f1c138884709ae 0xf62ba88490146 0x1d5c30a816d1079))) (q (q (w 0x71c42a8a8d1252 0x115c34b83f107d2 0x141bf8531071e 0x211c235840f0932) (w 0x15342ba88491086 0xfe428884b10a6 0x28e23584d50211 0x2a34079c16d0ead)) (q (w 0x182c34883f5107a 0x15d44248537042e 0x85c0f082088213 0x71c2b885370212) (w 0x42624c85750756 0x20f409c8abb01e5 0x182c34880ad0286 0x15d44248537042e)))) (q (q (q (w 0x227c498883c81e7 0x247c48c81eb089a 0x24f438b87150b1a 0xf2407985650afa) (w 0x4243f584c107a6 0x153401f80a310aa 0xc23588530b5a 0x168420785a5083a)) (q (w 0x20fc0d5843d108e 0x5c24280a1109a 0x2144202884b007a 0x12642ba88491086) (w 0x1c5c2c98be0807f 0x15342d6857d127a 0x14dc26b81f481e7 0x182c09b82170f8e))) (q (q (w 0x1f6c2068493091e 0x10d4012802106f2 0x5c2d680a310aa 0x20fc42680a1007a) (w 0x11ac2a681110eae 0x214c0798565103a 0xfc1b384850006 0x212442184050932)) (q (w 0x42642588510aea 0x840848745038d 0x15340888757007a 0xc429881d08d6) (w 0xfc1b38485108e 0x21442ba88491086 0x2a340e341099096 0x4241c78bcb07e2)))))) (q (q (q (q (q (w 0x214c2a681110eae 0x2124423800308d6 0x212c002881d0aea 0xde41b3884310a2) (w 0x96a084c03d007e 0xaac305885509b6 0x124c42985ab049a 0x14c422b87db0966)) (q (w 0x1264425852d0712 0xa1c41e41379076 0x215412d88530502 0x133424787db122e) (w 0x20ec3e3813708b2 0x10d408480cd018e 0x121440e8499007e 0x2144425803d000e))) (q (q (w 0x125201fc5751092 0x247c0c08a830562 0x12ac36d87a31222 0x13542dc80a3089a) (w 0x11ac00b884d107e 0x1fba00bc54d0b5a 0x20f43e3860314da 0x28e305869109e6)) (q (w 0x14e4359858f00d1 0x85c29b837f073a 0x5c42a85710146 0x16b42a681110eae) (w 0xde442987eb08d6 0x169420e884706ce 0x110411985a1081e 0x101401f843b177a)))) (q (q (q (w 0xf442588511086 0x2842ba8849103a 0x121412e4017890a 0xfe0018852807b) (w 0x1a6429860d1649 0xfe034803f108d 0x214c01f8675037d 0x307c202884280d3)) (q (w 0x214442985870aca 0x1be415886a68147 0x1334101850706ba 0x214c01f81bf0146) (w 0x2074428822b05ea 0x20f419487c702ba 0x183435b80691092 0x31c3e3406990a6))) (q (q (w 0x20f40348ad28147 0x173c03d8499103a 0x1a6429860d0fd2 0x2074034832715a5) (w 0xa2c3be4069907a 0xc5c41d8bfd103a 0x1834034803f037e 0x1fa4177406990a6)) (q (w 0x1a45e1820306ba 0x1ee429803f037e 0x20f410c827f14b5 0x1bbc57188508213) (w 0x1e8c253811f12d2 0x1df422a810905b6 0x1fa45fe823d1086 0xd7454c88451096))))) (q (q (q (q (w 0x1ec41e8bc30406 0x1a410a88490c1a 0xfe429803f037e 0x1a642984430419) (w 0x133426d80a30089 0x142c1cc84d080f7 0x35c068823e8147 0x290c52c40d182b2)) (q (w 0x11dc2538851080a 0x58c40e884300aa 0x24ec41e40d78f46 0x211c40e84790526) (w 0x2114084c85300d2 0x5c3be40d781ae 0x39c5de411f81ae 0x120420d811f04ea))) (q (q (w 0x211c42980d70efa 0xafc57e40e780d2 0x231c0a5854f023f 0x159c4ed884b1486) (w 0x143460f8a710de2 0x129c42884050456 0x59c0738845138e 0x1df4240893b107a)) (q (w 0x214c42687a301ae 0x211c421803f10aa 0x1a3206bc81d00d2 0x52c4268a43023e) (w 0x11143be40e79096 0x4264228109023f 0x276c425854f01ce 0x1bbc378856712d2)))) (q (q (q (w 0x214c2868c1f14e2 0x1a4423803f10aa 0x2144202881d01ae 0x153c07341379086) (w 0x4c377896907f2 0x39e521884b080a 0x1bcc3468a010a05 0x39c35a8a7d12d2)) (q (w 0xfc42a85671096 0x101440e8069108e 0x290c00940e79086 0x1c6438f89db0dea) (w 0x31c42280e702aa 0x1df43e38481088a 0x214c09b816b02ba 0x101406b8069108e))) (q (q (w 0x2074428822b1086 0x28c1ee81da81cf 0xbe441d40a3880a 0x14043e3867708e6) (w 0x1240c080a302ba 0x14bc57e87570086 0x21144258a4314ea 0x1bd40618481088a)) (q (w 0x55438c871f13b6 0x211c429884d107e 0xfc42a80d700d2 0x20741158843080a) (w 0x2bf402483868147 0x1f1a09bc40514ea 0x5ac0ae877d024a 0x4960348847029a)))))))) (q (q (q (q (q (q (w 0x31c0b8825501a1 0xce406182b10902 0x133426d85f50f8e 0x29f435086f30a16) (w 0x4da068c7e90d7a 0x128c52186730d5a 0x212c426883f0936 0x159c09280d10212)) (q (w 0x214c07384990146 0x1a4423803f10aa 0x8ac421840501ae 0x271a01fc81d10a2) (w 0xfc051c477023e 0x210c034884701ae 0x61c100403f90a6 0x4441fc87570932))) (q (q (w 0x2642068c84b10a2 0x11a073c4790836 0x17c424c8a2901da 0x25a437980d10a96) (w 0x28c57e86b514fa 0x1df402a8113020e 0x2074428861b17fa 0xfc41e80e7108a)) (q (w 0x210c034884701ae 0x2114521884b10a6 0x1a4423885301ce 0x212a01fc3d101ae) (w 0x212a023c03f034a 0xef4377891f0bda 0xe9a034c03f0b8a 0xa8442583710096)))) (q (q (q (w 0x1bc448c83e513b6 0x1014426883f0dda 0x1a424e84a90b72 0x72c552404b807e) (w 0x1014252807f002a 0x10fa00ac54d0b5a 0x2e9403fc49906ce 0x16842e184cd13e2)) (q (w 0x65c3028609029a 0x99402a883b062e 0x54422803d0efa 0xccc3f485ad0a9a) (w 0x118c01f8405103a 0x212430a88510bc6 0x212a01ec84b0aea 0x28e42289c7002a))) (q (q (w 0xfc40e8265051e 0x185403a871a81a3 0x5342a6899680eb 0x178c23181971096) (w 0x214420286150fd2 0x1d42668565007e 0x214401e80d11076 0xf62ba88490c2a)) (q (w 0x87a03ac4cd1459 0x8d404f875f0386 0x17e42b2830b0536 0x16e42e283330426) (w 0x52c10840d1862a 0x1d0c48889d713b6 0x293c56c80d10e82 0x1fa4426883f1096))))) (q (q (q (q (w 0x1e8c23585b90b8a 0xfc42880690956 0x3a434c87c71076 0x142c339875702ae) (w 0x154025808b07aa 0x213441f877d04ca 0x12a42358405103a 0x21544288069093a)) (q (w 0xfc2ba8849007a 0x60c00b80fc8097 0x21143d1804b090a 0xfc03484a50956) (w 0xf442a85751092 0xd9c13b404b90a2 0x1cd40e587030a56 0x106c0fc85ed16b6))) (q (q (w 0x293c2d681a5108a 0x101401f85c51096 0x27c2034c8510902 0x212c52785ad092e) (w 0x1df423b8047108a 0x2074025884700d2 0xfc01e88550b8a 0x15d44248851080a)) (q (w 0x99406c883a808f 0x211c266807b008a 0x28c26d87c709aa 0xf442a8851008e) (w 0xfc2ba8849103a 0x16bc2088b2e807b 0xf44214047894a 0x12944fa8502807b)))) (q (q (q (w 0xd9c0d5404b8b5e 0x1ee112858480d3 0xab2051c5971751 0x116a068c77702fe) (w 0x106c22c40d78406 0x15343f740e788f2 0x3b620589c081d3 0x19bc2af856b0481)) (q (w 0x7f42b481e28213 0x149429481ed0212 0x44e1d583768213 0x17e208fc369151d) (w 0x138412d412583a6 0x92c069827c826f 0x215414a80d68273 0x35e20d847b002e))) (q (q (w 0xf42ba85d70b15 0x35e01f80d70be6 0xc2a082c65f0209 0x82c14e86490582) (w 0x1a742e285f917da 0x16c405741438d7e 0x10ea057c5c50956 0x59c1a541558ca2)) (q (w 0x362d6800c82d7 0x204a0b6c00f0df9 0x174c2b040098012 0x5fe0648b6082e3) (w 0x90c53d87c10c99 0x1e2404e878a830f 0x20a404e882a837f 0x74e03c81988397)))))) (q (q (q (q (w 0x2fb20a3c63b028d 0x2ff20edc1350416 0x33406e41e18c36 0x2462de809081bb) (w 0xb20f6c5b10659 0x108c0dd402d8b76 0x20623880808377 0x3ba0fac5b3077d)) (q (w 0x11c408f40ef88e2 0x5c62cf8170823f 0x11a0fcc14f1121 0xe040d4404788ca) (w 0x4f61b6813c8353 0x61a00ac4710029 0x2d4044414f829e 0x2162d980848113))) (q (q (w 0x842008c5af0021 0x2e240a140b5816a 0x61e10382508287 0x1c4c1d484dd0249) (w 0x7545b5412587be 0xd8c1be872283fb 0x17142f6420186c2 0xb7c30f834e8407)) (q (w 0x1d740f8825e8413 0x14c42b985a302e2 0x8da0b8c6090c0e 0x1f7a0eec1d903ba) (w 0x119c39d41f1968e 0x13c41b420d8822 0x2ca43c982668423 0x7c2104c20906a6)))) (w 0x1f7a054c0a10152 0x7c617a82ff15ca 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139649050722388),(1,16980287575),(4,163),(5,995412629462950021),(6,14020088505353087230043),(7,80273342496881),(8,2535568626033715987675235796418580),(9,479172075354041372051171346722657340563524),(10,37783101282034714451451945),(11,959365686945308724),(12,539068416266718458408634578121970246172713),(21,40),(22,1720444882952609847),(25,548888),(26,116560514719828),(28,113260906135695),(29,77681749056007523851034782),(30,12953485364),(31,12080611380),(32,116010758881415),(34,122060220833942),(35,37782510954693660795731988),(37,309521885637935051963451965500),(39,1843241),(40,13577312604387119800337),(46,1148555358832697503),(47,869295344940499094),(50,12282405037),(51,116011228913830),(52,14430150725),(53,345764107516461582118808967110381446242440),(54,12886147125),(56,139102651064509),(57,66498041305732462838784140),(58,4523286863500661429379999558238240),(59,1491011),(61,13577312604387119833129),(63,117112081981509),(64,126035128889805808591347785),(65,86441664369572614550757395),(66,940872212773703600152112701513),(67,815231805896556657),(68,8052963399303364421297108674666500),(69,38387564133289735922196488),(70,202317320953929),(72,12617996333166656675859),(73,140202162692289),(74,309517654545131346151762182217),(75,140204712845465),(76,810733700538499093),(78,16979255381),(79,58337681405932862709162129),(81,14056941461103859884100),(82,13134969048988199067689),(83,2576168112700238546999185020272672),(84,623980117222938104293765619735),(85,120960709206169),(86,1008928926440464542),(87,314474552489441284032781615133),(88,8117526762519073652893),(89,12618577297518587592726),(90,3969998171224803875597914686913573309043097604),(93,2535581005434293308912123336982557),(94,972864940955279472),(97,12080840769),(103,12544348973408136634435),(104,77378373722796522057474193),(106,855784545655709831),(107,968391029953863732),(110,824242854582845526),(112,77380587633849634196521120),(115,122060220833990),(116,111225787599526600060182569),(117,108314513285254),(118,106389641527148872808505361),(119,37783101282034714451451974),(120,1878069771338743868),(121,37783101322569310590861380),(125,7969714099905612619909),(130,130871938887318910103969814),(131,1139514613868953628),(132,19185005272035899837104745114390520800404414230301528539250746),(133,13577366650333441073200),(134,38388006895679902000422967),(135,279807697917627081478013059104),(136,34156139297190099395354641),(137,1144037465621373086),(138,105565801291950),(139,2352987321590326626501989864341512),(140,103370942783158321096097879),(141,100616857968790),(142,77380587498735597725696160),(143,102762974748764479068676169),(146,67798375979971741878909431214751973442),(148,1148518522240098457),(149,972894631594786997),(153,104465887019143),(154,14093884498192559169598),(155,314474553079768621790184005663),(156,118209782268051),(158,126034243351507530727104548),(159,1153061705292898454),(160,9445602259984048185489),(161,4259615217133325848005234090235629674240065566),(162,547207885371119344095528091696),(163,824258248484053145),(164,12544222866020157857817),(165,812122821652292774044606210053),(167,105565398671510),(168,633901771793472780796741034008),(170,990909030103433240),(172,8191327264454925795460),(175,77378373754328316653076637),(176,990910679572848773),(181,309521886338924840862033125405),(182,9798992004),(183,9445602263833748168857),(184,633902377326338801279115247778),(190,1153027619224346784),(191,100617260572807),(194,2495028564418346339810553052266518),(195,4259926916113732481060309410252797336306876447),(196,2393564521407059343750799619760150),(199,240188780625134525140777033757),(200,869283249036984348),(201,240188176162233725025578639389),(202,77378373745327714468077713),(203,9445881489759424233632),(205,15089819494550180372486),(206,954863732155646025),(207,30528771538038851413549064),(208,1032565307699144883961235914802),(209,2292174755704676234238832587186217),(210,37783101282034715055530057),(211,117112082473092),(212,29319698144468333557448726),(213,14430150852),(216,13134536697925339521029),(217,118211795525765),(218,1148536116774953113),(219,12081004709),(220,117108727029910),(221,972895730300821651),(223,1139528367697231896),(227,1135030266232430748),(229,139102583947304),(233,37222603098597377750967094208105644168),(235,2576175539736011340464121482543136),(237,115457101809206639326847023),(238,12886433969),(239,102763306808175503287689289),(240,139102650900633),(241,279807395833728110513388732462),(242,102266259734690),(244,9445602249538486378641),(245,1711436585126035516),(246,1711436585125765173),(247,434201),(248,623977094723809038644799873087),(250,13134536697925339783204),(251,139103321989273),(252,139650259132566),(253,1351821),(254,1135012671898640540),(255,14027366532),(256,534855082711522775972787028022),(257,14020097521898996146268),(258,9445872506202152771741),(259,1603345246199783460),(260,77379554359467530802954397),(262,12544240881519320178708),(263,5608377720134768689176),(264,16913277052),(265,14093884498193632993367),(269,841837009926003066741935742996),(270,76170591749961291077812380),(275,1139534410984095768),(276,999917878962077875),(279,2576175540340953888138649257287712),(280,1148555358832672935),(282,869296994543485073),(285,77380661434330680401559725),(286,17114833112),(291,8265145769249180598430),(299,14093884489946423025695),(300,5903647236803081060484),(306,12080840759),(309,77380661420819881519218832),(310,2576175539736601708337021558587421),(313,15101255873),(314,972895731106570390),(320,139102516682905),(324,12886392857),(327,17181614233),(330,118761551708365),(331,968382781602914387),(332,4482934968770488364536959594659862),(335,76170591758970140204089500),(336,3813588059840100953665745196412329075820142596),(338,869295345544577186),(339,66498963579883554308505740),(340,1139516821281816738),(342,77378373745326065200660625),(345,1139528367697477686),(346,1573027),(349,9445863475360914858144),(350,99135164195684672134783001),(357,126035128889805808591347748),(358,12581165902559571255337),(361,1148536666665402575),(362,1153044660110418005),(363,851279847053607069),(364,6916581478613943833437058046877713),(372,13134568224770857803817),(376,864795044384989340),(385,14093884494344268242975),(386,2535581005434293326934769056317472),(391,972883632921452694),(392,1148524020670759074),(396,720660063086321797),(399,29961965642268063782281230876102828140299580145668),(400,1148522920622260386),(405,15348127970173423124560),(411,139102651064513),(413,106390158035981836896362576),(414,972885831676248197),(415,972895729025867926),(426,1148555906575147164),(427,279803768724218863351327096840),(433,950348591616016516),(442,990910679572619397),(445,13691822212),(450,314470926228392185669124931588),(453,2535588435190149223542019976560672),(456,9445872513896586551469),(465,99135164227209869526376455),(468,15053020595190753755202),(472,1032498818955705305665744052297),(477,529896674200279170007562338438),(478,106390158108042179981795401),(481,14093884491595489370191),(492,1657386792527716423),(493,38388006895679902000398389),(498,124826276857160326758129737),(499,123151275712597),(503,117112082825369),(515,99135496273106795925676049),(522,32039670540121858879045636),(533,14161453220),(535,9334876759544845008920),(536,17114603673),(546,1139528917520195737),(547,120960776315027),(549,12617996333166656798742),(581,117108727029896),(582,15680241428790008881193),(586,114861087508179586625601596),(587,14430150749),(604,954842291477291049),(606,76166975773704256911294488),(623,123314344747336099095494722),(625,14497259667),(626,99135643833552435346219033),(629,1153061705292898479),(632,118761551708325),(634,314474553264218049226603929629),(642,83572547723273),(647,103367511432038389325045782),(650,12101501009351378804804),(653,972895727750684819),(654,1144031963700273247),(656,9297861653862831333392),(657,115465033918149040544342047),(663,99136086568917154631327761),(668,2353026939601072314785845666693188),(672,38387564133289735922196528),(673,13134644792563807584292),(674,911234490275623093606938165289),(676,55314997876959025681563678),(686,7708197100478817968404084289929252),(689,15906472108),(695,1648386740299874350),(698,225),(699,140200014921903),(700,2576175539736601658792478325252116),(701,2048763558749591434808852929445961),(709,9372081019710147657881),(717,128150748948012475185659933),(718,999917878961578119),(740,8264965603269557600352),(753,17114529985),(756,990898033041580185),(758,14020088513050473963612),(769,106389051190802268360810527),(779,106390158108042179712901137),(782,76170444072408314362691612),(786,815249400767201437),(787,1842008532686258180),(788,1787965337157812228),(790,1148524020133937302),(791,1819512527466643500),(792,1842030525603495980),(793,1783483730447679532),(795,12282404996),(797,1148518522441425049),(799,702645111263600673),(804,262470492037476332793191841836),(808,119311306506264),(809,100617260753055),(810,7969808689242353901701),(811,119302783664152),(812,532533),(814,119304528494616),(815,3547423),(820,262463237744553761983627837444),(822,1134986279256858705),(824,8781650078267037679670),(825,14499618272979467206722),(830,8389501000),(832,2535551290943898797158613677056029),(835,99135164227213718555533380),(837,7084410011351044702364),(838,102762421323925919114084425),(839,309519165702428380786294431785),(840,1148555359906439358),(841,8191327264456335212694),(849,554658800159247563837660037256),(853,869295345343234198),(856,99139259521501017833545753),(861,3514697),(863,14942340130748496445506),(872,1148557008100139191),(874,103366240837765),(878,100617462079638),(880,138546787295301),(890,3514721),(891,1134987379439861884),(896,38388006895680449608409117),(897,3449189),(898,104465887019183),(909,9445881521098123124919),(910,972864941223780502),(915,76167972019532010070442038),(916,9371810781190369296534),(920,999917878961954966),(925,102762421305909871135760404),(926,9408663735841026490518),(927,314473646569853334957396074527),(930,972863841443651720),(931,869299742987010207),(934,725163654659670032),(937,7084373967159050666048),(942,869298644079460514),(943,869298643609600157),(961,633883637647924156426177716369),(962,12148162697),(969,105015844151461),(974,9445602263832338882705),(988,77378373754332164943773841),(994,77380661164111952100982929),(1009,1148557005482795170),(1011,9408978994412750389408),(1015,13577312604387119996969),(1017,67707962898192418075803672),(1023,9408708777335999340706),(1032,9335047910077265846336),(1041,869299743725289634),(1042,65289890352962715876794501),(1068,1153060607593291957),(1069,1153060609606779084),(1102,846786653761943454492976930847),(1107,118761551528117),(1109,7708197100478817968404084290191428),(1115,815247201072857245),(1123,2292162378420272540184352588832797),(1141,4482662615614874320411988995997769),(1154,314474552157368362210888507414),(1157,14093884498192558907423),(1158,103367511432038939215175702),(1159,1720444882952806462),(1160,3416421),(1162,106115020243101),(1164,3383639),(1166,14093884498192760234015),(1167,3416445),(1170,2535603292888878138225496202870816),(1171,309521885785522518650746675232),(1177,3383679),(1179,314474553190408551085539557407),(1181,16980312257),(1187,141295566454848),(1189,119307279958088),(1190,119302649348120),(1193,14093884498192089202719),(1195,141304357945408),(1196,141295700901952),(1198,1148557007965921461),(1200,2352999702804366491168061698736148),(1202,29319661241973535297216529),(1203,824242854582845512),(1204,3416405),(1208,79169669439529),(1209,3449173),(1213,684626311486185496),(1218,9445881489758954447001),(1219,7969961822626344386713),(1221,12148162692),(1222,2576145827362085572270253016735817),(1225,12617965749),(1228,119307279974472),(1233,3514709),(1238,450613),(1240,972883632921452680),(1243,1148524020133961878),(1250,1135023662652203097),(1252,2576175541550174941234547688718396),(1253,954863183070961718),(1254,954846690396545048),(1255,1157541660923166784),(1260,314474553079768617940953825316),(1261,3449161),(1262,240188780772721987431166410760),(1264,240188780625112002195978715144),(1268,118211795779737),(1272,2535603292888878138225496202870864),(1275,2535603292888472287334577115463712),(1276,12618144956902162473030),(1279,12282405028),(1286,972894631594369157),(1289,314474552489432276835339001887),(1292,77380661294719090073796767),(1293,102762273731957281459183645),(1296,105558821085248),(1299,7969952822022615801989),(1303,314466089824209518745889587232),(1304,1148555905367113890),(1315,100061262946358),(1320,13577312604388260708369),(1324,240188176162202194881257144328),(1328,972878135564689561),(1332,1032498818955705305665744052292),(1333,3481969),(1336,279807093454708266964170965024),(1337,279804977834523939713378205728),(1338,99135643847065983477424198),(1340,105557948440601),(1341,12148162733),(1342,3481929),(1344,79172421296209),(1346,139646432895001),(1347,554659404806624820135881441416),(1348,864776896871931929),(1353,106115020128413),(1357,1153060604975915181),(1362,309521886338996906152921006128),(1363,972895731105652759),(1366,309521886043794948980335935524),(1367,139646432976951),(1369,963875879145349161),(1370,117660629778485),(1373,62870046267194771252543621),(1375,21103462059576420399833892246081765407),(1379,118757524570145),(1388,314473646569925403547489656873),(1389,120960776314949),(1391,118761685950660),(1394,855784546461016217),(1400,15385147566807594008612),(1405,17181712599),(1406,99136086609457797950636040),(1410,17181712597),(1412,1144014372990861353),(1413,1144019871287582878),(1421,100067638542377),(1424,15906611365),(1426,17181630677),(1428,12617998517),(1434,869298644079460476),(1438,1130522268155822230),(1442,15101075609),(1443,869295345343127702),(1444,968380035039117471),(1445,1153060607593250997),(1446,3481957),(1447,968380035039142047),(1449,102762974748767778006278212),(1453,314474553190503138224398532656),(1457,1143993478645424169),(1458,981897982156210240),(1460,963870386419851397),(1468,14020097521898996146236),(1472,1148557009039663292),(1474,869298644079050780),(1478,99135496273110094796341256),(1480,108312969494662),(1490,240188780625112002195844497416),(1494,972865490711142535),(1495,118761551708292),(1497,9372080983420290474079),(1500,118757994471559),(1502,14765711573),(1508,2048763558749443847342714987479048),(1513,972895731106103431),(1514,972895731106177159),(1517,77681453790995008613195909),(1519,2576175539736417191355040100188240),(1521,9445602259978007330832),(1529,13134644785966536564809),(1534,17181630617),(1544,100617462005910),(1546,972895729965326489),(1550,972865490711093381),(1554,2393564522011669832017055712542742)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1524031 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x214a10ac2871109 0xa2c3cb4217935a 0x87e14388368433 0x89624c84a70c39) (w 0x1ee43e2831b1669 0x1dbc1de818d1206 0x67c4b480530dde 0x22ec20282250d1a)) (q (w 0x22142e0848911de 0x109c2218817043e 0x84447284650822 0x67e47f8217106e) (w 0x22ec10fc4050af5 0x23bc47f84650822 0x23940cf895909aa 0x89410c419f8422))) (q (q (w 0x8444728885033e 0x20dc1438217106e 0x85e07b8196833f 0x286a10cc5c1136e) (w 0x1f7c3b784a705b2 0x60c0bb818d0f7a 0x23942328411029a 0xaec11c42258422)) (q (w 0xd441a781f304d6 0x8940cb4233862e 0x23fc40b821910a6 0xb5210cc19f10da) (w 0x22144ab82190422 0x142c20288ba8433 0x243448c86ed11fe 0x8de10888e508ca)))) (q (q (q (w 0x8dc0b18b851325 0x16e401f82430152 0xa4410888e509aa 0x67c4368885106e) (w 0x1bda054c2191206 0x1ae0e0806b00b2 0x25a437783bd1175 0x1d7c3de84a71436)) (q (w 0xc5413f809f00d6 0x239423284110886 0x8d412589030422 0x205c0cf886d0492) (w 0x15c2df810080d7 0x1ef406883190dee 0x92c03587df031e 0x21b42328411102e))) (q (q (w 0x23fc48184d5033e 0x23ba02bc21111ca 0x4b424c88bb043e 0x63c3de806305c6) (w 0x15c5a386ab0fbe 0x67c43684650822 0x239447f890309aa 0x1c12c40578422)) (q (w 0x23bc475812c80c7 0x7445d805f05c6 0x1194208881701f2 0x7610888e509aa) (w 0x2e92031c0630ded 0xc543ef86e102b6 0x22ec02981c504fe 0x67c436883708ca))))) (q (q (q (q (w 0x844472840b09aa 0x21b400e806280d7 0x23943b7840b033e 0x25943de401d8422) (w 0x1dbc205806b003a 0x239447f890300ae 0xebc543401d8422 0x4b41538345076a)) (q (w 0x34445d83bd0932 0x185c3b7805900c2 0x24640c786ed0f7a 0x2fc393890d0fbe) (w 0x205c00e80a1018a 0x67c43684650822 0x23fc48184d50b72 0x2b9200ec21111ca))) (q (q (w 0x2840fc4057862a 0x129c02b87df0312 0xfc12189150f7a 0x240c2dc84650822) (w 0x72030c21111ca 0x2a43cb8061044a 0x67c43688ff0432 0x574082401d910a)) (q (w 0x24343ef81270dc6 0x2fc39380f70046 0x53c4ff80a1018a 0x119424c84a70f7a) (w 0x74199821111ca 0x72011c19f10da 0x53a030c837051a 0x21b401f83330142)))) (q (q (q (w 0x15ba031c01d033e 0x1cec388808305f6 0x197c4b486bf0c4e 0x128c26f8049009a) (w 0x6a437c86ef0936 0x180c10f8ba5021e 0x23dc26b815d00c6 0x8ac2328411114a)) (q (w 0x1014477801d106e 0x13647f821111ca 0x1b8402682930979 0x67c41b80611176) (w 0x7c4011404d803a 0x23bc45d8489043e 0x119420884270886 0x239426a85b911fe))) (q (q (w 0x21b401f85c10486 0x1342f98621033e 0x184108801d0666 0x13605f87268047) (w 0x3f4030c347114d 0x8c4658485051e 0x3dc030828e80c7 0x18603180231196)) (q (w 0x1ae50685a90ca9 0x1bda026c04d10d9 0x1e1427185a9141a 0x18424281031772) (w 0x1bda030c0231196 0x262a041c0cb0182 0x239204fc1a70b52 0x1ac04f40a98422)))))) (q (q (q (q (q (w 0x123c2ce406b8206 0x106c010829f00b6 0x18c46c80ab13d2 0x2a427e818d0306) (w 0x854031c0ff00d6 0x18c0a740f9906e 0x1e2031c0f910da 0x87403783c903ba)) (q (w 0x1840cc81fd05e6 0x7ec0b08123038e 0x23641318a7b1722 0x90c05f80c904c2) (w 0x13f4436804d019a 0x1ac03180f50152 0x7cc351822880f3 0xa7c179806f091e))) (q (q (w 0x9140cc81fd038e 0x9407582630246 0x32c04183cb004e 0x13f405589e90836) (w 0x1ac03180f50152 0x9c5b4809e804f 0x9e03c826900c6 0x27a40418bdb051d)) (q (w 0x18c013806111b2 0x31410a886c804f 0x1ac0138177106e 0x283400f842a804f) (w 0x9c07f809f003f 0x120407e4027890a 0x9c465802311b2 0x136c3708ba480c3)))) (q (q (q (w 0x22ec10888e512b2 0x19b4021815b050e 0x307408189c50ede 0x33404187df10da) (w 0x12044728061018e 0x8c46c821117fa 0x18641b80271196 0x22ec4e286e10a5d)) (q (w 0x129c07686f113b6 0x2ecc3b788ff0f7a 0x178c0bb818d0306 0x232c01188d90902) (w 0x53a031c21111ca 0xa1c4368079819a 0x8c46c8063110a 0x18441b80271196))) (q (q (w 0x26640d288ce804f 0x1c6c2f18431099a 0x18646886150b46 0x18b430a82170bc5) (w 0x216a041c80100c7 0x1f9c0bb80ad048e 0x1a4421888d907e6 0x20c2d180610e36)) (q (w 0x200430a828f117e 0xb9411d4061862e 0x2ae0d884148107 0x62c16f861f0411) (w 0x165c5f980aa815b 0x211400a88428157 0xfc2ba8849051e 0x32601e883d0186))))) (q (q (q (q (w 0x16a423586030a91 0x1bd421d8847002e 0x1c7c24c8497090a 0x542c28aa5108a) (w 0x18842f98843080a 0x16b42eb85930192 0x15d4424803f0a9a 0xa1c41d80c30456)) (q (w 0x10f200bc03d107a 0x180c3e381290b52 0x211c292846b06ce 0x35c24289110dea) (w 0x161442287170e3e 0x15342d68405002a 0x20ec061822b1092 0x188400b883d050e))) (q (q (w 0xfc2eb85750192 0x150a00bc843007a 0xe045c6403d86ce 0x212c00b881c807f) (w 0x136c053401790a2 0x2ea064c2ff02ba 0x8ca05dc1670586 0x155403d40d781a2)) (q (w 0x1d1c28e85f881eb 0xd4c1a78a9b05ea 0x294207cc5f305c2 0xc4c382410194d6) (w 0x43e1528243020b 0x1cda093cbd302d9 0x20840f5822d0202 0x16a424c82610562)))) (q (q (q (w 0x10f4220887b0eb6 0x153407b817902ea 0x21f42458883110a 0x20ac34788d08203) (w 0x16544fb412d91ae 0x25a42d782c71436 0x1ed4252850d0dde 0x101428686ef0102)) (q (w 0x2060c1814d094a 0x24043dd87010fb9 0x4b424085e30102 0x982040c18302ee) (w 0x4b62e08243068e 0x5e646c80231195 0x27220c5c1ef0f29 0x11a0ccc5b10b8a))) (q (q (w 0xbc334404789aa 0x29c16282b70416 0x8bc612808f0136 0x16e451785c503ae) (w 0x10442db84d5008e 0x2942204047894a 0x5b2052c4990bb2 0x3ac56f419f9772)) (q (w 0x2574590826681d7 0x5b20d3c2e11702 0xd8a069c0db01a6 0x36e21d844702c2) (w 0x1eba0d4c0270f2d 0x23c20d8c4a50956 0x240441c88e70d1e 0x104446841c1917a))))))) (q (q (q (q (q (q (w 0x129420281a512c2 0x15341b682cc83af 0x233c46e882d041a 0x15d443141dd9162) (w 0x7ce01a878883e3 0x5a0fdc4771399 0x1b400b420983de 0x20b4146887a8417)) (q (w 0x84604e88ce841b 0x1f4a10ac19d1159 0x1f643f087d113b2 0x104448242178fba) (w 0x86645688af117a 0x104404ac54d0129 0xdfc14b421d894a 0x129407781a5012a))) (q (q (w 0x13342078458844b 0x3bc0d2809506fe 0x133c49240ef894a 0x126453442298b8e) (w 0x5c35a82e11696 0x291c20281ef09ca 0x9cc231886310ba 0x207c159861b1276)) (q (w 0x8be144842710ca 0x2194139801510c5 0x8e62528094846f 0x25425780ad0f49) (w 0x2184208823910c6 0x7bc23a8017046e 0x21b442e8865103e 0x2b64358289045e)))) (q (q (q (w 0x1294232809510b9 0x219404e80230822 0x78a0f8c86b03e2 0x243c1e182f705fa) (w 0x29d429c86b31266 0x116c22e84cd06fe 0x104c39f87c9018e 0x1dc2c885950b2e)) (q (w 0x1f220f1c4050b66 0x57407e822f818e 0x29f4379850b029a 0x10c3a28758846f) (w 0x116a11dcafd080e 0x8dc26684db045e 0x78c46387a50476 0x31c38e41e3880a))) (q (q (w 0x8fe26d87c9045f 0x1e9411f82370475 0x21bc0f1840f118e 0x21b40f0809710ae) (w 0x218c4e5840501de 0x120442e8a470aea 0x2b43bf81f110c2 0x2194435881f084e)) (q (w 0x2c1698620812f 0x2b620d8183088a 0x178c43680e910ad 0x196400b40e9847a) (w 0x1c442b812b03c7 0x21bc101886d03c2 0x1bcc48f8a6b01d2 0x12640a685090dde))))) (q (q (q (q (w 0x804506843b0206 0x219400480cb0182 0x21ac4318405103e 0x217c20d848510ba) (w 0x106c5d74071812e 0x30419e81aa8183 0xb0c07841f1890a 0x1e9442b87170a9a)) (q (w 0x2b42f180e90ce2 0x40c24c886f0a62 0x283421d84db01ce 0x1c406087c9099a) (w 0x219420d81f1018e 0x21ac4318405103e 0x217c147848510ba 0x5d43ac4071812e))) (q (q (w 0x283441281110206 0x217421e8baf06ce 0x1d6402c8362815b 0x60c08881031772) (w 0x12ac22087a506ce 0x13542e289f10932 0x121420285e310de 0x582060c41f08d6)) (q (w 0x98c13086550246 0x2ec00b87a5013e 0x16a40608857051a 0x21b42a685ad015a) (w 0x1c4430800308d6 0x207c4328009090a 0x217c42e886b10c6 0x50c24a4071812e)))) (q (q (q (w 0x55c488891f1266 0xaf45d286b50d66 0x27c4254849d00aa 0x2b62d684770b8a) (w 0x22c4f8849915b6 0x21bc2dc84d50b8a 0x15342d682890bc6 0x219403b800310da)) (q (w 0x207c02a840510be 0x39a060c85d08ee 0x1cd426689db0d62 0x11dc202820313e2) (w 0x125c2e285ad0a9a 0x219414485e310de 0x304430885d103e 0x21ac43180710efe))) (q (q (w 0xa22060c09710be 0x1704060886d0c36 0x2b2060c0710efe 0x171404589f100fe) (w 0x101403b85b909aa 0x153423b881f00aa 0x88c324408b8b5a 0xdac1c082c90572)) (q (w 0xd5c1c5822914e2 0x1014255816314b2 0x16b42a6847700aa 0x44403f8a70815b) (w 0x6543ac822d02d2 0x7bc00b82df1652 0x1014045886f0c2a 0x2b43d2854d08ee)))))) (q (q (q (q (q (w 0x1dc4338865103e 0x21bc02e87c880ff 0x22e26684d509ae 0x1c3415085b90a89) (w 0x1bcc339891914d6 0x278428583810dda 0x39e23b8055080a 0x55c3ac81e90f91)) (q (w 0x247c00640e982d2 0xdc41b586ef01ce 0x16fc0748ba50a16 0x1e9403f85a10116) (w 0x21b42a68289015a 0x30423c88610006 0x1c43bf805508ee 0x1dc0048863080a))) (q (q (w 0x2194435881f10ce 0x15d404b885f10ba 0xba45a6859a80e3 0xac44ec407f835e) (w 0x90c4ff8261035a 0x21dc4ec88868117 0x1ec204bc87d10ea 0x264a060c7af013a)) (q (w 0x90c004865305ae 0x3c639e81f881d3 0xc2c5812d0205 0x235c3c280350cba) (w 0x90c53d80f1019a 0x4f2091c7950012 0x143c0d486db094a 0x240409185b9013a)))) (q (q (q (w 0x2844ff81ad11da 0x235c26b88b908d6 0x3143ee88e3019a 0x241218a7b01e2) (w 0x16340c241238f2a 0xb5c3dd84ab02d6 0x16b4441870502ba 0x1f8c01380630642)) (q (w 0x1f7423584d70246 0x28406680c511ae 0x22e44c98a7b01e2 0x238c47680090f2a) (w 0x13ac15240f18486 0x41415241238c2a 0x241498883025b 0x3c60788243106a))) (q (q (w 0x4b612180090259 0x55e04e80031191 0x1c42ba80f10411 0x283414c837482c7) (w 0x28405f810302da 0x1c043dd830f0306 0x121403189010b72 0x135c45c846b0012)) (q (w 0x57a031c0570fba 0x1eec30a83170306 0x104402386810382 0x23b400480631192) (w 0x11ac41a88f31142 0x4d2031c8e31172 0x1b6c3a0890d0262 0x135c23584a5027a))))) (q (q (q (q (w 0x1640b641318b72 0x19741878103017e 0x34430a89010262 0x54c0ad87bb0eda) (w 0x4143ee8063029a 0x238c00488b900ae 0x23b40788017035e 0x5fc0ab88ff106a)) (q (w 0x196444140638f2a 0x5c0b180630263 0x18e038857501e2 0x1f7205ec4850179) (w 0x135426b890100ba 0x289c5d7405d899a 0x1db209ac5a90306 0x2bc3ee8165017a))) (q (q (w 0x240409a87bb0e02 0x7bc3ca865d0bc6 0x22e4235813100ba 0x168c0ab88ff084e) (w 0x76c3188124817b 0x18542ef8901056e 0x163c2c9855b0ab2 0x1db40fa82e901a2)) (q (w 0x101c28a8b4d0e72 0x1d0436989a30306 0x1a343ca87bb0d6a 0x7bc1b68681027a) (w 0x228400488b900ba 0x10440d785b511e6 0x232409884a508ca 0x23fc03185a3017a)))) (q (q (q (w 0x20d447188ed02ae 0x1c42ba80f1002e 0x18e069812680bb 0x2f603880cd03e1) (w 0x15d40788131002d 0x2f40c5412580e2 0x1c42ba80f1002e 0x3f2093c05d11ae)) (q (w 0x3340f088ff0102 0x7bc23887950902 0x49445c81271192 0x5c471805d11ae) (w 0x176038857501e2 0x3c6235803f063d 0x2b94092c33f04fd 0x4e2093c0cd0902))) (q (q (w 0x3a098c1bb0a6a 0x15ea020c0630082 0x21f443a806388e2 0x13240c08a810cb2) (w 0x158c00b85ef0932 0x1ca431081130546 0xd0c300832f1616 0x10842668bfd04f6)) (q (w 0x2cf422f85a9081e 0x3f40e1853508ba 0x4e623889e0826b 0x10c09c865910e9) (w 0x4840c080291502 0x6dc2b185ef05e2 0x44c27c8b0b091e 0xd0c300832f0c42)))))))) (q (q (q (q (q (q (q (w 0xdfc1c484cd17fa 0x1a4c00b85a30492 0x304413e898704fe 0x3f419e814d026a) (w 0x2f40f981310082 0x4bc02e857500e2 0x10639480c28053 0x1e5c49d823d0f02)) (q (w 0x1e3c097847101de 0x9fc247803a8227 0x117413a85350876 0xee20d8b25008a) (w 0x1e1c01d811303e5 0x1742ba80710052 0xc5c0414029825e 0xbd448780628077))) (q (q (w 0x24cc3b9834d094e 0x14143768783046a 0x1e6426d8ba50a16 0x7540ec82e50076) (w 0xdb430d805f02a2 0x4bc020403b8f0e 0xa4240878100e2 0x1043f180c28083)) (q (w 0xac004803b0f02 0x1e3c221865708c6 0xa42408787080a 0x1e5a01dc07100ba) (w 0x1e3c3c3803b044a 0xa423184810cae 0x28a014c44300ba 0x1e1c042823906da)))) (q (q (q (w 0x153421384a5139a 0x150a01dc78f0b5a 0x80c39a870300d2 0xa343c080930f32) (w 0x12644ff8017035e 0x195c20d81b30876 0x1e3c221803b03e6 0x27fc0f187808083)) (q (w 0x1b2022c1b3066e 0x1a60388029019a 0x129c2a582050ee5 0x244409e82e90932) (w 0x1e6426d850b0dde 0x186c22a81510da2 0x10140d780691276 0x1140f9836d139a))) (q (q (w 0x34c02087970f0e 0x3343c7805d0056 0x322034c0710052 0x18c3c085910b2a) (w 0x1e6425382e109b6 0x5c3f1842f1326 0x1140f989cd00d2 0x1043cb8787080a)) (q (w 0xa406680d30f1e 0xac02e80710012 0x3645a7814e8053 0xa940a740418eea) (w 0x2402080cd0dba 0x1f7c23880808083 0x11649d81770fa2 0x1cc2031c6590f95))))) (q (q (q (q (w 0x49a034c0cd0902 0x11403180690276 0x33405e81f301fa 0x10400b84430902) (w 0x492022c0710052 0x1b406c8b49062a 0xa43ba8041002e 0xd32031c04500e2)) (q (w 0xc5415485a30722 0x1e5c105861b1692 0x75403186570076 0x1143ba80d90236) (w 0x1c400480290082 0x822014c44300ba 0xee004805f00ca 0xa2020c615027d))) (q (q (w 0x21da01dc0710076 0x53c00b40458526 0xec014807103de 0x21dc0d989fe8077) (w 0x34c01482090526 0xee01580710076 0x22144b48149020d 0x288427280150d6a)) (q (w 0x5c149899310fa 0xec53c840503de 0xac038802900ba 0xec08782088077) (w 0xa603880090052 0xdd454089710289 0x60c4b3810300b2 0x63455d403b861e)))) (q (q (q (w 0x5fc02b800f0072 0x132c1e483d30ec2 0x107c20e8067038e 0x10f422080ed0b52) (w 0x2bc417a83670dde 0xb1c25584f5155a 0x16d40d7803b0f5a 0x178c45e85c50a9a)) (q (w 0x13542dc82811176 0x7cc4a585e3117a 0xbc1c240398f0e 0x16e44fc8213121a) (w 0x35a017c46509aa 0x60c01788bd0c2a 0x1d04047809b0132 0x129416580110db6))) (q (q (w 0x119404e81790a9a 0x2401c84270822 0x6bc4578787049e 0x27400181f28023) (w 0x4414688748073 0xc55a40119166 0x2b1c182403b83e6 0x10ec5d78499141a)) (q (w 0x40c02c875a80c7 0xf2032c14d02b6 0x1bbc01ec4411222 0x194182850b0932) (w 0x4a400787cb09ae 0x18c2d4841f02fe 0x18e242846b080a 0x6bc48880a515e1)))))) (q (q (q (q (q (w 0x40c02c875280cb 0x8b43ad81810372 0x1e9c03287170b0a 0x162c2a68063058e) (w 0x19643c08885090a 0x10140d7803b1566 0x1742ba80290022 0xee03881ef03e6)) (q (w 0x2ee405f8059001d 0x6040dc80598206 0x196443e4063890a 0x3f201dc03b00cb) (w 0x27455a405980b2 0x109c032868f02f2 0xa40f780110076 0xee038857500ba))) (q (q (w 0x127435f85671319 0x2b644f8862f0952 0x11ac20285b90b8a 0xc24044863280cb) (w 0x276c18181870296 0x1bc448889191266 0x135c23586ef0dda 0x5dc07e40698b72)) (q (w 0x1e5c3ef8485018a 0x13407e406d82f2 0x28340ad8298809b 0x40c050876f06ea) (w 0x13426b80fd00b2 0x154403d404d8b72 0x142c379806914d6 0x135c4ac804d029a)))) (q (q (q (w 0x1e5c0368485051e 0xcc014817911ee 0x11ac199805d080a 0x1482026c0710072) (w 0x1bcc5788a6b00a2 0x60c28e850b0dde 0x15340a68177031a 0x73c01f864880a3)) (q (w 0x12a407a85850446 0x29ac103800d03da 0x244448f8af113b6 0x101437786f10de6) (w 0x153423585b5035e 0x29f456d83a6807f 0x2d8a034c46b080a 0x7b403287bf00c6))) (q (q (w 0x16140e780690e6e 0x15342da808d01ea 0x140c2558499090a 0x1a62358405007e) (w 0x1264034803d0e2d 0x11ac0d784050a06 0x147201ec485007e 0x178c028803d14c2)) (q (w 0x11ac2028033090a 0x13400a81f30072 0x4401d81af0b6a 0x7bc2ba805d0052) (w 0xc5406a403d80e2 0x8d40ff807c80a3 0x92401880370872 0x714099827f00ce))))) (q (q (q (q (w 0x79c15b80648063 0x135417a88230332 0x56c3ba40378b72 0x71401880510e96) (w 0x1ca018c14d001e 0x16a42208105004a 0x111c01b80310876 0x1264255814d0ee6)) (q (w 0x1e6426a833b0a16 0x11ac20280330bc6 0x18540cb40318f22 0x1dd40b98772806f) (w 0x142c28684d70956 0x16fc0684051829a 0x24cc0a18b7880cb 0x150438b8715123e))) (q (q (w 0x1d2c4bd815b14a2 0x12a424e877300ca 0x16e419d850b0956 0x14401b879909aa) (w 0x7cc01f803d0062 0x11ac02680150a9a 0x4420280330012 0x7bc01d85b5035e)) (q (w 0x1c42ba805d0052 0xc60dc878a802b 0x1d9428e805313b9 0x474156816f0932) (w 0xdb446c861b05ca 0xc40f984710d1e 0xc63c5840500be 0xde238813d0655)))) (q (q (q (w 0x129c08e82e70f61 0x236430d80370932 0xf60d784050d1e 0x1d941ba822d0289) (w 0x236402c81030a9a 0xf40f986570502 0xc406280dd0a3a 0x236c3c585b5080a)) (q (w 0xf62a6826c8063 0x24ec2318bc90cad 0x8b4029803d11b2 0x60c28e87650f62) (w 0xc40a68177031a 0x543c5806111b6 0x4420280090b6a 0x1c42ba802903de))) (q (q (w 0x2ba00ac03b00ba 0x46421e403182ca 0xd9c242830f1232 0x142c5d281f30dda) (w 0x13542358033008e 0x16fc07e403d8b72 0x31402f82e3069e 0xf40ad87d9062a)) (q (w 0x14c01887b50306 0x11ac3c788e9080a 0x684377403189aa 0xe0c12983bd0336) (w 0xf6c0eb84a50096 0x16c423584050822 0x171446885b909aa 0x7cc2428058807b))))))) (q (q (q (q (q (q (w 0xc43b4818d007a 0xc6468878f0066 0x135c068818f0f69 0x6743ec82330822) (w 0x10414780c501ee 0xc447886150bc6 0x2344235803911de 0x4401d80150f1e)) (q (w 0x15d4038800903de 0x46015802900ba 0x249c1b8849d01cd 0x13542e28ba5124a) (w 0x101402a854d0b5a 0x21f443f8887110a 0xa4c236887110ea 0x560018009021e))) (q (q (w 0x43c379848d0f01 0x11ac2a684d50a16 0x1e3c0d48799080a 0xc00480150f0e) (w 0x24087858a802b 0x2a2431f87808063 0x140a780df01d2 0x540878637000e)) (q (w 0xac00480030062 0x162c2f380da800f 0x5fc4ff8261051e 0x21e4149878b0ca2) (w 0x24003810f0486 0x57455f40078056 0x101423887d50a3a 0x53c45782b1018a)))) (q (q (q (w 0xa4c115878b04c2 0x22fc46d810f10f2 0x25447840158486 0x25c10b8219126e) (w 0x53c0d680a1018a 0x16bc25282b113fe 0xf9c20880231326 0x5407280350072)) (q (w 0xc6004802b000e 0x1704310809d0429 0x1c00a80310912 0x15e2003c0090056) (w 0x43c00340158b5e 0x112003c0170012 0xc600481f30246 0x182c2b281a30215))) (q (q (w 0x24341ec84cd099e 0xa6c2c78207089e 0x6b40f280a10a4e 0x29ec0a7868b06aa) (w 0x33c214837313fe 0x24644b9870314d6 0x7ac39787350e6e 0x15344c982b105ae)) (q (w 0x16bc23284110486 0x16344fb4033894a 0x22cc3ec84050312 0xa4c3c740398c76) (w 0x1ed40b380390077 0x9840a782d70142 0x12942d784650822 0x90c2bb803310fa))))) (q (q (q (q (w 0x90c00482610562 0xec43e40338046 0x1dcc23580ba8073 0x1e9a01dc2930f0e) (w 0x21c443a887f015a 0xe601c803b0f02 0x9e40e382470461 0x1214345835502c2)) (q (w 0xe44ff8637028e 0x90c2bb80310c4a 0x243f181230066 0xa4c44240318056) (w 0x48c01580310352 0x1c5a018c0090fc6 0x1ec43f784ab15e2 0x22bc0d682d7080a))) (q (q (w 0x23642a689ff04c2 0x48c018887911a2 0xac00387e30aee 0xa400880170486) (w 0x1742ba80710012 0x244448f855c800f 0x182a008c54d0b5a 0x15941cd83970166)) (q (w 0x1c5c0e8810b0fde 0x6f400886670db6 0x28c44ff8279035a 0x264c53d82b10642) (w 0x153400485c90142 0x90c2bb85f311ba 0x21ec458882d0456 0xa646780090246)))) (q (q (q (w 0xd2018c2931059 0xc43c6858b0116 0x175c46e83331162 0x21ea014c02911ce) (w 0x2302014c029025a 0xa4472809d0006 0x1e43c64029919e 0xa4087887b0526)) (q (w 0xc3a014c82d0012 0xc63d98481019a 0x12b41d483fd0d0d 0xe8c21481df0336) (w 0x233c0ee841108ce 0x1c1c35d89a30062 0x22541b6807f0a86 0x15342da81af11be))) (q (q (w 0x2374416828d10f6 0xc601480171162 0xc4019c1ef0f19 0x832018c029002e) (w 0x233c0f7878d03c2 0x5c01888e5013a 0x12641ba40318052 0x8b4204805b154a)) (q (w 0x18c5dc87670206 0x22c441687b30322 0x185447385c5090a 0xe4c2294035851e) (w 0xbd413d80a1016a 0x15c3eb84e112a6 0xdc42cb843d0b52 0x1c0c2a1852706ce)))))) (q (q (q (q (q (w 0x2de436d87410e6a 0x16e401a82c70022 0x153443d861511ce 0x233c00180a9051a) (w 0x237c05e828f090a 0x5c2da882d035e 0x230445888dd0052 0x15d4038805d0062)) (q (w 0xa400b8033000e 0x15d4003805d00e2 0x16bc2d688c2800f 0xe9c02480aa8023) (w 0xa61b68a7d169a 0x239a005c00b0875 0x22f423382390aea 0x27401188f11202))) (q (q (w 0x1a011c8db0822 0xa0c0034031955e 0x3bc14389588067 0x120441c88f11202) (w 0x11c4011800717fa 0x8e45e857511ce 0x8c3cc828b000d 0x10ac21d40239072)) (q (w 0xc44434035890a 0xa2c01a87988063 0x23340038033002e 0xce41c80230002) (w 0xa2c3cc8bdb1611 0x2ebc00382691072 0x23340198437086a 0x22aa018c0310046)))) (q (q (q (w 0x15342d68911123e 0x10dc01885c0806b 0xc601188cd0066 0x99c0e38347150d) (w 0xce30f861b1526 0xfba01cca85000d 0x23344d680170856 0x1c01c87990002)) (q (w 0x2eba000c0230062 0xe0c225400b8016 0x6c01740238172 0x24cc4b980910852) (w 0x16bc39787351232 0x119400a8411094a 0x242a00ac10d09aa 0x1a143a0826f154e))) (q (q (w 0x1f5c0e485bb060e 0x99c1a380fd018e 0x6b400b85990856 0x1c0c29582e90a4a) (w 0xd400082030e6a 0x15342d780070c2a 0x5a00dc8dd11c6 0x6c5fe402f935a)) (q (w 0x237441688b106da 0xc6065816c8037 0x1fca00dc2730035 0x12642578273135a) (w 0x6e19980070036 0x6c3bd804f0f19 0x120423e878c8037 0x12bc3f9401b8036))))) (q (q (q (q (w 0x23744d680950932 0x104400383331162 0xf9c471801b119e 0x6e2ba801b119e) (w 0xd62b983110d21 0x187c5a28b050f11 0x6ac0bb8b688073 0x7c5ed80ff0206)) (q (w 0xa3c4d68017013e 0xe43c688c1090a 0x6e00382690036 0x7dc0f082111181) (w 0x2bec0df40398502 0xe43c68227084e 0xccc00d80a9128e 0x27400187d28037))) (q (q (w 0x21ec143882c8073 0x6e00d80070aea 0x21e2018c03102b1 0x1a01dcbbd0006) (w 0x3074043403d935a 0x5340b2851b0eb6 0x129c1bf838d14e6 0xdc0e689dc807f)) (q (w 0xfc01bc459099a 0x21d4510840508e2 0x220c43e803d002e 0x129c04e88791042) (w 0x31c009403f8036 0x25a43e58a7d0dde 0x87c34684db0da6 0x21d4510840508e2)))) (q (q (q (w 0x6c253803f081e 0x27443c888310fa 0x1d6c06380fa8027 0x14c01887cb0e9a) (w 0x87c08b84cd09b6 0x11c444184050b66 0x17e42c981088063 0x2444499802d04ae)) (q (w 0x9a403b86b50d66 0x1d1201fc3070b76 0x101c57e875b0086 0x21d42388a211042) (w 0x47c01f404190ee 0x25a44998b53121e 0x11c42d986b50d66 0x1f2c020830709b6))) (q (q (w 0x21d4510887d10fe 0x27443c822f10ee 0x4c3d3888510ee 0x6c003803b10ee) (w 0x17044ac88851106 0x26b407580168077 0x21e420d82750196 0x12cc25f800316ca)) (q (w 0x4e003801310ee 0x6ec018840f006d 0x288423888790712 0x130c4088877013a) (w 0x21d420280130f4e 0x256401d84990bce 0xad400d887d0b82 0x4e44288831042))))))))) (q (q (q (q (q (q (w 0x13f42f986210b81 0xc600d80130bae 0x1d6c60e81751049 0x9a42a6837b0222) (w 0x21e443a846b000e 0x220c009887d06ce 0x5a01bc01b1042 0xdc1bc8283013e)) (q (w 0x21f201bc821000e 0x21dc208803b8472 0x11ac4418013006e 0xde43c801b10ea) (w 0x1407f810101c5 0x138c04f85a90f0a 0xfe0038269087a 0x5c01f821d10ed))) (q (q (w 0x11ac01b887d007a 0x4c2eb887910ea 0x3ba01bc01b1106 0x21dc43a803f88e2) (w 0xf400b404193d2 0x6c020887c8087 0x10601b80131106 0x1bc20681d30205)) (q (w 0x7f408a8005004a 0xf2c169800b141a 0x106c095809f036a 0x2e00d84fd177a) (w 0x5c005803f10ed 0x4c2eb887d007a 0xc4000801b1106 0x2e43a8041006e)))) (q (q (q (w 0x274208803b0039 0x121443c887510ee 0x220c00584630902 0x1294509400b8036) (w 0x22cc461840508e2 0x2f6c4f4401391da 0x765928481013e 0x4e0098c150fb1)) (q (w 0xc624c85e90361 0xb7c28d86d5033d 0x1f4a01bc1831362 0x247460a87d1007e) (w 0xee101872f1266 0x29a01ec4811829 0x16ec26d830702a6 0xfc01e87dc807f))) (q (q (w 0x22e446487bb08e2 0xc401b80130076 0x17144d68017003a 0x4e24080070036) (w 0x4c00ec5e30001 0x9c01740138902 0x1c0f08013004f 0x1c49d80268027)) (q (w 0x216400b40278016 0x186c0038499135a 0x642e580f8806f 0x52c01c862902ee) (w 0x148c0118091005a 0x24cc1f289db14d6 0x1bb437886f31232 0x9a403b84d5077a))))) (q (q (q (q (w 0x69c00040198b7a 0x6c00380190047 0xbc30d84630026 0x20a432e88c3006e) (w 0x253446587fd118a 0x1c01384850cae 0x245401740198016 0x47426280e10b46)) (q (w 0x9e400818305ce 0x140c3b2879d0a39 0xec435a86ef0a5e 0x17cc1b684051002) (w 0x5c17084a70046 0x235c01380c1135a 0x72c231899911a2 0x5e430d893b013a))) (q (q (w 0x6c0038019084e 0x1cda00cc00b0026 0x3cc04283e30052 0x15341b681a50472) (w 0x2344011c405094a 0x20ac231802791ae 0x121400988bf11a6 0x1ffc3dc40298036)) (q (w 0x1f144d68017005b 0x29f4203876d031a 0x421486150da6 0x1294086841106da) (w 0x1c32e883511da 0x4401484630036 0x1f1201bc009090a 0x59403a402d805a)))) (q (q (q (w 0xd43da81710b86 0xb7416f817d0636 0xb43b482b10eba 0x64c3da40358c2a) (w 0x1e4c3ec88b70073 0xd3c1a9831b063a 0x6c00380351652 0xe43ec40358c2a)) (q (w 0x8e401a81770306 0x1c08684110002 0x12e453840358036 0x2a4a01cc14d031a) (w 0x59457887af035a 0x12e45288a710e2e 0x153424284630ec6 0x44e7802c8077))) (q (q (w 0xfe26a8bde807b 0x153401c803b007a 0xc401a88291186 0x1214008802908c6) (w 0x6401b84050012 0x1c017801b0016 0x129400a82028013 0xc743ce826a8023)) (q (w 0x1f143b0401582ee 0x2dc612814d02b6 0xac400a87d109ae 0x1fe42f681eb0b86) (w 0x16f444e40158b7a 0x2f8c0f480988053 0x8842c28a511502 0x86c01487d1130a)))))) (q (q (q (q (q (w 0x1cdc48c897314d6 0x185400a872f0e6a 0x22cc33e80110002 0x26642d784a50822) (w 0x243fc894b1172 0x2c00d800708c6 0x4400e40098032 0x22cc45c801b000e)) (q (w 0x26b403580168023 0x44456800702ee 0x38a00ac013115e 0x60c1878447175a) (w 0x4dc24c84ab0f5a 0x178c00080150fa2 0x22bc4598011115a 0x4c00d800704d2))) (q (q (w 0x234c01340119172 0x7200ac4711056 0x6c0038015021a 0x178a00ac0110026) (w 0x10a00ec00b0012 0x101426a89f10062 0x153400e80010b8a 0x24008801b08d6)) (q (w 0x9e00c85ad0016 0x5c04f8bdb0881 0x1264013828f135a 0x1c23584d513e2) (w 0x101400e80010b8a 0x442a685ad0036 0x4600580190012 0x7c08183bb01fd)))) (q (q (q (w 0x9a404f84e3000a 0x760178005800e 0x4c0038011117e 0x2c00c8009002a) (w 0x230c0028b1a8023 0x4c1348011105e 0x1c0058009002a 0x7446440058032)) (q (w 0x640048015000a 0x16003800b0026 0x260028265000d 0x133426b8a190ee9) (w 0x276c00680f10122 0x1c5438c891f1232 0x4442c283710e2e 0xb43a5897b0a0a))) (q (q (w 0x1de43c8826900ee 0x1e542a6840508d6 0x135c05b80b48017 0x16144bd817b0eea) (w 0x24644ed8a6b0296 0x1bb437886f31222 0x16f43c880510dde 0x1e542a6840508d6)) (q (w 0x1dcc16f80b0801b 0x2a008c4990956 0x2005c00d0c2a 0x34008800b007e) (w 0x243ca84050a9a 0x1e3c00187970b5a 0x1e043bd80070f12 0xe00d846b000a))))) (q (q (q (q (w 0x1e5c3ca821d0f1d 0x6c2358003013a 0x11c40114003800a 0x106c24c81548013) (w 0x94019400b8f16 0x2ef427882950042 0x1dd45ea800f0356 0x8844bd8933123a)) (q (w 0x41018b5b0e5e 0x138c00585c10bc6 0x16b42028781000e 0x1e2420d86570a9a) (w 0x1e443bd87950012 0x14001878b0036 0x6002800704ca 0x1e5c00183370f15))) (q (q (w 0x2162001c0050f02 0x1e5c00382650c36 0x2600280010f02 0x136c28281410ee9) (w 0x1ad4377850315fa 0xec2005c4050ef2 0x5c107800b05c2 0xdb40048499135a)) (q (w 0x186c001878903f6 0x6c00380010f2e 0x143ca87810ef6 0x143c380050f1e) (w 0x4143802a8003 0xa2c0154001800e 0x1000e 0x0)))) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  intro h28 h64 h74 h115 h116 h122 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
  have u52 := (R u116 Z2647 116)
  have u114 := (R u124 (R u116 (R u115 Z2675 115) 116) 124)
  have u120 := (R u124 (R u116 (R u115 Z2678 115) 116) 124)
  have u100 := (R u124 (R u116 (R u115 Z2681 115) 116) 124)
  have u84 := (R u124 (R u116 (R u115 Z2682 115) 116) 124)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u115 Z3027 115) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1524031 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3998,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1112 85),Z2023,Z3247⟩,⟨⟨(R u1 Z408 1),Z4074,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u28 Z1395 28),(R u124 Z2259 124),Z3569⟩,⟨⟨(R Z616 u92 92),(R Z4164 u120 120),(R Z616 u92 92),(R Z616 u92 92)⟩,Z1566,Z2439,Z3776⟩,⟨Z814,Z1770,(R Z2882 u52 52),Z3925⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4019 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1182,(R u121 Z2102 121),(R Z3314 u120 120)⟩,⟨⟨Z512,(R Z4095 u120 120),Z512,Z512⟩,(R u21 Z1461 21),Z2335,Z3614⟩,⟨Z711,Z1592,(R Z2511 u51 51),Z3833⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1841 u52 52),(R u121 Z2940 121),(R Z3943 u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4037,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u57 Z1251 57),(R (R Z2169 u74 74) u122 122),Z3378⟩,⟨⟨Z542,Z4115,Z542,Z542⟩,Z1515,Z2373,Z3663⟩,⟨Z767,Z1641,(R u37 (R u21 Z2720 21) 37),Z3882⟩,⟨Z979,(R u37 Z1911 37),(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),Z3961⟩⟩,⟨⟨⟨Z284,Z4055,Z284,Z284⟩,(R (R (R Z1337 u74 74) u92 92) u122 122),(R Z2222 u123 123),Z3475⟩,⟨⟨Z561,Z4136,Z561,Z561⟩,Z1539,Z2401,Z3722⟩,⟨Z789,(R u101 (R u65 Z1698 65) 101),Z2778,(R Z3906 u100 100)⟩,⟨(R u85 Z1069 85),(R u37 Z1971 37),(R Z3182 u64 64),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4002 u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1141 21),Z2030,(R Z3262 u123 123)⟩,⟨⟨Z460,(R Z4079 u100 100),Z460,Z460⟩,(R u28 Z1400 28),(R Z2271 u100 100),Z3579⟩,⟨Z622,Z1573,(R Z2459 u64 64),Z3810⟩,⟨Z818,(R u115 Z1808 115),(R u57 Z2915 57),Z3929⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z4023 u84 84),(R Z87 u74 74),(R Z87 u74 74)⟩,Z1199,Z2138,Z3321⟩,⟨⟨Z519,Z4101,Z519,Z519⟩,(R u85 Z1482 85),Z2343,Z3620⟩,⟨(R Z720 u74 74),Z1598,(R Z2565 u52 52),Z3861⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 (R Z1888 u5 5) 37),(R u121 Z2944 121),Z3947⟩⟩,⟨⟨⟨Z151,Z4041,Z151,Z151⟩,(R u121 Z1274 121),Z2191,Z3412⟩,⟨⟨Z546,(R Z4120 u120 120),Z546,Z546⟩,Z1520,Z2377,Z3672⟩,⟨Z774,Z1652,(R u101 (R u85 Z2746 85) 101),Z3886⟩,⟨(R u28 Z991 28),(R u101 Z1933 101),(R u57 Z3112 57),Z3965⟩⟩,⟨⟨⟨Z331,Z4060,Z331,Z331⟩,Z1341,Z2227,Z3512⟩,⟨⟨(R u28 Z571 28),(R Z4142 u114 114),(R u28 Z571 28),(R u28 Z571 28)⟩,Z1543,Z2415,Z3739⟩,⟨Z795,Z1723,Z2815,(R Z3910 u114 114)⟩,⟨(R u21 Z1077 21),(R u101 Z1985 101),(R Z3205 u122 122),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4009 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1157 85),(R u57 Z2067 57),Z3294⟩,⟨⟨Z470,Z4083,Z470,Z470⟩,(R u28 Z1408 28),(R u101 Z2307 101),Z3587⟩,⟨(R Z670 u69 69),Z1583,Z2468,Z3824⟩,⟨Z822,Z1819,(R u57 Z2921 57),Z3934⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4028 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1203,Z2142,Z3327⟩,⟨⟨Z525,(R Z4105 u100 100),Z525,Z525⟩,Z1500,Z2356,Z3651⟩,⟨Z730,Z1605,(R u116 (R u115 Z2626 115) 116),Z3874⟩,⟨Z899,(R u101 Z1892 101),(R u57 Z2953 57),Z3951⟩⟩,⟨⟨⟨Z159,(R Z4046 u120 120),Z159,Z159⟩,(R u28 Z1291 28),Z2195,Z3432⟩,⟨⟨Z551,(R Z4125 u114 114),Z551,Z551⟩,Z1527,Z2385,Z3710⟩,⟨Z780,(R Z1657 u92 92),Z2766,Z3898⟩,⟨(R Z1012 u52 52),(R u101 Z1939 101),(R u121 Z3138 121),(R Z3969 u100 100)⟩⟩,⟨⟨⟨Z365,Z4065,Z365,Z365⟩,Z1378,Z2234,Z3521⟩,⟨⟨(R u28 Z582 28),(R Z4147 u114 114),(R u28 Z582 28),(R u28 Z582 28)⟩,Z1547,Z2427,Z3760⟩,⟨Z804,Z1728,(R u115 Z2849 115),Z3917⟩,⟨(R u85 Z1103 85),(R u101 Z1997 101),(R Z3210 u122 122),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4015,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1168 85),(R u57 Z2080 57),(R u124 Z3302 124)⟩,⟨⟨Z478,(R Z4087 u114 114),Z478,Z478⟩,(R (R u28 Z1420 28) u60 60),Z2329,Z3608⟩,⟨Z678,Z1587,Z2477,Z3828⟩,⟨Z827,Z1829,(R u57 Z2927 57),Z3939⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4033 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1231 u84 84) u120 120),(R Z2164 u122 122),Z3335⟩,⟨⟨Z532,(R (R Z4110 u100 100) u120 120),Z532,Z532⟩,Z1510,Z2366,Z3656⟩,⟨Z757,(R Z1630 u64 64),Z2700,Z3878⟩,⟨(R (R Z932 u84 84) u114 114),(R u101 Z1898 101),(R u57 Z3011 57),Z3956⟩⟩,⟨⟨⟨Z178,Z4051,Z178,Z178⟩,(R u28 Z1302 28),(R Z2217 u123 123),Z3447⟩,⟨⟨Z557,Z4131,Z557,Z557⟩,Z1533,Z2390,Z3716⟩,⟨Z785,(R u37 (R u1 Z1672 1) 37),Z2770,Z3902⟩,⟨(R u85 Z1062 85),(R u37 Z1959 37),Z3178,(R Z3973 u114 114)⟩⟩,⟨⟨⟨Z402,Z4069,Z402,Z402⟩,(R (R Z1389 u92 92) u123 123),(R u124 Z2252 124),Z3546⟩,⟨⟨(R (R Z612 u74 74) u92 92),Z4159,(R (R Z612 u74 74) u92 92),(R (R Z612 u74 74) u92 92)⟩,Z1560,Z2432,Z3764⟩,⟨Z810,Z1756,Z2862,Z3921⟩,⟨(R u85 Z1107 85),Z2011,(R Z3234 u64 64),(R Z3994 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3999,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1129,Z2025,(R Z3258 u123 123)⟩,⟨⟨(R u1 Z411 1),(R Z4075 u120 120),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u28 Z1396 28),(R u124 Z2261 124),Z3570⟩,⟨⟨(R (R Z617 u74 74) u92 92),Z4167,(R (R Z617 u74 74) u92 92),(R (R Z617 u74 74) u92 92)⟩,Z1569,(R Z2456 u64 64),Z3778⟩,⟨Z815,Z1774,(R (R Z2884 u52 52) u64 64),Z3926⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4020 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1189,(R u121 Z2106 121),Z3317⟩,⟨⟨Z515,(R Z4096 u120 120),Z515,Z515⟩,(R u85 Z1475 85),Z2340,Z3615⟩,⟨Z713,Z1595,Z2551,Z3835⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1842 u52 52),(R u121 Z2941 121),Z3944⟩⟩,⟨⟨⟨Z141,(R Z4038 u100 100),Z141,Z141⟩,(R u121 Z1265 121),Z2170,Z3385⟩,⟨⟨Z543,(R Z4116 u114 114),Z543,Z543⟩,Z1516,Z2374,Z3665⟩,⟨Z768,Z1642,(R u101 (R u85 Z2736 85) 101),Z3883⟩,⟨(R u115 Z980 115),(R u37 Z1913 37),Z3105,Z3962⟩⟩,⟨⟨⟨Z287,Z4056,Z287,Z287⟩,(R (R (R Z1338 u74 74) u92 92) u122 122),Z2223,Z3505⟩,⟨⟨Z564,(R Z4137 u120 120),Z564,Z564⟩,Z1540,Z2409,Z3724⟩,⟨Z790,(R u101 (R u65 Z1703 65) 101),(R (R Z2802 u114 114) u120 120),Z3907⟩,⟨(R u85 Z1073 85),(R u37 Z1972 37),Z3183,(R Z3981 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4006,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1144 21),Z2031,(R Z3263 u123 123)⟩,⟨⟨Z463,(R Z4080 u100 100),Z463,Z463⟩,(R u28 Z1402 28),(R u37 Z2281 37),Z3582⟩,⟨Z625,Z1574,(R Z2460 u64 64),Z3816⟩,⟨Z819,Z1809,(R u57 Z2917 57),Z3930⟩⟩,⟨⟨⟨Z88,(R Z4024 u84 84),Z88,Z88⟩,Z1200,Z2139,Z3322⟩,⟨⟨Z520,Z4102,Z520,Z520⟩,(R u85 Z1484 85),Z2345,Z3635⟩,⟨Z721,Z1599,(R Z2567 u52 52),Z3866⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1889 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3948⟩⟩,⟨⟨⟨Z156,(R Z4042 u114 114),Z156,Z156⟩,(R u121 Z1277 121),Z2192,Z3415⟩,⟨⟨Z547,Z4122,Z547,Z547⟩,Z1521,Z2379,Z3680⟩,⟨Z775,(R Z1653 u92 92),Z2753,Z3895⟩,⟨(R u28 Z1000 28),(R u101 Z1936 101),(R u57 Z3117 57),Z3966⟩⟩,⟨⟨⟨Z334,(R Z4061 u120 120),Z334,Z334⟩,(R u28 Z1347 28),Z2228,Z3515⟩,⟨⟨(R u28 Z573 28),(R Z4143 u114 114),(R u28 Z573 28),(R u28 Z573 28)⟩,Z1544,Z2418,Z3756⟩,⟨Z796,Z1724,Z2826,Z3913⟩,⟨(R u21 Z1078 21),(R u101 Z1986 101),(R Z3206 u122 122),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4010 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1159 85),(R u57 Z2070 57),(R u124 Z3296 124)⟩,⟨⟨Z472,Z4084,Z472,Z472⟩,(R u28 Z1411 28),(R u101 Z2310 101),Z3598⟩,⟨Z671,Z1584,Z2471,Z3825⟩,⟨Z823,Z1820,(R u57 Z2923 57),Z3935⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4029 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1216,Z2143,Z3328⟩,⟨⟨Z528,(R (R Z4106 u100 100) u114 114),Z528,Z528⟩,Z1503,Z2361,Z3652⟩,⟨Z747,Z1606,(R u116 (R u115 Z2627 115) 116),Z3875⟩,⟨Z901,(R u101 Z1894 101),(R u57 Z2954 57),Z3952⟩⟩,⟨⟨⟨Z160,Z4048,Z160,Z160⟩,Z1294,Z2196,Z3433⟩,⟨⟨Z554,Z4127,Z554,Z554⟩,Z1529,Z2387,Z3712⟩,⟨Z781,(R Z1658 u92 92),Z2767,Z3899⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1940 101),(R u121 Z3144 121),Z3970⟩⟩,⟨⟨⟨Z378,Z4066,Z378,Z378⟩,Z1379,Z2236,Z3522⟩,⟨⟨Z587,(R Z4154 u120 120),Z587,Z587⟩,Z1550,Z2428,Z3761⟩,⟨Z806,Z1729,(R u115 Z2850 115),Z3918⟩,⟨(R u85 Z1104 85),(R u101 Z1998 101),Z3211,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4016,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1169 85),(R u121 Z2093 121),(R u124 Z3303 124)⟩,⟨⟨Z479,(R Z4088 u114 114),Z479,Z479⟩,Z1447,Z2330,Z3609⟩,⟨Z693,Z1588,Z2482,Z3829⟩,⟨Z830,Z1836,(R u57 Z2928 57),Z3940⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4034,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1235,(R (R Z2166 u74 74) u122 122),Z3337⟩,⟨⟨Z533,(R Z4112 u100 100),Z533,Z533⟩,Z1512,Z2368,Z3658⟩,⟨Z760,Z1634,(R u37 (R u21 Z2710 21) 37),Z3879⟩,⟨(R (R Z933 u84 84) u114 114),(R u101 Z1901 101),(R u57 Z3012 57),(R Z3957 u120 120)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4052,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,Z1313,(R Z2219 u123 123),Z3458⟩,⟨⟨Z558,Z4132,Z558,Z558⟩,Z1536,Z2392,Z3718⟩,⟨Z786,(R u37 (R u1 Z1677 1) 37),Z2771,Z3903⟩,⟨(R u85 Z1064 85),(R u37 Z1961 37),(R Z3179 u64 64),Z3976⟩⟩,⟨⟨⟨Z403,Z4070,Z403,Z403⟩,(R (R Z1390 u92 92) u123 123),Z2253,Z3551⟩,⟨⟨(R Z613 u74 74),Z4160,(R Z613 u74 74),(R Z613 u74 74)⟩,Z1561,Z2434,Z3769⟩,⟨Z811,(R (R Z1761 u100 100) u114 114),Z2869,(R Z3922 u84 84)⟩,⟨(R u85 Z1108 85),Z2016,(R Z3235 u64 64),Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4000,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1131 21),Z2028,(R Z3259 u123 123)⟩,⟨⟨(R u65 Z446 65),Z4077,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u28 Z1397 28),(R u124 Z2265 124),Z3574⟩,⟨Z618,Z1571,Z2457,Z3780⟩,⟨Z816,(R Z1788 u51 51),(R (R Z2885 u52 52) u64 64),Z3927⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4021 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1195,Z2112,Z3318⟩,⟨⟨Z516,Z4099,Z516,Z516⟩,(R u85 Z1478 85),Z2341,Z3618⟩,⟨Z717,Z1596,(R Z2562 u52 52),Z3840⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1843 u52 52),(R u121 Z2942 121),Z3945⟩⟩,⟨⟨⟨Z146,Z4039,Z146,Z146⟩,(R u121 Z1268 121),Z2185,Z3388⟩,⟨⟨Z544,Z4118,Z544,Z544⟩,Z1518,Z2375,Z3668⟩,⟨Z770,Z1647,(R u101 (R u85 Z2742 85) 101),Z3884⟩,⟨(R u115 Z982 115),Z1931,(R u57 Z3106 57),(R Z3963 u84 84)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z4057 u114 114),(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R Z1339 u74 74) u122 122),Z2224,Z3508⟩,⟨⟨Z565,Z4139,Z565,Z565⟩,Z1541,Z2413,Z3733⟩,⟨Z792,(R u101 (R u65 Z1704 65) 101),Z2806,Z3908⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1974 37),(R Z3184 u64 64),(R Z3982 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4007,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1145 21),(R (R Z2058 u100 100) u120 120),(R u124 Z3291 124)⟩,⟨⟨Z465,Z4081,Z465,Z465⟩,(R u28 Z1405 28),Z2299,Z3583⟩,⟨(R Z639 u5 5),Z1580,(R Z2461 u64 64),Z3820⟩,⟨Z820,(R u115 Z1811 115),(R u57 Z2919 57),Z3931⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4025 u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1201,Z2140,Z3323⟩,⟨⟨Z521,(R Z4103 u100 100),Z521,Z521⟩,(R u85 Z1487 85),Z2346,Z3644⟩,⟨(R Z723 u74 74),Z1600,(R u116 (R u115 Z2623 115) 116),Z3868⟩,⟨Z883,(R u101 Z1890 101),(R u57 Z2951 57),(R Z3949 u100 100)⟩⟩,⟨⟨⟨Z157,Z4044,Z157,Z157⟩,Z1282,Z2193,Z3417⟩,⟨⟨Z548,Z4123,Z548,Z548⟩,Z1524,Z2382,Z3707⟩,⟨Z777,(R Z1654 u92 92),Z2764,Z3896⟩,⟨(R u28 Z1003 28),(R u101 Z1937 101),(R u57 Z3118 57),Z3967⟩⟩,⟨⟨⟨Z335,Z4063,Z335,Z335⟩,Z1353,Z2230,Z3517⟩,⟨⟨(R u28 Z577 28),(R (R Z4144 u114 114) u120 120),(R u28 Z577 28),(R u28 Z577 28)⟩,Z1545,Z2420,Z3758⟩,⟨Z797,Z1726,(R Z2829 u51 51),(R Z3914 u120 120)⟩,⟨(R u21 Z1083 21),(R u101 Z1987 101),(R Z3207 u122 122),Z3986⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4013,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1166 85),(R u57 Z2074 57),(R u124 Z3297 124)⟩,⟨⟨Z475,Z4085,Z475,Z475⟩,(R (R u28 Z1416 28) u60 60),(R u101 Z2311 101),Z3602⟩,⟨Z676,Z1585,Z2474,Z3826⟩,⟨Z825,Z1822,(R u57 Z2924 57),(R Z3936 u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4030 u84 84) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1222,Z2148,Z3331⟩,⟨⟨Z530,(R Z4108 u100 100),Z530,Z530⟩,Z1506,Z2362,Z3653⟩,⟨Z749,(R u28 Z1612 28),(R u116 (R u115 Z2630 115) 116),Z3876⟩,⟨Z926,(R u101 Z1895 101),(R u57 Z2955 57),(R Z3953 u114 114)⟩⟩,⟨⟨⟨Z161,Z4049,Z161,Z161⟩,(R u28 Z1299 28),Z2203,Z3436⟩,⟨⟨Z555,Z4128,Z555,Z555⟩,Z1530,Z2388,Z3713⟩,⟨Z783,Z1659,Z2768,(R Z3900 u84 84)⟩,⟨(R u85 Z1060 85),(R u101 Z1941 101),Z3155,Z3971⟩⟩,⟨⟨⟨Z400,(R Z4067 u100 100),Z400,Z400⟩,Z1381,Z2238,Z3524⟩,⟨⟨Z596,(R Z4155 u120 120),Z596,Z596⟩,Z1553,Z2429,Z3762⟩,⟨Z808,Z1732,Z2852,Z3919⟩,⟨(R u85 Z1105 85),(R u101 Z1999 101),Z3231,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z4017 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1170 85),(R u121 Z2096 121),Z3306⟩,⟨⟨Z480,Z4092,Z480,Z480⟩,(R u21 Z1449 21),Z2332,Z3611⟩,⟨Z694,Z1589,Z2484,Z3830⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1839 u52 52),(R u57 Z2929 57),Z3941⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4035,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u57 Z1239 57),(R (R Z2167 u74 74) u122 122),Z3339⟩,⟨⟨Z539,(R Z4113 u100 100),Z539,Z539⟩,Z1513,Z2371,Z3660⟩,⟨Z762,Z1636,(R u37 (R u21 Z2716 21) 37),Z3880⟩,⟨Z936,(R u101 (R Z1904 u69 69) 101),(R u57 Z3015 57),Z3959⟩⟩,⟨⟨⟨Z247,(R Z4053 u100 100),Z247,Z247⟩,Z1319,(R Z2220 u123 123),Z3463⟩,⟨⟨Z559,(R Z4133 u114 114),Z559,Z559⟩,Z1537,Z2394,Z3719⟩,⟨Z787,(R u37 (R u1 Z1678 1) 37),Z2776,Z3904⟩,⟨(R u85 Z1066 85),(R u37 Z1969 37),(R Z3180 u64 64),(R Z3977 u120 120)⟩⟩,⟨⟨⟨Z404,(R Z4071 u114 114),Z404,Z404⟩,(R (R Z1391 u92 92) u123 123),(R u124 Z2255 124),Z3566⟩,⟨⟨(R (R Z614 u74 74) u92 92),Z4161,(R (R Z614 u74 74) u92 92),(R (R Z614 u74 74) u92 92)⟩,Z1562,Z2435,Z3774⟩,⟨Z812,(R (R Z1762 u100 100) u114 114),(R (R Z2880 u52 52) u64 64),Z3923⟩,⟨(R u85 Z1109 85),Z2017,(R Z3236 u64 64),Z3996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4001 u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1132 21),Z2029,(R Z3260 u123 123)⟩,⟨⟨(R u65 Z447 65),Z4078,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u28 Z1399 28),(R u124 Z2268 124),Z3578⟩,⟨Z621,Z1572,(R Z2458 u64 64),Z3782⟩,⟨Z817,(R Z1791 u51 51),(R u57 Z2914 57),(R Z3928 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4022 u84 84) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1197,Z2117,Z3319⟩,⟨⟨Z518,Z4100,Z518,Z518⟩,(R u85 Z1481 85),Z2342,Z3619⟩,⟨(R Z719 u74 74),Z1597,(R Z2563 u52 52),Z3854⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1844 u52 52),(R u121 Z2943 121),Z3946⟩⟩,⟨⟨⟨Z150,Z4040,Z150,Z150⟩,(R u121 Z1271 121),Z2188,Z3399⟩,⟨⟨Z545,Z4119,Z545,Z545⟩,Z1519,Z2376,Z3670⟩,⟨Z771,Z1648,(R u101 (R u85 Z2745 85) 101),Z3885⟩,⟨(R Z983 u84 84),(R u101 Z1932 101),(R u57 Z3111 57),Z3964⟩⟩,⟨⟨⟨(R Z326 u5 5),Z4059,(R Z326 u5 5),(R Z326 u5 5)⟩,(R (R (R Z1340 u74 74) u92 92) u122 122),Z2225,Z3509⟩,⟨⟨(R u28 Z568 28),Z4140,(R u28 Z568 28),(R u28 Z568 28)⟩,Z1542,Z2414,Z3737⟩,⟨Z793,Z1712,Z2814,Z3909⟩,⟨Z1076,Z1983,Z3200,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4008,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1156 85),Z2064,Z3293⟩,⟨⟨Z469,Z4082,Z469,Z469⟩,(R u28 Z1406 28),(R u101 Z2304 101),Z3586⟩,⟨(R Z669 u69 69),Z1582,Z2464,Z3823⟩,⟨Z821,(R Z1813 u100 100),(R u57 Z2920 57),(R Z3932 u114 114)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4026 u84 84) u114 114),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1202,Z2141,Z3325⟩,⟨⟨Z522,(R Z4104 u100 100),Z522,Z522⟩,(R u85 Z1488 85),Z2348,Z3645⟩,⟨Z724,Z1603,(R u116 (R u115 Z2624 115) 116),Z3873⟩,⟨Z898,(R u101 Z1891 101),(R u57 Z2952 57),Z3950⟩⟩,⟨⟨⟨Z158,Z4045,Z158,Z158⟩,Z1288,Z2194,Z3424⟩,⟨⟨Z550,Z4124,Z550,Z550⟩,Z1525,Z2383,Z3708⟩,⟨Z778,(R Z1655 u92 92),Z2765,Z3897⟩,⟨(R u28 Z1006 28),(R u101 Z1938 101),(R u121 Z3132 121),Z3968⟩⟩,⟨⟨⟨(R Z352 u69 69),Z4064,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1367,Z2232,Z3519⟩,⟨⟨(R u28 Z579 28),(R Z4146 u114 114),(R u28 Z579 28),(R u28 Z579 28)⟩,Z1546,Z2425,Z3759⟩,⟨Z798,Z1727,(R Z2832 u51 51),Z3916⟩,⟨(R u21 Z1085 21),(R u101 Z1995 101),(R Z3209 u122 122),Z3987⟩⟩⟩,⟨⟨⟨⟨Z35,Z4014,Z35,Z35⟩,(R u85 Z1167 85),(R u57 Z2076 57),Z3300⟩,⟨⟨Z476,Z4086,Z476,Z476⟩,(R (R u28 Z1419 28) u60 60),(R u101 Z2317 101),Z3604⟩,⟨Z677,Z1586,Z2475,Z3827⟩,⟨Z826,Z1825,(R u57 Z2926 57),Z3938⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4032 u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1230 u84 84) u120 120),Z2154,Z3333⟩,⟨⟨Z531,(R Z4109 u100 100),Z531,Z531⟩,Z1507,Z2365,Z3654⟩,⟨Z756,(R u28 Z1623 28),(R (R u115 Z2646 115) u123 123),Z3877⟩,⟨(R (R Z931 u84 84) u114 114),(R u101 Z1896 101),(R u57 Z2956 57),Z3955⟩⟩,⟨⟨⟨Z172,Z4050,Z172,Z172⟩,(R u28 Z1300 28),Z2214,Z3439⟩,⟨⟨Z556,(R Z4129 u120 120),Z556,Z556⟩,Z1532,Z2389,Z3715⟩,⟨Z784,(R u37 (R u1 Z1666 1) 37),Z2769,Z3901⟩,⟨(R u85 Z1061 85),Z1958,Z3158,Z3972⟩⟩,⟨⟨⟨Z401,Z4068,Z401,Z401⟩,Z1384,Z2241,Z3525⟩,⟨⟨Z598,Z4158,Z598,Z598⟩,Z1557,Z2430,Z3763⟩,⟨Z809,Z1735,(R Z2856 u120 120),Z3920⟩,⟨(R u85 Z1106 85),Z2009,(R Z3232 u64 64),(R Z3993 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z4018 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1180,(R u121 Z2100 121),(R u124 Z3309 124)⟩,⟨⟨Z484,Z4094,Z484,Z484⟩,(R u21 Z1456 21),Z2333,Z3613⟩,⟨Z697,Z1591,Z2488,Z3831⟩,⟨(R u21 (R u1 Z842 1) 21),Z1840,(R u121 Z2939 121),Z3942⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4036,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u57 Z1245 57),(R (R Z2168 u74 74) u122 122),Z3341⟩,⟨⟨Z541,Z4114,Z541,Z541⟩,Z1514,Z2372,Z3661⟩,⟨Z763,Z1640,(R u37 (R u21 Z2719 21) 37),Z3881⟩,⟨(R Z962 u51 51),(R u37 Z1910 37),(R u124 (R u116 Z3095 116) 124),Z3960⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4054,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R Z1336 u92 92) u122 122),(R Z2221 u123 123),Z3467⟩,⟨⟨Z560,Z4135,Z560,Z560⟩,Z1538,Z2399,Z3721⟩,⟨Z788,(R u101 (R u65 Z1692 65) 101),Z2777,Z3905⟩,⟨(R u85 Z1068 85),(R u37 Z1970 37),(R Z3181 u64 64),Z3979⟩⟩,⟨⟨⟨Z405,Z4073,Z405,Z405⟩,(R (R Z1392 u92 92) u123 123),Z2256,Z3568⟩,⟨⟨(R (R Z615 u74 74) u92 92),(R Z4163 u120 120),(R (R Z615 u74 74) u92 92),(R (R Z615 u74 74) u92 92)⟩,Z1563,Z2437,Z3775⟩,⟨Z813,Z1765,(R (R Z2881 u52 52) u64 64),Z3924⟩,⟨(R u85 Z1111 85),Z2019,Z3240,Z3997⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
