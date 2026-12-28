import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s1399933 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1564735) (lf 1062977070777794724) (lf 3539303)) (node (lf 29139004497941) (lf 8560262142083443753096) (lf 140203907735727) (lf 17046683672)) (node (lf 10625473221738958618640) (lf 102762974726248130400632852) (lf 17114816731) (lf 1597480)) (node (lf 4228259887) (lf 123709890928797) (lf 3457321) (lf 1966280))) (node (node (lf 11074117765) (lf 1564849) (lf 9076870068535266164902) (lf 3187075)) (node (lf 30238247673863) (lf 15906513101) (lf 974899) (lf 138548935098396)) (node (lf 1859747) (lf 103367511432038939215052822) (lf 2089087) (lf 14227767348)) (node (lf 1369121227842879504) (lf 69825364418639) (lf 3359031) (lf 15772336214))) (node (node (lf 22541666164743) (lf 55531042086981) (lf 909419) (lf 85771570872336)) (node (lf 32437673631771) (lf 16040845519) (lf 8389566565) (lf 139648580960286)) (node (lf 56628540153895) (lf 15101272279) (lf 3195139) (lf 15301640246)) (node (lf 11363464594523139899412) (lf 140202699514015) (lf 3293515) (lf 139653278580836))) (node (node (lf 6493974569610265067656) (lf 118211393167559) (lf 139104396091565) (lf 1335320)) (node (lf 105014166282391) (lf 132505178546321) (lf 17114783975) (lf 15033720928)) (node (lf 1925293) (lf 68725718605909) (lf 3473689) (lf 15435874371)) (node (lf 9224227824150620029082) (lf 1859683) (lf 3408225) (lf 9224227824150620029082)))) (node (node (node (lf 1597575) (lf 69823216672815) (lf 61029808136231) (lf 3309933)) (node (lf 46732801155093) (lf 1925325) (lf 8855513644349823500462) (lf 10469310492)) (node (lf 10805829777) (lf 121510599237829) (lf 68727732019261) (lf 15033172008)) (node (lf 7449600047) (lf 139103053717709) (lf 3244331) (lf 123159530176596))) (node (node (lf 1543577607) (lf 1450145) (lf 197919140266084) (lf 3416479)) (node (lf 47832447049751) (lf 15906480269) (lf 811059) (lf 10603626526)) (node (lf 29139809902597) (lf 119311441649815) (lf 115457138711704186634747966) (lf 15435874356)) (node (lf 11879686289) (lf 123710025195679) (lf 3506487) (lf 125359358771296))) (node (node (lf 9739988966106397196292) (lf 117111747322053) (lf 1958123) (lf 9664225296)) (node (lf 120407194837147) (lf 1712209) (lf 7852564533) (lf 1335348)) (node (lf 88859811084653856798556166) (lf 14564368585) (lf 3326211) (lf 1966134)) (node (lf 11363716799950764670996) (lf 53332690051105) (lf 3424597) (lf 138553901154406))) (node (node (lf 1204243) (lf 127008023109831) (lf 139104127393965) (lf 548888)) (node (lf 8191210140627843072142) (lf 6107603027) (lf 1908953) (lf 15436374118)) (node (lf 4094042157) (lf 68725987057741) (lf 3408159) (lf 1966275)) (node (lf 33538661785629) (lf 8634112179769926238370) (lf 3539297) (lf 33538661785629)))) (node (node (node (lf 1409359877) (lf 17114325179) (lf 131407277777095) (lf 3342703)) (node (lf 117108525670547) (lf 1679437) (lf 1085498367919587536) (lf 13087506460)) (node (lf 15100813457) (lf 990909030104334484) (lf 114852675792889672658288700) (lf 1925160)) (node (lf 12819226791) (lf 53332690034775) (lf 3178801) (lf 15772319828))) (node (node (lf 2617434119) (lf 581699) (lf 132506789404873) (lf 3359103)) (node (lf 18143619751945) (lf 6375989319) (lf 2023651) (lf 13423067166)) (node (lf 55528894275589) (lf 9076798001593970114710) (lf 1148555360443678910) (lf 16912449588)) (node (lf 3691421747) (lf 140202833862863) (lf 3178821) (lf 16107962464))) (node (node (lf 86321394720901) (lf 125908377182341) (lf 68726792429645) (lf 123154966773776)) (node (lf 8117414157133615939732) (lf 132505178595529) (lf 8523800663) (lf 1597603)) (node (lf 57727112241189) (lf 6376087635) (lf 3514795) (lf 1638595)) (node (lf 11437512784544503578646) (lf 106390194929471084095537184) (lf 3359063) (lf 16912449643))) (node (node (lf 12013707411) (lf 119310502125765) (lf 1957999) (lf 14362001432)) (node (lf 53328528793629) (lf 6107586579) (lf 8389615707) (lf 1966243)) (node (lf 11879686309) (lf 123709890978005) (lf 3244321) (lf 17047249022)) (node (lf 11658900734477227884572) (lf 57731139018789) (lf 3391845) (lf 11658900734477227884572)))) (node (node (node (lf 4630814725) (lf 140200551866527) (lf 9076870068535266394310) (lf 3506547)) (node (lf 30238247673875) (lf 7315497029) (lf 974965) (lf 123155772080156)) (node (lf 811043) (lf 103367511432038939215151174) (lf 139105000063164) (lf 442420)) (node (lf 16040452239) (lf 69825498701903) (lf 3424565) (lf 123159664394326))) (node (node (lf 13355786375) (lf 1630403) (lf 15638241481) (lf 3506559)) (node (lf 10330573015638421454856) (lf 14966989007) (lf 2056403) (lf 125354929586206)) (node (lf 1368103) (lf 53332287348761) (lf 70927023841377) (lf 1638454)) (node (lf 3691405331) (lf 140202699612319) (lf 3227975) (lf 15301697636))) (node (node (lf 9961593105863934074886) (lf 1630279) (lf 139104396091621) (lf 138548129792016)) (node (lf 52231030448159) (lf 132506252353741) (lf 7986667575) (lf 14228414548)) (node (lf 10920940892388331929636) (lf 9224371956933029675162) (lf 3211535) (lf 14362894422)) (node (lf 4094124083) (lf 8302034753247350751392) (lf 3490135) (lf 16913399932))) (node (node (lf 29138736029715) (lf 8560262142083443769540) (lf 140203907735783) (lf 876568)) (node (lf 18143888220177) (lf 8043744303020015894674) (lf 8255135803) (lf 17046986878)) (node (lf 15906349229) (lf 121510733455517) (lf 3227943) (lf 15302459492)) (node (lf 12684992669) (lf 128108474179749) (lf 3539301) (lf 12684992669))))) (node (node (node (node (lf 1106053) (lf 34638576148511) (lf 1892455) (lf 3342697)) (node (lf 46731190542357) (lf 12175328519692063703106) (lf 132507191861423) (lf 86871887822876)) (node (lf 10625756950164884652048) (lf 102762974708232082422267924) (lf 17114816699) (lf 1638440)) (node (lf 7449485359) (lf 139103322218701) (lf 3522857) (lf 16913072252))) (node (node (lf 11074183301) (lf 1564833) (lf 9076870067985174806694) (lf 3219847)) (node (lf 47830433718279) (lf 14832738501) (lf 1007699) (lf 139648446742556)) (node (lf 1351717) (lf 103367511432038389123694614) (lf 70927023726655) (lf 14362001460)) (node (lf 11879702673) (lf 69825364418591) (lf 3408183) (lf 16107880534))) (node (node (lf 22541129293829) (lf 55531042021381) (lf 876643) (lf 86871082516496)) (node (lf 50029859676187) (lf 14966972559) (lf 8389566549) (lf 327715)) (node (lf 56627600613383) (lf 14564384969) (lf 3227907) (lf 15435874358)) (node (lf 11363716799950764785700) (lf 9371954918371161194702) (lf 3342667) (lf 15435915366))) (node (node (lf 7674638256168252850316) (lf 127007486189767) (lf 132507057627309) (lf 327704)) (node (lf 7010483411371519295630) (lf 132506252353681) (lf 17114783959) (lf 15301640227)) (node (lf 1532079) (lf 53332555767885) (lf 3490073) (lf 15436636262)) (node (lf 1548349) (lf 6913040483) (lf 3440993) (lf 1548349)))) (node (node (node (lf 1597587) (lf 69823216672799) (lf 108203214782563847118798886) (lf 3342701)) (node (lf 29139004465157) (lf 1794255) (lf 9372026984762365821102) (lf 10469408796)) (node (lf 15100813471) (lf 990910679573217476) (lf 70926889492541) (lf 15301640232)) (node (lf 7449468943) (lf 139103053717661) (lf 3260715) (lf 125358553464916))) (node (node (lf 2617319431) (lf 104466222547104) (lf 132506789404901) (lf 3441021)) (node (lf 47832446984199) (lf 1695823) (lf 679987) (lf 10603642910)) (node (lf 55528894308389) (lf 118211661586583) (lf 115457138711704186634616894) (lf 876596)) (node (lf 16174686381) (lf 123710025162959) (lf 3522871) (lf 126458870415456))) (node (node (lf 9740061023700435124228) (lf 125907840344261) (lf 1925347) (lf 13422952464)) (node (lf 85837127663781805736280084) (lf 53331750412305) (lf 7852433461) (lf 442403)) (node (lf 88859811120685952352403462) (lf 15101272265) (lf 3350935) (lf 16912449590)) (node (lf 34638307581975) (lf 70925010313249) (lf 3473749) (lf 139653412798566))) (node (node (lf 1543675923) (lf 7896134315035445444742) (lf 8855504637150434525356) (lf 1597464)) (node (lf 8191210140077751713934) (lf 5704933395) (lf 16510681304) (lf 1335403)) (node (lf 7315267629) (lf 68725987057693) (lf 3440927) (lf 16912449603)) (node (lf 68723570810925) (lf 1876069) (lf 3195235) (lf 68723570810925)))) (node (node (node (lf 4630585349) (lf 12819226783) (lf 128108608413863) (lf 3482023)) (node (lf 117108525670533) (lf 6241787981) (lf 1085498367919587504) (lf 13423050780)) (node (lf 303139) (lf 990910679573102740) (lf 114852565098911132447113276) (lf 1966120)) (node (lf 11745419407) (lf 69825498701915) (lf 3211569) (lf 16107864148))) (node (node (lf 4764917767) (lf 680003) (lf 15638257865) (lf 3383707)) (node (lf 10330320810210796666888) (lf 7449731143) (lf 2023635) (lf 116558836432926)) (node (lf 88255274378863047984037892) (lf 1777753) (lf 1148555360443547838) (lf 17046683700)) (node (lf 3959857203) (lf 123710025097375) (lf 3227973) (lf 138553498501216))) (node (node (lf 95118293082253) (lf 7822338331541218279556) (lf 68726792429613) (lf 125353990062096)) (node (lf 8117414157133615939724) (lf 132505178595473) (lf 8523800631) (lf 1638435)) (node (lf 26940786663433) (lf 14967087323) (lf 3547567) (lf 14227767363)) (node (lf 11437512780695877238806) (lf 106390194929471083827036192) (lf 3408215) (lf 16913358972))) (node (node (lf 10403111059) (lf 119311039013063) (lf 69826438291535) (lf 15033171992)) (node (lf 18144022437905) (lf 14430150867) (lf 8389615675) (lf 16912449571)) (node (lf 15906250925) (lf 139103322218715) (lf 3178789) (lf 14228717652)) (node (lf 12685107357) (lf 107598678076773038304280644) (lf 3424613) (lf 12685107357)))) (node (node (node (lf 9463472261) (lf 140200551768223) (lf 9076870068535266394278) (lf 3539315)) (node (lf 47830433718291) (lf 5167947789) (lf 958547) (lf 125354795368476)) (node (lf 1351843) (lf 103366625961301253300994070) (lf 139104999932092) (lf 548916)) (node (lf 1450033) (lf 69825498701855) (lf 3473717) (lf 125358687682646))) (node (node (lf 13355901063) (lf 1728707) (lf 16175145161) (lf 3539327)) (node (lf 10330573015638421438472) (lf 16040730831) (lf 1859795) (lf 126454441230366)) (node (lf 30239724216359) (lf 53332287332377) (lf 211114890608764) (lf 14227767350)) (node (lf 102266595197074) (lf 140202699579599) (lf 3342663) (lf 15772450916))) (node (node (lf 87420906365063) (lf 56630687948871) (lf 132507057823949) (lf 10469212184)) (node (lf 52231030431767) (lf 132505178579089) (lf 2089207) (lf 14362001443)) (node (lf 10920940888539839889416) (lf 1810525) (lf 3375385) (lf 15033172035)) (node (lf 8254890043) (lf 1013431976714764448) (lf 3539287) (lf 17047617662))) (node (node (lf 46730922074131) (lf 8560226109437932765320) (lf 132507192058063) (lf 1925144)) (node (lf 53328528777241) (lf 1744981) (lf 17114833147) (lf 426024)) (node (lf 15906218125) (lf 139103053766813) (lf 3309863) (lf 15436677222)) (node (lf 16980091053) (lf 1062977070778040516) (lf 3359079) (lf 16980091053))))) (node (node (node (node (lf 1597573) (lf 69823216705591) (lf 57731273482279) (lf 3178861)) (node (lf 29138736029701) (lf 1695949) (lf 140203773452495) (lf 10469269532)) (node (lf 10805829789) (lf 102762974726246480931749908) (lf 9372081034554964132026) (lf 14227767336)) (node (lf 4228243495) (lf 123709890863261) (lf 3162411) (lf 17047289982))) (node (node (lf 13221666949) (lf 1548465) (lf 1908841) (lf 3375485)) (node (lf 47832447000599) (lf 15906480325) (lf 1007667) (lf 10940039198)) (node (lf 29140078370853) (lf 119311441748167) (lf 69827243532351) (lf 15033172020)) (node (lf 16174686383) (lf 123710025195735) (lf 3424567) (lf 138552827412566))) (node (node (lf 22541666164741) (lf 11953868503918561476612) (lf 1007723) (lf 9664102416)) (node (lf 87421711769747) (lf 16040714383) (lf 8389566517) (lf 1335336)) (node (lf 56628540203047) (lf 123709622493385) (lf 3252619) (lf 876598)) (node (lf 11363716799950764785684) (lf 8265145767599913156766) (lf 3375445) (lf 15772467302))) (node (node (lf 7674638256168252850312) (lf 127008023060679) (lf 139104127590605) (lf 426008)) (node (lf 8191210140627843104918) (lf 1728595) (lf 2023657) (lf 15302156388)) (node (lf 1053944579064430754) (lf 68725987057749) (lf 3522841) (lf 1925187)) (node (lf 33539064504349) (lf 106993846205060452603936802) (lf 3490145) (lf 33539064504349)))) (node (node (node (lf 873787397950718084) (lf 11732696719070832476190) (lf 108203214755541699262988326) (lf 3211631)) (node (lf 46732801187861) (lf 1794243) (lf 9372022478413690945710) (lf 10469425180)) (node (lf 10805813393) (lf 990910679573217428) (lf 114852675792889672658419804) (lf 15435874344)) (node (lf 11879702695) (lf 139103053652125) (lf 3309867) (lf 126458065109076))) (node (node (lf 4764803079) (lf 1597507) (lf 15638257893) (lf 3506557)) (node (lf 18143619768341) (lf 5436465223) (lf 111830139851395718072385586) (lf 10603749406)) (node (lf 55528088969221) (lf 9076798002144061571270) (lf 115457101795695841518534718) (lf 1925172)) (node (lf 132503030833297) (lf 140202833862871) (lf 3178813) (lf 15033262176))) (node (node (lf 110510650499207) (lf 125908377215173) (lf 2056427) (lf 116557896908816)) (node (lf 85837127663781805736230924) (lf 53331750395921) (lf 2023543) (lf 1335350)) (node (lf 95668720124038) (lf 1008925627905638600) (lf 3416479) (lf 17046683702)) (node (lf 11437260579116744491030) (lf 106390194929471084095537232) (lf 3490133) (lf 1966187))) (node (node (lf 5570224147) (lf 8486430125394151096454) (lf 9298240007368015970476) (lf 1638424)) (node (lf 1318945) (lf 6107619411) (lf 2056315) (lf 1925283)) (node (lf 4094009381) (lf 68725718556749) (lf 3490079) (lf 16913031292)) (node (lf 68723570810909) (lf 59930430972003) (lf 3342691) (lf 68723570810909)))) (node (node (node (lf 2483200005) (lf 17114325167) (lf 127008828350631) (lf 3359091)) (node (lf 85771907383428) (lf 7315529805) (lf 1085498367650955440) (lf 116558702215196)) (node (lf 319523) (lf 1761367) (lf 139105067180253) (lf 16912449576)) (node (lf 16040452263) (lf 69825498701911) (lf 3375413) (lf 138552693194836))) (node (node (lf 4765048839) (lf 811075) (lf 16175145189) (lf 3408255)) (node (lf 10330573015638421454868) (lf 5302181903) (lf 2023603) (lf 117658348077086)) (node (lf 94569074278532) (lf 53332287348821) (lf 1148555359906676926) (lf 548918)) (node (lf 3557187603) (lf 140202833862815) (lf 3293509) (lf 139653010145376))) (node (node (lf 918828892453707908) (lf 8412634141899923931268) (lf 13429720636300764741676) (lf 126453501706256)) (node (lf 8117414157133615890572) (lf 123709085556937) (lf 7986798679) (lf 1638563)) (node (lf 57727112241161) (lf 14967070875) (lf 3383707) (lf 14228676692)) (node (lf 11437512784544503480342) (lf 123709622460577) (lf 3424599) (lf 17046683755))) (node (node (lf 12013756563) (lf 119311039013061) (lf 69826438291503) (lf 15301640216)) (node (lf 53328528793625) (lf 14698586323) (lf 8523833435) (lf 16912769148)) (node (lf 12684992677) (lf 123709890977949) (lf 3227941) (lf 14362935382)) (node (lf 16980091067) (lf 107598678076773038304280612) (lf 3457381) (lf 16980091067)))) (node (node (node (lf 10000343173) (lf 1144019321196232862) (lf 8781695141208057757862) (lf 3252619)) (node (lf 30238650343447) (lf 14027432133) (lf 958515) (lf 126454307012636)) (node (lf 1368227) (lf 103367511432038939215151126) (lf 1139548160517701820) (lf 1597492)) (node (lf 26941189333009) (lf 69825364451415) (lf 3506485) (lf 126458199326806))) (node (node (lf 13356032135) (lf 1859779) (lf 1925227) (lf 3211649)) (node (lf 1269787) (lf 14966972615) (lf 1859763) (lf 16107421726)) (node (lf 56628003282983) (lf 14564384981) (lf 3162371) (lf 14362001462)) (node (lf 33538661834773) (lf 122609976598687) (lf 3162443) (lf 16107995236))) (node (node (lf 96217938927759) (lf 56630687883271) (lf 132507057823917) (lf 10603446296)) (node (lf 86441664369572614550798358) (lf 132506252353737) (lf 2023655) (lf 14362632278)) (node (lf 10920940892388331913224) (lf 53332555817045) (lf 3408153) (lf 15033983072)) (node (lf 12819341499) (lf 1013431976446263456) (lf 3318163) (lf 139654889193596))) (node (node (lf 46732801122323) (lf 8560262138234951729288) (lf 132507192058031) (lf 1966104)) (node (lf 53328528777233) (lf 102762974726248130400632900) (lf 16980599003) (lf 442408)) (node (lf 1433647) (lf 123709890928845) (lf 3375401) (lf 1638507)) (node (lf 16980091037) (lf 1062977070778040484) (lf 3408231) (lf 16980091037))))) (node (node (node (node (lf 1335431) (lf 34638307647519) (lf 57731273252903) (lf 3244397)) (node (lf 46730922074117) (lf 1794253) (lf 140203773452463) (lf 10940022812)) (node (lf 123705863954589) (lf 102762974726248130400518164) (lf 2072701) (lf 14362001448)) (node (lf 7449468967) (lf 139103322218653) (lf 3195179) (lf 117661971955796))) (node (node (lf 13221798021) (lf 1548449) (lf 57731273498665) (lf 3391869)) (node (lf 47832446984211) (lf 15906611405) (lf 811091) (lf 10603528222)) (node (lf 55528357437477) (lf 122610110881991) (lf 115457138711704186634747998) (lf 15301640244)) (node (lf 132503030849681) (lf 140202833862875) (lf 3473719) (lf 139652339056726))) (node (node (lf 22541666230281) (lf 11953940561512599404548) (lf 1941739) (lf 9664118800)) (node (lf 102815008792731) (lf 8781650092566125265038) (lf 7852564565) (lf 426019)) (node (lf 56628540137479) (lf 15101272277) (lf 3293443) (lf 1925174)) (node (lf 11363716796102272647188) (lf 1843297) (lf 3391829) (lf 16108011622))) (node (node (lf 7674638256168252833928) (lf 118210990497927) (lf 139104127590573) (lf 442392)) (node (lf 8191210140627843104910) (lf 5839167571) (lf 2023641) (lf 15435874339)) (node (lf 3288703013) (lf 53332555767837) (lf 3490077) (lf 1966147)) (node (lf 68723570860085) (lf 15504023779) (lf 3514795) (lf 68723570860085)))) (node (node (node (lf 1089541) (lf 12819325087) (lf 108203214782563847118569510) (lf 3285391)) (node (lf 46732801122309) (lf 1053962173398220994) (lf 132507192107185) (lf 10469531676)) (node (lf 15100813469) (lf 972894631594852500) (lf 114852675792889672658419772) (lf 876584)) (node (lf 16040468655) (lf 1826911) (lf 3326251) (lf 14227955796))) (node (node (lf 4764852231) (lf 565315) (lf 16175145191) (lf 3539325)) (node (lf 13745439023113) (lf 7449747535) (lf 2056439) (lf 13087522846)) (node (lf 55528894341157) (lf 9076798002144061571222) (lf 1148555360443678942) (lf 1966132)) (node (lf 16174686353) (lf 123710025162911) (lf 3277119) (lf 15772418144))) (node (node (lf 110510650499205) (lf 125908377247941) (lf 1941613) (lf 117657408552976)) (node (lf 6936696433977169445004) (lf 123709085573321) (lf 8523800679) (lf 1335363)) (node (lf 22542605918217) (lf 6376104027) (lf 3449251) (lf 1638467)) (node (lf 11437512784544503578662) (lf 106389051217826615441096736) (lf 3539285) (lf 1966315))) (node (node (lf 10134659219) (lf 8486466157489704943750) (lf 9298226494919463764140) (lf 14227767320)) (node (lf 18144022470681) (lf 5839151123) (lf 8523849851) (lf 1966115)) (node (lf 7315365933) (lf 68725718556701) (lf 3211553) (lf 17046683715)) (node (lf 68723570745373) (lf 55531981545509) (lf 3375461) (lf 68723570745373)))) (node (node (node (lf 4630683653) (lf 17114325151) (lf 131407143297191) (lf 3391859)) (node (lf 1237015) (lf 6241755205) (lf 1085497268139327664) (lf 117658213859356)) (node (lf 417827) (lf 48934106488855) (lf 139105000063196) (lf 17046683688)) (node (lf 16040583343) (lf 53332690001951) (lf 3391797) (lf 139652204838996))) (node (node (lf 11208302727) (lf 1614019) (lf 132506789388489) (lf 3441023)) (node (lf 10330573011789929414664) (lf 14027448519) (lf 2056419) (lf 123155906297886)) (node (lf 125355399856260) (lf 48934106603545) (lf 1148553160883421374) (lf 1597494)) (node (lf 3959873587) (lf 122610245099679) (lf 3342661) (lf 126459138850916))) (node (node (lf 1171471) (lf 8412670172895966150788) (lf 13429788191944845393964) (lf 16107307024)) (node (lf 1302559) (lf 132505178579145) (lf 7986798647) (lf 14227767331)) (node (lf 10920688686960707141640) (lf 16846119067) (lf 3178761) (lf 14362001475)) (node (lf 4228358203) (lf 1013431976714764496) (lf 3473751) (lf 17047576702))) (node (node (lf 1220629) (lf 128107132035269) (lf 13503516619794991923246) (lf 15435874328)) (node (lf 53328528793617) (lf 14698602707) (lf 8523833403) (lf 17046683683)) (node (lf 15906218149) (lf 139103053766869) (lf 3211559) (lf 15034024032)) (node (lf 139100906021021) (lf 107598678058756990325784612) (lf 3506533) (lf 139100906021021)))) (node (node (node (lf 13221568645) (lf 1564861) (lf 9076843046387410583718) (lf 3449251)) (node (lf 47830836387863) (lf 14832771277) (lf 974931) (lf 16107405340)) (node (lf 1466531) (lf 103367511405016791359471638) (lf 139104060407996) (lf 1638452)) (node (lf 26941055115281) (lf 52232909938719) (lf 3522869) (lf 14362173526))) (node (node (lf 1122313) (lf 1613893) (lf 893035) (lf 3342721)) (node (lf 17044376608787) (lf 16040714439) (lf 1126035161941164210) (lf 138549069316126)) (node (lf 30239321546759) (lf 123709622509769) (lf 3187075) (lf 15033172022)) (node (lf 33538661720085) (lf 140202699579551) (lf 3244363) (lf 138553766936676))) (node (node (lf 113810124972175) (lf 12027736546106338197510) (lf 139104396091597) (lf 286744)) (node (lf 86441664369572614550765582) (lf 123709085524113) (lf 2023639) (lf 15033172003)) (node (lf 10994736881380318609442) (lf 68725987057755) (lf 3424537) (lf 15302418532)) (node (lf 12550824091) (lf 1013430876934635680) (lf 3375457) (lf 12550824091))) (node (node (lf 15944596496389) (lf 8560262142083443769480) (lf 140203907735759) (lf 16912449560)) (node (lf 53328528744465) (lf 102762089264516544363790356) (lf 16980598971) (lf 548904)) (node (lf 3288719399) (lf 139103322218709) (lf 3408169) (lf 1925320)) (node (lf 139100905906333) (lf 1044961022799544484) (lf 3457383) (lf 139100905906333))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf442af861f0bc5 0x178e277852a8abf 0xc723efc4d30416 0x8540b247e185ce) (w 0x128c29547e38422 0x18a42f847e5893e 0xc8424f831a8be3 0x156c2aa85d10637)) (q (w 0xce418d43218172 0x2240e247e7872e 0xcb23f4c1b10996 0x17423f5c4e30776) (w 0x18cc2d047ed8c66 0x7443f8c55b0fdf 0x1fce04481b1016a 0x1f7e1cd85390fbd))) (q (q (w 0x1784313c6290c4d 0xf443fbc50d0feb 0x1fee22883690ff3 0x57c104813b039d) (w 0x15142b985890266 0x429e85430a7e 0xcdc05a457389a6 0x12e429747fd814a)) (q (w 0x9412a47ff8966 0x145c185830d08b2 0x156a400c2f509fa 0x201618e88038fda) (w 0x16a429584a503a1 0x17642a785510c6e 0xea414748078baa 0x12ac18e48098766)))) (q (q (q (w 0x12e4186480b8942 0x6c40e8480d8a2e 0x13ec28b480f8152 0x204e271832e9023) (w 0x71240ac6330c61 0x27c3f348178102 0x1cc422c87268fcf 0x42c35f48198e5e)) (q (w 0x84c0b2481b8f66 0xd24390420f841e 0xd24337481d8e3e 0xd2c339481f8cda) (w 0x13ec28d48218cda 0x174431985c49047 0x209e31985de904b 0x185425646318c62))) (q (q (w 0x10cc27546158aaa 0x1eac3bb882989ba 0x20b630f85989057 0x175a417c2170a65) (w 0x20ce2ff88318c26 0x171a41ac7ef0b29 0x20e62f088378c52 0x20ee33684390ce9)) (q (w 0x1792413c8270ba1 0x187c2e445e58bce 0x20fe2518526907b 0x1462124c2490615) (w 0x16840e7484189f6 0x72424e81c09087 0x136c26f87a68383 0x211622c851e8393))))) (q (q (q (q (w 0x17022b3c5510acd 0x57c141858d0bba 0xbfc24d8306908f 0xd6c0f1851a85ff) (w 0x57c2a5858e860f 0x212627f81648b1f 0x165a425c38b0619 0x117c28f484d8c52)) (q (w 0x179c2ce484f871a 0x71c429c5cd10a3 0x172a42bc30310ab 0xfdc18185f50c26) (w 0x216e2f385cc90b3 0x17ea42bc4cb10ad 0x21762f785fb8c66 0xa3a27ac4f50a55))) (q (q (w 0x16340af485f86f6 0x218615284908b1b 0xaf41a982a3051d 0x146a431c3dd07be) (w 0x21961c384eb095e 0x323f2c7e50639 0x6ea357c6a50d5e 0x219e08e814d02c6)) (q (w 0x714416c82d0c55 0x2041b581ed0a22 0x187c3154869898a 0x21b6416851090d7) (w 0x104c437c4dd09d5 0x21ce1b5851090e3 0x15fa438c33310e1 0xf0a43ac5970c52)))) (q (q (q (w 0x154c2ed43c386aa 0xffa43bc5ab0646 0x4ac33a8879849a 0x21b40e1487b8246) (w 0x21b626281ed06d6 0x137443ec34909d5 0x187c2ea487f8826 0x220e27d852e9103)) (q (w 0x18dc2d2c61f0b49 0x221e29581cf110b 0x1624444c61d0a85 0x5dc236488b8002) (w 0x16fa236c3fb07fe 0x222614180011112 0x14423fbc7f70799 0x6c40e147f58fea))) (q (q (w 0x223e30e85be911b 0xc6243fc87f0cd9 0x224e2688891872a 0x326064837b06b1) (w 0xff21acc46507f5 0x6c40e7489588ca 0x7dc0ff8164912f 0x7fe1c6885e83ef)) (q (w 0x14122a4c54b0a91 0xcac43384bf06ae 0xf407380e900e6 0x39e2f385d880e7) (w 0x4ac0ac432b8b52 0xd9c04683008a0b 0x11a40b2454b8996 0x146c27e84ff051e)))))) (q (q (q (q (q (w 0x7fe0ff81f70a3e 0x82c234c1050cb9 0x6c40fe81cf0456 0x7fc0c8818d0cce) (w 0x7fe33d8139023a 0x143422784910cf9 0x19fc29c836509de 0xd34131827303fe)) (q (w 0xf1c26e823909d6 0x189418a84170826 0x132c2ec85510b52 0x15542e2854b0cb6) (w 0xe5426883190ba2 0x21fc33782e704b2 0x1ca0ffc66510e2 0x82c4434073820a))) (q (q (w 0x13bc29c84d30736 0x19c4132866c90bf 0x19f20ffc68103fe 0xc9c1358273092a) (w 0x6440c68537057a 0xf408e8239029a 0x1374275841703fe 0x6440a641ff8826)) (q (w 0x21fe01e811d10cf 0x1aaa44cc83907a1 0xb9c3d1489b842e 0x71c0d88748913b) (w 0xc042e685510b3a 0xfec091845b113a 0x2241b284c307fe 0x6c418c873c913f)))) (q (q (q (w 0x4ac37e48a18942 0x1ff434b48a38e82 0x63411580ed020a 0x228c044811d029a) (w 0x71c0e281e303da 0x17442ae859d1142 0x17342aa854d0aa2 0x130c18085c50b8e)) (q (w 0x125444e48a18112 0x227c450814d031a 0x8aa44ec365023a 0x1254397489f83c6) (w 0xf1444e814d031a 0xc9c1a6827104e6 0x1134280828f09d6 0xe3c15e887f0a62))) (q (q (w 0xf1c26e82590472 0x105c209803d023a 0xbec0ff8871082a 0x22864338536913b) (w 0xf408e84dd113a 0xb9c180489d882e 0x1fd63fa83d09147 0x229624a81730921)) (q (w 0x3d43f3882707a1 0x9ac15e88a0914f 0x8e43c384eb0692 0x14ba450c03d023a) (w 0xc9c27548a9864e 0x228443388ab8a6e 0x13aa450c03d023a 0xcac18d48ad867a))))) (q (q (q (q (w 0x203e26c880e915f 0x22c624888a508dd 0xd2413984950f25 0x22d60c6814c9167) (w 0xaf413584eb1166 0x47411c887f0a6e 0x104c26e8315007a 0x59243fc89d082e)) (q (w 0x21fc45048b78a06 0x105c20984dd113a 0x1e1c1a4877490ff 0x227620984dd09d6) (w 0xc6c450c32b03a5 0xe5445cc0a50362 0x1d2439788bb89a2 0x9ac15b84950fb6))) (q (q (w 0x8e40a6818d1166 0xf409c811d04b2 0x22fe313855c917b 0x13ac43884171179) (w 0x227644e841309ba 0x2ec2b2c5530ac9 0x1cc34a48bd8c5e 0x6c442f88690d66)) (q (w 0x1c840b181930322 0x14e4277814d0e76 0x22b419387910f2e 0x47426e84eb113a) (w 0x1054209803d0272 0x1ce43f81ff0a0e 0x18aa44ec0830d15 0x143417f88c1907a)))) (q (q (q (w 0xff41ff844f047e 0x128c18048c38986 0x154431585cd0a22 0x17362cc859d0a9e) (w 0x150e2a285430001 0x17322a2c5551085 0x172418045cd8986 0x71431584ab0a9e)) (q (w 0x210e26185cd0a22 0x63424a82730f09 0xf408e84eb029a 0x1f6c20b841309ba) (w 0x22d424948c590fe 0x231e3d1803d023a 0x18ac286844f1122 0x17242aa854f0ba2))) (q (q (w 0x128425583010b8a 0x14e41b284c304b2 0x230c3cd45c989de 0x2242464c1230256) (w 0xb9c2688301104a 0x143422788c69197 0x71c2cc854f0c56 0x104c13285c91192)) (q (w 0x130c4658415082e 0xd9429c84ef04b2 0x3b445e454f90e2 0x124c227822b0a1a) (w 0x8aa2ccc191031a 0x1a4c0d7810d10ce 0x172608e80470c96 0x172408e85990299))))))) (q (q (q (q (q (q (w 0x130c20b8413007a 0x13bc42181ed03c6 0x153c43883650a72 0x1cc0ff8089118a) (w 0x71c25583008b33 0x8aa2e4c5970b8e 0x1e0245ec191031a 0x224462854f0b32)) (q (w 0x1c0a2a7c07303fe 0x232c2a7870704ca 0x21c412c8089118a 0x7fc03983650986) (w 0x1254150846e8a9f 0x78c28845998926 0x414312814d117a 0x1744354868b0aaa))) (q (q (w 0x232c44888a70106 0x1c8c17384d1072a 0x47412c871f04ca 0xd942618871007a) (w 0x1cc2a784ef0a72 0x21fc2a7873303fe 0x153e02380b880e7 0x1432308c58f0c21)) (q (w 0x154c2c1487f8532 0x16ae2a985aa8b07 0x224604481b1038d 0x1de22a9c5530b3d) (w 0x222c0af459f8486 0x172604485c89117 0xbfc091823f07fd 0x172604485c70b92)))) (q (q (q (w 0x130c2e6c5cd0389 0x16262c4815e914f 0x231628688c10601 0x189418084a30a19) (w 0xa0a463c4c30b8a 0x22a427545bf8b7e 0x13743c2878309f6 0x22a613284170826)) (q (w 0x165e2cb86290ab9 0x71a464c5f10afd 0x1fca466c4cb0112 0x233e269809d0416) (w 0x6ea44ec0891139 0x3a4358407580ea 0x1722468c0ed01ea 0x2740ea45c98c52))) (q (q (w 0x3ac35848d389a6 0x12fc38f8075119e 0x124c22f828f09fa 0x64c0c8818d11a2) (w 0x4740a6873902c6 0xc9c19483250efe 0x137411c878109d6 0x105420b8413007a)) (q (w 0x22a4134826510e2 0x1572075c1ff00e6 0x14f40004163906e 0x82c469418d8a7e) (w 0x1cc07587828327 0x171c18040eb84ca 0x1fb42ca43258a9a 0x13640528891063e))))) (q (q (q (q (w 0x1602193c4cb05ce 0x14f62b083298c26 0x21c412c83270e95 0x1ff4401831e864f) (w 0x14fe17384d9014a 0xf243df85c90ba5 0x22e429f812b063e 0x1d2c38a84d9014a)) (q (w 0x104c09c8259064e 0x1e941738871082a 0x1cc404484cb01d6 0x228418f432783fe) (w 0x136405281b1082b 0x160622688b68a9b 0x171e18081630169 0xc9a2e4c0a10171))) (q (q (w 0x13ec298432780e6 0x22d608e88b49153 0x73245bc2e71125 0x8040e6c1d50942) (w 0x804454873283ab 0x17642a885a9039a 0x29426c854d063e 0x219c454455185ce)) (q (w 0x4e408e85510f4e 0x1d340c888a88aa3 0x15462a8811d029a 0x2d4433c09f0d55) (w 0x7f445e80ed020a 0x1c64044854b0d1a 0x15542ad85c5029a 0x1cf417388b70ba2)))) (q (q (q (w 0x105c4388551023a 0x234612c84dd007a 0x4e41ca88b90e5d 0x22d424a87a309a6) (w 0xd34139855111a2 0xbec075832709d6 0xf41e384dd04b2 0x7fc43884170826)) (q (w 0xc9e1a4826a81d7 0x125445982b704d5 0xe543ed45518472 0x136415e88b91106) (w 0x22cc3a4872f04d6 0xc542a882590472 0xd243c348b389d6 0x15443d148d184ca))) (q (q (w 0x13ac19e84eb1166 0x22ec46887728aa3 0x154439d87210f2e 0x22d40a681911152) (w 0x47426e825909d6 0x105c209803d0272 0x7fe07581ff10e2 0x1e522a8c4d91171)) (q (w 0x3ae0ff80eb00e6 0x15562aa85a103a5 0x31406845a1813a 0x158c42881c490e3) (w 0xe5438b44998932 0x1cc3c148518e0e 0xc9a039c1ff04c6 0x1cc11c84eb115a)))))) (q (q (q (q (q (w 0x3ac20984dd007a 0x3ae26c841480e7 0x13140f6808d0b99 0x11dc08c861083ff) (w 0x6f41578189095a 0x178c21f816f03ce 0x143428883cd0a4e 0x18942ef86370c32)) (q (w 0x1764319861f0bce 0x22dc46585d10baa 0x13bc26284d105ce 0x1ec20dec39506ca) (w 0x9ac1a58273092a 0x22ac29b82bd09d6 0x8e408e814d0322 0x1c8a01ec03d116a))) (q (q (w 0x6463328721066e 0xf2139c8350389 0x1cc20b841309ba 0xc9e1a584ea807b) (w 0xf43da878509ba 0x7fa01ec41300e6 0x12a41fa41ff86de 0xa842494413838e)) (q (w 0x98c1a64415892a 0xcdc29f441784d2 0x173621d872e8a7f 0x107a2e8c36f0601) (w 0x175626e842d07ce 0x17ca2ecc34b0e71 0x209418045f390d6 0x11c32546118fc2)))) (q (q (q (w 0x18ce1a5871e8c3f 0x7ce0f981f902c9 0x1ce21dac3b50a65 0xafc24548258872) (w 0x11cc23a884690d7 0xe0c16a83de9157 0x22e646085129167 0x49c28985f307e9)) (q (w 0x1f3a093c4c108a6 0x1c7a2f9c77f0876 0x179c2fb48bb8b9a 0x232e22785189183) (w 0x1d02468c43b0e71 0x20243544825904a 0x17fa404c71d0e5a 0xebc1ee48d38c26))) (q (q (w 0x49e0f7812691ab 0x7be3b9843b0f25 0x1e0246bc4a50a59 0x214c18248d9885e) (w 0x17d630985f491b7 0x1462309c0c703c1 0x12dc29848dd88b2 0x238615083de91bf)) (q (w 0x238e21b82dd0929 0x106a2a4c5490001 0x16c03248e589c2 0x23a61f1840a91cf) (w 0x14c2409c3ad1025 0x20c43f048eb8b02 0x23042b145ff8bfe 0x23061c783da9063))))) (q (q (q (q (w 0x23b60fd81f502c9 0x1746265808d0ba1 0x2302308c2e70c21 0x12042c048c186b6) (w 0x16ca477c5370a66 0x223e1238283111e 0x16040b282190a65 0x14d425785368433)) (q (w 0x1aec05487428a6b 0x6ee08f81ba8a6f 0x9ba246c4490919 0x1124244426f8472) (w 0x9b611c826c8913 0x9aa11ec23d07d1 0x8ec17c426b8472 0x95e11b825685f3))) (q (q (w 0x952129c23704a5 0x4740a64255846e 0xfa6224848a829b 0x11ba235c44708d5) (w 0x46c09a446f888e 0x4de08d8136826b 0x1d2245c4df1159 0x1124435407583be)) (q (w 0x115e21f845683bf 0x52a22ac43f08a9 0x4540a4414b822a 0x91e11782468293) (w 0x91212fc23104bd 0x110423b4245845e 0xf9622183e488ef 0x2242099c1130265)))) (q (q (q (w 0xcd445b486b8996 0x201e26988069123 0x2002431c23710c5 0x13043fd428d851a) (w 0x1fee26988868983 0x23120dec3350379 0x110445548018986 0x15ce0898572910f)) (q (w 0x22a3c5470001 0x16140af40018a82 0x16162c3815e8a83 0xa0a0afc58b02bd) (w 0x170414145878b7a 0xa0e2e182828b17 0xf922dec5ed07c9 0x185c25643e58bd6))) (q (q (w 0x170e30d84ac8b83 0x1702256c6190959 0x179c2b145c18c52 0x15b62f3856c8ac7) (w 0x161a2a0c6210a81 0x188c00045878c42 0x161631185848003 0x15d21f2c62307c9)) (q (w 0x18742bc45758c3a 0x16ce30e85b28af3 0x57a2dcc61d0b71 0x17742da415f8c1e) (w 0x151e2ee85468b6b 0x322c5c5dd0b15 0x8dc006423b8476 0x8b6116800c846f)))))))) (q (q (q (q (q (q (q (w 0x3211cc2390019 0x1d7c00645dd8e02 0x17ae3a8800c8bcf 0x322f6c7550019) (w 0x1dc4006460f8eda 0x18663b4800c8c2f 0x3230dc7590019 0x1d8c006461d8e6e)) (q (w 0x188e335800c8c43 0x32314c75d0019 0x1a44006466b8e3a 0x2e005828e801b) (w 0xa3a348c6d1051d 0x241474005800a 0xa3e37686908013 0x1d211ec1210479))) (q (q (w 0x1b3c1164075823e 0x16f608c85bc845b 0x17721f2c11907c9 0x1b942f345dd8d8a) (w 0x17ae36a85ea8bcf 0x183a2f6c6d90bd9 0x1be430b460f8dea 0x186637886188c2f)) (q (w 0x187230dc6dd0c35 0x1ba4310461d8d9a 0x188e33086228c43 0x19aa314c6e10c51) (w 0x1a1c006466b8d92 0xa36143828c801b 0x104a0dec5390379 0x6cc44544138256)))) (q (q (q (w 0x7040e28129036a 0x10dc12682808d23 0x16ac0e846cf85ba 0x146a376c63b0da3) (w 0x12e4380c46b02f2 0x20341868313054a 0xa64423471d86fe 0xfd41fb843f02d6)) (q (w 0x1c0638085168e6f 0x19a3a8c8070fc1 0x16c4122475582f6 0xbac17488888eb3) (w 0x2ec0b182fe8ebb 0x146c0b988488ebf 0x129445347638a3e 0x50c44547699086))) (q (q (w 0x13ec2994143827a 0x6a40d181648edb 0x1dc604c85428353 0x2ea27ac39309e9) (w 0x504474407f80fe 0xedc17b80c8901b 0xf2418040c989fa 0x210e0dc81d0876f)) (q (w 0xe4c1e840998132 0x138c3b6484986ba 0x226e44d874c914f 0x229e1df8217114d) (w 0x146a455c09d0171 0xe2412448ad854e 0x231609f81d2916f 0x1f5c00280090c2d))))) (q (q (q (q (w 0x14402780668c2f 0x13602688e6809f 0x1b8a473c2170455 0x23c6089811907ea) (w 0x742050c0a10ee1 0x57c2d74771813a 0x8aa0afc1d7041a 0x8bc17e420d8402)) (q (w 0x181422b45af8466 0x1642479c43f0b0e 0x73a2c8c1a10a82 0x5ac22b48f5840a) (w 0x23d60db88f491ef 0x5c12285490b6d 0x6040e748f9845e 0x23f608488e691f7))) (q (q (w 0x103247fc10511cd 0x5fc47440338066 0x9043ae41838306 0x16be2d7830105fe) (w 0x1afa018c0310065 0x1252019c7dd077e 0x1184107490188f2 0x111422085269207)) (q (w 0xf4c1578526920b 0x9c11b42af8732 0x172602085c8920f 0xc0200ac01502b5) (w 0x179a036c07b00da 0x1ee002800b0012 0x5722f3c14f03a5 0x241a29ec0bb0a7a)))) (q (q (q (w 0xcc41749078236 0x191a019c7dd0d7e 0x14aa417c749035e 0x2740e949098732) (w 0x243623f88829217 0xb4c23d8269058d 0x8e2134c3bd00be 0x6ac11542c78016)) (q (w 0xb4e10b810511de 0x162e2c5860908a9 0x18261158903092d 0x2c00280090c35) (w 0x156402c461b8f42 0x156626b880c80b3 0x23aa3d0c7e311dd 0x23ae0d581a50fc6))) (q (q (w 0x8aa464c8c902b5 0x1822481c1af0212 0x18260d782e10212 0x109c40682b30819) (w 0x20360a084d707c6 0x23ac21884790829 0x11c4293490f88f2 0x2e43f881929223)) (q (w 0x10640ca81649227 0x118425b84ff083e 0x244a48ac51f0a36 0x22143ef4913813a) (w 0x146248bc1930fbf 0x24483491989fe 0x246e0028254920f 0x11e429784b70835)))))) (q (q (q (q (q (w 0x12dc20c491d885e 0x247423c80730a5e 0x16ac300491d885e 0x2e43f881cc923f) (w 0xe641c985be9243 0x15162a2857c8727 0x185e3eb800b0c2d 0x1f5e179833d0619)) (q (w 0x248e3c283bf0d61 0x2ca492c32902b5 0x24a62d489278ac6 0x592495c35b07a1) (w 0x156a496c1ab034a 0x99c16345a18b42 0x2430c426784c2 0xcb2163c7cf0016))) (q (q (w 0x8f21dec261077a 0x7c13c423d8896 0x95c13c401f84fe 0xf4441c83008c33) (w 0x24c60cb8488925f 0x149a456c8ad1081 0x24ce1e886318c62 0x204249ac4ef0a4d)) (q (w 0x18a49bc45f0712 0x14320d3c1a700ba 0x136c27548bf917e 0x24ee15282549273) (w 0x151c050814703a5 0xbfa49ec58d0b12 0x24f249fc243010e 0xf420d493d89ae)))) (q (q (q (w 0x136c2908419007b 0x104415f826c9283 0x19400d8054857f 0xb3c1ee401b80c6) (w 0x9ba208c3b300ab 0xbe425f426f857a 0x250e22c851685f3 0x23aa4a2c35b07b5)) (q (w 0x125a4a3c4e108f2 0x209c18e494988b6 0x16c4123482787a2 0x1cc20d4247831a) (w 0xf9c1fe45b18832 0x10b41f383fa9297 0x253e26885e2929b 0x208a4a8c4d50fc1))) (q (q (w 0x16c24a9c1fd0716 0x255626e842d07ce 0x1842419c8330819 0x136c3b6495789a2) (w 0xd14126830a92b3 0x1c241a5870292b7 0x257e1bf851e92bb 0x209a4b0c2dd092d)) (q (w 0xd7e1af839105da 0xc024b1c2dd07b9 0xc7a1a7c34f06a2 0x941864351814a) (w 0x20405a40258616 0x259e42981c492cb 0x25a627084790a5d 0x8b600580050459))))) (q (q (q (q (w 0x147a0bbc1770269 0x7f428d496b83fa 0x25be126830e92db 0x25c623f83c10a69) (w 0x146200fc01f0c31 0x186623384fb03f6 0x17e2368c6d10bb5 0xcf419749738aa6)) (q (w 0x10ec49c497589be 0x18542ca81c492ef 0x25ee0d8877092f3 0x132c04688db0389) (w 0xc3a46dc22f0466 0x25d24bec30d0546 0x25dc3b3497f8776 0x1d3a4c0c76f0e9e))) (q (q (w 0x10bc27549838696 0x10b4437498589ba 0x8c40528322930f 0x82c4bd43238466) (w 0x1d5c1d786ad1313 0x170c07385ab0646 0x8cc0d884c5095a 0xe3c27784d3046a)) (q (w 0x263621d87669317 0xee196803b065d 0x263e26f82f3067a 0x16a24c8c4df09d5) (w 0xd0427549938ada 0x43c1ed499589be 0x266608383da932f 0x8cc26580890605)))) (q (q (q (w 0x24c4299499b845e 0x2634275452f8a5e 0xce40a0854c9263 0x8c438d86690dfe) (w 0xce41a8454d8466 0x263626c82330462 0xea4cec48f0455 0x74201dc4af0972)) (q (w 0x147a4c9c0dd1326 0x6c42e048e191c2 0xf6616a83d8933f 0x8b24d0c24d0625) (w 0x116448c422d8012 0x8b63b2822c9233 0x8b23b2c9670605 0x14d24d1c3a50756))) (q (q (w 0x168a4d2c2b90576 0x7b446d49a78b82 0xe0c1c2876b0d1e 0x12e428b48db86b6) (w 0xa7614e82a10616 0x6c419180a50da1 0x25ec02389288647 0xeb43b784d30dfe)) (q (w 0x1364191497b813a 0xc8e1c7897b0eae 0x82c3b782271045 0x1ab434780810646) (w 0x444085810f0c92 0xe0c1eb83df01da 0x2602191c7350cd2 0x25ee3b587351316))))))) (q (q (q (q (q (q (w 0x236e1be88db0ea5 0xc8c46d897b07ad 0x1c6c39a86690362 0x2a443b880e8647) (w 0x21de3b786ad0416 0x8cc11883a70752 0xec443b48db871e 0x8c446d822d0766)) (q (w 0x268c3ab838f0466 0x24a243bc4d70e36 0x204023890b013a 0x42c34786490d5a) (w 0x1bfc08781410222 0x1c6c0d880ed09ae 0x21dc1ee86690e6a 0xc8c3b389850ec2))) (q (q (w 0xb743b343238e6a 0xc8e4c183230e9e 0x24c2324c43b09d5 0x1d82347c34309be) (w 0x1cd4275854d09ba 0x1d5c21d83230eb6 0x1c6a2a6c7670d1e 0x15341a487531336)) (q (w 0x26342e988370672 0x1a3c3ab83230eb6 0xc8e3a786690e6a 0x9e22a6c2d10929) (w 0x9b4196468f849a 0xbde17b832e8d5b 0x5de1ff817707f5 0xb7414044bb8976)))) (q (q (q (w 0x1bfe1bf830a8503 0x1ff239ac3b11219 0x202c0e947538112 0x1400585ec8eaf) (w 0xfa22f6c7910012 0x96c44843e9831e 0x81410488468eb7 0x1e461a384ea8ec3)) (q (w 0x14e41b284ef0ff1 0x9c09a47f98986 0xff41fd817510ef 0x11644228517096e) (w 0x1f4047854882eb 0x240058622908b 0x22311c67b000a 0x74233dc2cf05aa))) (q (q (w 0x1fbc05284d91016 0x7740b248918fda 0x77628d851702f2 0xb1e3e78005058d) (w 0x2592038c0710375 0x7b443941bb81de 0x7ac288487389de 0x12dc0fe851891b7)) (q (w 0x9261be8248921b 0x15d405588c50265 0x4ce2c685890a8e 0x1b4a2bac2ad04bd) (w 0x10ec36949318872 0x20fe41f831c92f7 0x2ea4c0c3f70dc5 0x2940e94983808e))))) (q (q (q (q (w 0x13ac259896e9317 0x266e24d831c931b 0x11e44d1c4e11151 0x221644285289353) (w 0x1b4a197c4b9065d 0xe5429349ab8686 0xd9445149ad89de 0x9c613883fe9147)) (q (w 0x2ea4d7c4790b31 0x8fc4c049b181f2 0x44c1a4830f12de 0x1b1c26286d30232) (w 0x109c43786e69303 0x10941a4896f0dc6 0x1dc4c086d30d86 0x45c2e082e5038e))) (q (q (w 0x1b1c26281190226 0x1b0e2f8884d0dae 0x24e22a6c47f0a99 0x13bc37b86e78692) (w 0x1b4a4c0c6d3084a 0x24c447849b38692 0x44c08b81c30a12 0x23c64c086c7098a)) (q (w 0x1bdc47886e70da5 0x1b0c42685f109de 0x262c36546c38dae 0x1b0c2d18117022a) (w 0xa841fd46c38cbe 0x45c08a898a8da7 0x23c623c8940822b 0x44c43588350229)))) (q (q (q (w 0x197c36189418d8e 0x5ec23546c38d96 0x250432f49818552 0xe1c28d49418d96) (w 0x1fbc08a865e9317 0x78c03b81c10b2a 0x12cc28d830d0d96 0xd1c1bf8791095e)) (q (w 0x250436b86c70226 0x1a124dac6c30de6 0x20428d86858716 0x126c0e181c703c6) (w 0x136c37b8395063a 0x1b1c0898117095e 0x1b0c37989410dae 0x26cc27546f78672))) (q (q (w 0x16a442680e70dee 0x197c08a80a50b46 0x1b7c4a086d70d96 0xc244a646df936a) (w 0x78c342851e8def 0x71c0e1844f0102 0x168c42685f107ea 0x45c264865f022a)) (q (w 0x1b5c36381190226 0x1b0c37986cb1282 0x1b8a089c6df084a 0x44e36f81131262) (w 0xf7a08ac48111d9 0xd141ef41178572 0x128c449411985ba 0x1b2a157c2af055a)))))) (q (q (q (q (q (w 0x23c2089c11309b2 0x26ac36d465f885e 0x1b6c26f84eb0226 0x44e377897b0226) (w 0x1232342c3650ed1 0x1b0e24984970576 0x2382129c02704a5 0x7f442746c78706)) (q (w 0x16f611a85bc8d97 0x25d211ac23507c9 0xd1436743e585e6 0x1b5e0d788fc8d9f) (w 0x16c236dc4e11239 0xbcc4bf45b189ba 0xa7614f829c8dbf 0xa32371c4db0a65))) (q (q (w 0x13ec456428d86ee 0xd4626c83508ddf 0x26b2379c4c510e5 0x138448747698a72) (w 0x104e2648412909f 0x20fa3abc4d90ead 0x12c4210483f89a2 0x109c2ac441d883a)) (q (w 0x156629c86f28843 0x213a379c4d10ed1 0x10d40ba42898512 0xd741b1828282eb) (w 0x4ac26483f68ed3 0x7ac2c8484f87c6 0x241a439c11303ce 0x187c33648ad8016)))) (q (q (q (w 0x147c4c080d491c3 0x1ac018888a91e3 0x71c0e1818103ae 0x154c44b81d302b2) (w 0x135c0d885ab0b06 0x70a0c0c1130282 0x154c0c0815902d2 0x6060a081b10b06)) (q (w 0x60c0c4854502b1 0x10840a084d7084e 0xc403585468307 0x71c1fb81d3002e) (w 0x15f442685f10fde 0xc8c0d884c90afe 0x109c09584d707c6 0x71a00bc1130282))) (q (q (w 0x6c42a981810022 0xbac2e140318646 0x23dc2a3824509e2 0xfd439b80130532) (w 0xb401885f907ee 0x181400b815b02b2 0x13242c685410b6a 0x109c206880d0646)) (q (w 0x60c1f184d70282 0x1084220812b0362 0xbc42e141818226 0x1d742e142f189f2) (w 0x23cc2d984f3048a 0x13c608982990b7e 0x170c0c682e90eb1 0x60427884f905e2))))) (q (q (q (q (w 0xfdc1fa829902d6 0xc8c26480310bf2 0x5642108441101a 0x109c206815b005a) (w 0x44c1f184d70282 0xbc62de86148063 0x91a278c131038d 0x6b424b42478226)) (q (w 0x214c0e044f988c2 0x14641ad81e30602 0x5040e945458a2e 0xa96152851e8b67) (w 0x16d63f787ed0ead 0x1cde1fe82a304a5 0x13240e3897307ed 0x2d440187e0901b))) (q (q (w 0x75c0ec81ce9007 0x1ee3dd807a839f 0x2ec05c806b11f1 0x26c18e406b8226) (w 0x26c12d888883b3 0x214e08989510632 0x91c141836105f9 0x74a444c1130a92)) (q (w 0xbf2445c0a70372 0x189c41b836d10fe 0xe6c1cb87a691e7 0x1ad41ca86c08737) (w 0x3f4341439b8736 0x3dc32046438c86 0xf6a07bc64301e2 0x85c1da4117822e)))) (q (q (q (w 0x190e2f88412876b 0x23de10580a90399 0x211a47ec5bb04bd 0x241e089839d0742) (w 0xa4e1e9829307a1 0x1a42443c113110d 0x44c0a146918226 0x636089818c8287)) (q (w 0x1d72000c1130001 0x44c2a4475d8226 0x150e08985428a93 0x16322a3c1130a8d) (w 0x44c2c7458d8226 0x162608985888b1f 0x16122a0c1130a81 0x44c2d745858226))) (q (q (w 0x211e08988468b5f 0x23e22c8c1130b21 0x44c0af48f98226 0x28608980a082bf) (w 0x1d82487c1131279 0x44c42247618226 0x44e0898132908b 0x1d0a099c3530789)) (q (w 0x15ec0a4491d89ba 0x151c2c6457b8a8e 0x1e6c09587068a8f 0x24f60c685569263) (w 0x1d2c4a0c4db1105 0xd7449749738e9a 0x13743e543918722 0x294401497589b6))))))))) (q (q (q (q (q (q (q (q (w 0x25fe041897b89b2 0x188a4c0c5490505 0x188a4d5c38d06f6 0x203c32e49ad86a6) (w 0x26ce10082170cce 0x824442c885112d 0xa920a2c14508ea 0x4ac0e342a58546)) (q (w 0x198c33381b1136b 0x45608a88a8936f 0x26e60bd817901a9 0x8aa4ddc3370fc1) (w 0x7820bcc17902e6 0x7424dec4b7097a 0x26fe0d884d9014a 0x97a4e0c42b0835))) (q (q (w 0x225a4e1c5bf0b72 0x2740e649c58282 0x14624e4c141138f 0xff2226c447089a) (w 0x10d44e5c3fb10ee 0x586225844702c2 0x1ab24e6c565016d 0x1ab626f898f05e6)) (q (w 0x5863dd81610f9d 0x16323ddc4db0a61 0x5c0c1816f03ce 0x17c42fd81c307ea) (w 0x5642bf857d109a 0x6c43e984c90256 0x1d1c226872d0282 0xf8c21e819b044a)))) (q (q (q (w 0x5e3888161084e 0x70c102816f0301 0x213426781b1138a 0xfd42be85fb0fde) (w 0xf8c095857f0be2 0x158c0dd4161884e 0x10f60b081588307 0x113600b88290f89)) (q (w 0x70a2bec11107bd 0x4ac0d8815d10ea 0xd2c226458d8992 0x1dfc21985b10f5e) (w 0x5c3e2844b0892 0x112e05285b4802f 0x23f2226c0a50635 0x29c18e47118a92))) (q (q (w 0x4ac264843c8e5b 0x50a21ec4270282 0x1220dac1b3036a 0x124c3e74049927a) (w 0x5e00b84470892 0x5a223c24310a5 0xe541e640178be6 0x17ce40586ec8893)) (q (w 0x13240e146ed900e 0x8c09a47478256 0x11361ca844c8eff 0x16443d7c1b30385) (w 0x150430247c590e6 0x4b412183f68c0b 0x1f3e1d08282825b 0x1f4e2c4813f0a85))))) (q (q (q (q (w 0x214e04d80a30a91 0x13ce27981e70a1d 0x522439c2e711e5 0x2ac2a141498aee) (w 0x21d604785428aef 0x23ce02080a3016d 0xc7a47ec0ab0a91 0x24f6429854904ba)) (q (w 0x108444584411301 0x5fc0a544418282 0x1da20a5c15b02ba 0x13b4293476990a6) (w 0x41408786b6939f 0xac4009888e93a3 0x26ec1a7831f016e 0xb9c1808303052e))) (q (q (w 0x223e005866a869f 0xb4e16981f911dd 0x223e0028009111d 0x125a4e9c2d5058d) (w 0x250a4eac459086e 0x1ccc393872f09f6 0x76c30a49d78e62 0x56008801483b7)) (q (w 0x276622284430c29 0x115a0cec19d0b11 0x4ac20981c102de 0x6c4092857288af) (w 0x5a40ac45738256 0x1a320f8c1cb03e2 0xd842df49db83fa 0x67c0ce45bf86da)))) (q (q (q (w 0x5fc024815a833b 0x19a42a18589033a 0x1ebe0f387ae82ff 0x19a40a1817f02b1) (w 0xc0c14b824693bb 0x73c0bf49df8602 0x85c4d4417f82d2 0x2786394872f0d52)) (q (w 0x278e09281e90381 0x7440a0852505e1 0x5fc28242f183a6 0x11e44e0417f8256) (w 0x103a4e0c4e107ce 0x1cd4447440f8282 0x275c39783730706 0x1cd600b87250e66))) (q (q (w 0x1852447c4b707f5 0x121c44149d78a4a 0x29c42149e589c2 0x56a421c1b913ae) (w 0x222c2a480190026 0x279e233813493af 0x5923f1c0170fc5 0x5c4314165802e)) (q (w 0x83e00b820e90c7 0x7da2ccc0170b31 0x5c23641f7802e 0x7ce00b81f288db) (w 0x23b2458c0171161 0x5c10c48ed802e 0x1600b80048433 0x6a23b1c0170ec5)))))) (q (q (q (q (q (w 0x5c00441a9802e 0x2e00b800a8013 0x2452304c0170c11 0x5c4754915802e) (w 0x1e8600b87a091d7 0x24b248dc0171235 0x5c4a3492d802e 0x99e00b8266928f)) (q (w 0x19ea0eec01703b9 0x5c456467b802e 0x26be00b89ae915b 0x67200bc0170229) (w 0x150c024815311ea 0x6dc0ed40498cd2 0x1bc44e086e8822b 0x54e08e86e50df2))) (q (q (w 0x6de339810b0cb9 0x18720edc0050cd5 0x19ec30ec0050016 0x183e005860e8cd7) (w 0xb54167867b000a 0x2c00486208cf7 0x41434f4621800a 0x424082864091eb)) (q (w 0x270623884948c83 0x274434c810b0d05 0x27a622e87e293a3 0x76e005800903b5) (w 0x1776002800b0bb9 0x199a4f5c3e307e9 0x1aa24f6c7190112 0x183a4f7c65d0112)))) (q (q (q (w 0x1c92307c0050012 0x19924f8c6730112 0x27ce44e865b011a 0x1aaa4fac09f0375) (w 0xb041e249f78216 0x12524fcc76d1152 0x2400649fb8902 0x1772006c0050016)) (q (w 0x2430e45dd8012 0x214c15682828c3b 0x21c1e988490526 0xa4e1188395015a) (w 0xfd2223c4470e81 0x27dc39f4849889e 0xea41d981da93ef 0x27f6168848c8767))) (q (q (w 0x8aa4ffc3a90c45 0x7b445c4a01925a 0xc6245cc5d106de 0x39c2f287e10526) (w 0xd42149c4d105ce 0x58c3fe4a038ba6 0xd420b1c2e70606 0x29405a48339066)) (q (w 0x158c073834e940b 0x281e2d185a9106e 0x21020a4c2350291 0x176a11ac6ef08d6) (w 0x3d441349cd939a 0x1b8e10b86e29413 0xe5c5044a0b8d52 0x283600983029413))))) (q (q (q (q (w 0x16624ccc3871331 0x283e0f981f90902 0x282e1c783971415 0x76a06ec0bd01b9) (w 0x270a508c3730706 0x26ec18f83a1005a 0xb9c2ae85d3016e 0x26ec49e87ce863f)) (q (w 0x10721d0c2e7063e 0x216c1a747cf88e2 0x16542ce87ed0ac6 0x24f605287e9069f) (w 0x2d2509c4b107fd 0x6140af4a158b2e 0x18163028454942f 0x226250cc4710de5))) (q (q (w 0x22662a5836701f6 0xf323b2c4cb0ec9 0x1fa241cc3011072 0xb5c24b4a1b83c6) (w 0x258e1a58962943b 0x287e26a84d90e85 0x24f604484cb1279 0x260612e825b1301)) (q (w 0xc0a3e7c2590f9d 0x20dc0e389df0032 0x1f8200cc4cb109a 0x4c42a346d18da2) (w 0xc0412187688a8f 0xc023b4c2e70606 0x9740754945928a 0x86c4544a21828e)))) (q (q (q (w 0x145a511c4e1090e 0x223e232824b111e 0x171a44fc201113d 0x168a512c36701f6) (w 0x15242de4325864a 0x28a62ad80b4944f 0x7741b983830c39 0x13ec3b6848513ca)) (q (w 0x1b3439f89730e86 0x25ce4ba85070e9a 0x27961dc83c10c39 0xbe210cc3c10431) (w 0x86203ac075018a 0x146c28c89ab08ce 0x31633084fb03ee 0xf0431189ab111d))) (q (q (w 0x31410d89590772 0x237433e40c589b6 0x146c44389ce8433 0x1fa443581e302da) (w 0x176c07385530c72 0x8141ad835d06c6 0x1b44308831d0796 0x132c173839512f6)) (q (w 0x5b60d884d90112 0x176c28d85531435 0xb9c308831d06b6 0x86e26c80890996) (w 0x1fcc4df83c90649 0x86c1c785330402 0x132c17384fb09b6 0x16c217cc4d90112))))))) (q (q (q (q (q (q (w 0xe82192c6391222 0x90c3f787ed1086 0x1d942ca884d0482 0x22426582e70fd2) (w 0xd761ce81b109b2 0x90c1d0c5fb0061 0x5840e3880d0b2a 0x6c4265812b07c6)) (q (w 0x15ce09485728793 0x1223b2c8a10639 0x5840ad8031123e 0x5040d8812b087a) (w 0x223e0558a209087 0x216c18e88c10601 0xb9c2ca859d0fda 0x23060fe898a9143))) (q (q (w 0x17142d581150ae5 0x216c2a541158b9e 0x289c08a49118b3a 0x154c0e281c70252) (w 0x19f208ac1b10b9e 0x196c1ad81fd122a 0x224c2a5830104b2 0x16542ce87ed10b6)) (q (w 0x19dc33084cb05ce 0x45409489de939f 0x2ac4e789b7038e 0x132c33482e7014e) (w 0x208433181b109a2 0x1374336843309d6 0x12dc1ff41158cee 0x146c33a8123047e)))) (q (q (q (w 0x7f44db81c70606 0x174c32d8553106e 0x1f841ad83670bb6 0x132c17381150c22) (w 0x20841ca81b109a2 0x1374336843309d6 0x245447841158cee 0x96438882ab1356)) (q (w 0x273e33b86610cd2 0x24541ab84170c45 0x23c4068851b0d96 0x2432068c1fd0cc2) (w 0x98c20f83e11092 0x5fc09c80d11356 0x160c2a985f10386 0xc642ed85d30b56))) (q (q (w 0x6c41f5812b139e 0x2ac0fe866d0cee 0x5fe054865d020a 0xb0403a820f01c9) (w 0x14644d5837b08ce 0x4140fe86610a36 0x21264d5876286af 0x1754155822b032a)) (q (w 0x14b412c87110402 0x17042e986351126 0xf9c238835709da 0x5fc33a85bd12aa) (w 0x2ac32e8845020a 0xc5417d80970152 0x1344265866905ce 0xe541a586610362))))) (q (q (q (q (w 0x19b421984eb1042 0x23c03b867709ba 0x6564f981fd00fa 0xf844d58263083d) (w 0xd5e1f583f501a2 0x17540c784171091 0x5bc1ab867512aa 0x15cc2c4822b0386)) (q (w 0x154c2f88543020a 0x4e409f865d0b56 0x82c10485db0ba6 0x1f843b28201040a) (w 0x27cc0fe81950da2 0x45403b808f00fa 0x13ac410834b072a 0xb9c17d866d0866))) (q (q (w 0x6c426884cb0cd2 0x19dc26e86610cc6 0x4e412c80ea822b 0x33a0cac41b0832) (w 0x119c09a80750042 0xdec1fd83ff0a2a 0x8425b82188043 0x19d441d81fd047e)) (q (w 0x7c40e14021820a 0x154c4e282050ae6 0x1d60d885ab0b06 0xbf401084af0431) (w 0xb9c18a82fb06b6 0x8633a81fd0996 0x173c01081750cf9 0x1d94054865d00ea)))) (q (q (q (w 0x1dc0a08507072a 0x210c33a89f3011a 0x6342d684cb09a2 0x6c44478669011e) (w 0x27c2010c07d05ce 0x20ec010882110ca 0x1f44f9884303fa 0x223c26884cb011e)) (q (w 0x2832010c2e70362 0x56c2ce804910b6 0x8142b981c702b2 0x642d1857f138a) (w 0x5040d884cb0cd2 0x6dc4a240498792 0xe8c41b88210ce6 0x1d942d1838f072a))) (q (q (w 0x8402480a71116 0x6c444784d10996 0x198c08a814105ce 0x1a344ed898a8043) (w 0x199a024c4af0e7e 0x5fc36840218042 0x13ac33a8201071e 0x10cc4aa85311106)) (q (w 0xb9c17d8677090a 0x23c03b84db0996 0x19cc41189ab00fa 0x13ec4f981fd1316) (w 0x199c0d884d90cda 0x17bc2c183a080eb 0xf8c09583f50bf2 0x1f8c4fc41158362)))))) (q (q (q (q (q (w 0x20ec33a80c50c32 0x13ec4c584db0cc2 0x19b40fe882306f6 0x1d408a8666818b) (w 0x2104227808f0996 0xc544f980c503fa 0x5fe30c87e280eb 0x208a03ac0750cc5)) (q (w 0x152c1ad865b03fa 0x208a0c6c4cb0602 0x12141f38895135a 0x1db433a812303c6) (w 0x26dc0e381c50a62 0x173c2d585531366 0x10cc2758821031a 0x136c27d84cb05ce))) (q (q (w 0x6de33381b10cda 0x44c46e817d0911 0x49409481e30582 0x14c43b681d70cea) (w 0x222c4db81c7038a 0x16ac2a989b3138a 0x6c426c84fb0cd2 0x11aa089c6770282)) (q (w 0x89c00b84391166 0x145c49c821f03f6 0xd6c33988211046 0x44c2e78301031a) (w 0x132c1738667036e 0x19b426d84fb0cc2 0x198c34080750227 0x121c29840218042)))) (q (q (q (w 0x1a7434388ed0fc6 0x1d627d81fb03fa 0x13ec29882c10ed9 0x860108664831b) (w 0x132c04688550a95 0x75e1e58956836f 0x132c1ca80a512f6 0x15e40ce41f18112)) (q (w 0x23340a5815d0366 0x15742b0884d0652 0x11c40180bb0146 0x171a0a5c08901fe) (w 0x1aac1ad809f01ea 0x23b427f86090a36 0x13e424a847d02ca 0x52c323882f05c2))) (q (q (w 0x7c43a086cd0256 0x134417384cb0112 0x6762198403072a 0x1dc210cc0ff0a9d) (w 0x8ac354820111ae 0x11c423e88ed0c12 0x19140d782e1092a 0x16ac2b286390432)) (q (w 0x2943f085db01ce 0xe5426886c90e32 0x39c19242fd8866 0x86c3f084b709da) (w 0xc961ca84d1014a 0xd5e04f80f51005 0x9d443b81ab092d 0xf9c1d0c3fb07fa))))) (q (q (q (q (w 0xf8621984590797 0x1824095814b0c8d 0x276c3a086cd0d56 0xd5c0ce8899064a) (w 0x8417382fd0112 0x10cc201839509a2 0xc960f883248297 0x52a20dc6fb0dfa)) (q (w 0x84219841b07c2 0x1cbc19287488297 0x13ac21980210296 0xf840ce414b8866) (w 0x10cc20d81f10e92 0xc9610c8644833b 0x1a2c2ed810d0aca 0x1c64052897f0fc2))) (q (q (w 0x414346441f81da 0xd5c4bd88990d56 0x3b420f8089033a 0x10cc275841b0296) (w 0xe54268802105ce 0x1d240f8872e8297 0x53c1f7870a833b 0x20dc05b886b0606)) (q (w 0x39c25685650aa6 0x1d9427685db0ba6 0x2940d8821b0fc2 0xfbe04484cb05ce) (w 0x10bc397841b8e72 0x52c1a684eb085a 0x1344010831505f6 0x8aa0a5c395078e)))) (q (q (q (w 0x195437481fd0352 0x5b427f82010d3a 0x1d4451280ed01fe 0x7c44bd83230436) (w 0xe5426882e7014a 0x200a0b6c0890996 0x132c1ca84d103ae 0x17c422b41a98112)) (q (w 0x17d422b41d7909a 0x1da42e785cb0aa6 0x182c0eb85d30eb6 0x2164120824310a6) (w 0x132c17383e30256 0x260a0d4c1a90112 0xb8424b41d781fe 0x115e275834d03e3))) (q (q (w 0x75c323882f104a 0xd6c18085cf0aca 0x6a43a0845902ea 0xb9c18a82fb033a) (w 0x22426583c70a0e 0xc0a235c6fd0646 0x20dc3f68175088e 0x156c1ad83630146)) (q (w 0xe4449788030aba 0x182432380ff03ae 0x1b3437e832305ce 0xd341b1c3570d56) (w 0xf1c18a82fb09d6 0x22644ed874911a2 0x1344173874308d6 0x5b404484cb072a)))))))) (q (q (q (q (q (q (q (w 0x27021c8c0210296 0x191420581af05c2 0x12a438f82190876 0x5042da87650ab6) (w 0x234c37d840b814a 0x1c6405287e10bae 0x1cbc223c2e70e52 0x52c1c884d1072a)) (q (w 0x904181414b8042 0x1674426885b063e 0x21aa18fc12b10d6 0x168c503884d0256) (w 0x132c05289bf0723 0xb9c18f446b8112 0x29404484cb09a2 0x1ce41ce8779063f))) (q (q (w 0xd2c39f44898646 0x1d8a28ac3ef0836 0x78c1ad822b031e 0x255c0ca820101da) (w 0x6c4235897b127a 0xb9c370873f014a 0xc8c04484cb09a2 0x15940a780b68a9f)) (q (w 0xd3c3b285db10d6 0xb9c05281b10fc2 0x1f822bcc0890996 0x15e439c457f939a) (w 0xfac1f3854f0696 0x13ac19184d10a2a 0x1cfc18f87a88a2b 0xe7419184890696)))) (q (q (q (w 0x48c13885d48a9f 0xd3c0e9886b0272 0x1cfc05281b1140e 0xc8c04484cb0696) (w 0x156a138c3e707d6 0x53c2c780b705e2 0x8240e9886b024a 0x11ac503834f040a)) (q (w 0x134417380a50362 0x1ce4178c0890996 0x14542a783eb04e2 0xc8c20184d109d6) (w 0x10b4244841a84e3 0x100c26882710866 0x8240a484ac84e3 0xfac27680e70056))) (q (q (w 0x1f842bf87650da2 0x134417383ef0436 0x6c405280890996 0x52621983268057) (w 0x9c613887090e06 0xf2420dc2f10af1 0x224268873f0f56 0xfbc3a444898646)) (q (w 0x12b621c843b09a2 0x224276c3c9063d 0x10441b9866a8a2b 0x1aac45983db07ba) (w 0x13b4178454f93ee 0xe3c1d1839d0a9e 0x2241a584eb095a 0xbc613884890646))))) (q (q (q (q (w 0x12b639c83c90ef5 0x1ce420dc4d10835 0x22417884ad09db 0x1772178c32304e2) (w 0x1b1c1ed84ad86e6 0x1a9c0f1810b0822 0xe3c1d183e306ba 0x13ac21c83ef0e16)) (q (w 0x1c0c05284d10696 0xbc438687090dfa 0x1c92138c2710646 0x173427542f18292) (w 0x1c7c13887250696 0x52e010814b04e2 0x22644ed83630e91 0x132c1ca84d105ce))) (q (q (w 0x13740b687430112 0x21da138c14b0042 0x23741fd83fd03f6 0x1d042d6c45906c7) (w 0x141c138819d0352 0x1d0c19184b1095e 0x8426e816d0dfa 0x5b43a4843b0296)) (q (w 0x1ce4010814b09ba 0x52c26e802102da 0x2942ff840a833b 0xb9c39487190e5e) (w 0x1d920d4c39509a2 0x2940a08611093a 0x13740d4427185ce 0x1bec0ce814b0042)))) (q (q (q (w 0xe7428a419d833a 0x6a6268841b07de 0x216c0e083070601 0xfd42fc85f70aa6) (w 0x4ac1f18545089e 0xb9c0d487430e82 0x6a604484cb0646 0xc1e4fb84110d55)) (q (w 0xc1c2a783a90c39 0x3bc40143078d56 0x134404f83a30817 0xc1e45983068a2b) (w 0xc1a276c32309d9 0x145427689f70696 0x6a41f5841b0092 0xc8c26e84af0912))) (q (q (w 0x84044819d0296 0x1044256851a8093 0x1c0c0f1834b1166 0xe8c35383e306ba) (w 0x17720d4c0a50436 0xe0c1b984e70822 0x24f40f1851b0e06 0xe8c353810b0352)) (q (w 0x1bf438680a50436 0x134401080490e12 0x52c19184dd095e 0x3b41ee4049833a) (w 0x9c42e382cf071e 0x262c1ad8a11113a 0xd2c05282e70a36 0x104450883da8353)))))) (q (q (q (q (q (w 0x42c1a588b30766 0x1a2c28a86a904e3 0x13440d481fd113a 0xe8c10586d08353) (w 0x6a4354849d059f 0x294268872904e2 0x137425787250e3e 0x6740a580210e32)) (q (w 0x12602486fb0092 0x158c42d83b70ea5 0x1f04095886b0b3a 0x136405283ef05f2) (w 0x52e04484cb05ce 0x172c2a985f50825 0x276c411419d8b9e 0x6742a5830106b6))) (q (q (w 0x13ec0958545089e 0x6a6265874d0e82 0x6a2138c39706ad 0x22402482e70296) (w 0x4940af41a98042 0x74449e886b0276 0x9c4503834f03a6 0x136405281b10646)) (q (w 0x1872183c0890996 0x13ec28d86ef06a6 0x154c4f1869086af 0x152c0be80a30b9e) (w 0x78c4ed88ed144a 0x1f8c3b6818d06ae 0xc8c3a686cd0c32 0xc1c04484cb05ce)))) (q (q (q (w 0x1240d4835d87d6 0x29417c41a98042 0x6a417cc7170dfa 0x1cca0d4c0490042) (w 0xb243aa438389f6 0xf3c11087e3007e 0x35c07a89f90172 0x177c10c864513c2)) (q (w 0xdec2ed87ed0aca 0x1b2444e841f063a 0xb9c18a87331416 0x146405284d9078e) (w 0xece1c1851b06b6 0x16ac0ea43b78806 0xc7411a85db02f2 0x282c0a0841f088e))) (q (q (w 0x136417383b30e66 0xedc1c18519014a 0x5e601080490352 0x5e40eac1fd1139) (w 0x131c30841798042 0xd6c11aca0b0e4e 0x8d21d9c4fb1046 0xecc0fe868b06ce)) (q (w 0x1240bc873309f6 0x8405284d90352 0xdec0c681da82f3 0x1ccc364889d0fc6) (w 0x146c28c82a708ce 0x76a0eac1d50706 0x1f8c3b6818d06a6 0x1b2437788230c32))))) (q (q (q (q (w 0x282c4bd42358e66 0x1a2c399838301f6 0x5e40ea823503fa 0x1c640d480490042) (w 0x5e60d486fb0352 0x52e0a583eb060d 0x136c38b874d0e66 0x5e6024802102f2)) (q (w 0x5243f785b30f95 0x4ac43587850b2a 0xe3c3b687b50f82 0x6c405284d907de) (w 0x36412c853e8353 0x4ec3e5815f0baa 0x1db409281390282 0x281c1c7886b03a6))) (q (q (w 0xfac49e8579069e 0xc8c23582010352 0x12426c80a50362 0x8404484cb02f2) (w 0xc040ce87408353 0x2104411844f06b6 0x67604484cb05ce 0x287c04f834b1141)) (q (w 0x121c35581c10e72 0x14c447683b50256 0x87c366873f0e82 0x13ec04484cb044e) (w 0x176439f41d583c6 0x1d340ea819c860f 0xdcc0c6861c833b 0x208c366873f0fc6)))) (q (q (q (w 0x27c20541d58dde 0xe3c24386ab143e 0x14c43b688ed076a 0x87c366873f13b6) (w 0x18640ea837389f6 0x2240d4819d0e9a 0x6760bc80490042 0x1fbc2fd825d0881)) (q (w 0xe7c12082430e52 0x58c178855b0562 0x1c7c3fe853f12f6 0x2304345889d01de) (w 0x1c9c1da84c70d52 0x13ec19184d90e4a 0xe3c4bf41638e66 0x1aa4345876d01de))) (q (q (w 0x1b241da88c10fc6 0x6a630c84fb0e4a 0x12401081630e66 0x67438c819d02f2) (w 0x6c41c881d2833b 0x1ccc0eac0a50996 0x50446086a30106 0x25d43b787b50e9a)) (q (w 0x67425784cd09b6 0x6760bc80490042 0x208c0f187e90df9 0xb9c265830106b6) (w 0x2d42ae8837109a 0x2304344808301de 0x136c1da86a7013e 0x1c5c37d870909f6))))))) (q (q (q (q (q (q (w 0x1240bc819d05e3 0x10e419340218042 0x5e604481d48093 0x67633c80a50e89) (w 0x168c05b85e710d5 0x27642e0855b0b2a 0x111438787450362 0xb9c04484cb0886)) (q (w 0x13643a241d58cf2 0x6760ce872b03aa 0x132c4cf40218042 0x1072193c72b03ab) (w 0x19f420b838388f6 0xe4621280d11356 0xf841cfc41707d1 0x8ac1c885d512aa))) (q (q (w 0x82c33b865d020a 0x1b4409c81410402 0x13ac1a682e70eca 0x14841e3831505f6) (w 0x199c331839509a2 0x10944f981fd00ee 0xdc12b827a876b 0x19f40a682d10006)) (q (w 0x26ac1c68073117a 0x13ac1e380d10722 0x10a2039c1fd084a 0xd3433b807307d6) (w 0x41421283c709d6 0x9d424b40738c06 0x246448683fb125a 0x109c33a867d08b2)))) (q (q (q (w 0x2ac32e884500e6 0x27cc0fe83b50152 0xbec275834d00ee 0x198c19183c7062a) (w 0x109433381b10cc2 0x9641ad891480e7 0x224c18081fd01a3 0x19f43f6885b0cb6)) (q (w 0x4ac2ca859d036e 0x198c26582e7136e 0x109433381b10cc2 0x19f20a6c02100e6) (w 0x19dc0a6867507c2 0xc5417d84eb069a 0x5360108425078e 0x154c0dbc573038d))) (q (q (w 0xc044e285cf040a 0x5d400c835b0b46 0x19d43b2867d014e 0x5342138141111e) (w 0x198c33381b100e6 0x1344010832305ce 0x224a00cc4cb072a 0x20dc3f6830101a2)) (q (w 0x191c0eb855d0ab6 0x1aac36682e70c12 0x702039c4d104e2 0x1cc0f189db1222) (w 0x1d0c3a0812b0e92 0xd3417383ef0dfa 0xf1c18a82fb09d6 0xe542688021084a))))) (q (q (q (q (w 0xaa039c0890996 0xf843a4402b8836 0x1cc1f5802b0e86 0xc5417d84eb069a) (w 0x641ca8323078e 0x115a039c021084a 0x15940eb8647105e 0x5d41ad83010b9e)) (q (w 0x109c3a0874908b2 0x1cc201816d0dfa 0xbec26580190112 0x10941e382e7062a) (w 0xbf439740198042 0xe5420f84270e52 0xf84397407389a2 0xc5417d84eb069a))) (q (q (w 0x18244f740d1878e 0x1ca40a081930e5e 0x1b2444e81fd01a2 0x159410c86450b56) (w 0xe5426887e10bb6 0x1cc3938719014a 0x13ac1a686650df6 0x10941e3831505f6)) (q (w 0x222c24e89de81a3 0x23cc0aa80450eca 0x20dc03980d10afe 0x176c2e985ab0aca) (w 0x1bec38c80a50fc2 0x13441ca80190cca 0x13ac1a6832305ce 0x10941e3831505f6)))) (q (q (q (w 0x251c2a640198042 0x109c4d586770cfa 0x27cc0fe80c51046 0x199433086810226) (w 0x8421283150cc6 0x31623087e280e7 0x4ac2a287491352 0x1b343a1874109f6)) (q (w 0xb9c0a5835d0e9a 0x6403980890996 0xc5417d84eb069a 0x3460108425078e) (w 0xd7406884270e81 0x6403982f90296 0xc5417d84eb069a 0x3460108425078e))) (q (q (w 0x1bec0418075076d 0x44e39487190e66 0x3ec03a82350765 0x29426c811312f6) (w 0x1ccc27d8a0b0e32 0x20640d784568227 0x191408984270e5e 0x1f842ed85650432)) (q (w 0x13ec26c80a51416 0x34437d87330e32 0x13ac1a6801900e6 0x1094283831505f6) (w 0xc0a00cc3c70042 0x154c41b886b07e2 0x2943f085db0ba6 0x1ce04484cb05ce)))))) (q (q (w 0x1344039839d063d 0x2574191830701a3 0x52e31987248227 0x44c191841b060d) (w 0x63c22c81de829b 0x42c11585d507fa 0x1a9c10081390246 0x78c4df81d310d6)) (q (w 0x281c1a781950746 0x294015893d07ce 0x1c3437e870b0362 0x224089814d0e12) (w 0xb9c410814b0996 0x109400c832309d6 0xae26885210042 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950938648330244),(2,119860593524869),(4,119860593524871),(5,119860593524883),(6,981897982155915292),(10,10920940888539839766533),(11,77078356160951919157158050),(12,76473634366144453121073237),(13,515044718053547161499015979150),(15,574473094970082798742581878982),(16,1139467886235672661),(18,990910679573217413),(21,626472013502259151156927979605),(24,59488956659663841706005026728650768388),(25,76171551115762207072157726),(29,1130525566757953671),(30,74357719601440902302195838),(36,135255299989705),(38,62871559003799854343397511),(39,62871559003799854209179781),(42,8302034751047723458720),(44,14462598659849064669190),(53,5679292591859628373405997279019014),(54,841834288957424684238159142931),(56,12483715221),(57,19608242840928193490152244789146722329),(58,9408979023550210687004),(61,1026940575633997924),(63,84628054144112147782762501),(76,11437512784544503373843),(80,14647012062339038109700),(98,9408979020804653572258),(100,1139531116677685405),(104,11601851328745107848749935797756565618625337434137),(110,86443915016481287933517846),(115,3514711),(117,217903744076384856869003640854),(123,711654512695975969),(138,2353026940507951205470604561293316),(139,1013430876934627488),(140,8892344074404737130656),(147,2535603289261842429467073706270749),(150,881448370657337264749968433157),(153,8265145769249180598430),(154,11544076420),(155,15302172804),(161,2150190453584585897409895756611588),(162,316951037953367150220173287471),(164,135255434207433),(165,14563409972),(169,89618654216292),(175,38085074311364760144543774),(176,735374771010397199157640470569),(177,2821379143348727732043565931276488818402074649),(178,102266259734690),(182,42041500635372894041411467604423778329),(186,139104396026076),(187,1044961022799544452),(188,160630891242694577270320328382252809764889),(191,1148557008569884834),(192,886396201694690895436865437737),(193,129660541019333776495550486),(198,1148557009710866622),(200,117661971980340),(201,11437553313091718209561),(206,58829778378837),(211,72845455265533977341075596),(212,347130056084763698750893000503586147696665),(218,2150190453584401461496005454520324),(219,231997675199934759797019889317968914386248728664227846),(221,84628054238688839737745430),(222,314474552673922235021151223861),(224,1387141674136010772),(228,16576921686),(230,1396149973036613654),(231,11437512783995016241190),(234,1032478869355378396349382189109),(235,84628386437713650757304337),(236,846786653651262990050518048787),(237,119860593524788),(238,9335178522162974015650),(247,15638102100),(248,8892393620596902461585),(249,103915527094429),(251,1139514621251829917),(255,38690238310050060988465181),(262,103365905481791),(263,105014904504479),(268,84628386437713650757320721),(269,42041906201858204361988203650981502998),(278,119860593524803),(283,887298196832829572),(284,896305396087570564),(285,950348591616016516),(286,15436906723),(290,1459212463857246212),(291,30225949706249592599789572),(292,8302007727800893153481),(297,954875284611965093),(298,1026932878649892996),(299,1026937276964839556),(303,1468229558850871302),(307,65894390187793823386845316),(308,8892371093253319286929),(309,963883583378350214),(310,1035941177416278150),(311,1035950524204638342),(313,11474397264393022095380),(320,72846340934460285912645768),(321,15053020595190753755202),(324,9408924972109419585698),(326,9335137989218249908424),(327,119860593524899),(329,583945811860391454229127441630674815229973),(334,1139529467276435661),(338,139101979844796),(343,4259921507319066984096736471205054338518605856),(351,1076488417469587590),(355,131956026753228),(359,2576158200112611641413052664111126),(361,631423777865780787002555490461),(376,626435744583891506671863005209),(379,9076798003793396162710),(383,12544200349672429617172),(387,14563409974),(397,12617996333166656798742),(400,232759326963731751916120752136),(401,67),(402,693289946908383776250714595350),(403,1032478869355418935893055651895),(404,3481897),(405,2810167),(407,9261373532570816012438),(423,3445625765726124080235897855332908330989568020),(424,103366404595866019574505497),(427,9408979010906968522806),(428,9335097462319832735940),(431,2596457949944125916191783693582358),(433,76473782548159418215473378),(441,347130056084664663547750170081594150428692),(449,8892375605649039999142),(457,119688342092277903713206338),(461,1144031963700273247),(463,5152326322788222396876328179130545),(464,72846488539945221484126409),(478,74356907868128919269482655),(481,9371954918370892693659),(484,2576123542325499983154278962634772),(485,72846488539946321197080777),(492,68010268698602297154412704),(498,122060220833942),(519,886400735498763035595321565225),(520,8302007724501753921695),(522,1085498367650930864),(523,8523404687681584226503),(525,172881056695239753684064365720525047406617),(526,1071984270166769830),(528,13208364209366676987945),(542,38387195256937462955900969),(548,871548477969045276132096270416),(549,124825059259460919339827225),(550,846789373845037587407613386777),(554,1639370194458083372),(555,4990069520932430133020826237534353),(564,88521222373400),(566,76171182117838041390874820),(567,1135037413527748780),(571,1648378493358686254),(581,15571017941),(582,1144045712428351662),(588,10367606130769331109908),(605,1044961021792911492),(608,2596457951153199336783898911285280),(632,93091568209844249846513669),(633,114852675792886373586264117),(634,115457138711701986202050622),(636,9335137996364538290321),(642,89464348029142593159110694),(663,77078245480486929828659406),(666,140203706269886),(667,1035914782559625239),(670,2109588490735310581555671108583432),(672,1751958533056086060),(673,1787965337157812228),(675,17614319630945720700304932218622590982),(676,1842008532686258180),(678,9408924972659309617328),(680,232759326963731764562383650841),(681,3547445),(682,15237542059880044871702),(684,14020097521897922011165),(687,84931761631311416244502560),(689,3514649),(690,3547417),(691,3514653),(694,3514655),(697,421971238626495623837783361260723659489286),(698,1468229559052197894),(699,119989097627488584571437060),(701,252559716987521837668862312452),(702,1013430876934635665),(704,1148555905367113890),(705,3547433),(706,1769972931565568044),(707,14352044320389790793794),(708,1783483730447679532),(709,269902968788186869195566759980),(710,257522055762161382530610438152),(711,1842030525603495980),(712,3910970979345934680080),(715,2531609),(716,76171219038349435975631020),(719,1026930671908069381),(720,84931392507254564823752729),(722,3449143),(725,3547447),(726,9335178533710598021346),(727,462803294968600701273900144005811613515780),(728,1071984270166999137),(729,93696104915636158038614038),(730,124825059259460919339827222),(732,3252551),(735,119688268305299409180672066),(737,130568490055422470280331314),(739,2352987321590326626475598363672596),(740,84628054247701536751951879),(744,102763306749625409194074141),(746,127008962560166),(750,119860593524776),(753,115457138711705835902058558),(754,3514721),(757,109960961769604),(758,981901280825409620),(760,3416421),(761,7769009664852241035361846418661398),(762,3481957),(765,3383655),(770,32947139744644019507281964),(772,626470506219228777598032273553),(775,1135026966690889852),(776,2393611563733162676467502080507924),(777,75564874335441879278280861),(778,124826092412252981700476978),(779,1144034165945630846),(781,981902380337037398),(782,119860593524790),(783,900799093062967305),(784,1035947774888738918),(785,119860593524760),(787,3416445),(788,1008886589873487968),(792,106692426519498125118128222),(793,15101272116),(800,88521356574736),(801,1032535084037082625523725967380),(804,135256105222345),(815,140203907670242),(829,9298172442926567202940),(834,316950432567985021336018133012),(839,70126147119328882568274118),(854,69521425955105635894411464),(855,711649014467035166),(865,76775681939149551442460846),(869,139104395829405),(871,8892362091552025682056),(873,8560320698774741164228),(875,1148550408748392593),(877,1148550411634589793),(879,1148536116775346326),(881,140204511576223),(883,140203303542985),(886,63639386761104551587633500101638807574),(887,140204712763580),(889,14093884498193632993367),(891,8707903660213745164501),(895,9335065929974743187652),(896,9335178533160573698252),(904,30830486412040401280090116),(910,76473413554725100480798868),(918,846786653651262990050518294547),(922,76473634456231289880838196),(923,584377824689863859029543551173),(931,11363649245956354228265),(936,21270224090760580003734259801065447446),(937,84628017489329076144701465),(939,846844682090604492249092112406),(940,1747442840008957956),(942,262468981064678267941168398340),(943,227807566732794247322431291400),(944,2576128490155799620174094440783916),(945,9335043396581027332258),(946,2393557092557860895833533362520086),(950,1148557009710989502),(952,93696104730988573316341785),(959,11544076437),(968,135255501316309),(976,9408947495606255190178),(983,11363757363134139375652),(989,140204511707326),(994,51177813426153845169603150163604701200),(999,1044962118283944007),(1001,17613609726801645310645872814238875652),(1003,120960709206164),(1007,11474446839726003904543),(1008,103367511432038939215175702),(1009,140200551743650),(1010,63477573699765219608126880083576602646),(1011,12618009843414641926169),(1012,11363577188362450542617),(1013,9408812373322977894598),(1014,3383639),(1015,3383607),(1016,2547993),(1017,2393542236369772647757286555721750),(1018,21270183535851542438757256940415844384),(1019,21270183535851542844599138460688384080),(1020,314474552895283167754157989920),(1021,316951037953259041289128001574),(1023,140203706269907),(1024,2596457951153457568679633971986452),(1025,2393557092557860909331686183059476),(1026,84931392682915844300881942),(1027,103670111970446155260026902),(1028,1013432525395492894),(1029,12617996333166656643094),(1030,257522057164172478927826354196),(1031,11437373172956055117855),(1032,140204713017564),(1033,9408852906269715611798),(1034,3383679),(1035,93091568025196665124397081),(1036,130300450209844),(1037,1134995625105686558),(1038,14563311668),(1039,14563311640),(1040,14563409944),(1041,140204712886460),(1043,21270041497080665636292930020198055958),(1044,15503917257),(1045,123159798661216),(1046,3121461),(1047,11878711312),(1048,2924825),(1049,160630559239959010684460686724348699263001),(1050,2548021),(1051,3416405),(1052,21270000932261458332952081026184249364),(1053,15637184536),(1054,3449173),(1055,7748727258272121498166378772488214),(1056,140204713017532),(1058,15089819494550180372486),(1059,262470492037476332793191841836),(1061,9335025395928627650708),(1062,3416373),(1063,107598235332395619655786537),(1064,1144031959606616104),(1065,15089828501747556081668),(1067,217903139613466041255649902612),(1069,3514709),(1070,2941285),(1071,38388006895662307465281567),(1072,8892402627796627202245),(1073,8302007725051375820960),(1075,711616573504430103),(1076,316950433490362739825284718617),(1077,11363577185613537116185),(1078,316950433490362739825284775965),(1079,15571149016),(1080,66497856775239681491239059),(1081,8458081755156237015113465927999565),(1082,119989023840511190087385094),(1084,8560320698775009566884),(1085,574472490396442902166744899608),(1086,135255501217993),(1087,940873120095352198416701169733),(1088,3449175),(1090,2596462902913983726132705387520038),(1091,314470321470415540720478142508),(1092,254429624301692745535431551915748568815979434134781956),(1093,11437512798288398827539),(1094,11363716799950899028004),(1096,124825059259460919809728537),(1097,103367843486943064869191750),(1099,11437512784544503603238),(1101,105011816611870),(1103,96767761178685),(1105,841837009926003066741935742996),(1106,1085498367650955437),(1107,140204712845471),(1108,1148557009711120574),(1109,84628054247696588882518024),(1110,981897982156251301),(1111,11474298200596664598550),(1112,76171219038349435975893196),(1113,9335065929974206242976),(1114,11879637126),(1115,9335025395928628043977),(1116,2535603292888878097688151082835997),(1117,1908788),(1119,84931761757427600584441948),(1120,139104999973021),(1121,315820090238240890759275090892326087335956),(1122,93696104699460626541625351),(1123,1020101282609553472421054029844),(1124,13171443665532405186568),(1125,139104999669869),(1126,11363577184513824161817),(1127,314463369482712331315556114457),(1129,3481959),(1130,8302007728900270194847),(1132,15638257864),(1133,940873120095352198416700973101),(1134,1139548160853319868),(1135,1148553160883462334),(1136,109960826789897),(1137,8892402626148500578480),(1138,9408911461862038323366),(1139,1148521270884958367),(1140,108203214782563847118823462),(1141,9408947495607328972962),(1142,139100905914530),(1143,77078097884006443725979810),(1144,626470203840285489743847989396),(1145,84628054391816724358004743),(1146,131952201162780),(1147,11437553330685045162015),(1148,3099395315889445421062),(1149,93696104699460627078701094),(1150,123615875086332472095555588),(1151,1148521270884950173),(1152,9408924972660920287408),(1153,1085471976418697361),(1154,14093889002893308944478),(1155,2576128491667288936085707345477676),(1156,945824880326280696910983061566),(1157,93696104699460626340372505),(1159,3456759802610970293228846808983953707041439748),(1161,314463368375831114154378469384),(1162,5132058769069541985837987443212450),(1163,38388006895662306659917849),(1164,1139543212245352635),(1165,8412697195593711812805),(1166,16576725046),(1167,2941239),(1168,217896187293743957622208512008),(1169,1004420927826411550),(1170,15680200859556904206344),(1171,15827450544176243048456),(1172,11474018942780788867080),(1173,106393626163482031922282528),(1174,132503634845858),(1176,1026938368556441637),(1177,21270224100671354684636769964616515616),(1178,115457138711705835902189662),(1179,1148557009375371469),(1180,17114661080),(1181,1067478469435760772),(1183,102762421323925919113617413),(1184,140204713033950),(1185,1139548160853319900),(1187,1148550411634221218),(1188,8892375604549595537584),(1189,1062977070912282788),(1190,129757876101316),(1191,115457138711705834291388478),(1192,103366958029716727928627222),(1193,140204712829085),(1194,130857387728993),(1195,2576153250166027710283027342082068),(1196,140204712902846),(1197,8449622216635707965641),(1198,14563409960),(1199,1139540463198052540),(1200,8892393620598513279152),(1201,1085491220154228896),(1202,84628054238689389493559318),(1203,12581201908815595192340),(1204,1148555360108077278),(1205,139104060407965),(1206,139104999932061),(1207,8449581680390569533588),(1208,1148550410023714975),(1209,9335052369690387808310),(1210,16576921702),(1211,140203907547337),(1212,2474746160557239841457292339200020),(1214,972894631594926228),(1216,2150190460839210870385628521054212),(1218,16175128792),(1219,15504023768),(1220,93696437024583479422345241),(1222,8560320693277451427988),(1223,122060220833927),(1224,15571026135),(1225,2393557084698662332589892580884502),(1226,15571099863),(1227,1013431976714764445),(1228,9335065933273478979741),(1229,103367511535625029246705686),(1230,8892407134143825543328),(1232,8449599696438547783828),(1233,1148557009174192318),(1234,140201759989950),(1235,93998484012079937745469490),(1236,1148557009375518910),(1239,631425591254555267487008948396),(1240,84628054130599149541924872),(1242,93091568209844249846685716),(1243,11363716822490752942100),(1244,8744747577974843482260),(1245,103367511432038389324652566),(1246,1022421581635739802),(1247,11437373172956055117849),(1249,262474119257666047147430658054),(1250,93696104915640006664953897),(1251,11437260579115939127321),(1252,93695551328666361425813529),(1253,1062977070778040492),(1256,88517128732700),(1257,8855450585157538005193),(1258,9335137994715271078064),(1259,4560924392418323822031692019704357676793511942),(1260,15237542093418975084594),(1261,139100904931356),(1262,3300654586388159879863221498903696558469988356),(1265,11363433064927097757716),(1266,1148540514217484342),(1267,1139541013221908612),(1268,9408924975409564999842),(1269,107598678076773038438522916),(1270,5704695829),(1271,86867123093525),(1273,10469679125),(1274,84628054391823321830498329),(1275,88517128929310),(1276,631425893670441575936614187166),(1277,9408924972659376521391),(1278,76775681952659249403863214),(1279,8302039249149591019544),(1280,8892186430823780860064),(1281,125731532258736659306569753),(1282,84628054391824421409202196),(1283,3467926510924654703377433573605556692495548436),(1284,21270041497080061025804663764105240598),(1285,9408965430831403950132),(1287,5172638443557316737721337946325149),(1289,1112516666678870180),(1290,11400484171913575448596),(1291,38085074311364760010285086),(1292,14094388902452416749655),(1294,8892393620597171101872),(1295,15436013655),(1297,1148557008703971487),(1300,15200513451097743081492)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1399933,get4 s1399933 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1399933 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x52a089c42712b9 0x257419183070836 0x13ac01588210226 0xae01084250032) (w 0x5544358597016d 0x58c04481790256 0x13ac18384d9014a 0x8421280190646)) (q (w 0x21aa0a5c3eb0056 0x2940bc834f02a2 0x53604484cb09b2 0x25cc1b983b106ad) (w 0x2240a6874d0e7e 0xac178814b0646 0x6421284eb1042 0x6a439341518042))) (q (q (w 0x52c0a887330e32 0x64275882105e2 0x52e0158021084a 0xbc439a814d060d) (w 0xac0a588210226 0x6427585070646 0x19da00cc021084a 0x4bc2a3402b89ba)) (q (w 0xac21386628227 0x19f2015c0190042 0x10940a5c6750b5a 0x52a0a8c4b1095e) (w 0x820a5c4b1095e 0xae015801902a2 0x1d0c39480d10e19 0xc8c26e802112ea)))) (q (q (q (w 0x1a9a068c02b0032 0x1c244b181518216 0x1cc0b6838f0746 0x1bf437d87030e26) (w 0x137426d84cd0e2e 0x6401080d1084e 0x106c38640738056 0x13744ba87430e52)) (q (w 0x16b43a440d18646 0x55625884af0e82 0x1c9c397881906c5 0x10942838155029a) (w 0x53619184b1095e 0x101c20281d51405 0x281c4df81d30a4a 0x132c04481b10436))) (q (q (w 0x1c5c37e86fb014a 0x133425782e7029a 0x1cc068832309b6 0x67400c80210056) (w 0x8606288408033 0xb3a015c47b0929 0x4fc3b240738152 0x6c403940d18156)) (q (w 0xfec4f383fe829b 0x26a4062849282ab 0x125a062c94708f2 0x24b412588ad05a2) (w 0x12dc1fe83fb09fa 0x58e22c88dd1232 0xf320b6c4871345 0x4b401841798bc2))))) (q (q (q (q (w 0x169c2f8832911a6 0x4ac1f184c70b46 0x1f8c0b6418f8362 0x4da0b6c8ed03f6) (w 0x10dc0b141958046 0x67616e89d482c7 0x17aa0d4c20f1401 0x77e00580050012)) (q (w 0x86e052809f13ed 0x24b211ac47d11d9 0x98c1c142719232 0x9d6125835884c7) (w 0x125a015c2d10055 0xdec28d42cf88be 0x11ec147816485e3 0x13f427f85b108fa))) (q (q (w 0xbe622f8461096e 0x27120b2c46102c9 0x109c4f542fd831e 0x125a1a7c5f5063f) (w 0x10d41e5435782e2 0xf9c4a6886f0e6e 0x12c41b14359886a 0xd7621a8459095e)) (q (w 0xff21b1c4350741 0xff21abc9cb06ae 0x14720b8c9cb02e2 0x1f3a1b9c4fd06f6) (w 0x6c401843838272 0xe46095874d0f96 0xfec1fe82a504a5 0x10d422c88dd096e)))) (q (q (q (w 0xe76215894a84a7 0x5221d0c4270791 0xcac18e414989ba 0xece02080b88657) (w 0xa8628b82a10e01 0x98a092c1250385 0x109c42741c38862 0xed626c888a84c7)) (q (w 0x236a1dbc2330eb9 0x132427843c9898a 0x8be11782468797 0x2712123c33d0d59) (w 0x8c438843e189ae 0xfbe26b840e87d3 0x1132096c4c70259 0x10bc17c43f18672))) (q (q (w 0x516269814485f3 0x270a202c4c310e5 0x131445c44078462 0x103e11889808817) (w 0x532039c4d900e5 0xcdc401414d89a2 0x106e26489b68827 0x452169c21705a5)) (q (w 0x13643b24115884e 0x10a619c8a08883f 0x16ba068c4d901a1 0x4ac018442b898e) (w 0x110626887508063 0x5821dbc3b71111 0x109c0c741618992 0x4562648114831f)))))) (q (q (q (q (q (w 0x283a214c09f0851 0x130c1db444783fa 0x113612c8278876f 0x13aa156c2ad07d1) (w 0x13fc0b24467895e 0x7dc0b2c51b0a3e 0xb44241849488d7 0xd3e1a7859a88f7)) (q (w 0x120e340883b1271 0x121e3c284390f81 0x266408b88b313fd 0xc2083c387020e) (w 0x17ec19485f5025a 0x199c2ca859b0362 0x19dc20d842707c6 0x6419b86650cc6))) (q (q (w 0x17ec19480308837 0x52420d84828913 0xccc19b83350ce6 0x6419b866d0032) (w 0x74c18b83ee8837 0xfbe0a085a30bfa 0x19d441d814b0091 0x52433b86670742)) (q (w 0xbec0c886630cda 0xcdc19a8673062a 0x103220dc41b0032 0x168c2fe81cd062e) (w 0x4fc1f441cd89aa 0x103648f840c862f 0x71a241c5550ab5 0x22d4015449d8252)))) (q (q (q (w 0x14256c4310386 0xdc13d40038006 0x95c20b81c3095a 0x3aa001c2d10006) (w 0x29426c88330952 0xcdc19a8672806f 0x23da12bc0190387 0x13641d180a90656)) (q (w 0x27b410582fc84f7 0x41c33b89ef084e 0x19944f984d10292 0x1a04331866d0cea) (w 0xcdc19982570836 0x13ec46041078032 0x95c08389f30657 0x12bc46041078836))) (q (q (w 0xcdc4f9866d0092 0x6412b81070836 0x1be423c88e48033 0xb1a083c11d0242) (w 0x1e443bb4257874e 0x201405a44178ee6 0x190a20dc2ef0136 0x5243c444a9909a)) (q (w 0x261422c8362895b 0x1bdc1a6436387ce 0x131e4c2845902ea 0x5d4263879106b1) (w 0xd6621684dd08b2 0x131e1bb83890bb9 0x64219887d0e75 0x12b2273c73909ba))))) (q (q (q (q (w 0x13b626e843310fa 0x137439d87910e7d 0x14561c5896a89e3 0xc4a0b6c16d1045) (w 0x68c3b1451d8046 0x24c06a41a38456 0xae4032405180a2 0x146a02fc05f01d2)) (q (w 0xe1c34a406585f2 0xe244f2409386fe 0x226c270816d0eda 0xe1e35586cd0e9a) (w 0x20fa292c2ef0af5 0xe0e1f885b50706 0x1492048c09110e1 0x22442da831d0412))) (q (q (w 0x29419184d90fda 0x1fb440a83828a4b 0x26d21c1c395014a 0xbbc0db453f8992) (w 0xe54102831d0936 0x13640e9813f0646 0x236420b41b78362 0x5241e384dd0032)) (q (w 0xe5448281b6882f 0x10cc43e454589b2 0x137438287030a8f 0x153e27687768a97) (w 0x1822a3c4dd0a8d 0x17ac107805b02f6 0x2440d180510442 0x1ac40fe838b0a2a)))) (q (q (q (w 0x151c36a861f0d26 0xe7c2ea4051807e 0x74c10081390456 0x6c405284d9137e) (w 0x39c31d883e8123 0x11c404885a90b56 0x165429f878b12aa 0x7f41c1886f0c12)) (q (w 0x1acc32686950866 0x3d402886d90ee6 0x2d402380ed01f6 0x6c40528019016e) (w 0x2242048c3950a42 0x1fbc3f688150a8a 0x2442ae855b109a 0x17b2048c0a5072a))) (q (q (w 0x85c1c6837b031a 0x1e5c359869502da 0x3ec07a80510db2 0x137405b80b501da) (w 0xddc1c481de80a3 0x1b543c2816d031a 0x17b21c6c4dd0a8e 0xf9c13a839f86a6)) (q (w 0x10cc0b6818d12b2 0x1b643b987970f16 0x14fc4df8201071a 0x15742ad884d0fde) (w 0x152c2a7809100a2 0x139c0d88019014a 0x153a028c41709ba 0x6420b80510672))))))) (q (q (q (q (q (q (w 0x2462a3871e80a3 0x6402882758e42 0x19bc2a3866c80a3 0x2682028c0510032) (w 0x246c1884345868a 0x8da1c6c4b909fa 0x93c14780090016 0x8ec188423784a2)) (q (w 0x24002891b0016 0x28c1d9424f851e 0x149401a83f084a3 0xe5405287ed0b6a) (w 0xd1c4c3871c806b 0x105e2a387808767 0x276c1c5806512d5 0x105c21784f10d1a))) (q (q (w 0x1cec02880810032 0x12b43b944e78032 0x149626887e489e3 0x14403b83b30f61) (w 0x16d418b83f08a8b 0xc5e1ca80a50fda 0x83c10e819712a9 0x4340d188f11372)) (q (w 0xc5c2ad82190c96 0xc4415281df0556 0x146c25c84ff09fa 0x1a4c1c581fd0a2a) (w 0x15142a3854b0daa 0x148403b84030032 0x14403c80850102 0xe320d1c4e7014a)))) (q (q (q (w 0x146c48a8495056e 0xd6436581fd034a 0x1b841c5846b08fa 0xd1c21784dd0d32) (w 0x145210ec9850692 0x1961c581fd00ca 0x26141a4821d0d26 0x20403b83150346)) (q (w 0x643c941a380a2 0xbc42f6421d8346 0x115c01582f9062f 0x152c10c864d035e) (w 0xd342ad86cb03fa 0x10bc27883c70706 0x68c34a821d130a 0x20426e8019062a))) (q (q (w 0xae27380a500a2 0xce400c83b30a9d 0xce42788333130a 0x14403b80190056) (w 0xd1c4c283b28057 0xac00c82748347 0x87605288668057 0x1ed435180650fb5)) (q (w 0x1dc0d180810056 0xf044a041a380a2 0xa1c1e24275890a 0x254c34942f9850a) (w 0x14404081a30a8e 0x7dc37783168347 0x13ec36c8a2304ea 0x27e41bd816c83ef))))) (q (q (q (q (w 0x1b6418a89bf0402 0xb415642758032 0x179405c87e707a6 0x9d42d4856301ce) (w 0xcac3c480f5072e 0x7dc359809f0e76 0x640d187970d2a 0x214040802b0806)) (q (w 0xb626e805100f2 0x20ac0a483b30ee5 0xb41998339130a 0x14403b84030032) (w 0x14621780c4805b 0xb436487330e5e 0xbbc396402b8056 0x316015867c8173))) (q (q (w 0x68e104813b112d 0x3140fbc81f1309 0x2312015c02b0032 0x11840d440ab8156) (w 0x31628d851f09fe 0x19f20d4c2550dfd 0x213429f4255930a 0xce4199825484eb)) (q (w 0xab642e818084ab 0x21341f785230399 0x6c421383e30e8e 0xce433e41cd8282) (w 0xc7c0f282ac862f 0x14641c5844f0cb6 0x7340b481e30a36 0x52c33384c9087a)))) (q (q (q (w 0x12bc340867710f6 0x198c43e84cd0962 0xccc18b843b1272 0xce433682550672) (w 0x16d20e6c3390cca 0x120c05a42558282 0xab605281b10282 0x234c29f808b0061)) (q (w 0x168c2d3884d0652 0xca44eb43178362 0x22c1e5880d0b36 0xc5c05583b50002) (w 0x6c4095842707c6 0x7a40e2432b8282 0x81c101849b0b1e 0x21343f68891063a))) (q (q (w 0x6c44fa855d0ab6 0x80e1cb809f0102 0x208c46e837700f5 0x9aa103c93709f6) (w 0x41c2118431057a 0x1e003811d0242 0x21343f6899b0389 0x20405a855d0ab6)) (q (w 0x41e0d880a501f6 0xc74405849b0389 0x15742ad884d0fda 0x158c0eb411d816a) (w 0x161404589e284d7 0x62c23b860d0002 0xad401784a30a5a 0x18ec06f831b063a)))))) (q (q (q (q (q (w 0x304426856d01ce 0x168c2d485ab017e 0x82c054880f1326 0x20408e402f8362) (w 0x62e05482548117 0x16a212ac19b0a09 0x60e05489bf0306 0xab215ac0810559)) (q (w 0x25a2156c08101f6 0x14840288479000e 0x203a003c4e109f6 0xd3610580a9115e) (w 0xbe1ca80f1005d 0x17c07183c301d1 0x29410c405d80ba 0x11d4239805880bf))) (q (q (w 0x18ec296800101be 0x11402080470ada 0x16a42d584a305de 0x5044e4827b1226) (w 0x5a02cc09f0416 0x12fa00bc1fb0fc6 0x47c090828f05ea 0x1f8c1e288ee81c7)) (q (w 0x2104411846106ee 0x136c27d80e3002e 0x80c33040f1926e 0x1bac35286870d9a) (w 0x136c00b8020823f 0x8408f86c88043 0x18fc078818d143e 0x141c00389530a76)))) (q (q (q (w 0x14840e683c7062a 0x16543a340f189b6 0x80e21c86e6823f 0xdee34481070cc5) (w 0xe3634181070cb9 0xece34e81070ced 0xf0634981070cd9 0x1a3404f80f50115)) (q (w 0x287c1e086ab0cce 0x1c040f182030117 0xddc071816d1046 0x27e40c6838f05f2) (w 0x13ec1e3831512b2 0x1982071c4db12a6 0x1a9434386cd0306 0x197415a86a68407))) (q (q (w 0x1ef215ac6830d76 0x1c4187823f07e6 0x126c17284a7097e 0x16a42f880e7063a) (w 0x1364054880f0b46 0x88c03180f7056a 0x1e041a486e7084a 0x5fc10884fb047a)) (q (w 0x21040bd8173089e 0x80c3f1821511da 0x13644a984db0402 0xb0c15c841700c7) (w 0x7741bb8315078a 0x13ec4a982010406 0x1c61e380e3042a 0x3de00681830c45))))) (q (q (q (q (w 0x121416282bb00c5 0x3dc35740638e92 0x3de00580050012 0x3dc03880631281) (w 0x13ec0ee83770e92 0x85410188ed0dde 0x18e4a980e30402 0x1a9c24282ad0d75)) (q (w 0xe5c4a086830cba 0x136407b8063071e 0x7741bb86ef0e92 0x80410188ed09f6) (w 0x1cbc071821512a6 0x2d4250849880c7 0x3c40314071823a 0xcac4f24063839a))) (q (q (w 0x13544118207098e 0x8b431081db002e 0x18fc1dc828f001a 0x14ec4ac89710c7a) (w 0x141c10b800712a6 0x24dc26d8521062a 0x16d408f400780c6 0x41c0a080a50d36)) (q (w 0x1d24006c1b106f6 0xecc3a140e38cfa 0x41a071ca1f01c6 0x1d433080f189b2) (w 0x38c201816d070e 0x208c0f189530a42 0x1d64ac838f09b6 0x2411d80950621)))) (q (q (q (w 0x8dc147800b000a 0x35c408807508ca 0xee426d818d12a6 0xb1a004c21712b2) (w 0x136c0c680090712 0x1cbc10b89590772 0x1e0e68063000e 0x1a743e1802f0e19)) (q (w 0x2626689750d76 0x1b14372843d0dd1 0x18e0cd892d0df2 0x19d403ac31711ed) (w 0x340a086810cb6 0x7f41d9837b071a 0x3618a839b03c6 0x1a24331820b0305))) (q (q (w 0x14fa06bc7170d4e 0x17e42c18553002a 0x109c0958115063e 0x560a081b10992) (w 0x540a582ad0d35 0x2426684e501ae 0xe2c227832309ba 0x12bc006851b0a32)) (q (w 0x1c2004c4dd099a 0x1c60f189db0102 0x1a3418f88310375 0x146c28c838b089e) (w 0x3d4264812b00e2 0x1d043a186fd013e 0x137400486ab0cce 0x2618a839b095e)))))))) (q (q (q (q (q (q (q (w 0x96420e86f90469 0x203c18d81390416 0x2a43f787ed0b6a 0x1a6c3dc802e81c7) (w 0x16543a387c101ef 0xe34201842f01c6 0x78c0fe800d06f6 0x6c426c83150736)) (q (w 0x1d432d400d8646 0x1d60a086810cba 0x1a0c071c0f500b1 0xc541cd82ad0d46) (w 0x19d2083c32309b2 0xba03ac10700ea 0x1f2c35d869d0f86 0x196a083c32309b2))) (q (q (w 0x19e4340865d005e 0x14fa017c32309b2 0x1a4c04081bb0b2e 0x45635880a50362) (w 0x4543e080f70d71 0x1d40838547005e 0xbe19184d901ae 0x11ac381843b08f5)) (q (w 0x19d203ac6c50bba 0x543e086b901c6 0xc8c26c83150736 0x1e404283e881af) (w 0x22442ad80b50b92 0xd3410580f50556 0x1aec33b85370c42 0x18c03a80d70f96)))) (q (q (q (w 0x146c22784ff09fa 0xe2c03286cb12d6 0xc541cd800d005e 0xbe21d887c801b) (w 0x2400680638e72 0x78c25b88dc8013 0xd64184808b07f6 0xd741c5887d09d6)) (q (w 0x240ba8459086a 0xd2004c3150736 0x22441e58185121e 0x156c42687ef0b6a) (w 0x29420d80b50aba 0x20407d81e903ca 0x1a24385866306f6 0xc5438b88510e1e))) (q (q (w 0x3619181b109b2 0x16242c880430a85 0x2ac0d1816b040a 0x5444b815b076a) (w 0x58421e8427062e 0xc8c0d884d90282 0x7dc33b40358256 0x1a0432d8675006a)) (q (w 0xc2021c0190cf2 0x109c469815b008a 0x1a6c2d381610256 0x50415681d30d46) (w 0x1d605281b109b2 0x20407d8a150a7d 0x35e3db869d0117 0x38e2a3808b0d25))))) (q (q (q (q (w 0x1fbc3f681b71121 0x2d42ae855b109a 0x1a6c1ca808101f6 0x35c07187c10f72) (w 0x3402180a500ea 0x54374400d8362 0x31422786c50dca 0x19408281fd12d6)) (q (w 0x172006c00d0716 0x75c01f8647044e 0x25c2ce85630176 0x1c40e0820f125a) (w 0x78c0fd81f511da 0xe5436683c7062a 0x10e07d80810e9a 0x157448181d70c8d))) (q (q (w 0x113c23084a9041e 0x1a3404080430a32 0x109c09584af0d9a 0x199c3a086fd00c6) (w 0x24740314043801a 0x312021c00d0086 0xe2c08281fd0d9a 0x12006c00d0086)) (q (w 0x4d424b84930576 0x12dc46e81fb044a 0x13ac18483fb0802 0x10d41ae83770712) (w 0x22021c17508b2 0x1ca2004c043001a 0x1c6c02c800d8122 0x73407a871909a2)))) (q (q (q (w 0x10e0038733072a 0x7f447681990035 0xb8427c8609092a 0x191445b8109035e) (w 0x10ec01782190966 0x16d440e871f0ab6 0x29436480190282 0x10c3548719001a)) (q (w 0x1bec39983950cca 0x2600381cd0012 0x25b2006c35d09d5 0x16d4514401b8716) (w 0x16642683ca8087 0x3ac0e984a70819 0x1c00487da80c7 0x19620b87c6800f))) (q (q (w 0x1a7c28a844f002a 0x2940d887bd0116 0xd2421c846680e3 0xab434f87810036) (w 0x134433e806500e2 0x73400387490e26 0x1e004872f0012 0x2601b84ab00c5)) (q (w 0x9411381191275 0x12cc28b851b0dfe 0x25201bc37f095e 0xb6412780050016) (w 0x4641ef8117051a 0x2e1bf81fd044e 0x25c2031c8ed02c9 0x940d44065842e)))))) (q (q (q (q (q (w 0x294004407186fe 0x9cc4df40098282 0x246003877680eb 0x113c18b85150d31) (w 0x6c40a0801503a6 0x1c2439284d5014a 0x1cfc00c84ed0f56 0x1c04887a90ce6)) (q (w 0x25bc01189e6800f 0x12c42598a1307f6 0x1c126843910fa 0x1c2003c0910692) (w 0x257c28d845f0972 0xf7a005c37f0016 0x146c1508091844e 0xa7404882a4812b))) (q (q (w 0x25425c80710616 0x2e1a3837f0016 0x12e437f4071800e 0x1c0c00a871e8123) (w 0x250c2578790812b 0x1c43c0837f086a 0xdc3804071800e 0xdfc25784b3116e)) (q (w 0x9dc04840c5868e 0xdfc45983df0e02 0x35e2da855a8123 0x1f1c39780150f79) (w 0x257c22787130e92 0x21f40488149044e 0x1c41a380c5005e 0x12cc0244091800e)))) (q (q (q (w 0xdfc038809112b6 0x1bbc1cf4007800e 0x5c4ac818d1046 0x1c636c84db0042) (w 0x24600380190ee5 0x6400380710f25 0xdcc16885ec818b 0x1a5424b81fd0d96)) (q (w 0x5401a819b089e 0x1c14048878f087a 0xd600380190f26 0xbc2001c0030bd9) (w 0x7f4365800309fa 0xccc052808b0d2a 0x6c43c689850cde 0x7bc390873b006a))) (q (q (w 0x1e2c06287970f26 0x6438287890122 0xab440f4003800e 0x1c841ae84eb0666) (w 0x58c0fe873b0d2a 0x1c21c87050db2 0x1e4c26a80910032 0x1e4a062c019000e)) (q (w 0xc062878d06c6 0x1c00c87890122 0x1c00c80708007 0x1e3401a872080e3) (w 0xf1c04884ad0876 0x1c43cb878b0006 0x6439d80070032 0x6944764035800e))))) (q (q (q (q (w 0x1b6401a8163033a 0xc0488019000e 0xe00380190f26 0x2a440385f30a49) (w 0x3ec50240078416 0x8c41198318806b 0x246022885280e3 0x1c603880b911f9)) (q (w 0x15da03fc04500fd 0x2944b240a7814e 0xc01586768173 0x38e28a8692818b) (w 0x95a075c2ef03b1 0x2543bc40f78762 0xab407140958ef6 0x254336844f0672))) (q (q (w 0x1364381877b0eee 0x2e00587390e3e 0x2e00580030055 0x14aa003c3a3000d) (w 0x24e2015c4f7040a 0x36c05a40958682 0x22405a40d981b2 0x7b43fa40db8676)) (q (w 0x41e09d87d281c7 0x1e543df86cf0f05 0xa6422a41158f66 0x12bc25a86128233) (w 0x7144168512823b 0x7b4262808d06de 0x4d62698988823f 0x130c04689670ba1)))) (q (q (q (w 0x1c8400c8722811b 0xcfc1d580548297 0x5b60da815a82cb 0x24c09a80811251) (w 0xdfc390873b0d66 0xb840d680668127 0x2ec014842a80cf 0x1062014c93f016a)) (q (w 0x5ce26e83e7085a 0x77c11b837d0615 0x4960f5812482ff 0x61639e80190e75) (w 0x636326810d0d29 0x171a03ac1b100e9 0x6660e1836f05ce 0x5da0cec6db0fb9))) (q (q (w 0xe141ec4177886a 0x6b603e88748353 0x12e423f826d0661 0x6d627185330a6a) (w 0x6c42ca84890b35 0x6ee08588d4836f 0xcb20e6c29f07b5 0x7661d684df0682)) (q (w 0x77613c86d308d9 0x8620f2c2e30af9 0x1e400041e9813a 0xf7c1d389d283df) (w 0x7d61a583db022e 0x1252046c1ed0119 0xd243c241f7885e 0x9c1fc813683f7))))))) (q (q (q (q (q (q (w 0xd1401381368407 0x12ec4ad42078626 0x8c09b8439049a 0x4da103c347040e) (w 0x42c2084211849a 0x135c0a0890b0d82 0x1fbc3a687cb0362 0x7b40e085950292)) (q (w 0x185c35187dd0102 0xdf41b8838106fe 0x48c1a38785040e 0x1f6a103c6810e2e) (w 0x74c05281c9005e 0x1f2c0d884d70282 0x85638b85470e9a 0xe443e084871319))) (q (q (w 0x234c0e38077010a 0x169c0d8884d0652 0x151c10a874d0b46 0x1a0438b8123098a) (w 0x135c19c82ac842b 0x1b0418b890a845b 0xbcc24583bd090e 0x50411687a70392)) (q (w 0x1d343e581b109ae 0xe242a386a30c2e 0x8543ee838b06ee 0x81c3da86810e2e) (w 0x9410842078f0a 0x65418942118616 0x14720cac2030872 0x93425d4027804e)))) (q (q (q (w 0x9c09b8211032a 0x26f2013c2070f0a 0x116c1fd4137818e 0x7ec0134195886a) (w 0xd619c8034804f 0x9e3cb80270e65 0x20320aac02302a9 0x7b40e041fb87c6)) (q (w 0xac420342038102 0xe5c09d815e840f 0x7ee09581fa8423 0x1a0210ac3a505ed) (w 0xce4340422d8676 0x1e5c21d848a8463 0x1e1411887a7045a 0x3621a800c845b))) (q (q (w 0x8c625284ab0815 0x1b4020829b045d 0x1fc05d80cd05fe 0x158c2b3885b016a) (w 0x10ec4c840418106 0x702041c34300ff 0x5ca066c16902ce 0xf61f38975007a)) (q (w 0x1a3a0b3c4631439 0x98400241738872 0xa7c0ed400584ce 0x20220e0c3530572) (w 0x8ce1ed83df05b2 0x6e41da82ef134d 0x177c495830c8373 0x3ec02185b500ee))))) (q (q (q (q (w 0x1c941ca868b0672 0x12cc01b87330036 0xd240178977095e 0xc37d800b0282) (w 0xde05283150296 0x17da11ac2fb1039 0x20c39742378bca 0x1cc417d814b0477)) (q (w 0x8ec38f414b8e3e 0x1cbc00680368477 0x1c842a38729103a 0x1c8c398871f0296) (w 0x3633287190476 0x76a01bc2db059d 0x88c1ee414b870a 0x85c4e486a88477))) (q (q (w 0x22ec275424f8402 0x8ca12bc34109be 0x9e400f810b0546 0x2413d82590d52) (w 0xd2c16e87190282 0x1c841738665099e 0x1c7c39386fb084e 0x25bc452877e8013)) (q (w 0x14b4390847110f2 0x16ac073863b1376 0x82c1d181930b52 0x92c0ca4193814a) (w 0x1aa408589631012 0x3427782dd0326 0x12c41a587190cca 0x133c39780490966)))) (q (q (q (w 0x22ec38c871f0282 0x95c39187290df6 0x1c8c0c880088327 0x202408589628013) (w 0x18042d588f70d52 0x92445884710842 0x12cc39782dd0012 0xd2c0c984eb0e4e)) (q (w 0x1bec38c81410e3e 0x141c12b87231176 0x1232004c729001a 0x255a0c9c491034a) (w 0x8ce1ca84c3066a 0x92626d88df0b61 0x1c7a12bc1f30455 0xf7a0c8c191005e))) (q (q (w 0xb741d883a70296 0x43c38f834b12c6 0xd54069414b8e5e 0xae41e2817b0446) (w 0x23fc24982490382 0xf9c2cc81f7088e 0x11e436d8947085e 0x3428386c90cbe)) (q (w 0x282c06b41c18e4a 0x76c32285010432 0x29416882e105ae 0x6bc240825681af) (w 0x86412786450a62 0x16d42ed855b0b56 0x2943648a0b12a2 0x50439284db0322)))))) (q (q (q (q (q (w 0x1c7c21d86e70e42 0x1cbc0a581c10e52 0x1bec33287190e46 0x12040b3858083ef) (w 0x24b42a6849503b6 0x59e36485030a02 0x16d4086855b0649 0x35c0b38a0b03ee)) (q (w 0x1ca40a0871f0876 0x6440a587250382 0x1bec33280a50e5e 0x35e26d87230e32) (w 0x1c7c0a5c34312ed 0x35e39780d702cf 0x1c620b3c1670e5d 0x27cc07d8199014a))) (q (q (w 0x1c7c1a587250cca 0x1a2c00687210986 0x8d40b3872301ae 0x35c4bb871e81af) (w 0x22043ab40d78e5e 0x1bcc31d86370b56 0x6bc170849508e2 0x156c21d82190c8a)) (q (w 0x1ca40a0844b0e5e 0xe5437d800d1052 0x1c6405280d70e66 0x59e38f86650672) (w 0x125a0c8c43509d5 0x192438f41938326 0x1cbc0b3872309be 0x7e423e859882cf)))) (q (q (q (w 0x1bb42f1419983e6 0x78c48141c189a2 0x3fc31686450a22 0x110441382930402) (w 0x1aa438c80a50c22 0xe5426882e70852 0x130c1b286650e46 0x1cac38f881d0686)) (q (w 0x35c399853909de 0x59e0b38333001a 0x76e1ca80a50381 0x26120b3c1670e5d) (w 0x1ccc004872f0c66 0x260b3872501ae 0x9c206bc2d71291 0x1faa0b3c1a511da))) (q (q (w 0x69615d82b70ffe 0x137c19e82f30659 0xf94037823883ef 0x14ba037c1f7131e) (w 0x1bc3eb41f98a02 0x96179833d004a 0xdac29c84c501c5 0x2140f7406f89de)) (q (w 0x1fb426882ae81c7 0x7be1ca83d3102a 0x1f6211ac0130489 0x6c44854115822a) (w 0x1d2c0a084d7062e 0xf1c40d87150cfe 0xc0414b822e8473 0x64338422f8606))))) (q (q (q (q (w 0x6438342458cde 0xb9c046424f8e0a 0x1e4c3ec869f0f46 0x98604089b084af) (w 0xff201ec42d0079 0x48408d8459086e 0x62449a411b8de2 0x82c3fd4121929e)) (q (w 0x100c01e41898362 0x99e26284f2807b 0x35a015c4d30055 0xd240b940d7886e) (w 0x6961dd81a482e7 0x2aa016c0030059 0x134400340ab89b2 0x4962628124800f))) (q (q (w 0xc202fc33900bd 0x136403840318362 0x6e626c81b880e3 0xbf20fdc42703f5) (w 0x294021426d89ae 0x9c619c83828087 0x1d12139c337140d 0x9de2228443064e)) (q (w 0x9ee33f80890e61 0xa360d8827303a5 0x188a118c2310119 0x22c2149c6810a9a) (w 0x251c480429b90c2 0xa860528740853b 0xa960d884c50389 0x192a0acc8fb02b1)))) (q (q (q (w 0x2f402d80cb01fa 0x205a02dc0e501d2 0x2032072c4c503da 0x56c0db80130022) (w 0x6c40a08161111a 0x2652008c12b07c6 0x5041034013886a 0xd4418e836d06c2)) (q (w 0x1fb418080ab03a6 0x15742ad88370fde 0x29426c833705ce 0x3a604481b10986) (w 0x1de442d85bf0855 0x97c2ea859d0b72 0x964158877b10d6 0xc7409c8141029e))) (q (q (w 0x1fbc3f681d306a2 0x6c426c82e70e9e 0x3a405b804511e6 0x2943be80190f06) (w 0xed207ec3370112 0x14fc117814f04e6 0x3f42ca85c510d6 0x3a447980b7008a)) (q (w 0x1d3c3be81b10112 0x29426c833705ce 0x3f600c87830986 0x21e0228087016d) (w 0x1c0c09cc0fd0e3d 0x1c0c09c8738840f 0xebc0e688d48273 0x8be493859c839b))))))))) (q (q (q (q (q (q (q (q (w 0x1efc38a853f008e 0x137c32c87830092 0x3bc04481b1013a 0xf7416f8782855b) (w 0xd0435082ad0222 0x6941ee42ad875a 0xdd41c2810f0c1e 0xabe1d68341132e)) (q (w 0x183c29a81a50475 0xdf41b88005057e 0x940fb898f0f22 0x1bd415782ad0f2a) (w 0x961d6834109be 0x12e40fbc2230a65 0x7661d684df03b2 0x7de1d684df03ed))) (q (q (w 0x19fc11dc0250019 0x1a8411c800c855b 0x1efc1eb87c9070a 0x137c024867b04ca) (w 0x7641a083ad050e 0x38415686be8473 0x8e415f85350e96 0x12e401d80951026)) (q (w 0xeb41a081d903ee 0x9440d83dc8077 0xf1c307800d034a 0xeb43a5867f0682) (w 0x137c11d8032804b 0x94280867f0a42 0xa7c1ee40258e96 0xeb4012803b07b6)))) (q (q (q (w 0x5b446640258682 0x15742b0884d0652 0xa8c00f40338166 0x234c018403b84f2) (w 0x74c0ad85a7008a 0x6c4213812b02c2 0x1243ee87310f7e 0x135c33f84df004a)) (q (w 0x963c187150282 0x213429f80850061 0x169c46983290b46 0x6c40b6c1d301c3) (w 0x19fc02487bf001a 0x1e0c38a814109ae 0x74c0d8800c834b 0x3638a814109ae))) (q (q (w 0x1dc13d896f0f29 0x93400e817683b3 0x1e0c3ca811512de 0x9ca08ac7d90f7e) (w 0x1efc0ec81150996 0x3439881b101c2 0x1e940d284b10966 0xf1c3b587d1004a)) (q (w 0xd2c26b867f0e2a 0x19ec0dd400d8f06 0x1e9435f84df042a 0x3404b80a5013a) (w 0x3633f87830696 0x1e0c00681490f91 0xdc44ad400d8e96 0x102441f402585ea))))) (q (q (q (q (w 0x15942f481ee822b 0x14c03341a58ab6 0x2940a0828c80cf 0x19fc0ddc4cb09aa) (w 0x1fb403887e083b3 0x14fc42b85950486 0xb9c06884d9108a 0x21aa038c12b0362)) (q (w 0x15942a980b7029e 0x2243f0841f0bb6 0x6c426c82e7014a 0x7be12181b6829f) (w 0x4ac3e8876b03b1 0x766398871504f6 0x168c426886b0cfd 0x19fa0ecc1d90e62))) (q (q (w 0x13640ec81d3014a 0x1cc40d887150282 0xe3c1ca819c83b3 0x19fa0cec00d0f66) (w 0x7643e4819d029e 0x1ecc19a87310fb2 0x171a0cec715001a 0x6743a541d98996)) (q (w 0x7de23c8248833b 0x85628083b90a65 0x27e044809f0825 0x24605a80910175) (w 0x5ee0bd82a908dd 0x8d211cc5870eb1 0x23e403580910b6e 0xa54286406b84a2)))) (q (q (q (w 0x132048c369079a 0x7e2026c1af05c2 0xa3c00241f98516 0x8d6277886c800b) (w 0x4ec2d5858302b1 0x56622780148277 0x80410b87710d69 0x10c414e423b8456)) (q (w 0xa5c43f424385ba 0xfd414c806a8493 0x924423406b87ee 0x14a448482ff030e) (w 0x154c40a885b0c5e 0x13bc29c85950b3a 0x1e940ce8794830f 0x12cc12686fe8493))) (q (q (w 0x3940248793001a 0x38442687bd0376 0x1f340a081d30b46 0x6c4040834b0ece) (w 0xcdc12b4251814a 0x1f1c2a3802d0f26 0xc5433e81b104a2 0x243a482518d3e)) (q (w 0x95e26887810e26 0x6a4139c375058d 0x1af41c7841107b6 0x6c419b8073029e) (w 0x9407087bc80e7 0x50416a82c703a6 0xe043e383df022e 0x29403987930a8e)))))) (q (q (q (q (q (w 0x134412b87490362 0x1c4c1a5867d0012 0x15416340258f02 0x1561c2837501ee) (w 0x1d24039c4d904a1 0x943ed81f500aa 0x1e04389834b0012 0xb540fc82c6804b)) (q (w 0xeb404a83dd0866 0x15626f81650696 0xdc43c983a10e91 0x137c02487bd0e26) (w 0x23a204ac0550fb6 0x2fc06188870286 0x159c09680cb0182 0x166c2ce85fb0bea))) (q (q (w 0x80c07781270b2a 0x1af43c984ef03da 0x22cc0e6837d0fb2 0x109c04a82c70522) (w 0x1d9c3e684cf07c6 0x1ef409581650696 0x1f6c38984df0092 0x1561ad808100aa)) (q (w 0xf6c1ef83a513a5 0xe14139409582ca 0x1f1c04a80550d3e 0x943d181650292) (w 0x19f43c080090696 0x14fc0f781fa804b 0x10e427540558362 0xefc19786e2812b)))) (q (q (q (w 0x242c0e986bd012e 0x6c426b814101c2 0x1c4c3a480bf89be 0x30e02385908183) (w 0x73c0b7815b0346 0x440b0843d01c2 0x1d240d88141002a 0x109c06087db099e)) (q (w 0x1c4c09584c90f9a 0x32e41487c68183 0x137c04a87bd0182 0x21e40aa81dc8183) (w 0x9643c9824d12de 0x1f6c1ca83f11376 0x25425884b309b6 0x38407387bd0872))) (q (q (w 0x1c4c0a081d30b52 0x32c05284d90362 0x19f406087a30e92 0x8cc10881d28183) (w 0x53c4df87e9024a 0x1d240d884d9014a 0x173c2d585530e26 0x67417383650602)) (q (w 0x1e4c26580890032 0xccc1a183490f46 0x1ec433e87cd0182 0x32e1b283008183) (w 0x130449981eb110d 0x131427787f506be 0x9406040ef872a 0x27a012c0090f02))))) (q (q (q (q (w 0x306355873b01ea 0x54a07bc0890d09 0x29429f82330376 0x1bac36286cd0362) (w 0x49e1b280890646 0xc744ec80d9142d 0x26fc0f5823303a6 0x6c415280a509b2)) (q (w 0x15942d582e706ca 0x17143f685cf0aa6 0x36626580891146 0x239c44d83970181) (w 0x120450f81f30456 0x1bcc346874d1202 0x125422784710462 0x191c41782e1092e))) (q (q (w 0x49c06c86fd03ae 0x17142b28553102a 0x132c17388a30b9e 0x27a424b40c18112) (w 0x49e0d782e10456 0x12dc3f1899d0f75 0x8fc20083ff08ba 0x193c07f80470ebe)) (q (w 0x1c1c36e843b024e 0x231c08c82fe824f 0x74c2d187ef106e 0x16242c780a10c16) (w 0xf9c3ce8141028a 0x13bc29c84d31186 0x24c409481270f4e 0x4940f181e70246)))) (q (q (q (w 0x10ec152886b0a7e 0x1c1c3cf83650112 0x8ec3d341198362 0x1434289853903c6) (w 0x6bc1708497089e 0xc04327849f0946 0x158c42d862f03ae 0x16542ce85530fde)) (q (w 0x1c1c39e81b10232 0xc8c21d83650182 0x2102060c0890996 0x8400b88a9133a) (w 0x1b743d381c9002f 0x1ad4304864e8043 0x1fbc2b1813503ae 0x24c443585950b3a))) (q (q (w 0x6436e808902c6 0xfc02e864e8233 0x2ec0eb80970d6a 0x3ec2b180db119e) (w 0x7f40e286970b3a 0x78c112821f11da 0x1b7401085210232 0x61400c824f0362)) (q (w 0x132c04480c10492 0x1e32010c43b078e 0x2942da82710282 0x1d1c302405d872a) (w 0x177c2878091024a 0x81402e86250b2a 0x131427785390382 0x7f40f9824902fa))))))) (q (q (q (q (q (q (w 0x1e3c0f180f10d2a 0xe5405281b10db2 0x86432640bb8f0e 0x804359855b1206) (w 0x14e40e0800700ba 0x5b202ec395014a 0x1e343c580c18282 0x174124802d02c6)) (q (w 0x2940d886d90176 0x5a05dc78709b2 0x1fc402f401789b6 0x6bc0a0864d03a6) (w 0x2940fb822b0f1a 0x14c32640f189b2 0x2f410c8077019e 0x264c2b180b50d2a))) (q (q (w 0x16a407a83970306 0x1f8c10b89bf0d66 0x1b6421d80f10402 0x136405281b10e0a) (w 0x7cc17089fa817b 0x39410c86950c9a 0x168c2d4884d0ac6 0x7dc3c6814103a6)) (q (w 0x92405e8225043e 0x136405d8797002e 0x1c1439d81b1014a 0x10ec01086d90f0e) (w 0x74c07087c08043 0x6c4052814110f2 0x1e9c3e58717004e 0x1efa013c2fb0e9a)))) (q (q (q (w 0x11c437985270006 0x194c0d782e1092a 0x7413e40bd872a 0x10ec126896f02ee) (w 0x286414d401d8692 0x212c18782e10f92 0x38403b86550d3a 0x7405e853f0116)) (q (w 0xfc418e82590946 0x158c073863b0432 0x168c2d485ab109a 0x12c42a383490876) (w 0xe5401784cd0966 0x69a00ec0a50362 0x240c24b81f302f6 0x101a05ec1af05c2))) (q (q (w 0x13041af8321034a 0x195407f804700be 0x1f242778539017a 0xfac045869d0036) (w 0x1ba405281b1072a 0x8c0bb40bd8f86 0x10ec126896f10f2 0x742d940238692)) (q (w 0x1edc15081b1019f 0x8c26685470e82 0x3c601784b10966 0x13340d880a5019d) (w 0x11420740cf805e 0x3ac176815b0122 0xca42f2862f0636 0x16742a987ed0c2a))))) (q (q (q (q (w 0x2322093c5950b36 0x8fc07782630162 0x1dc186830f06b6 0xe54093853f0f5e) (w 0xf8c213812b0992 0x1f12058c53909de 0x154c10c815d024a 0xc6a077c5650b06)) (q (w 0x4562ed863b022a 0x1ebc02280790285 0x154c077853f024a 0x14e4058813d022a) (w 0x22c346801b0e96 0x4ac26483950646 0x7c2058c745084e 0xc7c323882f089e))) (q (q (w 0x174c2b285f10432 0xe54058880b0bb6 0x7c2058c12b0992 0x113c07f8647105e) (w 0x109c191831f00d6 0xc3a5406b87c6 0x3be1ca86f30a4e 0x2bc02380cd0b21)) (q (w 0x102423a815b0a0a 0x1fb440a889301de 0x160c2a9806b0bde 0x109c09584c90aca) (w 0x12ac252809b0e8a 0xca412a40cd8366 0x158423884090926 0xc7c03580ef089e)))) (q (q (q (w 0x176c2fc863b1126 0x132425284ab019a 0x33604d84270256 0x157411c88f900b1) (w 0x98c03582ed0532 0xc8c2fc85c3063e 0x1d141f1812b0992 0xa0c16683ce80b3)) (q (w 0xbb41ad81690342 0xc342a4859302ba 0x38c05786150bca 0x17dc03b8085015a) (w 0x1ac3a3853f0bde 0x1642b285830aa6 0x4ac26482fb0646 0x28c3a283e3084e))) (q (q (w 0x158c03540598136 0x1ae2cd859d0bea 0x14e402c88150241 0x1d2c15585ef09de) (w 0x8fc00d861d04c6 0xc3c4be868d06f2 0x14fc03b8081061a 0x2c404d80cd00d6)) (q (w 0x12bc1a482fb019e 0x4ac26483950966 0x12c4266802701e2 0x10ec2a386e7005e) (w 0x16600480250042 0x4d410080bd0d75 0x6c400e80ab137e 0x12bc0788059123a)))))) (q (q (q (q (q (w 0xbc25884cd004e 0x10ec01085470dce 0x24b200ec009004a 0x2041158689023a) (w 0x1b1444681c703c6 0xc38a40598362 0x3fc025406b8a72 0x155c03c841b016e)) (q (w 0x4bc0988541121e 0x4542b2855300b2 0x80410482050d4e 0x13344df813503a6) (w 0x2940d8870f072a 0x162025c06b0992 0xac10082090226 0x39c31d80eb0a4a))) (q (q (w 0x168c2d485ab109a 0x1c3c1ca84cd0096 0x1c35384c9014a 0x51c2a8402b80d6) (w 0x1c2c386802b04ba 0xc8c1ca801d0dfa 0x151c37384cd004e 0x12c425980230876)) (q (w 0x240128021005e 0x66c44f8010803b 0x10f421380e1112e 0x1e7426481b10282) (w 0x743cd87070e7a 0x12cc26680270046 0x151c01786e70962 0x24012843b0042)))) (q (q (q (w 0x68c0e780c2803b 0x440ad843f02d6 0x5421e816101c2 0x6c4267812b084e) (w 0x65c4fe40218282 0xae1108493092e 0x1d343e0808900a9 0x16840f4404b8f2e)) (q (w 0x6c407083e080b3 0x28e1df86e28137 0x2ae26f834309d5 0x76012843b003a) (w 0x9041e483990ec1 0x14e4294893505d2 0x32c17f84d309de 0x216c317878508e2))) (q (q (w 0x197c21785b1102a 0x1dec2ca859d0aa6 0x1df43a7805510d6 0x2b609583650112) (w 0x83c109845d0d85 0x156c02f40af8442 0x2f61ca80a50b6a 0x2241b288bf03ad)) (q (w 0x2f43ba848b0ee6 0x31c4de8171089e 0x8ac481892d0c96 0x1a4c38184c50daa) (w 0x6c4277853910d2 0x10d439c89170d62 0x494048858a8187 0x177c12d82ed0a1e))))) (q (q (q (q (w 0x154420f86250b2a 0x1dd41ca80a50b6a 0x1d3c07b87730916 0x13bc26281b10efa) (w 0x30a048c1410a72 0x10d404881e3015e 0x8448b87790d62 0x1ce436a877b0282)) (q (w 0x1c0c00484c5004a 0x2212048c521003a 0x11f40f980c30402 0x134c36a895508e2) (w 0x13bc29c88690d26 0x1dca057c7390362 0x1dd443580c38916 0x1fec2d18395109a))) (q (q (w 0x32e26981b1112e 0x26f43ba80ad0185 0x24b432580c7017a 0x131436a822b1206) (w 0x1ac40d888690d26 0x4ac0658201122e 0x66205ec4ef0a72 0x1de405e80c3844a)) (q (w 0x1c0c28386d5015e 0x13bc29c88690d26 0x2be21787390362 0x16540c3881509e9) (w 0xd9443581eb03ce 0x134c262808901ee 0x76c3ba40bd8a72 0x1d3c05e87730916)))) (q (q (q (w 0x1dd205ec5390efa 0x9c4065c7730916 0x8644de855b015a 0x6bc496864b018e) (w 0x82c0e5822b0d62 0x4ac06180bd0402 0x131428386d507d6 0x13bc29c88690d26)) (q (w 0x5c2056c42f0362 0x99c2b940c7891e 0x16ac313844f0132 0x48c31d8635073a) (w 0x8ac10080bd0a52 0x11c423e81f3018e 0x2b43bc895507ce 0x24421780af027e))) (q (q (w 0x13bc29c88690d26 0x1df43a786d509a6 0x2401287390362 0xf2048c01d0e06) (w 0x14040ef403d88f2 0x11743f187bb134a 0x23ac2498495082a 0x26621a84db0daa)) (q (w 0x158c02080350195 0x3ec1b580e50b3a 0x78c0f986930102 0x2b626281b10daa) (w 0x2be072859704c1 0x1a4c30980590d61 0x23842c084bd015e 0x6ac49680c70c96)))))))) (q (q (q (q (q (w 0x6c436a822b035e 0x77a02cc4810e06 0x14c16d80d506f2 0x1dcc470869300ee) (w 0x1fcc49080e5016a 0x27424b884d0ac6 0x11742d185a901ea 0x85c3f183e10d62)) (q (w 0x2b402c82010442 0x50404c848108fe 0x10d401e877b09ae 0x1ce40d886d50ef2) (w 0x26a02cc7850e06 0x12043bd81f3041a 0x37a04cc6d508f2 0x18436d8057071e))) (q (q (w 0x14c3bd80f5013a 0x85c3f1809b0d62 0x14e0d786d50402 0x197c3a381b70ef5) (w 0x1eec11584b703c6 0x6c401f804500a6 0x2492022c1af0132 0x10943bd859b0282)) (q (w 0x78c223865f0e8e 0x1b543dd822b096e 0x14e09583eb0362 0x85c35880f51155) (w 0x6bc04c804500a6 0x1dd449182d2808b 0x1b540f4805f0d62 0x271c35840538f0a)))) (q (q (q (w 0x41c11586d70402 0x1ebc0f18079010a 0x16943a3853f024a 0x1142b4856b109a) (w 0x1d3c029864b035e 0x136c26281b10efa 0x26e2022c12b0f0a 0x122c47382b90266)) (q (w 0x26bc48086db0926 0x1dec2178479128e 0x1dcc0f180770302 0x1d1c29f81250f5e) (w 0x156c42685fb10d6 0x1b541e380450aba 0x1e1426285070362 0x6d2022c12b07d6))) (q (q (w 0x248c10b805b0db6 0x2742b387750d62 0x22c2ce8097014a 0x2040f6836b01ca) (w 0x1e1402c80450d26 0x1ce40d887030122 0x116004801d004a 0x124c24b82bb03bd)) (q (w 0x59c22c83770712 0x1dcc005843502ea 0x2e38186d501fa 0x1a4c2ce80fb0081) (w 0xd6c0f181fd0fd2 0x1c0c1f5817504a6 0x1dd424587730996 0x2841c940418016))))) (q (q (q (q (w 0x904251852d03a2 0x24fc17f83010402 0x18c476835b0456 0x14e269847108fa) (w 0xd9c0148399079d 0x324164869301f6 0x14c13481df092a 0x75c358864b006e)) (q (w 0x158c42d85e5026a 0x16542ce87ef102a 0x1de4010853f0ef6 0x1dcc26580890082) (w 0x6c43be874f0916 0x1c0c36a80170f0a 0x1143c1800b0eea 0x7400480250e72))) (q (q (w 0xde26480208053 0x10bc21a877b0ef2 0x192c135859c80a7 0x1de40d780890a7e) (w 0x122c02080290ee6 0x1c0c005877500a6 0x1143c180170f0a 0x7436a87390362)) (q (w 0x91a00ec0250012 0x1e1449180970dbe 0x384029890b03a6 0x1de40d884d70282) (w 0x10d439c877b0e06 0x1dcc3ba848b130a 0x1e72014c0250012 0x11641484eb09be)))) (q (q (q (w 0x15e382848b0e0d 0x13244bb80210459 0x10ec02b8333008a 0x64202cc33b0672) (w 0x16e3c3878b09be 0x12c425980230f35 0x10ec02d802f0916 0x1cec245873c80b7)) (q (w 0xa421d805b00b2 0x74199833b0672 0x8aa00ec0250012 0x113c0cd81e30056) (w 0x109c00a843d0022 0x151c37386770d02 0x132421d86670cc6 0xcd44c886708057))) (q (q (w 0x10ec199802b0cde 0x19c40e1866e80b7 0x12c425984df0046 0xccc02d86750322) (w 0x20b41e4405b878e 0x4a442b4061824a 0x3c0478177047e 0x8140308589014e)) (q (w 0xd943fd8145083e 0x13bc29c839505ce 0x1a0433882490282 0x12c426f835d0cee) (w 0x19a40c8898712ee 0x199c0d886630cf2 0xf85f6 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1769950938648330244),(1,16979599447),(2,8043748803320638677191),(3,4722938488406671810591),(4,52),(5,76473450322036581225373721),(6,16913277052),(7,4888627756307455563542346103955480),(8,2576153253188748146221171624812585),(9,132506520920279),(10,3984960646211910934569),(11,1148557009374953632),(12,16979255381),(13,139104999874717),(14,10738212889),(15,574473094970082798742581878982),(16,314471832627739587057102954521),(17,8892362092101781569737),(18,1966240),(19,345765437069065063862134568598410201833497),(20,7969894247734702669849),(21,72845639850068300855156760),(22,1139537705156648985),(23,135256105197769),(24,886454532439467932373360123908),(25,649855940775686133694504631868813896527100195749553569796),(26,84628386433217747979804692),(27,38387195256937462955843609),(29,574473095154568256077478568134),(30,1148550411634647166),(32,42041724001885841143878981672250023961),(33,232759326963664201220714864660),(34,1044953874295472214),(36,135255299989705),(37,628942456550678210946017861657),(38,8892235955024707068039),(39,62871559003799854209179781),(40,1148557009375518882),(41,596757526243815461527428079641),(42,31133566480215799031472148),(43,127549120872488),(44,596747851184668128602550083609),(45,72845196943528311682146328),(46,22016455587330441340759717469345180142665032081433),(47,84628386433217748785111057),(48,316950433490340221827147997225),(50,140203907473567),(51,72845197002109746018394248),(53,581034177429430312),(54,841834288957424684238159142931),(55,314474552489441284032781615133),(56,67958830040633119784719279233455005737),(57,594279228350629581848213626921),(58,287228385538451353318900047892),(61,1026940575633997924),(63,132505648423113),(65,16174997705),(67,84628054382809525103280133),(69,2048763556934763688188181169250326),(70,37782178872765186451062813),(73,42041399456076040726292460455508230152),(74,135255299915977),(79,292182262238226992594793259033),(81,140204511518879),(83,14647106643980540108804),(85,15571017929),(87,309511608144956658305802051592),(88,6902558610634024162730628670768345674319362148509611563457956632156381206),(92,693273021577825671729526317081),(93,22016455590056689461017842355051627789754275536921),(95,42374010678804150384283335447965671449),(96,2393579379406396224198170376347670),(97,623994626140793147029099659421),(98,139095066730520),(101,127556771299412),(104,232759326963785807757710794759),(107,1085493418036633776),(108,309514329519489540355665600537),(109,84628386424209449414762518),(110,86443915016481287933517846),(112,770029838001851637697752670233),(114,11363757328498918924313),(116,5699666615675685070290609437483033),(120,328067596484251249494497982311054948245529),(131,2150098843603716459575852614696964),(139,1013430876934627488),(140,189339092548885895273941370803984691908198209637654553),(141,139103590490275),(143,37783433354946639397535773),(146,11363757328498919055401),(154,11437553313092724842521),(155,8375677596759980499101),(156,109957001945113),(157,1072091741169988442425332670500),(161,2150190453584585897409895756611588),(164,15503990985),(165,140203907539145),(166,38386641791581349694840863),(167,232759326963799318556794232857),(168,123705862979614),(172,8744220617228975251497),(175,38085074311364760144543774),(176,89767428043307229095829545),(177,9335137994714801209506),(178,1013428127551529120),(185,1031441426616492230),(188,125733008043305150890836048),(189,138554371768461),(191,567044548113810799563835556040),(194,139102583947318),(196,316951037953259037440702988319),(197,1022569605757963434224976732191),(198,954851637325955088),(199,93997782959226897801060393),(200,135256105328856),(201,76775681939149551442723022),(202,1085493419445952708),(206,138546787311701),(214,14647097636781151133702),(219,93393320049403090404974596),(220,36876517584271886373928979),(221,144296839413380026924446053385247345811476),(222,314474552673922235021151223861),(225,123151275712597),(228,16576921686),(234,1032478869355378396349382189109),(235,84628386437713650757304337),(236,1866199586675567077478861807730708),(242,1085491220020134033),(251,9408924972660920139873),(255,38690238310050060988465181),(257,11363757328497979400217),(259,900767759934611481),(266,1148553159608090783),(269,725132322403459095),(270,86867257270295),(279,11400231966485950660616),(282,316951038063953011582129438749),(283,2924897),(286,15436906723),(289,9408924972110761762978),(290,139102583947288),(292,138552828133500),(295,139102583947304),(303,1468229558850871302),(310,257522661737839316826474324009),(311,1035950524204638342),(314,15385039450176544382996),(315,1878065922980880466),(320,72846340934460285912645768),(324,9408924972109419585698),(329,596757224676790201967589703704),(333,76171219038349435975893189),(336,1026875696460537879),(338,11363757332347545362452),(361,77078097884006441846825117),(387,14563409974),(399,107598678076772488547999780),(401,67),(404,3481897),(407,9261373532570816012438),(423,93393799696300595745202212),(427,8892393620598781919440),(430,139104798777573),(475,3791296842547965806306443742599900221635870724),(514,1032480683002470323365738094669),(520,8302007724501753921695),(521,292182262238226981049451331604),(527,232759326963785807757710770198),(548,871548477969045276132096270416),(550,8560262142083443753031),(554,1639370194458083372),(564,88521222373400),(581,15571017941),(590,93091567993669817861308421),(670,2109588490735310581555671108583432),(675,15503892681),(678,9408924972659309617328),(681,3547445),(684,14020097521897922011165),(687,84931761631311416244502560),(689,3514649),(690,3547417),(694,3514655),(698,1468229559052197894),(710,257522055762161382530610438152),(719,1026930671908069381),(737,130568490055422470280331314),(750,119860593524776),(758,981901280825409620),(776,2393611563733162676467502080507924),(781,981902380337037398),(782,119860593524790),(784,1035947774888738918),(785,119860593524760),(787,3416445),(788,1008886589873487968),(792,106692426519498125118128222),(800,88521356574736),(815,140203907670242),(877,1148550411634589793),(883,140203303542985),(931,11363649245956354228265),(937,84628017489329076144701465),(943,227807566732794247322431291400),(968,135255501316309),(976,9408947495606255190178),(983,11363757363134139375652),(989,140204511707326),(1007,11474446839726003904543),(1014,3383639),(1015,3383607),(1019,21270183535851542844599138460688384080),(1020,314474552895283167754157989920),(1021,316951037953259041289128001574),(1024,2596457951153457568679633971986452),(1039,14563311640),(1040,14563409944),(1044,15503917257),(1047,11878711312),(1050,2548021),(1051,3416405),(1052,21270000932261458332952081026184249364),(1054,3449173),(1062,3416373),(1064,1144031959606616104),(1071,38388006895662307465281567),(1073,8302007725051375820960),(1077,11363577185613537116185),(1105,841837009926003066741935742996),(1107,140204712845471),(1112,76171219038349435975893196),(1113,9335065929974206242976),(1125,139104999669869),(1126,11363577184513824161817),(1127,314463369482712331315556114457),(1136,109960826789897),(1137,8892402626148500578480),(1145,84628054391816724358004743),(1146,131952201162780),(1147,11437553330685045162015),(1152,9408924972660920287408),(1155,2576128491667288936085707345477676),(1157,93696104699460626340372505),(1169,1004420927826411550),(1174,132503634845858),(1176,1026938368556441637),(1180,17114661080),(1187,1148550411634221218),(1195,2576153250166027710283027342082068),(1200,8892393620598513279152),(1201,1085491220154228896),(1210,16576921702),(1212,2474746160557239841457292339200020),(1218,16175128792),(1219,15504023768),(1224,15571026135),(1226,15571099863),(1227,1013431976714764445),(1247,11437373172956055117849),(1256,88517128732700),(1260,15237542093418975084594),(1262,3300654586388159879863221498903696558469988356),(1273,10469679125),(1278,76775681952659249403863214)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1399933 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x173c05385530939 0x132c0d688a30c22 0xb9c068836509b2 0xa5422a40638362) (w 0x1e61b288391002 0x1154202829502f1 0x20f41db408586ca 0x40431582cb059a)) (q (w 0x2143fc850d0fee 0x181c03c807d011e 0x18406880630ae2 0x13bc29c8395029a) (w 0xb9c04684cb0cd2 0x24b2031c3650362 0x35c0ca8225026e 0x85403286230496))) (q (q (w 0x19626d8661042e 0x19740548397083d 0xf433b814100ca 0x23432d80630d02) (w 0x19c412282e70492 0x19e417d800f0686 0x199c0d8805b0cc6 0x7433680090cea)) (q (w 0x12cc011400f804a 0x207c33781910962 0x743368675001e 0xac337400f804a) (w 0x17f401840658cda 0x58427781d5011e 0xb9c12483e300aa 0x19c412286770d02)))) (q (q (q (w 0x133426f84dd09b6 0x8144ee403185f6 0x5843fd81b9011e 0x5041f1842700aa) (w 0x1e60d8812b0992 0x10ec333803109d5 0xc6032866d0cc6 0x57c284813b0b85)) (q (w 0x74c0db80a90e8e 0x63c1368453011e 0xf8c213801500aa 0xb9c09584c90282) (w 0x34a03ec4d90362 0x124c1a9835502f6 0x251c36d80c30526 0x1f433b84790512))) (q (q (w 0x19840d8808d0cb6 0x16c331843b0cf2 0x199c34082e707d6 0xacc318844880fb) (w 0x1e40de825f0aea 0x1c403080d10b76 0xd9417386690362 0xe54268853909de)) (q (w 0x92403e866700c3 0xc41a18671048a 0x16c007806505f6 0x7433c866d0cc6) (w 0x1632007c0250012 0x47c0cd897907da 0x196c4f9849703da 0xa041c282a7007e))))) (q (q (q (q (w 0xec15e88630c46 0xb741ef835307d6 0x7633784cb0362 0xc1428981bf02ad) (w 0x169c41b86270652 0x66c01f823f0b46 0x238c13f827911ee 0x104416082bd0cba)) (q (w 0xd5c227845b0c46 0x12433b84b10282 0x13bc00e8675130e 0x91426582e7001a) (w 0xd6c331843b0cde 0x258c16e83df06a6 0x19d200ec67109a6 0xac25884b30046))) (q (q (w 0xa9c0c9402b805e 0x5940a486230063 0x10ec3338521003a 0x258c16e83df06a6) (w 0x24e4340401d8056 0x19b4410843b003a 0xe4140401d8ce6 0xae16e886304de)) (q (w 0x1f5401cc0890375 0x25d40e487970e2e 0xc8c1f580491272 0x258c4c2802a80b7) (w 0xb741ef805b0076 0x12c3e540658876 0x19413283ad0e2e 0x258c1ef805b0076)))) (q (q (q (w 0x1ea2025c43b05ba 0x2240c887ab00aa 0x1e2438484db130a 0x1942025c04b0f6a) (w 0x1adc079803f00ce 0xb4c3d08753016e 0x2341c780e90d32 0x294173814f0f66)) (q (w 0x1e6426d80170112 0x1eb43da87890e12 0xccc1a583430dc2 0x1dd200bc1b10096) (w 0x1c0a025c3410272 0x6443bd877900aa 0x22426d804b130a 0x5c3b987770f0a))) (q (q (w 0x13640604017803a 0x1dec3bc8703014a 0x261426d81910052 0x743bb8785068e) (w 0x3c00b82fb0362 0x9a014c009004a 0x1b9c24584b1099a 0xa421d8547005e)) (q (w 0x94007801d002e 0x1b9c3a640178012 0xea014c7390876 0x1241ef83ad0056) (w 0xc1c16e89630486 0x10ec26d873f0d9a 0x5c01487390e9a 0x113200bc00f004a)))))) (q (q (q (q (q (w 0x1fb430e83190546 0xc0410e85c50822 0x134417383370c22 0x1872014c3df06b6) (w 0x10ec0b281490062 0xc64b1835305ba 0x1cec4f984c50051 0x22cc1be8385001a)) (q (w 0x5cc458402987be 0x3cc04f873b0126 0x125413f882f007e 0xb0415e86ab043a) (w 0x1344014861d0822 0xe3c1a980310e7a 0xc1c16e896307be 0x10ec00b85210e7e))) (q (q (w 0x24012800f003a 0x1ec01086208053 0x131414d82c10bba 0xac006827902e6) (w 0xd4c21d854706fe 0x258c1a582dd07be 0x22419b89568063 0x3cc06e81e08097)) (q (w 0x193425784b50ada 0x89449680490b52 0x82c09a8221035e 0xb0435984951162) (w 0x12c36c85ed0822 0xe3c21d800d098a 0xb741ef835306b6 0x16e05289630696)))) (q (q (q (w 0x13ac015835d003d 0x10ec018805b0292 0x7e4b182dd0696 0x20407c822f01c9) (w 0x6bc025864d0d2a 0xa0424b84c5007e 0xe1415182a7001a 0x29400f88b306fa)) (q (w 0x258c1c781b10876 0xd2c16e83df06b6 0xa9c4c28192801b 0xb741ef843b050a) (w 0x3cc059401f8696 0xfc2d4864f0ac6 0x22404e8135035e 0x1e1c35a849504fe))) (q (q (w 0xc420882c1057a 0x1484006801f0c36 0xb741ef83530876 0x12006c9630696) (w 0x122c01d8193054e 0x340b280130292 0xb744b183df06a6 0x1621d85210696)) (q (w 0x12cc01180390f11 0x3843d481910962 0x1eb40d8814103a6 0x1eaa006c0a50e12) (w 0x1fc3cc800d130a 0x2006c4d30646 0x13c2b7862900d2 0x40c0d782e1009a))))) (q (q (q (q (w 0x23cc05b80470ca2 0x3a434c80870ea6 0xb9c35b87b3011a 0x2940a680890032) (w 0xd0c1a487990f12 0x1eb4384800d0666 0xc8c01481b1000a 0x24012800f003a)) (q (w 0x81c3ba4001802e 0x161a383410ee6 0x2cc1d480f30d61 0x192c470817f00ee) (w 0x265c0f28117061a 0x158c07286930702 0x168c2d48779109a 0x50426281d30042))) (q (q (w 0x2c259877b0f06 0x81c3b98791130a 0x14c26981b1014a 0x5c3bb80050e06) (w 0x94007801d0002 0x26543ba40058012 0x743818053000a 0x1ddc00b8009004a)) (q (w 0x80a002c00f0002 0x1ce2007c7030256 0x50a000c001000a 0xcc3d7815b00da) (w 0x67c42688370652 0x14f42cf855d0ac2 0xcec1b2875f03ae 0xcba002c4c50112)))) (q (q (q (w 0x2943ba80a31246 0x242c0e986b1012e 0x1e140a084d701c2 0x13a4029877b0ef2) (w 0x1c0c272842f086a 0x1dca009c7390362 0x192c470848b000a 0x42c08487750eee)) (q (w 0x242c0e986b1014a 0x109c0a084d701c2 0x6c43be874f01da 0x1dda002c7790256) (w 0x26140fb890107aa 0x1ac43ef8134802f 0x14e411a8693020a 0x20d409a401d8362))) (q (q (w 0x42c34986b1001e 0x1e1400e8777021e 0x4ac002877b002e 0x8ba002c7030ef2) (w 0x238404080e5013a 0x42c08886930d62 0x3e0d880ed021e 0x2d43c283331271)) (q (w 0x16743f78563026a 0x6c404080e50b2a 0x17c0654017813a 0x135c485401d81b6) (w 0x1e1401e877b0282 0x742ad87ef026a 0x5c349810d0c96 0x5e0d880ed013a))))))) (q (q (q (q (q (q (w 0xce427584df0ee9 0x192c47080af0666 0x1ac408281090d26 0x140078777002e) (w 0x88c39c81b10026 0x1600087030452 0x3e2ae82750ef1 0x264419981d70082)) (q (w 0x1ddc32580530102 0x42c08487850d26 0x6c438188a7020a 0x143c1800b0eea) (w 0x3c06d40178002 0xccc3b980410112 0x26544c8848b0eee 0x2c3ba81b10e06))) (q (q (w 0x5c358809d0026 0x143c1800101da 0x4643cc40058e72 0x52419982270f4e) (w 0x1543ce898500a2 0x61412786dd0f36 0x10ec17d80890032 0x3043c6400b8106)) (q (w 0x6c401680a509b2 0x61438287870f16 0x1a74052808a801f 0x3400a80590f3a) (w 0xf42009c0830362 0xc1ca831f046e 0x1cfc39e87430672 0x20c264812b0026)))) (q (q (q (w 0x4e19c80f08007 0xd2400187a90f36 0x8f426686e7004e 0x6c21d80830a8e) (w 0x2e2001c02f095e 0x1a2402c806b0abe 0x15c42886fd0e16 0xd6c1bf80030e12)) (q (w 0x146428d801b089e 0x8f425784cd004e 0x151c01786e7044e 0x10ec076800b001e) (w 0x89c0b140038106 0x1c12001c0030236 0x1c2438386fd01b2 0x75c08486468017))) (q (q (w 0x173c0ec8565043a 0x3641b288a305ce 0x3e26280ed0112 0x158c040805f0319) (w 0x74c1cb85a90086 0x1e3410a81410d66 0x1e5c2a6803d0bda 0x1740d880a509b2)) (q (w 0x89c076800f0e76 0xbc11480d70446 0x5e21d84eb0666 0x1eb439f80e90ea5) (w 0xbc07680170f12 0x242c35a40178092 0x127c1758107020a 0xc040f381290d2e))))) (q (q (q (q (w 0xa9443580e5024a 0x156c42688370fde 0x6c43cf84c50aba 0x42435a40198112) (w 0x2d40eb809d0c9e 0x1e6404483650032 0x2c00b873d0f0e 0x13ac19983430492)) (q (w 0x10ec076802f0092 0x75c32040178646 0x217c00c81ff0d6a 0x6c419d83650a72) (w 0x113c08f40198112 0x43c4b086970037 0x13bc0a080190f32 0x1e1c0e4879d0362))) (q (q (w 0x137c191843b0e7a 0xe8c3a6401989ba 0xdbc13b89d101d2 0x104c05a81d90aba) (w 0x3b404482e7066e 0x82c03a401d8436 0x1a54359808103da 0x1cec3cb810f0216)) (q (w 0x76262801d0f12 0x3c39d805d0f2d 0x10ec00c801d0672 0x2a00cc4db099a) (w 0x1c5c19b88cf02a2 0x6438386fd0e0a 0x137c26d80230492 0x89c00b84b10966)))) (q (q (q (w 0x1e5a00bc0ed0452 0x74007873b0176 0x66002843b0002 0x40028003002d) (w 0x1a5c2ac8798802f 0x4d435a81050216 0x88c25b87ba803f 0x7c3d3865f08f2)) (q (w 0x1543f7862f0f3a 0x233404485950aa6 0x24c43cd87870362 0x2764074401f8e7a) (w 0x6c426282e70ea6 0x7dc3c4402589b2 0x1b643c687970486 0x942ad40298876))) (q (q (w 0x17c32640258ea6 0x1a54087810d0f12 0x6c42ad859501ca 0x7402c80188057) (w 0x8040a080290a42 0xac3f789bf03a6 0x29426c80250f16 0x92400f80ed0362)) (q (w 0x400b80050006 0x43c1b7868c8033 0x3c10d873f03b2 0x1cec04482e7066e) (w 0x3b4124801f0032 0x5c00080050006 0x113c1a78202801f 0x4ac08789610d1a)))))) (q (q (q (q (q (w 0x10ec055800e8033 0x43c344400f800a 0xb9c19b800b011a 0x1bf40d887050e0e) (w 0x10ec00787150156 0x2e00080050006 0x14e400380b10e85 0x151c1a4843b0026)) (q (w 0xbc26684b3095e 0x36006873e801f 0x7635d81050d39 0x3c00e80210161) (w 0x151c1a4843b0026 0xbc26684b3095e 0x414353400f898a 0x3c37e8689000e))) (q (q (w 0x1a72003c3390a72 0x1a6c344868d0042 0x7e10e8006801f 0x1c1c3cd80210089) (w 0x414006801f0e7a 0x13140f6800f021e 0x133437380270692 0x122c2a3823d005e)) (q (w 0xdc3a5401f8876 0x9638a87bf0f92 0x1aec2ac810b0019 0x1fbc3178135003a) (w 0x843a385950aa6 0x39200ec1b1098a 0x43c2d1869b109a 0x4c0a0800d03a6)))) (q (q (q (w 0x743cd82a10f6e 0x1b9c01383490362 0x151c11e802f099a 0x4e00f843b0916) (w 0x1bc10e8105001d 0x3419c83950162 0x1d043a1873d0032 0x8a41a480ed0026)) (q (w 0x1b9c01384b3095e 0x151c11e802f099a 0x4e262843b0916 0x3c003810f0019) (w 0x133437380270692 0x13142a3823d005e 0x10ec2458707014a 0x32003c0130dfa))) (q (q (w 0x82c2b18151006a 0x20407280750b3a 0x1bf438381b1000e 0x94262801f0026) (w 0x122c11e84cd004e 0xd242a3802f0dce 0x400180170016 0x124a001c0050876)) (q (w 0x107a002c49713fa 0x2a41cb86770282 0x414339865d03ee 0x6c4046865b021e) (w 0x56433b400785ce 0x6444c289610cea 0x198c00383330386 0x10ec373866f09b6))))) (q (q (q (q (w 0x2e0a58680800f 0x19c412280070339 0x1a04373866f0016 0x70c03140078876) (w 0x196a005c6790ce6 0x3608789610036 0x19cc0e180610015 0x198c21d8679001a)) (q (w 0x199c00384ef0362 0xc33682290446 0x624234400b8002 0x142c0be865b120e) (w 0x4400281ed03ce 0x109c227845308a2 0x5040118675002a 0xbc33b84b10966))) (q (q (w 0x13bc005866f0a8e 0x10ec33c8669098a 0x199c00385210cc6 0xc33682290446) (w 0x232c00a40058002 0x58c0178675095e 0x1433f8245018a 0x89c3318661062a)) (q (w 0xc000866d0cce 0x140558670800b 0x24001866d0876 0x1c4c08780728007) (w 0x50401687c6800b 0x1fbc07281d30fb2 0x2e42ae855b109a 0x19f405280090362)))) (q (q (w 0x151c3e3400789b2 0x27c2ad87930316 0x1af432b839700be 0x1c34f88f5021a) (w 0x136400287b10672 0x243a4871301da 0xc00087810cfa 0xd0c26f80948003)) (q (w 0x1e1a18828800b 0x1f1c05f80210fb5 0x143de84c9000e 0x1c4c00087a30686) (w 0x1e0433e80090e92 0x6 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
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
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h36 h56 h92 h96 h122 h124 h128
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u91 := (R u124 (R u96 (R u92 Z1427 92) 96) 124)
  have u90 := (R u124 (R u96 (R u92 Z1433 92) 96) 124)
  have u84 := (R u124 (R u96 (R u92 Z1438 92) 96) 124)
  have u76 := (R u124 (R u96 (R u92 Z1439 92) 96) 124)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1399933 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1553,(R Z2593 u122 122),Z3792⟩,⟨Z471,Z1870,Z2841,(R Z3939 u76 76)⟩,⟨(R Z798 u32 32),Z2140,(R u121 Z3143 121),(R Z4021 u84 84)⟩,⟨(R u21 Z1131 21),Z2368,Z3512,(R (R Z4110 u36 36) u56 56)⟩⟩,⟨⟨(R u65 Z67 65),(R u96 (R u92 Z1637 92) 96),Z2645,Z3866⟩,⟨Z520,(R u101 Z1934 101),(R u57 Z2922 57),Z3959⟩,⟨(R u85 (R u65 Z875 65) 85),Z2195,Z3211,(R Z4039 u90 90)⟩,⟨(R (R Z1206 u32 32) u56 56),Z2399,Z3572,Z4128⟩⟩,⟨⟨Z149,Z1729,(R u37 (R u21 Z2716 21) 37),Z3896⟩,⟨Z621,(R u101 Z1998 101),(R u57 Z2951 57),Z3980⟩,⟨Z945,(R u124 Z2255 124),Z3319,(R Z4057 u91 91)⟩,⟨(R Z1309 u28 28),Z2428,Z3668,Z4147⟩⟩,⟨⟨Z400,Z1796,Z2794,(R Z3921 u76 76)⟩,⟨Z756,Z2056,(R u121 Z3036 121),Z4000⟩,⟨(R u85 Z1064 85),Z2335,Z3436,Z4089⟩,⟨Z1496,Z2488,Z3759,Z1496⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1571,Z2613,Z3816⟩,⟨Z475,(R u101 Z1892 101),Z2855,(R Z3943 u84 84)⟩,⟨(R u96 Z811 96),Z2154,Z3167,(R Z4025 u84 84)⟩,⟨(R u21 Z1144 21),Z2372,Z3521,Z4115⟩⟩,⟨⟨(R u1 Z90 1),(R u96 (R u92 Z1649 92) 96),(R (R (R Z2668 u36 36) u56 56) u60 60),Z3875⟩,⟨Z531,(R u101 Z1941 101),(R u57 Z2927 57),(R Z3964 u90 90)⟩,⟨Z897,Z2205,Z3233,(R Z4043 u90 90)⟩,⟨(R u96 Z1222 96),Z2412,Z3578,Z4133⟩⟩,⟨⟨(R Z163 u36 36),Z1749,(R u101 (R u85 Z2742 85) 101),Z3904⟩,⟨Z648,Z2011,(R u57 Z2955 57),(R Z3984 u90 90)⟩,⟨Z959,(R u124 Z2263 124),Z3327,(R (R Z4061 u56 56) u91 91)⟩,⟨(R Z1314 u28 28),Z2439,Z3710,Z4152⟩⟩,⟨⟨Z406,Z1808,Z2799,(R Z3926 u76 76)⟩,⟨Z775,(R u57 Z2070 57),(R u124 (R u92 Z3098 92) 124),Z4004⟩,⟨(R u21 Z1078 21),Z2343,Z3462,(R Z4096 u56 56)⟩,⟨Z1517,Z2537,Z3764,Z1517⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u96 Z1583 96),Z2626,Z3825⟩,⟨Z492,Z1905,(R Z2906 u128 128),Z3948⟩,⟨(R u96 Z823 96),(R Z2168 u122 122),Z3181,(R Z4029 u84 84)⟩,⟨(R u85 Z1166 85),Z2383,Z3545,Z4119⟩⟩,⟨⟨(R u1 Z102 1),(R u37 (R u1 Z1672 1) 37),Z2679,Z3880⟩,⟨Z576,(R u37 Z1969 37),(R u121 Z2936 121),(R Z3969 u36 36)⟩,⟨Z903,Z2222,(R Z3259 u128 128),(R Z4048 u90 90)⟩,⟨(R u57 Z1239 57),Z2416,Z3632,(R Z4137 u56 56)⟩⟩,⟨⟨Z284,Z1758,Z2770,Z3909⟩,⟨Z720,Z2043,(R u57 Z3011 57),Z3992⟩,⟨Z993,(R u37 Z2287 37),Z3337,(R Z4080 u36 36)⟩,⟨(R Z1364 u28 28),Z2458,Z3716,Z4158⟩⟩,⟨⟨(R u65 Z440 65),Z1846,Z2806,(R Z3930 u76 76)⟩,⟨Z781,(R u57 Z2083 57),(R u57 Z3111 57),(R Z4010 u56 56)⟩,⟨(R u85 Z1103 85),Z2356,Z3471,Z4102⟩,⟨(R Z1524 u32 32),Z2557,Z3776,(R Z1524 u32 32)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1595,Z2641,Z3840⟩,⟨Z515,(R u37 Z1911 37),(R u57 Z2914 57),Z3952⟩,⟨(R u21 (R u1 Z849 1) 21),Z2191,(R (R Z3206 u122 122) u128 128),(R (R Z4034 u90 90) u91 91)⟩,⟨(R u85 Z1171 85),Z2390,Z3566,Z4124⟩⟩,⟨⟨(R u65 Z118 65),(R u101 (R u65 Z1698 65) 101),(R u124 Z2687 124),Z3885⟩,⟨(R Z590 u28 28),(R u101 Z1986 101),(R u121 Z2940 121),Z3973⟩,⟨Z936,Z2230,Z3267,(R (R Z4053 u36 36) u91 91)⟩,⟨(R u57 Z1251 57),Z2424,Z3645,Z4142⟩⟩,⟨⟨(R Z323 u5 5),Z1765,Z2790,Z3916⟩,⟨Z734,Z2051,(R u57 Z3015 57),Z3996⟩,⟨(R Z1011 u28 28),Z2325,Z3384,Z4084⟩,⟨(R u21 Z1452 21),Z2483,Z3722,(R Z4163 u56 56)⟩⟩,⟨⟨Z462,Z1865,Z2837,(R Z3934 u76 76)⟩,⟨Z788,Z2112,(R u57 Z3124 57),Z4016⟩,⟨(R u85 Z1111 85),Z2362,Z3501,(R Z4106 u36 36)⟩,⟨(R u96 Z1540 96),Z2583,Z3783,(R u96 Z1540 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1565,Z2594,Z3800⟩,⟨Z472,(R u37 (R Z1888 u5 5) 37),Z2842,Z3940⟩,⟨(R Z801 u32 32),Z2141,(R u121 Z3144 121),(R (R Z4022 u36 36) u84 84)⟩,⟨(R u21 Z1133 21),Z2369,Z3515,(R Z4112 u36 36)⟩⟩,⟨⟨(R u65 Z69 65),(R u96 (R u92 Z1638 92) 96),Z2646,Z3868⟩,⟨Z521,(R u101 Z1936 101),(R u57 Z2924 57),Z3960⟩,⟨Z883,Z2196,Z3220,(R Z4040 u90 90)⟩,⟨(R u96 Z1216 96),Z2401,Z3574,(R Z4129 u56 56)⟩⟩,⟨⟨Z153,Z1732,(R u37 (R u21 Z2719 21) 37),Z3897⟩,⟨Z622,(R u101 Z1999 101),(R u57 Z2952 57),(R Z3981 u84 84)⟩,⟨Z946,(R u124 Z2257 124),Z3321,(R Z4058 u91 91)⟩,⟨(R Z1310 u28 28),Z2429,Z3670,Z4148⟩⟩,⟨⟨Z403,Z1797,Z2795,(R (R Z3922 u76 76) u84 84)⟩,⟨Z771,Z2057,(R u121 Z3037 121),Z4001⟩,⟨(R u85 Z1066 85),Z2340,Z3437,Z4090⟩,⟨Z1500,(R u57 Z2490 57),Z3760,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1572,Z2616,Z3817⟩,⟨Z476,(R u101 Z1895 101),Z2856,(R Z3944 u90 90)⟩,⟨(R u96 Z813 96),(R Z2164 u122 122),Z3173,(R Z4026 u84 84)⟩,⟨(R u21 Z1145 21),Z2374,Z3522,Z4116⟩⟩,⟨⟨(R u1 Z91 1),(R (R u96 Z1656 96) u128 128),Z2674,Z3876⟩,⟨Z532,Z1958,(R u57 Z2928 57),(R Z3965 u91 91)⟩,⟨Z898,Z2211,Z3234,(R Z4044 u90 90)⟩,⟨(R u96 Z1223 96),Z2413,Z3579,Z4134⟩⟩,⟨⟨(R Z164 u36 36),Z1750,(R u101 (R u85 Z2745 85) 101),(R Z3906 u36 36)⟩,⟨Z694,Z2020,(R u57 Z2956 57),(R Z3985 u91 91)⟩,⟨Z962,(R u124 Z2266 124),Z3328,(R Z4063 u91 91)⟩,⟨Z1358,Z2451,Z3712,Z4153⟩⟩,⟨⟨(R u1 Z408 1),Z1813,Z2802,(R Z3927 u76 76)⟩,⟨Z776,(R u57 Z2074 57),(R (R u124 (R Z3099 u122 122) 124) u128 128),Z4007⟩,⟨(R u21 Z1080 21),Z2345,Z3463,Z4099⟩,⟨Z1518,Z2541,Z3767,Z1518⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u96 Z1587 96),Z2630,Z3830⟩,⟨Z503,(R u37 Z1907 37),(R Z2907 u128 128),(R Z3949 u36 36)⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z2169 u122 122),Z3183,(R (R Z4030 u56 56) u84 84)⟩,⟨(R u85 Z1167 85),Z2385,Z3546,(R Z4120 u56 56)⟩⟩,⟨⟨(R u1 Z103 1),(R u37 (R u1 Z1677 1) 37),(R u124 Z2681 124),Z3881⟩,⟨(R Z586 u28 28),(R u37 Z1970 37),(R u121 Z2937 121),Z3970⟩,⟨Z906,Z2223,(R Z3260 u128 128),(R Z4049 u90 90)⟩,⟨(R u57 Z1242 57),Z2417,Z3635,Z4139⟩⟩,⟨⟨Z287,Z1760,Z2771,Z3910⟩,⟨Z721,Z2047,(R u57 Z3012 57),(R Z3993 u36 36)⟩,⟨Z995,(R u101 Z2304 101),Z3339,Z4081⟩,⟨(R Z1365 u28 28),Z2460,Z3718,Z4159⟩⟩,⟨⟨(R u65 Z443 65),Z1849,Z2823,(R Z3931 u76 76)⟩,⟨Z782,(R u121 Z2093 121),(R u57 Z3112 57),Z4013⟩,⟨(R u85 Z1106 85),Z2358,Z3488,(R Z4103 u36 36)⟩,⟨(R u96 Z1529 96),Z2562,Z3778,(R u96 Z1529 96)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1599,Z2642,Z3841⟩,⟨Z516,(R u37 Z1912 37),(R u57 Z2917 57),Z3953⟩,⟨(R u85 (R u65 Z862 65) 85),Z2192,(R (R Z3207 u122 122) u128 128),(R Z4036 u90 90)⟩,⟨Z1182,Z2392,Z3568,Z4125⟩⟩,⟨⟨(R u65 Z129 65),(R u101 (R u65 Z1703 65) 101),(R u124 Z2690 124),Z3886⟩,⟨(R Z591 u28 28),(R u101 Z1987 101),(R u121 Z2942 121),Z3974⟩,⟨Z941,Z2236,(R (R (R Z3286 u32 32) u56 56) u60 60),(R Z4054 u91 91)⟩,⟨(R (R Z1282 u90 90) u91 91),Z2425,Z3651,Z4143⟩⟩,⟨⟨Z331,Z1782,Z2791,(R Z3918 u76 76)⟩,⟨Z743,Z2053,(R u124 (R u121 Z3026 121) 124),Z3997⟩,⟨(R Z1013 u28 28),Z2329,Z3432,Z4085⟩,⟨(R u21 Z1456 21),(R Z2484 u128 128),Z3724,(R Z4164 u56 56)⟩⟩,⟨⟨Z463,Z1867,Z2838,(R Z3935 u76 76)⟩,⟨Z790,Z2117,(R u121 Z3132 121),(R (R Z4017 u84 84) u90 90)⟩,⟨(R u85 Z1112 85),Z2365,Z3505,(R Z4107 u36 36)⟩,⟨(R u96 Z1541 96),(R Z2588 u122 122),Z3784,(R u96 Z1541 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1566,Z2598,Z3810⟩,⟨Z473,(R u101 Z1889 101),Z2849,Z3941⟩,⟨(R u96 Z806 96),Z2142,Z3155,(R Z4023 u84 84)⟩,⟨(R u21 Z1140 21),Z2370,Z3517,(R Z4113 u36 36)⟩⟩,⟨⟨(R u65 Z70 65),(R u96 (R u92 Z1643 92) 96),Z2647,Z3873⟩,⟨Z522,(R u101 Z1937 101),(R u57 Z2925 57),Z3962⟩,⟨Z894,Z2198,Z3227,(R Z4041 u90 90)⟩,⟨(R u96 Z1217 96),Z2409,Z3575,Z4131⟩⟩,⟨⟨Z155,(R Z1734 u36 36),(R u37 (R u21 Z2720 21) 37),(R Z3901 u90 90)⟩,⟨Z645,(R u101 Z2000 101),(R u57 Z2953 57),(R Z3982 u84 84)⟩,⟨Z954,Z2260,Z3322,(R Z4059 u91 91)⟩,⟨(R Z1311 u28 28),Z2430,Z3707,Z4149⟩⟩,⟨⟨Z404,Z1799,Z2796,(R (R Z3923 u76 76) u90 90)⟩,⟨Z773,Z2064,(R u124 (R u92 Z3087 92) 124),Z4002⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2341,Z3439,Z4092⟩,⟨Z1506,Z2511,Z3762,Z1506⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1577 u32 32),Z2618,Z3820⟩,⟨Z478,(R u101 Z1898 101),Z2858,(R Z3945 u91 91)⟩,⟨(R u96 Z817 96),(R Z2166 u122 122),Z3179,(R Z4027 u84 84)⟩,⟨(R u85 Z1156 85),Z2375,Z3524,Z4117⟩⟩,⟨⟨(R u1 Z92 1),Z1659,(R u124 Z2675 124),Z3878⟩,⟨Z566,(R u37 Z1959 37),(R u57 Z2929 57),Z3967⟩,⟨Z899,Z2217,Z3237,(R Z4045 u90 90)⟩,⟨Z1224,Z2414,Z3598,Z4135⟩⟩,⟨⟨Z174,Z1752,(R u101 (R u85 Z2746 85) 101),Z3907⟩,⟨Z697,Z2026,Z2999,(R Z3986 u91 91)⟩,⟨(R (R Z983 u84 84) u91 91),(R Z2271 u76 76),Z3331,(R Z4064 u91 91)⟩,⟨(R Z1362 u28 28),Z2456,Z3713,(R Z4154 u56 56)⟩⟩,⟨⟨(R u1 Z421 1),Z1814,Z2803,(R (R Z3928 u36 36) u76 76)⟩,⟨Z777,(R u57 Z2076 57),Z3105,Z4008⟩,⟨(R u21 Z1081 21),Z2346,Z3465,Z4100⟩,⟨Z1519,Z2542,Z3774,Z1519⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u96 Z1588 96),Z2636,Z3833⟩,⟨(R (R Z506 u76 76) u90 90),(R u37 Z1908 37),(R Z2910 u128 128),Z3950⟩,⟨(R u21 (R u1 Z842 1) 21),Z2170,Z3192,(R Z4032 u84 84)⟩,⟨(R u85 Z1168 85),Z2388,Z3563,Z4122⟩⟩,⟨⟨(R u1 Z104 1),(R u37 (R u1 Z1678 1) 37),(R u124 Z2684 124),Z3882⟩,⟨(R Z588 u28 28),(R u37 Z1971 37),(R u121 Z2938 121),Z3971⟩,⟨(R (R Z930 u84 84) u90 90),Z2224,(R Z3261 u128 128),(R Z4051 u91 91)⟩,⟨(R u57 Z1245 57),Z2418,Z3639,Z4140⟩⟩,⟨⟨(R Z298 u69 69),Z1761,(R Z2776 u56 56),Z3911⟩,⟨Z723,Z2048,(R u57 Z3013 57),(R Z3994 u36 36)⟩,⟨Z999,(R u101 Z2317 101),Z3341,Z4082⟩,⟨(R Z1366 u28 28),Z2479,Z3719,Z4160⟩⟩,⟨⟨(R u65 Z449 65),Z1855,Z2824,(R Z3932 u76 76)⟩,⟨Z784,(R u121 Z2096 121),(R u57 Z3117 57),Z4014⟩,⟨(R u85 Z1107 85),Z2359,Z3491,(R Z4104 u36 36)⟩,⟨(R u96 Z1530 96),Z2563,Z3780,(R u96 Z1530 96)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1605 u91 91),Z2643,Z3854⟩,⟨Z518,(R u101 Z1932 101),(R u57 Z2918 57),Z3954⟩,⟨(R u85 (R u65 Z868 65) 85),Z2193,(R Z3209 u122 122),(R Z4037 u90 90)⟩,⟨Z1188,Z2394,Z3569,Z4126⟩⟩,⟨⟨(R u65 Z130 65),(R u101 (R u65 Z1704 65) 101),Z2700,Z3888⟩,⟨Z618,(R u101 Z1995 101),(R u121 Z2943 121),(R Z3977 u56 56)⟩,⟨Z943,(R u124 Z2252 124),Z3317,(R Z4055 u91 91)⟩,⟨Z1294,Z2426,Z3661,(R Z4144 u56 56)⟩⟩,⟨⟨Z334,Z1785,Z2792,(R Z3919 u76 76)⟩,⟨Z747,Z2054,(R u124 (R u121 Z3027 121) 124),Z3998⟩,⟨(R Z1015 u28 28),Z2330,Z3433,Z4086⟩,⟨(R u85 Z1475 85),(R Z2486 u128 128),Z3756,Z4167⟩⟩,⟨⟨Z469,Z1868,Z2839,(R (R Z3936 u56 56) u76 76)⟩,⟨Z792,Z2138,(R u121 Z3137 121),(R (R Z4018 u84 84) u91 91)⟩,⟨Z1129,Z2366,Z3508,(R Z4108 u36 36)⟩,⟨(R u96 Z1542 96),(R Z2589 u122 122),Z3786,(R u96 Z1542 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1570,Z2604,Z3813⟩,⟨Z474,(R u101 Z1891 101),Z2850,Z3942⟩,⟨Z807,Z2143,Z3158,(R Z4024 u84 84)⟩,⟨(R u21 Z1142 21),Z2371,Z3519,Z4114⟩⟩,⟨⟨(R u65 Z71 65),(R u96 (R u92 Z1644 92) 96),Z2651,Z3874⟩,⟨Z528,(R u101 Z1939 101),(R u57 Z2926 57),(R Z3963 u84 84)⟩,⟨Z896,Z2201,Z3232,(R Z4042 u90 90)⟩,⟨Z1218,Z2411,Z3577,Z4132⟩⟩,⟨⟨Z158,(R Z1735 u36 36),(R u101 (R u85 Z2736 85) 101),(R Z3902 u91 91)⟩,⟨Z647,Z2009,(R u57 Z2954 57),(R Z3983 u90 90)⟩,⟨Z956,(R u124 Z2261 124),Z3325,(R Z4060 u91 91)⟩,⟨(R Z1312 u28 28),Z2435,Z3708,(R Z4150 u56 56)⟩⟩,⟨⟨Z405,Z1800,Z2797,(R (R Z3924 u76 76) u91 91)⟩,⟨Z774,(R u57 Z2067 57),(R u124 (R u92 Z3088 92) 124),Z4003⟩,⟨(R u21 Z1077 21),Z2342,Z3456,(R Z4095 u56 56)⟩,⟨Z1507,(R u121 Z2516 121),Z3763,Z1507⟩⟩⟩,⟨⟨⟨Z35,(R u96 Z1582 96),Z2619,Z3823⟩,⟨Z479,(R u101 (R Z1904 u69 69) 101),Z2889,Z3947⟩,⟨(R u96 Z819 96),(R Z2167 u122 122),Z3180,(R Z4028 u84 84)⟩,⟨(R u85 Z1159 85),Z2382,Z3525,Z4118⟩⟩,⟨⟨(R u1 Z101 1),(R u37 (R u1 Z1666 1) 37),(R u124 Z2678 124),Z3879⟩,⟨Z567,(R u37 Z1961 37),(R u121 Z2935 121),Z3968⟩,⟨Z901,Z2219,(R Z3258 u128 128),(R (R Z4046 u56 56) u90 90)⟩,⟨(R u96 Z1228 96),Z2415,Z3610,Z4136⟩⟩,⟨⟨Z180,Z1755,Z2753,Z3908⟩,⟨Z718,Z2042,(R u57 Z3010 57),Z3991⟩,⟨Z992,(R u37 Z2278 37),Z3333,(R Z4079 u36 36)⟩,⟨(R Z1363 u28 28),Z2457,Z3715,(R Z4155 u56 56)⟩⟩,⟨⟨(R u65 Z434 65),Z1817,Z2804,(R Z3929 u76 76)⟩,⟨Z778,(R u57 Z2080 57),(R u57 Z3106 57),(R Z4009 u56 56)⟩,⟨(R u21 Z1085 21),Z2348,Z3470,Z4101⟩,⟨Z1520,Z2551,Z3775,Z1520⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u96 Z1589 96),Z2639,Z3835⟩,⟨Z512,(R u37 Z1910 37),(R Z2911 u128 128),Z3951⟩,⟨(R u21 (R u1 Z847 1) 21),Z2179,(R (R Z3205 u122 122) u128 128),(R Z4033 u84 84)⟩,⟨(R u85 Z1170 85),Z2389,Z3564,Z4123⟩⟩,⟨⟨(R u65 Z117 65),(R u101 (R u65 Z1692 65) 101),Z2685,Z3883⟩,⟨(R Z589 u28 28),(R u101 Z1985 101),(R u121 Z2939 121),Z3972⟩,⟨(R (R Z933 u84 84) u90 90),Z2227,(R Z3262 u128 128),(R Z4052 u91 91)⟩,⟨(R u57 Z1248 57),Z2421,Z3641,Z4141⟩⟩,⟨⟨Z300,Z1763,(R Z2777 u56 56),(R Z3914 u56 56)⟩,⟨Z724,Z2049,(R u57 Z3014 57),Z3995⟩,⟨(R Z1010 u28 28),(R u101 Z2322 101),Z3351,Z4083⟩,⟨(R u21 Z1449 21),(R Z2482 u128 128),Z3721,Z4161⟩⟩,⟨⟨Z459,Z1856,(R Z2829 u56 56),(R Z3933 u76 76)⟩,⟨Z786,(R u121 Z2102 121),(R u57 Z3118 57),Z4015⟩,⟨(R u85 Z1109 85),Z2361,Z3500,(R Z4105 u36 36)⟩,⟨Z1536,Z2565,Z3782,Z1536⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u96 (R u92 Z1633 92) 96),Z2644,Z3861⟩,⟨Z519,(R u101 Z1933 101),(R u57 Z2921 57),(R Z3957 u56 56)⟩,⟨(R u85 (R u65 Z873 65) 85),Z2194,(R (R Z3210 u122 122) u128 128),(R (R Z4038 u36 36) u90 90)⟩,⟨Z1194,Z2395,Z3570,Z4127⟩⟩,⟨⟨Z141,Z1712,(R u37 (R u21 Z2710 21) 37),Z3892⟩,⟨Z619,(R u101 Z1996 101),(R (R u121 Z2945 121) u122 122),Z3979⟩,⟨Z944,Z2254,Z3318,(R Z4056 u91 91)⟩,⟨Z1305,Z2427,Z3665,Z4146⟩⟩,⟨⟨Z335,(R Z1788 u36 36),Z2793,(R Z3920 u76 76)⟩,⟨Z749,Z2055,(R u124 (R u121 Z3028 121) 124),Z3999⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2332,Z3434,Z4088⟩,⟨(R u85 Z1490 85),(R Z2487 u128 128),Z3758,(R u85 Z1490 85)⟩⟩,⟨⟨Z470,Z1869,Z2840,(R Z3938 u76 76)⟩,⟨Z795,Z2139,(R u121 Z3138 121),(R Z4020 u84 84)⟩,⟨(R u21 Z1130 21),Z2367,Z3509,(R Z4109 u36 36)⟩,⟨Z1546,(R Z2591 u122 122),Z3789,Z1546⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
