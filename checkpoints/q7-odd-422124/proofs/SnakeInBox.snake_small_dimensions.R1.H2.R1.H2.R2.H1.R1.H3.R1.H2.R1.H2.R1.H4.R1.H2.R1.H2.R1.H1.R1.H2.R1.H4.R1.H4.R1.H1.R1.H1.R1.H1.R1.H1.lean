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
private def s1399935 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3318163) (lf 155653) (lf 155653)) (node (lf 8412490009117514285188) (lf 1966315) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 8560262142083443769540) (lf 16175145189)) (node (node (lf 86321394720901) (lf 138548129792016) (lf 86321394720901) (lf 86321394720901)) (lf 3288719399) (lf 8265082710607389065360) (lf 974931)) (node (node (lf 47830433718291) (lf 1597603) (lf 47830433718291) (lf 47830433718291)) (lf 31339772698647) (lf 1794139) (lf 114852675792889672658288700)) (node (node (lf 52231030431767) (lf 1638467) (lf 52231030431767) (lf 52231030431767)) (lf 17114325179) (lf 9371954918371161194654) (lf 3211559))) (node (node (node (lf 4630618117) (lf 3424615) (lf 4630618117) (lf 4630618117)) (lf 127005875364007) (lf 1053962173398220994) (lf 1958123)) (node (node (lf 6493974569610265067656) (lf 126454038577176) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1450033) (lf 102762974726248130400632852) (lf 1728691)) (node (node (lf 118207768879239) (lf 1966115) (lf 118207768879239) (lf 118207768879239)) (lf 31339772813337) (lf 68725987057693) (lf 115457138711704186634616894)) (node (node (lf 53328528793617) (lf 17046683715) (lf 53328528793617) (lf 53328528793617)) (lf 12819341473) (lf 8302034753247350751392) (lf 3309875))) (node (node (node (lf 4765048839) (lf 3252619) (lf 4765048839) (lf 4765048839)) (lf 128104447385737) (lf 15906480269) (lf 9298226494919463764140)) (node (node (lf 46732801122323) (lf 123155772080156) (lf 46732801122323) (lf 46732801122323)) (lf 16174686353) (lf 103367511405016791359471638) (lf 2023655)) (node (node (lf 84628054252196339615170568) (lf 11275165736) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 68723570860061) (lf 139103053717661) (lf 3252619)) (node (node (lf 123705863938201) (lf 14227955796) (lf 123705863938201) (lf 123705863938201)) (lf 1613893) (lf 107598678058756990325784612) (lf 3277119))) (node (node (node (lf 9739988966106397196292) (lf 3342721) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 3288703013) (lf 1712209) (lf 132507192107241)) (node (node (lf 86321931657349) (lf 116558836432926) (lf 86321931657349) (lf 86321931657349)) (lf 33538930286613) (lf 14564384981) (lf 8389615707)) (node (node (lf 10404369013426501148690) (lf 16107601972) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 16980091053) (lf 105785658228184424664121374) (lf 3473689)) (node (node (lf 1351717) (lf 15772418144) (lf 1351717) (lf 1351717)) (lf 12027664488512300269574) (lf 108203214782563847118569510) (lf 3244369)))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 1335429) (lf 1335429)) (node (lf 30239724216359) (lf 17047576702) (lf 30239724216359) (lf 30239724216359)) (lf 8560262142083443753096) (lf 15638241449)) (node (node (lf 17043571204103) (lf 10200834072) (lf 17043571204103) (lf 17043571204103)) (lf 7449600047) (lf 6107619411) (lf 811091)) (node (node (lf 30238247673863) (lf 14228414548) (lf 30238247673863) (lf 30238247673863)) (lf 93696104730989123407855654) (lf 14967087323) (lf 139105000063164)) (node (node (lf 122606352326799) (lf 14362001475) (lf 122606352326799) (lf 122606352326799)) (lf 12819226783) (lf 53332690051105) (lf 3457321))) (node (node (node (lf 10000343173) (lf 3244397) (lf 10000343173) (lf 10000343173)) (lf 1384489) (lf 7315529805) (lf 68726792429645)) (node (node (lf 1204243) (lf 138548666662936) (lf 1204243) (lf 1204243)) (lf 11879702697) (lf 121510599237829) (lf 8389566517)) (node (node (lf 100615985488007) (lf 17046683683) (lf 100615985488007) (lf 100615985488007)) (lf 4228358203) (lf 123709890978005) (lf 140204578693311)) (node (node (lf 53328528744465) (lf 15034024032) (lf 53328528744465) (lf 53328528744465)) (lf 12752224416) (lf 1013430876934635680) (lf 3473717))) (node (node (node (lf 10134610055) (lf 3375485) (lf 10134610055) (lf 10134610055)) (lf 1044931881915957384) (lf 7449747535) (lf 13503516619794991923246)) (node (node (lf 29138736029701) (lf 15771861020) (lf 29138736029701) (lf 29138736029701)) (lf 3557187603) (lf 122610110881943) (lf 17114783959)) (node (node (lf 119307817394327) (lf 139649252048936) (lf 119307817394327) (lf 119307817394327)) (lf 68723570745373) (lf 1826911) (lf 3416479)) (node (node (lf 123705863905425) (lf 139652204838996) (lf 123705863905425) (lf 123705863905425)) (lf 11953940561512599404548) (lf 128108474179749) (lf 3293509))) (node (node (node (lf 110511187370119) (lf 92368640737296) (lf 110511187370119) (lf 110511187370119)) (lf 7315365933) (lf 123709085573321) (lf 132507192074417)) (node (node (lf 117108257235077) (lf 126454441230366) (lf 117108257235077) (lf 117108257235077)) (lf 93091568025198314593337364) (lf 119311441666201) (lf 8255135803)) (node (node (lf 1286173) (lf 13087719478) (lf 1286173) (lf 1286173)) (lf 139100905971869) (lf 123710025162959) (lf 3375389)) (node (node (lf 55528894308389) (lf 126459138850916) (lf 55528894308389) (lf 55528894308389)) (lf 127008023109831) (lf 9076870068535266394278) (lf 3473749)))) (node (node (node (node (lf 1597575) (lf 3375461) (lf 1597575) (lf 1597575)) (lf 56627600613383) (lf 1695949) (lf 132506789159081)) (node (node (lf 87420906365063) (lf 100065759117336) (lf 87420906365063) (lf 87420906365063)) (lf 11879702671) (lf 14698586323) (lf 2056439)) (node (node (lf 47832446984211) (lf 15033720928) (lf 47832446984211) (lf 47832446984211)) (lf 93696104730988573316399126) (lf 53332555817045) (lf 2089087)) (node (node (lf 8191210140627843104910) (lf 15301640259) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 140200551866551) (lf 106390194929471084095537184) (lf 3195179))) (node (node (node (lf 11074183301) (lf 3285391) (lf 11074183301) (lf 11074183301)) (lf 89464347826477860678582308) (lf 7315628109) (lf 139104396091621)) (node (node (lf 14161191059) (lf 10940022812) (lf 14161191059) (lf 14161191059)) (lf 11879686313) (lf 990910679573217428) (lf 2023543)) (node (node (lf 7896026205551489900678) (lf 11274838056) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 8254906427) (lf 139103053766813) (lf 1148555359906676926)) (node (node (lf 10805829789) (lf 1925320) (lf 10805829789) (lf 10805829789)) (lf 565315) (lf 8634112179769926238370) (lf 3408183))) (node (node (node (lf 13356032135) (lf 3506557) (lf 13356032135) (lf 13356032135)) (lf 1532077) (lf 14027448519) (lf 132507192058031)) (node (node (lf 46732801187861) (lf 10603487262) (lf 46732801187861) (lf 46732801187861)) (lf 12282405043) (lf 9076770979996205891734) (lf 16577798361)) (node (node (lf 972865490711134356) (lf 13423247412) (lf 972865490711134356) (lf 972865490711134356)) (lf 16980091067) (lf 69825498701911) (lf 3383707)) (node (node (lf 303139) (lf 14362173526) (lf 303139) (lf 303139)) (lf 125908377247941) (lf 1062975421309026468) (lf 3342663))) (node (node (node (lf 110511187370117) (lf 13422952464) (lf 110511187370117) (lf 110511187370117)) (lf 15906250925) (lf 123709085556937) (lf 1085498367919587504)) (node (node (lf 117110136283269) (lf 139648580960286) (lf 117110136283269) (lf 117110136283269)) (lf 103915996881045) (lf 14564368585) (lf 17114816731)) (node (node (lf 85837127663781805736230924) (lf 123157516910646) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 34638576148511) (lf 123710025097375) (lf 3408159)) (node (node (lf 88253503491431971867082756) (lf 138553766936676) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 119310502125765) (lf 9076870067985174806694) (lf 3408215)))) (node (node (node (node (lf 1089541) (lf 3506533) (lf 1089541) (lf 1089541)) (lf 100617059377319) (lf 1794255) (lf 909419)) (node (node (lf 783713206245908614) (lf 116558433779736) (lf 783713206245908614) (lf 783713206245908614)) (lf 16040452263) (lf 1744981) (lf 2056419)) (node (node (lf 87421443301523) (lf 15436374118) (lf 87421443301523) (lf 87421443301523)) (lf 1107986125593821334) (lf 53332555767885) (lf 69827243532351)) (node (node (lf 18144022470673) (lf 1966147) (lf 18144022470673) (lf 18144022470673)) (lf 140200551833759) (lf 123710025212121) (lf 3326251))) (node (node (node (lf 4764803079) (lf 3391859) (lf 4764803079) (lf 4764803079)) (lf 89464347826477860678565896) (lf 14832738501) (lf 139104127590605)) (node (node (lf 15944596496403) (lf 10469531676) (lf 15944596496403) (lf 15944596496403)) (lf 132503030833297) (lf 48934106488855) (lf 7986798679)) (node (node (lf 31338296188949) (lf 117659019165736) (lf 31338296188949) (lf 31338296188949)) (lf 16845873339) (lf 139103322218701) (lf 3162371)) (node (node (lf 123705863954585) (lf 117661971955796) (lf 123705863954585) (lf 123705863954585)) (lf 1614019) (lf 59930430971973) (lf 3522871))) (node (node (node (lf 13745036271621) (lf 3408255) (lf 13745036271621) (lf 13745036271621)) (lf 1925295) (lf 16040714439) (lf 140203773452463)) (node (node (lf 99516071190675) (lf 100066161770526) (lf 99516071190675) (lf 99516071190675)) (lf 12282388627) (lf 48934106603545) (lf 16510681304)) (node (node (lf 1269787) (lf 125356405981236) (lf 1269787) (lf 1269787)) (lf 12685058221) (lf 69825364451415) (lf 3178773)) (node (node (lf 1351843) (lf 139652339056726) (lf 1351843) (lf 1351843)) (lf 8412670172895966150788) (lf 61029808136231) (lf 3260747))) (node (node (node (lf 110512261177481) (lf 125353990062096) (lf 110512261177481) (lf 110512261177481)) (lf 12684992653) (lf 132506252353737) (lf 974965)) (node (node (lf 7822230220957885309060) (lf 12080930868) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 103366241058964) (lf 123709622395033) (lf 68727732019293)) (node (node (lf 8117414157133615939732) (lf 15772074038) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 69823216672799) (lf 122609976598687) (lf 3211553)) (node (node (lf 125906229469349) (lf 16108011622) (lf 125906229469349) (lf 125906229469349)) (lf 128107132035269) (lf 16175145191) (lf 3539287))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3375457) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412526037914533249156) (lf 16912449643) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 7969930299079227113608) (lf 132506789388489)) (node (node (lf 95118293082253) (lf 139647641436176) (lf 95118293082253) (lf 95118293082253)) (lf 4228259887) (lf 5839167571) (lf 974899)) (node (node (lf 17044108140551) (lf 1638435) (lf 17044108140551) (lf 17044108140551)) (lf 30239992635415) (lf 6376104027) (lf 114852565098911132447113276)) (node (node (lf 86441664369572614550798358) (lf 1638595) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12819292335) (lf 9371954918370892693662) (lf 3309863))) (node (node (node (lf 2483200005) (lf 3457383) (lf 2483200005) (lf 2483200005)) (lf 6715398561535624495238) (lf 1679437) (lf 1925347)) (node (node (lf 7674638247921714299016) (lf 10201423896) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 26941189333009) (lf 102762974708232082422267924) (lf 1126035161941164210)) (node (node (lf 118209782161559) (lf 1966243) (lf 118209782161559) (lf 118209782161559)) (lf 31339772715033) (lf 68725718556749) (lf 115457138711704186097745982)) (node (node (lf 18143888220177) (lf 17047249022) (lf 18143888220177) (lf 18143888220177)) (lf 12685025441) (lf 1013431976714764448) (lf 3375413))) (node (node (node (lf 10134560903) (lf 3449251) (lf 10134560903) (lf 10134560903)) (lf 792726454291169416) (lf 1695823) (lf 1957999)) (node (node (lf 15944596496389) (lf 125354795368476) (lf 15944596496389) (lf 15944596496389)) (lf 1466419) (lf 103367511432038939215052822) (lf 2023639)) (node (node (lf 84628054252200188107210760) (lf 15771959336) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 33538661785629) (lf 139103053652125) (lf 3293443)) (node (node (lf 10805813393) (lf 15772319828) (lf 10805813393) (lf 10805813393)) (lf 55531042086981) (lf 128108474425509) (lf 3547567))) (node (node (node (lf 9740061023700435124228) (lf 85771570872336) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 4094042157) (lf 53331750412305) (lf 132507192107217)) (node (node (lf 99516339658901) (lf 117658348077086) (lf 99516339658901) (lf 99516339658901)) (lf 33538661720085) (lf 123709622509769) (lf 8389615675)) (node (node (lf 102815008792731) (lf 138550545711156) (lf 102815008792731) (lf 102815008792731)) (lf 16980091037) (lf 123710025195735) (lf 3490073)) (node (node (lf 29140078370853) (lf 16107962464) (lf 29140078370853) (lf 29140078370853)) (lf 12027736546106338197510) (lf 128108608643239) (lf 3375445)))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1597573) (lf 1597573)) (node (lf 56628003282983) (lf 16913399932) (lf 56628003282983) (lf 56628003282983)) (lf 745549) (lf 128108474212521)) (node (node (lf 25840603766799) (lf 10939990040) (lf 25840603766799) (lf 25840603766799)) (lf 7449468943) (lf 5839151123) (lf 811059)) (node (node (lf 47830433718279) (lf 14362001443) (lf 47830433718279) (lf 47830433718279)) (lf 93696104730989123407855638) (lf 16846151899) (lf 139104999932092)) (node (node (lf 122608365609119) (lf 14362894422) (lf 122608365609119) (lf 122608365609119)) (lf 17114325167) (lf 70925010313249) (lf 3506473))) (node (node (node (lf 11074084997) (lf 3309933) (lf 11074084997) (lf 11074084997)) (lf 22542605918217) (lf 6241755205) (lf 68726792429613)) (node (node (lf 1543675923) (lf 139648178307096) (lf 1543675923) (lf 1543675923)) (lf 132503030849705) (lf 121510599237781) (lf 7852564565)) (node (node (lf 118209782210711) (lf 17046986878) (lf 118209782210711) (lf 118209782210711)) (lf 4094124083) (lf 139103322218715) (lf 1148555360443678942)) (node (node (lf 10625473221738958618640) (lf 15302459492) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 104466222547104) (lf 6913040483) (lf 3506485))) (node (node (node (lf 11208351879) (lf 3391869) (lf 11208351879) (lf 11208351879)) (lf 1044931881915941000) (lf 6375989319) (lf 13503584176538449985582)) (node (node (lf 46730922074117) (lf 16107405340) (lf 46730922074117) (lf 46730922074117)) (lf 3959873587) (lf 122609976533143) (lf 17114783927)) (node (node (lf 119307817394325) (lf 100067638165556) (lf 119307817394325) (lf 119307817394325)) (lf 11658617006051033448476) (lf 53332690034775) (lf 3449251)) (node (node (lf 15100813465) (lf 123159664394326) (lf 15100813465) (lf 15100813465)) (lf 125907840344261) (lf 1062977070778040516) (lf 3342661))) (node (node (node (lf 110512261111943) (lf 98965710602256) (lf 110512261111943) (lf 110512261111943)) (lf 90673421238059478307602444) (lf 132505178595529) (lf 132507057856721)) (node (node (lf 117110136316053) (lf 10604077086) (lf 117110136316053) (lf 117110136316053)) (lf 93091568007182266614972436) (lf 14564384921) (lf 17114833147)) (node (node (lf 33537319477269) (lf 13423263798) (lf 33537319477269) (lf 33537319477269)) (lf 139100905906333) (lf 140202833862871) (lf 3440925)) (node (node (lf 55528088969221) (lf 15301697636) (lf 55528088969221) (lf 55528088969221)) (lf 7896134315035445444742) (lf 8781695141208057757862) (lf 3490133)))) (node (node (node (node (lf 1335443) (lf 3391845) (lf 1335443) (lf 1335443)) (lf 56628540137479) (lf 1679555) (lf 15638012073)) (node (node (lf 96217938927759) (lf 10201096216) (lf 96217938927759) (lf 96217938927759)) (lf 16040468655) (lf 14295916691) (lf 2023651)) (node (node (lf 30238650327047) (lf 15301640227) (lf 30238650327047) (lf 30238650327047)) (lf 855784546461073558) (lf 68725987057755) (lf 70927023825007)) (node (node (lf 8191210140627843072142) (lf 15435874371) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 140200551866527) (lf 106390194929471084095471648) (lf 3244331))) (node (node (node (lf 13221666949) (lf 3342703) (lf 13221666949) (lf 13221666949)) (lf 89464347790445215167578120) (lf 14027432133) (lf 139104396091597)) (node (node (lf 14161207443) (lf 92369446043676) (lf 14161207443) (lf 14161207443)) (lf 132503030833321) (lf 972894631594852500) (lf 8523800679)) (node (node (lf 7896026205551422750854) (lf 13087604776) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 94905178124558541550665754) (lf 123709890928845) (lf 1148553160883421374)) (node (node (lf 123705863954589) (lf 1966280) (lf 123705863954589) (lf 123705863954589)) (lf 581699) (lf 1876069) (lf 3424567))) (node (node (node (lf 1122313) (lf 3539325) (lf 1122313) (lf 1122313)) (lf 1925293) (lf 14966989007) (lf 140203907735759)) (node (node (lf 46732801122309) (lf 10940039198) (lf 46732801122309) (lf 46732801122309)) (lf 12550840499) (lf 9076798001593970114710) (lf 16510681304)) (node (node (lf 972861642219094152) (lf 116560312827956) (lf 972861642219094152) (lf 972861642219094152)) (lf 103916399665309) (lf 53332690001951) (lf 3178761)) (node (node (lf 319523) (lf 15772336214) (lf 319523) (lf 319523)) (lf 125908377182341) (lf 1892455) (lf 3162443))) (node (node (node (lf 110512261111941) (lf 116557896908816) (lf 110512261111941) (lf 110512261111941)) (lf 12684992677) (lf 132505178579145) (lf 1085498367919390896)) (node (node (lf 6641530511650192507012) (lf 11274616867) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 103366241173668) (lf 119311307448473) (lf 17114816699)) (node (node (lf 121506840682651) (lf 125356540198966) (lf 121506840682651) (lf 121506840682651)) (lf 69823216705591) (lf 140202833862815) (lf 3440927)) (node (node (lf 88255274378863047984037892) (lf 139653278580836) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 128107132035271) (lf 1908841) (lf 3424599)))) (node (node (node (node (lf 1409359877) (lf 3539301) (lf 1409359877) (lf 1409359877)) (lf 96218610196615) (lf 1925327) (lf 876643)) (node (node (lf 927837191354310790) (lf 117657945423896) (lf 927837191354310790) (lf 927837191354310790)) (lf 12819226767) (lf 64327403610133) (lf 2056403)) (node (node (lf 87421443301511) (lf 1925155) (lf 87421443301511) (lf 87421443301511)) (lf 1107989974220062870) (lf 68725987057749) (lf 69826438225983)) (node (node (lf 53328528793629) (lf 1966275) (lf 53328528793629) (lf 53328528793629)) (lf 140200551768223) (lf 123710025179297) (lf 3391789))) (node (node (node (lf 4764852231) (lf 3424627) (lf 4764852231) (lf 4764852231)) (lf 92919941079177) (lf 15906480325) (lf 139104127590573)) (node (node (lf 29138736029715) (lf 13423050780) (lf 29138736029715) (lf 29138736029715)) (lf 11879653521) (lf 103367511432038939215151174) (lf 7986798647)) (node (node (lf 84626873552489231146975240) (lf 123156577386536) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 1548349) (lf 123709890863261) (lf 3187075)) (node (node (lf 10805829777) (lf 123159530176596) (lf 10805829777) (lf 10805829777)) (lf 1630403) (lf 57731139018789) (lf 3227961))) (node (node (node (lf 22541129293829) (lf 3441023) (lf 22541129293829) (lf 22541129293829)) (lf 1532067) (lf 16040845519) (lf 9372026984762366017710)) (node (node (lf 117108257235091) (lf 10603749406) (lf 117108257235091) (lf 117108257235091)) (lf 1482805) (lf 53332287348761) (lf 1900760)) (node (node (lf 17044376608787) (lf 126455917625396) (lf 17044376608787) (lf 17044376608787)) (lf 12685058205) (lf 52232909938719) (lf 3375385)) (node (node (lf 1368227) (lf 125359358771296) (lf 1368227) (lf 1368227)) (lf 1630279) (lf 108203214782563847118798918) (lf 3293515))) (node (node (node (lf 110512261243017) (lf 126453501706256) (lf 110512261243017) (lf 110512261243017)) (lf 15906349229) (lf 123709085524113) (lf 958547)) (node (node (lf 1237015) (lf 12214255651) (lf 1237015) (lf 1237015)) (lf 1499191) (lf 15101272217) (lf 68727732019261)) (node (node (lf 8117414157133615890572) (lf 16107618358) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 11732696719070832476190) (lf 140202699579551) (lf 3244321)) (node (node (lf 125905424130181) (lf 138553901154406) (lf 125905424130181) (lf 125905424130181)) (lf 119310502109321) (lf 132506789404873) (lf 3359067))))) (node (node (node (node (node (lf 1106053) (lf 3408225) (lf 1106053) (lf 1106053)) (node (lf 8412526040113556504708) (lf 16913358972) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 8560226109437932765320) (lf 132506789388457)) (node (node (lf 918828891648401540) (lf 85772107743256) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449485359) (lf 6107603027) (lf 1007699)) (node (node (lf 30238650343447) (lf 1638563) (lf 30238650343447) (lf 30238650343447)) (lf 34638307581975) (lf 6376087635) (lf 139104127525053)) (node (node (lf 86441664369572614550765582) (lf 14227767363) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 12819292319) (lf 9371950412022486253726) (lf 3375401))) (node (node (node (lf 4630683653) (lf 3539303) (lf 4630683653) (lf 4630683653)) (lf 8486285992611741450374) (lf 5436448837) (lf 2056427)) (node (node (lf 7674638256168252850312) (lf 15771828248) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 26941055115281) (lf 102762974726246480931749908) (lf 8389566565)) (node (node (lf 100615985488019) (lf 16912449571) (lf 100615985488019) (lf 100615985488019)) (lf 31339638497305) (lf 51132995575837) (lf 115457138711701987074490430)) (node (node (lf 53328528777241) (lf 14228717652) (lf 53328528777241) (lf 53328528777241)) (lf 104466222547104) (lf 1013431976714698912) (lf 3391797))) (node (node (node (lf 11208302727) (lf 3187075) (lf 11208302727) (lf 11208302727)) (lf 1044931881915957412) (lf 5436465223) (lf 69826438291535)) (node (node (lf 29139004497941) (lf 126454307012636) (lf 29139004497941) (lf 29139004497941)) (lf 3691421747) (lf 103367511432038389123694614) (lf 2023607)) (node (node (lf 84628054252200188107194376) (lf 16107503656) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 68723570810925) (lf 8265136760400524181660) (lf 3326211)) (node (node (lf 15100813469) (lf 16107864148) (lf 15100813469) (lf 15100813469)) (lf 55531042021381) (lf 130307766132933) (lf 3178821))) (node (node (node (lf 110510650499207) (lf 86871082516496) (lf 110510650499207) (lf 110510650499207)) (lf 7315267629) (lf 53331750395921) (lf 132507192107185)) (node (node (lf 117108525703317) (lf 123155906297886) (lf 117108525703317) (lf 117108525703317)) (lf 93089501971846011145191444) (lf 15101272279) (lf 8523833435)) (node (node (lf 120407194837147) (lf 139650057355316) (lf 120407194837147) (lf 120407194837147)) (lf 103915996946589) (lf 140202833862875) (lf 3522841)) (node (node (lf 55528357437477) (lf 138553498501216) (lf 55528357437477) (lf 55528357437477)) (lf 127007486189767) (lf 128108608413863) (lf 3391829)))) (node (node (node (node (lf 1204359) (lf 3539297) (lf 1204359) (lf 1204359)) (node (lf 30239321546759) (lf 17047617662) (lf 30239321546759) (lf 30239321546759)) (lf 745551) (lf 16175145161)) (node (node (lf 43432789811215) (lf 92369177608216) (lf 43432789811215) (lf 43432789811215)) (lf 11879702695) (lf 6107586579) (lf 679987)) (node (node (lf 47832447000599) (lf 14362632278) (lf 47832447000599) (lf 47832447000599)) (lf 93696104703966975552176150) (lf 9224371956933029675162) (lf 1139548160517701820)) (node (node (lf 7010483411371519295630) (lf 15033172035) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 17114325151) (lf 106390194929471084095537232) (lf 3522857))) (node (node (node (lf 13221568645) (lf 3342701) (lf 13221568645) (lf 13221568645)) (lf 57727112241189) (lf 7315497029) (lf 13429720636300764741676)) (node (node (lf 5570224147) (lf 86871887822876) (lf 5570224147) (lf 5570224147)) (lf 11879702673) (lf 121510330671253) (lf 7852564533)) (node (node (lf 7895918115861830975622) (lf 98967321215016) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 8254890043) (lf 123709890977949) (lf 1148555360443678910)) (node (node (lf 10625756950164884652048) (lf 15436677222) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 12752126112) (lf 106993846205060452603936802) (lf 3522869))) (node (node (node (lf 11208417415) (lf 3416479) (lf 11208417415) (lf 11208417415)) (lf 10994736881380318609442) (lf 7449731143) (lf 140203907735783)) (node (node (lf 46732801155093) (lf 138548935098396) (lf 46732801155093) (lf 46732801155093)) (lf 3691405331) (lf 9076798002144061571270) (lf 16577781943)) (node (node (lf 720660063086346376) (lf 12080144436) (lf 720660063086346376) (lf 720660063086346376)) (lf 12685107381) (lf 69825498701915) (lf 3514795)) (node (node (lf 15100813457) (lf 125358687682646) (lf 15100813457) (lf 15100813457)) (lf 125908377215173) (lf 1062977070778040484) (lf 3211591))) (node (node (node (lf 110510650499205) (lf 100065222246416) (lf 110510650499205) (lf 110510650499205)) (lf 11879686309) (lf 132506252353743) (lf 132507057856689)) (node (node (lf 99516339626117) (lf 16107421726) (lf 99516339626117) (lf 99516339626117)) (lf 93091568025196665124454420) (lf 123709622493385) (lf 16980599003)) (node (node (lf 85837127663781805736280084) (lf 116560447045686) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 9298010295745849426076) (lf 123710025162911) (lf 3490077)) (node (node (lf 55528894341157) (lf 15772450916) (lf 55528894341157) (lf 55528894341157)) (lf 8486430125394151096454) (lf 9076843046387410583718) (lf 3539285)))) (node (node (node (node (lf 1597587) (lf 3424613) (lf 1597587) (lf 1597587)) (lf 88859811084653856798556166) (lf 1794253) (lf 8855486620552901755048)) (node (node (lf 113810124972175) (lf 13087473688) (lf 113810124972175) (lf 113810124972175)) (lf 12819226791) (lf 14698602707) (lf 2023635)) (node (node (lf 47832447049751) (lf 15302156388) (lf 47832447049751) (lf 47832447049751)) (lf 1107989974220161190) (lf 68725718605909) (lf 70927023726687)) (node (node (lf 1318945) (lf 15436636262) (lf 1318945) (lf 1318945)) (lf 105015642808479) (lf 106390194929471083827036192) (lf 3260715))) (node (node (node (lf 13221798021) (lf 3482023) (lf 13221798021) (lf 13221798021)) (lf 89464347826474012186542088) (lf 14832771277) (lf 139104396091565)) (node (node (lf 7748434236364146507923) (lf 98966515908636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879686289) (lf 990909030104334484) (lf 8523800663)) (node (node (lf 1253401) (lf 13423149096) (lf 1253401) (lf 1253401)) (lf 12819341499) (lf 139103322218709) (lf 70927023841377)) (node (node (lf 88521357598865) (lf 16913072252) (lf 88521357598865) (lf 88521357598865)) (lf 680003) (lf 59930162520133) (lf 3473719))) (node (node (node (lf 13745036271623) (lf 3359103) (lf 13745036271623) (lf 13745036271623)) (lf 1433763) (lf 16040730831) (lf 140203907735727)) (node (node (lf 83417800140907063963435012) (lf 92369580261406) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12148170899) (lf 1777753) (lf 2015464)) (node (node (lf 972865490711134344) (lf 117659824472116) (lf 972865490711134344) (lf 972865490711134344)) (lf 139100906021045) (lf 69825498701903) (lf 3178765)) (node (node (lf 417827) (lf 16107880534) (lf 417827) (lf 417827)) (lf 7822338331541218279556) (lf 61029942616103) (lf 3195211))) (node (node (node (lf 92919001391241) (lf 117657408552976) (lf 92919001391241) (lf 92919001391241)) (lf 11611185293) (lf 132506252353741) (lf 1085498367650955440)) (node (node (lf 7822122132367603810436) (lf 11275624488) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 103366241173652) (lf 14564368537) (lf 9372081034554964132026)) (node (node (lf 121506840682645) (lf 126456051843126) (lf 121506840682645) (lf 121506840682645)) (lf 34638307647519) (lf 122610245099679) (lf 3490079)) (node (node (lf 99517413531813) (lf 15435915366) (lf 99517413531813) (lf 99517413531813)) (lf 128106595147913) (lf 57731273498665) (lf 3473751)))) (node (node (node (node (lf 2483101701) (lf 3359079) (lf 2483101701) (lf 2483101701)) (lf 127005338443943) (lf 1794243) (lf 1007723)) (node (node (lf 1187857) (lf 123155503644696) (lf 1187857) (lf 1187857)) (lf 16040583343) (lf 102762974726248130400632900) (lf 2056371)) (node (node (lf 100615985504407) (lf 1335403) (lf 100615985504407) (lf 100615985504407)) (lf 9076653868811560468630) (lf 53332555767837) (lf 115457138711704186634747998)) (node (node (lf 18144022437905) (lf 16912449603) (lf 18144022437905) (lf 18144022437905)) (lf 9371806279240076607646) (lf 123709890961569) (lf 3178801))) (node (node (node (lf 2617434119) (lf 3506547) (lf 2617434119) (lf 2617434119)) (lf 128104447402149) (lf 15906611405) (lf 8855504637150434525356)) (node (node (lf 46730922074131) (lf 116558702215196) (lf 46730922074131) (lf 46730922074131)) (lf 16174686377) (lf 103366625961301253300994070) (lf 7986667575)) (node (node (lf 84628054144109948558278664) (lf 125355600674856) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 33539064504349) (lf 139103322218653) (lf 3195139)) (node (node (lf 15100813471) (lf 125358553464916) (lf 15100813471) (lf 15100813471)) (lf 1728707) (lf 107598678076773038304280644) (lf 3440955))) (node (node (node (lf 22541666164741) (lf 3506559) (lf 22541666164741) (lf 22541666164741)) (lf 1053944579064430754) (lf 14966972559) (lf 8855513644349823500462)) (node (node (lf 99516339626131) (lf 13087522846) (lf 99516339626131) (lf 99516339626131)) (lf 33538661834773) (lf 53332287332377) (lf 2056315)) (node (node (lf 32437673631771) (lf 12080472116) (lf 32437673631771) (lf 32437673631771)) (lf 16980091061) (lf 69825364418639) (lf 3408153)) (node (node (lf 1466531) (lf 126458870415456) (lf 1466531) (lf 1466531)) (lf 56630687948871) (lf 108203214782563847118798886) (lf 3342667))) (node (node (node (lf 24740957921293) (lf 15771762704) (lf 24740957921293) (lf 24740957921293)) (lf 15906218125) (lf 132505178546321) (lf 958515)) (node (node (lf 17044108140563) (lf 12215148598) (lf 17044108140563) (lf 17044108140563)) (lf 31339772796967) (lf 14564270233) (lf 114852675792889672658419804)) (node (node (lf 1302559) (lf 138550679928886) (lf 1302559) (lf 1302559)) (lf 12819325111) (lf 140202699514015) (lf 3178789)) (node (node (lf 125906229502117) (lf 139653412798566) (lf 125906229502117) (lf 125906229502117)) (lf 119311039013001) (lf 15638257865) (lf 3391835))))) (node (node (node (node (node (lf 1204357) (lf 3440993) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 17046683755) (lf 1368103) (lf 1368103)) (lf 8560262142083443769480) (lf 15638241481)) (node (node (lf 1171471) (lf 86871619387416) (lf 1171471) (lf 1171471)) (lf 4228243495) (lf 5704933395) (lf 1007667)) (node (node (lf 47830836387863) (lf 14227767331) (lf 47830836387863) (lf 47830836387863)) (lf 93694038668630720082395158) (lf 104576584825608357357961242) (lf 139105000063196)) (node (node (lf 122606352326807) (lf 14228676692) (lf 122606352326807) (lf 122606352326807)) (lf 17114325175) (lf 1843297) (lf 3408169))) (node (node (node (lf 4630814725) (lf 3178861) (lf 4630814725) (lf 4630814725)) (lf 8486322024707295297670) (lf 6241787981) (lf 1941613)) (node (node (lf 7674638256168252833928) (lf 16107372568) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1369121227842879504) (lf 102762974726248130400518164) (lf 8389566549)) (node (node (lf 118209782145171) (lf 16912769148) (lf 118209782145171) (lf 118209782145171)) (lf 1405154423310975000) (lf 68725718556701) (lf 115457101795695841518534718)) (node (node (lf 53328528777233) (lf 14362935382) (lf 53328528777233) (lf 53328528777233)) (lf 12752224432) (lf 1013431976446263456) (lf 3424565))) (node (node (node (lf 13355786375) (lf 3219847) (lf 13355786375) (lf 13355786375)) (lf 1044928033423917192) (lf 6376005711) (lf 69826438291503)) (node (node (lf 46731190542357) (lf 10469859356) (lf 46731190542357) (lf 46731190542357)) (lf 3959857203) (lf 122610110882003) (lf 17114783975)) (node (node (lf 119307280507029) (lf 138549740404776) (lf 119307280507029) (lf 119307280507029)) (lf 68723570810909) (lf 9298167940976811278492) (lf 3350935)) (node (node (lf 10805780625) (lf 138552693194836) (lf 10805780625) (lf 10805780625)) (lf 11953868503918561476612) (lf 130307766132901) (lf 3227973))) (node (node (node (lf 92919001325703) (lf 10939924496) (lf 92919001325703) (lf 92919001325703)) (lf 4094009381) (lf 1513254010252525584) (lf 132507192074449)) (node (node (lf 99516071190661) (lf 125354929586206) (lf 99516071190661) (lf 99516071190661)) (lf 93091568025198314593337380) (lf 14564384969) (lf 8523833403)) (node (node (lf 981886983818403986) (lf 12214362166) (lf 981886983818403986) (lf 981886983818403986)) (lf 139100905971885) (lf 123710025195679) (lf 3277083)) (node (node (lf 29139809902597) (lf 139653010145376) (lf 29139809902597) (lf 29139809902597)) (lf 127008023060679) (lf 9076870068535266394310) (lf 3424597)))) (node (node (node (node (lf 1335431) (lf 3342691) (lf 1335431) (lf 1335431)) (node (lf 56628540153895) (lf 139654889193596) (lf 56628540153895) (lf 56628540153895)) (lf 12175328519692063703106) (lf 16175145129)) (node (node (lf 9961593105863934074886) (lf 98966247473176) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12819243183) (lf 14430150867) (lf 111830139851395718072385586)) (node (node (lf 47830836371475) (lf 15033172003) (lf 47830836371475) (lf 47830836371475)) (lf 93696104730989123407757334) (lf 1810525) (lf 139104060407996)) (node (node (lf 8191210140627843104918) (lf 15033983072) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911309471) (lf 106389051217826615441096736) (lf 3162411))) (node (node (node (lf 11074117765) (lf 3211631) (lf 11074117765) (lf 11074117765)) (lf 26940786663433) (lf 5167947789) (lf 13429788191944845393964)) (node (node (lf 10134659219) (lf 10469269532) (lf 10134659219) (lf 10134659219)) (lf 16174686383) (lf 990910679573217476) (lf 7852433461)) (node (node (lf 7896026205551489900690) (lf 100066832859176) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 4228341811) (lf 139103053766869) (lf 1148555360443547838)) (node (node (lf 88521357631641) (lf 1638507) (lf 88521357631641) (lf 88521357631641)) (lf 12617908384) (lf 15504023779) (lf 3359031))) (node (node (node (lf 13355901063) (lf 3441021) (lf 13355901063) (lf 13355901063)) (lf 1433773) (lf 5302181903) (lf 132507192058063)) (node (node (lf 29139004465157) (lf 139648446742556) (lf 29139004465157) (lf 29139004465157)) (lf 92484965266054652776169490) (lf 9076798002144061571222) (lf 16577650871)) (node (node (lf 7969714099905612644488) (lf 13087703092) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12685107357) (lf 53332690001999) (lf 3547567)) (node (node (lf 8264866511433774596240) (lf 126458199326806) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 117111478853765) (lf 1044961022799544484) (lf 3227975))) (node (node (node (lf 92919001325701) (lf 13087408144) (lf 92919001325701) (lf 92919001325701)) (lf 12685025453) (lf 132505178595473) (lf 1085498367919587536)) (node (node (lf 117110136348821) (lf 138549069316126) (lf 117110136348821) (lf 117110136348821)) (lf 93091568025198314593222676) (lf 15101272277) (lf 16980598971)) (node (node (lf 85837127663780156267462668) (lf 117659958689846) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 1564735) (lf 140202833862863) (lf 3522845)) (node (node (lf 55528894275589) (lf 16107995236) (lf 55528894275589) (lf 55528894275589)) (lf 8486466157489704943750) (lf 9076870068535266164902) (lf 3359063)))) (node (node (node (node (lf 873787397950718084) (lf 3457381) (lf 873787397950718084) (lf 873787397950718084)) (lf 88859811120685952352403462) (lf 1925325) (lf 893035)) (node (node (lf 96217938911367) (lf 13423018008) (lf 96217938911367) (lf 96217938911367)) (lf 11745419407) (lf 8043744303020015894674) (lf 2023603)) (node (node (lf 47832446984199) (lf 15435874339) (lf 47832446984199) (lf 47832446984199)) (lf 1107989974220161174) (lf 51133398294557) (lf 70927023726655)) (node (node (lf 18144022470681) (lf 1925315) (lf 18144022470681) (lf 18144022470681)) (lf 140200551833775) (lf 106390194929469984315408416) (lf 3309867))) (node (node (node (lf 1543577607) (lf 3359091) (lf 1543577607) (lf 1543577607)) (lf 89464347826477860678582280) (lf 15906513101) (lf 132507057627309)) (node (node (lf 1220629) (lf 100066027552796) (lf 1220629) (lf 1220629)) (lf 16174686381) (lf 1761367) (lf 8523800631)) (node (node (lf 18143619768341) (lf 116559507521576) (lf 18143619768341) (lf 18143619768341)) (lf 12685107379) (lf 123709890928797) (lf 211114890608764)) (node (node (lf 10805829785) (lf 17047289982) (lf 10805829785) (lf 10805829785)) (lf 811075) (lf 55531981545509) (lf 3506487))) (node (node (node (lf 22541666164743) (lf 3383707) (lf 22541666164743) (lf 22541666164743)) (lf 1532079) (lf 14966972615) (lf 132507191861423)) (node (node (lf 86321931657363) (lf 98966650126366) (lf 86321931657363) (lf 86321931657363)) (lf 12550856883) (lf 53332287348821) (lf 2015448)) (node (node (lf 972865490711117960) (lf 123157382692916) (lf 972865490711117960) (lf 972865490711117960)) (lf 139100906021021) (lf 69825498701855) (lf 3211535)) (node (node (lf 811043) (lf 138552827412566) (lf 811043) (lf 811043)) (lf 8412634141899923931268) (lf 57731273252903) (lf 3244363))) (node (node (node (lf 110511187435657) (lf 123154966773776) (lf 110511187435657) (lf 110511187435657)) (lf 15906218149) (lf 132505178579089) (lf 1085497268139327664)) (node (node (lf 7822230220957885309074) (lf 12080021539) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 99517749035156) (lf 15101272265) (lf 2072701)) (node (node (lf 6936696433977169445004) (lf 12214689846) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 69823216672815) (lf 140202699612319) (lf 3522847)) (node (node (lf 99517145063557) (lf 15772467302) (lf 99517145063557) (lf 99517145063557)) (lf 119311039013061) (lf 15638257893) (lf 3490135)))) (node (node (node (node (lf 4630585349) (lf 3408231) (lf 4630585349) (lf 4630585349)) (lf 100617059360903) (lf 1925339) (lf 1941739)) (node (node (lf 44531361898505) (lf 125354526933016) (lf 44531361898505) (lf 44531361898505)) (lf 8781505959783715618958) (lf 102762089264516544363790356) (lf 1859763)) (node (node (lf 100615582834823) (lf 1925283) (lf 100615582834823) (lf 100615582834823)) (lf 31339772813353) (lf 68725987057741) (lf 115457138711704186634747966)) (node (node (lf 53328528793625) (lf 16913031292) (lf 53328528793625) (lf 53328528793625)) (lf 12819341489) (lf 1013431976714764496) (lf 3227955))) (node (node (node (lf 4764917767) (lf 3539315) (lf 4764917767) (lf 4764917767)) (lf 97318121808009) (lf 14832738445) (lf 9298240007368015970476)) (node (node (lf 46731190509587) (lf 117658213859356) (lf 46731190509587) (lf 46731190509587)) (lf 132503030800529) (lf 103367511432038939215151126) (lf 2089207)) (node (node (lf 84628054252200188107210772) (lf 126455112319016) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 68723570860085) (lf 139103053717709) (lf 3227907)) (node (node (lf 10805813401) (lf 126458065109076) (lf 10805813401) (lf 10805813401)) (lf 1859779) (lf 107598678076773038304280612) (lf 3178813))) (node (node (node (lf 22541666230281) (lf 3539327) (lf 22541666230281) (lf 22541666230281)) (lf 1417261) (lf 8781650092566125265038) (lf 9372022478413690945710)) (node (node (lf 117110136283283) (lf 13423067166) (lf 117110136283283) (lf 117110136283283)) (lf 29140480991253) (lf 119311441764553) (lf 8523849851)) (node (node (lf 50029859676187) (lf 15772057652) (lf 50029859676187) (lf 50029859676187)) (lf 12684992669) (lf 69825364418591) (lf 3424537)) (node (node (lf 1859747) (lf 15033262176) (lf 1859747) (lf 1859747)) (lf 56630687883271) (lf 108203214755541699262988326) (lf 3178833))) (node (node (node (lf 9887797121270329483268) (lf 16107307024) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1433647) (lf 132506252353681) (lf 1007735)) (node (node (lf 30238247673875) (lf 1335363) (lf 30238247673875) (lf 30238247673875)) (lf 34638441930775) (lf 8265118743802991411352) (lf 114852675792889672658419772)) (node (node (lf 52231030448159) (lf 139650191573046) (lf 52231030448159) (lf 52231030448159)) (lf 12819325087) (lf 8265145767599913156766) (lf 3227941)) (node (node (lf 6641602578041397330052) (lf 1966187) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 128107132035209) (lf 15638257833) (lf 3211615))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x28461ee854f0975 0xc4e18986970635 0xbe218dc2d1062d 0x1c82509c0ed03ee) (w 0x1adc1bc8a158dbe 0x286624184be942f 0x286e1c0838b04b9 0x287634086850e41)) (q (w 0x287e0348071002d 0x12f2510c84d1025 0x1fbc25ec4c30d02 0x136c0a1875b0ea2) (w 0x33417444c38aa6 0xbd2511c2c50d5e 0x215c3f74a2586b6 0x28a642b87ae944f))) (q (q (w 0x4fc1858a2b8eb6 0x285a516c0cd058a 0x212a517c5570e6a 0x28ce4028a31909a) (w 0x28de2c88a358dfa 0xc2251cc6290a3e 0x7cc12683770412 0x1cec3a0877d0f26)) (q (w 0x1adc00187390e7e 0x43426c813e83e7 0x18c401983d68efb 0x1bb438384af0962) (w 0x289c3ad4a3b8922 0xc2a51fc4bf147b 0x216c3db87210d0e 0x1fcc3fb874b0e9a)))) (q (q (q (w 0x1a0c34684be9483 0x454162830a9487 0x291e3758706948b 0x2124524c85710a9) (w 0x157c38087211497 0x5a526c6df0d6a 0x12ca527c1190236 0xba21e7c0f1079e)) (q (w 0x18c44ac4a51818a 0x1c1a529c96112c6 0x6e40aa4a558d22 0xdfc1c4825c94af) (w 0x296e36e872694b3 0x29764a884f112a5 0x297e27a84fd1349 0x297c44b84f11131))) (q (q (w 0x13f427d89a894c3 0x225c27b889c94c7 0x1bac3854a6594c6 0x29a630986da94cf) (w 0x1f8a535c951125a 0x283a536c7ef10ae 0x1b5c34886bf0e12 0x1e9c421876a94df)) (q (w 0x29c61a182e502e2 0x1afc4db860d1419 0x2392539c6d70db6 0x299a53ac1cb036e) (w 0x215c4014a7786ba 0x165442ac85514f3 0x1d4441b868e94f7 0x29f62fe86d2906f))))) (q (q (q (q (w 0x210c3d34a7f8d82 0x2a0e41a87f49503 0x28a43d14a859046 0x2a261cc8312950f) (w 0x2a2e46f8a6911a9 0x2014546c84d0fc9 0x225c303889e951f 0x29e653c87ee9523)) (q (w 0x1f9a404c80b1011 0x1a1438e4a939086 0x120c26b849e952b 0x2a663758708952f) (w 0x1b6a54dc1bf1159 0x1a5c17a4a9d8c1a 0x2a86158825c953f 0x2722551c4fd12a1))) (q (q (w 0x2a9648489c31436 0xc22553c2bd075d 0x11e42d44aa98f5e 0xbbc33e82e49557) (w 0x1afc36189d885cb 0x2694075895085df 0x2abe36286d8955b 0x1db2558c6310e1d)) (q (w 0x7e4179476d8e9a 0x258407589c49567 0x1e5c40087da956b 0x1b5a55bc24d081e) (w 0x2aee4d38ab98d86 0xbd255ec6c50dad 0x184c36c4abf85aa 0x2b0e15e83a69583)))) (q (q (q (w 0x1c2a562c1f505f1 0x19ec2534ac786ba 0xe341d6449f893e 0xcec38544a7836e) (w 0x1d1c3cc4ac98a1e 0x286c1d34799849a 0x1c2a565c35d03ea 0x1bbc12e4acd86d2)) (q (w 0x164c42a8a16959f 0x2b462a084b08b27 0x1e92569c26d04b9 0x18cc3874ad5909a) (w 0x202c3d54ad78a86 0xbac56dc7eb15b3 0x269a56fc4a315bb 0x1fa2570c4fd09d6))) (q (q (w 0x128c571c817106a 0x8641894ae58b82 0xe461c8825c95cf 0x2b7a574c80b0fd5) (w 0x1afc36a4adf8d5e 0x2bb60e5895695d7 0x91a577c2bd0495 0x1c3a578c1d903b6)) (q (w 0x215c40e4af38c4e 0x1e5e3cb824c95eb 0x2b3257bc6bf0dad 0x116432f4af98a7a) (w 0x142421c842088b3 0x2bee2d385a908ae 0x2bf615881f50495 0x19da57fc2bd0759)))))) (q (q (q (q (q (w 0x12fa159c6350566 0x237400b4b01943a 0x1b3c18c48dd91a6 0x2c0e0ed81dd11fa) (w 0x184412582770ce1 0x184415e8248960b 0x6fc1b183ae960f 0x2a06540884e9613)) (q (w 0x1c02585c843109d 0x292c37f4b0d8a42 0x2c3e07081569497 0x1ee4262874f0ff1) (w 0x2c4e1e685ce9623 0xba258ac4f10da5 0x210c3f94b178d1a 0x1caa58dc85b1633))) (q (q (w 0x210c3d94b1d8dd6 0xc24590c85b163f 0x210439f4b238e42 0x2c9e0018793164b) (w 0x172c2e782770c7d 0xd541b3825c9653 0xc59287d69657 0x28d42c64b25881e)) (q (w 0x28ce5198700946b 0xb141734b2d8b2e 0x2cc642087d6965f 0x12ea599c2d105ed) (w 0x2cde35a8b358aa2 0x14360b285310a19 0xc2259cc6390b99 0xdac12e4b3b858a)))) (q (q (q (w 0x2154390435786ae 0x1d163a3874486d7 0x204c24e86890b79 0x1fda3a3c7490fca) (w 0x2cf63db88139016 0x8c255fc0dd157d 0xb5c12e4b3f83d2 0x147406884a09683)) (q (w 0xde45914b438d5e 0x1b7c39a86b70aae 0x2d1e0f082ea968b 0x1b525a4c37d0751) (w 0x17962f28b4b8d82 0x1642582c2b11609 0xe3446c4b4d951e 0x114431b8420969f))) (q (q (w 0x11461dd86750ce2 0x164231bc4830941 0x9c43374b519466 0x29e42c84b538cea) (w 0x2d5e27086d296ab 0x29125accb3d0979 0x1bcc12e4a458d7a 0x2d7659e830c96b7)) (q (w 0x2d7e08682c5097a 0x1d92261c1070985 0xd7c52c47658e9e 0x2d860d883af075a) (w 0x213a5b1c0c71169 0x1a142504b659526 0x1d3442787eb0e02 0x1d363d387ab0e96))))) (q (q (q (q (w 0xa3d3c1b10751 0x2aa239fc7410e7e 0x1a9c3a647418ea2 0x1d2c3f384a08e9b) (w 0x1c04174884f0d1a 0x2cd23a5c6a70e9a 0x120c35a84a114da 0xa5414683a68fcf)) (q (w 0x2aa6240866e8fd7 0x2cd614a828d0755 0x19c433a84370c81 0x2da602f814296cf) (w 0x1bf25b5c7991065 0x2d0418b4b6d885a 0xbca5a0c1db0442 0x1d3c3c64b6f85a2))) (q (q (w 0x1ee63a787b88f1b 0x33419082c505d5 0x1d3e3a787ac96e3 0x9323d6c3c51355) (w 0x189c37e4b27964e 0x1d241e0884b0b96 0x2dce3a682e89097 0x1e4c1264b758d4e)) (q (w 0x2dde5b284a08f27 0x1a1437e4b798dfa 0x1a9c3f188490942 0x1f5e3eb840e96f7) (w 0x9725bec34d04b9 0x1d721a9c36506a6 0x22ea3d2c7a5109a 0xc417a4b7f818e)))) (q (q (q (w 0x2e0e13982f49703 0x2e1635780cd05d5 0x1adc08283791459 0x2d8e0668b62970f) (w 0xc3a5c4c63b0b99 0x1d725c5c6b7020a 0x2e3e2518b8d951a 0x1ce639d87390005)) (q (w 0x128239dc3791715 0x23323a4c7490fca 0x20d43c447e586b6 0x13025c8c7611717) (w 0x1af4086877d147a 0x6942c84b938906 0x2e5e5ae84c0972b 0x2d6a5ccc3850751))) (q (q (w 0x2e3409f4b5b8c4a 0x2e342504b9b8942 0x7440ea8b84973b 0x2e860848142973f) (w 0x1d7a261c19f0985 0x2d5459b475f9086 0x1bac3964b558aa2 0x2e962418b369747)) (q (w 0xc1e1878683060d 0x2cd2187c10711b1 0x2d7a59ac3630362 0x3240a24b5f8d7a) (w 0x1d443d7830c974f 0xba25d4c1050ea3 0x2b6633c876315b2 0x25225d5c4f11365))))))) (q (q (q (q (q (q (w 0x1f9a5d6c9390aa2 0x1a8a5d7c6af0a3a 0x3445d74bb1892e 0x2ece27a86d8975f) (w 0x1e125dac4fd0db5 0x2ee63d78bb790ae 0x2dca5cbc6bd172d 0x2dce354834701a2)) (q (w 0x2eee2df8ae30941 0x2d425dec1bf02a1 0x2efe35483470336 0x1a3c32481d716d5) (w 0xcfc16e84490512 0x1c7450a861704d2 0x20f437e87010b1a 0x202c424880310b6))) (q (q (w 0x1fcc3fb88571086 0x120c5d287e70fde 0x146c36f86a90d6a 0x13f436c47e78aa2) (w 0x13f403d81568fdf 0x1fce1ac8b7c80f7 0x2d42059c0b3092d 0x13ec36d47f7834e)) (q (w 0x254c26c895496fb 0x2a1c1744bc1911e 0x2d7e1908b5e9787 0x2dca5e2c4f70da5) (w 0x1a2c2df4b738a4e 0xa5c04d4bc785d6 0xfa41f284fe852f 0x2e4e26c8b929793)))) (q (q (q (w 0xebc076826d0401 0x7141ad82f505e6 0xe9c0de839c9797 0x9b41278251075e) (w 0xe7617a80310402 0x1b6c5e6c60d12f5 0x25825e7c4f70646 0x2f4e36d8bd18c1a)) (q (w 0x3d25eac32512a1 0xc405781fd1796 0x1fcc12e82f516de 0x2cc3514bd785a2) (w 0x189420f8623132e 0x4c007812c8167 0x13bc0598bd717b3 0xdf41c186d709ca))) (q (q (w 0x2ce16886c5070a 0x2f5e1688319062a 0xeb41d482ad0fe5 0x2f7606388b697b7) (w 0x1a5c38485c705e5 0x2f7e36d86d70d22 0x1c241d4863b1435 0x286a5f0c6eb06ba)) (q (w 0x2f8e1d483af056a 0xbca5f2c4e51571 0x9c4384869d04da 0xe740fe8a5897cf) (w 0x12825f4c2f30752 0x57c55b4beb8a4e 0x2c6c3934bed82ba 0x13bc36b4bef9432))))) (q (q (q (q (w 0x2fce2fc86d497e3 0x16bc2f64bf58d82 0x4ba2f6c6c10bee 0x2fde59982f705aa) (w 0x2fe600380050259 0xbd416a82d1025d 0x2f64101820104e6 0x13dc4b5420397f2)) (q (w 0x2056585881497f7 0x269a585cbe512a9 0x1b145f286d709ee 0xb445c08b6e97fb) (w 0x12542b184cc9703 0x286453684a097ff 0x300e02f88709803 0x2864063855f1159))) (q (q (w 0x4f44db89a50d6a 0x1e2441a87610fea 0x2fdc0f08c030466 0x3ec0968733015e) (w 0x6540de81cd0b36 0x1fac1d6831706b6 0x4d414c828d052a 0x17cc16884b7040e)) (q (w 0x13dc27784d50daa 0x125a3c4c6c50dae 0x107c4cb86a30162 0x2dbc59987f30c4a) (w 0xbd2058c2d10d8a 0x2e4409e4497816e 0x237c60181070466 0xebc1c28195039a)))) (q (q (q (w 0x804057826d0636 0x31c5c082f501ea 0x4d44d888bb0fe6 0x13dc26a85f3040e) (w 0x78416885f71796 0x8a411285e30162 0x1b5c27787890daa 0x26940ed84b70d8a)) (q (w 0x1b1436b84f709de 0x189420f8bb08163 0x2f2c0fe85c304ba 0xb445b782f501ea) (w 0x1b1436b84ef0daa 0x107c3118bb083fb 0xdf40fe87f30c4a 0x44026821f0636))) (q (q (w 0x13bc058800d000a 0x4d411482d10dae 0x2c636284b703b6 0x7f61a7835f04b9) (w 0x4f210fc5730e5d 0x2ddc3804233973a 0xc8c5e7896a8b87 0xb4c10082f28bc7)) (q (w 0x1b145eb425184a2 0x1e240588bfc8f13 0xbca058c1350452 0x181c4b5439d873a) (w 0x2dde5e6896a932f 0x2e763228647156d 0x2f4a058c0b10bc5 0xc940588bd509ee)))))) (q (q (q (q (q (w 0x29f627b8a7c8163 0x39c0ab802b05ed 0x285e2af8a169763 0x293e0dc8bb1149d) (w 0x1fd4188868d0989 0x1a1c18844c58f6a 0x20d442d87b50e4e 0x2f3e41088231086)) (q (w 0x29645eac2af0759 0x6f45f483590fe6 0x2fde53286da97af 0x18344534bfd8b0e) (w 0x7f2603c897180b 0x30261d683af0706 0xabc12e81fd1691 0x225a5a4cc09056e))) (q (q (w 0x301c5fe4c0b8c1a 0x29641ac8be8980f 0x157c2624c0d837a 0x59a262c379022a) (w 0xa440c9818d0ace 0x16a2148c3ad01b2 0x1772607c53908e2 0x5745ce4bcf979e)) (q (w 0x10840cc850102da 0x11fc236847510e2 0x189c314862b0ce6 0x260c42487690e06) (w 0x1a9436f89af1206 0x30460af85068a03 0x1294609cb650e05 0x305635283c30c52)))) (q (q (q (w 0x79438188150b7d 0x30545ce87038c56 0x1fec18882cb1822 0x2f3c28088570f5e) (w 0x2ab414e84830a4e 0xabc17b83ad016e 0xde408a855f0402 0x22ec19d83590fe6)) (q (w 0xe7446f85ab0d4a 0x2f5c36f89ab1796 0x240c4d789b50c02 0x17cc11489b3120a) (w 0x83c36286bf0d62 0x13ec34b81cb1762 0x1c0e35287028a03 0x1294010819900fd))) (q (q (w 0x1da43f1816f02da 0x1fec42288570eaa 0x9340af8c110f1e 0x210c3de4021973a) (w 0x57418883330f66 0x2f3c38180210596 0x293c47683790abe 0x149c0aa8c1501f6)) (q (w 0x36455a8a1f0906 0x80413f82f7016e 0x232c19d83590fe6 0x1a945e5839d0dbe) (w 0x27fc4908a0b0b56 0x18344f789231336 0x17cc11485010c0e 0x83c36286bf0d62))))) (q (q (q (q (w 0x13ec34b81cb1762 0x26c43068a008043 0xbcc0ec839c80ff 0x8a4010835d17be) (w 0x1b1435f869709f6 0x2f444a8402180fe 0xecc010c02102df 0x13ec3068aba8667)) (q (w 0xcce361833313aa 0x16f21cec80b1031 0xccc53944a595c6 0x301c27d8bfd063e) (w 0x2c45fe8b770162 0x18344b543338d8a 0x2c45bb8bfc8a03 0x265c4b947558d8a))) (q (q (w 0xebc15b8a588ed3 0x20d441147af8752 0x177c1db80208f67 0x17cc26288351046) (w 0x183455d820f0d62 0x1ef627d8a7309f6 0x1a2c3448b110621 0xde441a88230bbe)) (q (w 0x283408a855f098a 0x1ac42f987bd13aa 0x131610786c30d7e 0xd6c1a682910fe5) (w 0x293c5f48c0d02a2 0x72c500899b11da 0x237c4d88bd68523 0x8a426282910c1a)))) (q (q (q (w 0x13ec34b86c50d7e 0x24ac010890c8523 0x1b0c35f829111fe 0x2c2c01089648523) (w 0x1d5418f8291129a 0x301c5fe86bf0666 0x15b42d342918162 0x13161a487028667)) (q (w 0x2712381cbb71039 0x1b5a3aac9a50c1a 0x1c458747bd89f6 0x25fc18f8964903b) (w 0x265e0458bec91ff 0x56c044808b164d 0x6640c1818502ba 0x301c14887bc943f))) (q (q (w 0x18344d642918162 0x293e27d86db13f2 0xa4605882911142 0x26ca556c55f11d9) (w 0x1b6c2fe8ae38bf2 0x20d440b4b0b89f6 0x20d62fc86da902f 0xeb2587cb0b0521)) (q (w 0x1fcc52c8b11851a 0xad452c4bb186b2 0xa7a5dbc3a9075e 0x2ec452c82ad0126) (w 0x24e5db83590fe6 0x1c2c5d8c69d05e9 0x2f5e13883ae9797 0x9725f4c5f9114d)))))))) (q (q (q (q (q (q (q (w 0xebc1be8383056e 0x2fa45fb4bfd8752 0x2c41488b0f0b0e 0xa461be825c8163) (w 0xc52587cb1b1431 0xbe258dc6cb070e 0x1c22014c0290056 0x120c4e74be98c62)) (q (w 0xa3c5694c0d937e 0x157c5878a1695a7 0x2b4a50bc6bd022a 0xebc17a82f905a6) (w 0x304607584b2961f 0xbca60bc6990e59 0x30662e6869f8d3e 0xa60dc4370b51))) (q (q (w 0x1f45f647458e8a 0x30760cc816d02e2 0x307260fc6c70bd1 0x2340458bed0692) (w 0x1dac3b981850306 0xdbc1d4408b8332 0xabc3f9476b8676 0xe0c58883149843)) (q (w 0xeb41c187f29623 0x13ec55e4c23875e 0x309e30389b2984b 0x269c4b589810041) (w 0x26dc36d82db0c1a 0x30a635f86db0c1a 0x26644bd802113a9 0x293c6148a0d05b6)))) (q (q (q (w 0x2f9436b86bf0d82 0x23b2010cc250db6 0x292527c97b022a 0x13ec01040a58122) (w 0xe461cb83908043 0x1cb4614c2990629 0x30ae36586eb072e 0xb4418d82950631)) (q (w 0x30be2d585dc985b 0x4ca5c1cb8305ed 0x18f2618c007000a 0x1c2c5ef82770a72) (w 0x1a5c17986910e12 0xa341894c338dae 0xe1c365831a986b 0x30e65ad872c986f))) (q (q (w 0x208e4118a831431 0xbdc25983cd0401 0x30ee30089b29507 0x4b405782f70406) (w 0x1b541d6804d037a 0x1b1427284f70166 0xa841148abd0f12 0x2ce16880210162)) (q (w 0x1fca101c39d0ec5 0x2fd44d9439d9362 0x3d40068225187b 0x2e0417a83af038a) (w 0x30b427784f7073a 0x2cc3c486c5157a 0x2c4150822905a2 0x3409740b18042))))) (q (q (q (q (w 0x29641d640b38262 0x302c5fb412f837a 0xe763008c268263 0x8405885e3180d) (w 0x178e02683148163 0x23f2410c8431041 0x8444583230f12 0x8605881db0452)) (q (w 0x2c61b0835104b9 0x1e2635780d117d5 0x95e127825706d9 0xdb605882931745) (w 0xeb2605c69d0e59 0x3002613c383186a 0xb42594c018906 0x3a634a80e902ae))) (q (q (w 0x1dda61ac60d12a1 0x292c50a47778f86 0x30d661a86da9497 0x8427d89610042) (w 0xc7c28086da987f 0x30fc18f897b09f6 0x13dc54e4c3f984a 0x310e4b089511883)) (q (w 0xc9460340218042 0x2d6a010cc3f0042 0x301e399872f0caa 0xf242078b310f8d) (w 0x23bc08a897c9663 0x308c6108bfc987f 0xd6415b83ae9843 0x9741c9872e9847)))) (q (q (q (w 0x187c384439396b6 0xea417a8b0f0d3a 0x1a443994b0f86ba 0x4544ba47318e62) (w 0x9d4100473391d2 0x12c14b402f805e 0xbe0ec802e8097 0x197a13ac6250de9)) (q (w 0xeec1f742978c42 0x1976310865c87df 0xfb232dc6210cb5 0xefc2d843ed8776) (w 0xfae1dd83ea8b63 0xf521ecc3b907b1 0xee41eb43d58772 0x88e0ed822287af))) (q (q (w 0x892113c1db044d 0x187c31e422583b6 0x18fe30f863e8c7b 0x802320c61f0c81) (w 0x7640ff420183b2 0x8160ec820483ff 0xc6a22cc62108b1 0x1b0c5ab465f8d8a)) (q (w 0x2d5e36286d48deb 0x2892569c1d915a5 0x185c3174c4581c6 0x18b630b862c8c5f) (w 0x85210bc1d3042d 0x754167421583a6 0xf261d883c8859f 0xf8a1f0c3b307c1)))))) (q (q (q (q (q (w 0x7440f843e38766 0x192e30c864a83e3 0x19221e3c3b1078d 0x186c2d646498c32) (w 0x288e1908a228b5b 0x2e925b8c6af16e1 0x1b0453e4ba589ae 0x284635c8a10988f)) (q (w 0x2f9a5f5c6a717d5 0x1adc5204be786ce 0x29ae5318a6a9483 0x2e1a57dc3b915f5) (w 0x1b345a04b878642 0x114612984509683 0x2eda128c25b04a1 0x148c60a425b8376))) (q (q (w 0x28ee20e8a3a976f 0x28b251cc6a51471 0x1adc5914a2d8642 0x1f9e26b87e69647) (w 0x2de25dfc521177d 0x18645ce4b798d4e 0x24e0dd8092973b 0x2f3a565c1d91595)) (q (w 0x7440f94bcf8d76 0x1d0e3a1800283e7 0x932001c73d0005 0x1e44126473d8f1e) (w 0x9363ca824c8f1f 0xb3a135c79b04d5 0x1e8416747918f3e 0x1e563e9840e859f)))) (q (q (q (w 0x103a3cdc7d5081d 0x1f6c207479f8fb2 0x103e3ee840e8f43 0x141a3e9c7fb0a0d) (w 0x203c2d645078ffa 0x1f5641c868e8b5b 0x1a3a3ecc83b0d1d 0x20f434747db907e)) (q (w 0x1f4e42b87d28d1f 0x141a135c84d04d5 0x21343ea4507909a 0x1f6642187d88fab) (w 0x1dd23b1c80b0ec5 0x1f0c3b747759016 0x1cf6422873c8edf 0xa3cac8450f29))) (q (q (w 0x211c3c74003908e 0x1e6e423879a8f1f 0x1eea3bfc8410efd 0x21043e347bb9082) (w 0x1f1e42087ce8f87 0x9323c8c8410f21 0x20c43cf424d9062 0x1f2640087c88f3f)) (q (w 0x1e823a1c8010e85 0xef400b47a19002 0xee61dc8016877b 0x5a1ddc3bb002d) (w 0x104c00b43bf877e 0x107620e80168827 0x5a3e7c933002d 0x261c00b47dd9306))))) (q (q (q (q (w 0x1ff64cf80168ff7 0x5a400c9a3002d 0x262c00b480b9336 0x20c64b48016901f) (w 0x5a41cc995002d 0x263c00b483b912a 0x20fe4a78016907b 0x108200bc86f002d)) (q (w 0x24042104015802a 0x2e00584209083 0x2102008c0110841 0x77c2d84421923e) (w 0xefe0ef83be8b63 0x1f3a2d6c1d70b59 0x24143ee47cf91ea 0x1fee48487fa8fbb))) (q (q (w 0x20023fec9270ff9 0x248c40548019256 0x203e486880e9017 0x20e2418c8fd1061) (w 0x222c41d48399232 0x20f6488883c9077 0x5a41fc8f9107d 0x2d04189401790ce)) (q (w 0x210e26b8bae9083 0x1f9a422c4151475 0xe7c1b647e78e6a 0x211e0f48bc686db) (w 0xbdc5c1802b0401 0x215e3dc830a909b 0x9ec385486790be 0x10b455b486f8c7a)))) (q (q (q (w 0x16fc2e0861704ca 0x24060fb82f6912b 0x612437c86f0e0d 0x6140468183132e) (w 0x24ce5208a18923f 0xdb41c5c38b0759 0xad4148436d8162 0xa461d783a9055a)) (q (w 0xab44a7c3830759 0xea24b4c2910162 0xc4179436d86da 0x94612882d31307) (w 0xea45f3828f04ba 0xf1a4c3cb0f075e 0x1214592498b8f8a 0x2e3424f498f890e))) (q (q (w 0x31c4cbc145132b 0x9dc31e499b8a3a 0x1c2c179899f887a 0x268e34886970e12) (w 0x1c3c3858271159d 0x1d2c3438b749477 0x1b0c27086d68e97 0x82c1088b26959f)) (q (w 0x846375872e8417 0x8024c3c35d130d 0xbcc17a803104ee 0x2d06387870b0d3a) (w 0x946169825105e9 0xad615a82ad04b9 0x5125bac0ff0e7d 0x83c61740c38186))))))) (q (q (q (q (q (q (w 0x2f1e01980f4975f 0x30560a18305046d 0x31260e981d10461 0x1bb42ba84950a19) (w 0x1e343b28c14892b 0x15d62c484a08a1b 0x32c05e81090e89 0x4fa60ac1450286)) (q (w 0x1d12625c0ff017a 0x312c60a805d00ae 0x312e166830a982b 0x4ac626c385062d) (w 0x1642095c6cf05a2 0x842627c5110a9a 0x2d3c4bf4c518d92 0xe141c388f0969f))) (q (q (w 0x28742504b4f969e 0x20144018a8d1492 0x314e2878a1d8b22 0x128434686810615) (w 0x1d743ad8a8d1452 0x314262ac105027e 0x50a628c57b071a 0x83c2ef4c57820a)) (q (w 0x316e21e870a98b3 0x29a62ec20d0619 0x292036c08100da 0xe341d5406580ca) (w 0x296095896a8103 0x7440eb85bf1225 0x2dd60848b7498bf 0x31860e181b110c9)))) (q (q (q (w 0x1f021a5c7bf0695 0x936194837b049a 0x1c021bdc36f0755 0x12721a0c3410dc6) (w 0x18ba3dfc3b50762 0x1f0630b8795104e 0x1cf43ce4c6384ca 0x1e543ef42a7854e)) (q (w 0xdcc184479d88ce 0x3196132862e8fbf 0x1f2a3efc2cb0fbd 0xec401283c70e8a) (w 0x31a616882f498cf 0x1e4a635c3990421 0x301a197c32f0f22 0x1e461c383a706b2))) (q (q (w 0x8d2636c2830611 0x1d1a637c1d303a2 0x2023a3c6290786 0xfc2ef4c718376) (w 0xa141408c2e98e7 0x127c1e1898e850b 0x1f9263ac7bf0942 0xd7463447e586ba)) (q (w 0xf601e8c7298ef 0x16f2639c64d0ce9 0xd745b74c798b56 0x1034205846698f7) (w 0x10361c383a68817 0x16f2233c63514b1 0x11f420244318862 0x31fe313870698fb))))) (q (q (q (q (w 0x802640c0350771 0x15c5d04c838c6a 0x321601182349743 0x2b605e80ad0941) (w 0x3202643c6cf0635 0xb044364c8183b2 0x29446f4c8992f6 0x220c1608a0c814b)) (q (w 0x3236373871e9917 0x151a647c1050619 0x2a62648c4b30872 0x117a1b3c3670c6a) (w 0x254237864f07d2 0xadc1d540958af2 0xfa61c681b1180e 0x11be3d0882b0c59))) (q (q (w 0x119e1d584670ced 0x15e632882210bd1 0xe1c3c882b7180d 0x4440747918d96) (w 0x1e864e980150016 0x2a0a407c383074d 0xf3c16a80df1706 0x1c9433f87229057)) (q (w 0x23e3ab808e8cff 0x301a391c6bb175d 0x286c61c47259436 0x31a23abc2b7055e) (w 0x8d2541c35b01de 0x20542de4c398e06 0x1a9431484250dfa 0x7ac61c85de902b)))) (q (q (q (w 0x3fc084874507c2 0x2eba07fc20f0b56 0x28a457a83070e36 0x83c35b81430eb6) (w 0x103c3e380fe9873 0x6ec1d540ff8fae 0x6ec2334c938582 0x177a233c2c108fa)) (q (w 0x16ac2fa8baf089a 0x2c9a64ac20f0d76 0xc1c16582cd06ea 0x16fa64bc105191e) (w 0x19f40f2823104ca 0x1e345108c8f192e 0x325e412881f0f72 0xdd432581e516d5))) (q (q (w 0xc1c5d782350596 0x28a457a8b8b191e 0x1aec082875b0ec2 0x143c2c74b6b841e) (w 0x177c3e883e09933 0x1d9457a8c15192a 0x83c2d5880d1006 0x50c515873a9937)) (q (w 0x1d945d04c9d820a 0xe9a64fc80d1936 0x2d4450e833b06de 0x28ba650c7350dbe) (w 0x1c3a590c73b1642 0x80413b80b718a6 0xb445b78b8105ea 0x328e377870898a7)))))) (q (q (q (q (q (w 0x16e624e85b90df9 0x32965b78b810401 0x1c22653cb910469 0x32a612e8b2b0c6a) (w 0x1cd4655c6df16a1 0x1ca43514cad8aae 0x131c26485b10cbe 0x1b0c5ab86d70bf2)) (q (w 0x131c351472985a2 0x1ca436b86250c46 0x3202394c2d10d86 0x1a642f44caf8022) (w 0x32c62fc864d0e56 0x179439586990bcd 0x32c62fc8cb10c9a 0x301a659c7b91049))) (q (q (w 0xd961b283530736 0x28ae0a18a2b060d 0x32d62aa854d0fad 0x32de28e80c71439) (w 0x237a3a0c7410f09 0x2daa65cc9b70af6 0x8d25b5caf5192a 0x1d8c09d4cbb9716)) (q (w 0x2e440a14cbd8f6e 0x3ec65fc2371723 0xb4418a831b040e 0x49c11283189983) (w 0x203c5c080f5001a 0x32844da835d18ee 0x22ec2ab851d018e 0x30843c881c3136e)))) (q (q (q (w 0x4d4052896b05a2 0x24142fc86d709aa 0x1b0c36a87551362 0x3152093c2c1159e) (w 0xdbc46f88bb018e 0xe9c12d81c30a36 0xd9c1ac8c23136a 0xb044d889050e4a)) (q (w 0x2f6c14e87f2901f 0x24e0dd825b0126 0xf843b18c150fa1 0x1cec64a85df0f6e) (w 0x26dc04988df192e 0x49c35d820f101e 0x8a402e80571806 0x240c2f986d709aa))) (q (q (w 0x26044d88905135e 0x16ac56787550d56 0x1b0c36a85f9135a 0x26d428d8590824f) (w 0xe9c3af835d100e 0x330407d82a10286 0x146c50e480f990e 0x314c05b89b5190f)) (q (w 0x203c1b783a118d2 0x17cc36b84d50452 0x26ac35586c30daa 0x11242428c628743) (w 0x16fc3938239084a 0x201c4cb858f0942 0x2a345108a491716 0x1d7c1b7850f0dba))))) (q (q (q (q (w 0x1c243ae875b0ec2 0x9dc0a283a70e1e 0x329405b81e104da 0x26d41ae8c7718f6) (w 0x1acc2ab83a10e6a 0x25ac6108791136e 0x1b5c26a8229014a 0x26044d889050be6)) (q (w 0x16ac56787550d56 0x1b0c36a85f9135a 0x41446f40a59356 0xe9c1b7838d1456) (w 0x24143928359056e 0x11942cb43a19362 0x42407f8c9b0a32 0x1aec2aa854d1872))) (q (q (w 0x22ec0d8898681ff 0x241428d851d136a 0x1aec64f475f9362 0x201c07f8590900f) (w 0xe9c150850c81ff 0xdbc38b8baf104a 0x325463a450d8d76 0x1d743ad8a8d15ea)) (q (w 0x266c0848145078a 0x143445d8a2b018e 0x26d41ae89870362 0x21c43af80ff0e6a) (w 0x26dc64e88df0126 0x49c052820f0742 0x26043aa89ad0d56 0x240c4d789051362)))) (q (q (q (w 0x135456782291356 0x1b542fc85f30dae 0xabc12e40a58d86 0x7641794109856e) (w 0x2ea43ad412783ba 0x1f440018c15059a 0x32542ef83e10f9a 0x16ac02e8057192e)) (q (w 0x1d6a1d0c20f0d76 0x4141d0814316d6 0x26dc65c872912d6 0x26bc4c08755135a) (w 0x17e42f989ab1206 0x1f361b38a1a8a1b 0x1b5c26a8acf0a19 0x143605286c30daa))) (q (q (w 0x1c3c407c17501e9 0x2e046348635001a 0x974112850b04ea 0x3084351837d0fe6) (w 0xb4432f8c2d0632 0x17e44d8896b0b62 0x8a409a8b030daa 0x1b5c26484c7159e)) (q (w 0x237a13ac7110d86 0x240c60183a10126 0x26044d88905135e 0x62c08483a68743) (w 0x26d41ae898704a2 0x237c3af85910e6a 0x83c40383a1193a 0x26c44c08755135a))))))))) (q (q (q (q (q (q (q (q (w 0x8a44d58903120a 0x9d42a485f90be6 0x1b5426a80a50a1a 0x26cc3618acf0dae) (w 0x237c0498870814b 0x21ca0c5c9051362 0x24244e188e10126 0x22c41ad812684eb)) (q (w 0x2804049887e8743 0x27b40498878898f 0x67c0d4818a8a17 0x1aec62c40a5814a) (w 0x54008880a8a1b 0xb420045b19402 0xf64200402d880e 0x164454784a0880f))) (q (q (w 0x201e4c182f48ebf 0x2a6243cc29d0cb9 0x190c617498398b6 0x215642a871c9337) (w 0x1b7c38e4b038b22 0x2ae62738ab896d7 0x14fc52340a5814a 0x1afc3694ba98c66)) (q (w 0x305605289a6975f 0x13c44dc851b01fd 0x21d402f81a9182a 0x83c59088e30126) (w 0x13544e787350bea 0x1b6c4b786c105de 0x24344e98b570daa 0x27344e889891216)))) (q (q (q (w 0x18344d340ff814a 0x3fe05280ff13a7 0xbca60ac60d09fd 0x1a5c38488071906) (w 0x274c36a4c398d22 0x3fc4eb835d1872 0x2944ea80a50452 0x3fe21d83d6814b)) (q (w 0x1a1440c8ae90939 0x109431488150b7a 0x2dd4109830c902b 0x274e3cb87930e86) (w 0x112622484450bb5 0xc5240ac6a51029 0x16ac4624c538432 0xf14065849e98b3))) (q (q (w 0x274e35d89d298b7 0x17962f385e50bd1 0x13ac36b4c638d7e 0x2512641c6c318f7) (w 0x24d464bc4f1153a 0x327e2788a9c9937 0xc4a650cbe91871 0x11a42d34cc181f6)) (q (w 0x26a662c5711987 0xfba04dc45d0092 0x31044a2445d88ae 0x1c40738156998f) (w 0x3326318870680e3 0xdb61c386cb06d9 0xd440588109129d 0x19343ab4ccb97fa))))) (q (q (q (q (w 0x18344a24ccd8d8e 0x12fa668c935199f 0x24d2669c59114f2 0x334436d4cd58c1a) (w 0xe9c3328a9899af 0x33665d186550162 0x2efe2ab86df177d 0x292425f82ff0e41)) (q (w 0x128217fc6bd144e 0x21243f1870105c2 0x146c39a86df05fe 0xb8626b84830d5e) (w 0xea217fc11b02a9 0x268a390cc231436 0x17241004c399872 0x10c0ab4cdb806a))) (q (q (w 0x1f141e44cdd82a2 0x2e0c1004cdf8e72 0x13f466b4ce185ee 0x338e15b84a699af) (w 0x1b52672c1151801 0x1ad450a4ce78c02 0x33ae66b893499d3 0x2862614c29d1851)) (q (w 0x178c32f4ced8d72 0x28a2f1c2d10d8a 0x73c04d812d0086 0x1b5204dc1870992) (w 0x28c0e744c999aa 0x33be3e68cd899ab 0x1afc668ccd10da9 0x19646058b1a99e3)))) (q (q (q (w 0x13411242218442 0xd3c15a8b609817 0xd8c2a08a6699e7 0xdae1b5859099eb) (w 0x24da64dcc9b126d 0x12fa67bc939159e 0x1b1449c892f021a 0x17dc36a4cf98d86)) (q (w 0x120c64d4cfb8d82 0x1ac43618cf91272 0x326e5138ceb111a 0x334267cc4e71269) (w 0x326e2c888031936 0xe9a67ec66d074d 0x29546734cff84e2 0xc844964a558c62))) (q (q (w 0x1b14385892f06ba 0x3406675888d0d22 0x143c6808ccf0da9 0x24da667c9351936) (w 0x333c4a3851b192e 0x177a64bc9351936 0xa40514a85950a 0x328264dc29b0402)) (q (w 0x24bc190892d06ba 0x251466886910d8a 0x223464b8735128e 0x325e678894919d6) (w 0x223426d84dd19ed 0x1ad46004ca199d6 0x334627386d8999f 0x33cc12d4cf78c0e)))))) (q (q (q (q (q (w 0x21a40d288b319e7 0x325c0cf88d50352 0x23d4675888d1942 0x1afc10848699286) (w 0x32865c18cda992f 0x336e0dd82b50749 0x2eb43618cf90dad 0x251a434ccf110d2)) (q (w 0xf342574ceb94ee 0x331c49d44ed89da 0x24d2434c93510d2 0x24d2663c9451882) (w 0x3002678c93b09ee 0x331c49d4cf98abe 0x340625284a2998f 0x334a4b4c1cd12d1))) (q (q (w 0x144e289854b0912 0x1282681c4790b4d 0xc22281c5030a0a 0x1302282c1d303aa) (w 0xcc2584d05821a 0x265409f4d07895e 0x1ddc1bc8182932b 0x3426517855710be)) (q (w 0x342e28d86a70f7d 0xbe417a82d51901 0x343e062813e9a1b 0x3446063851d093d) (w 0xba2689c4fd1301 0x19543984d1595b6 0x154c0cd8cd29a2f 0x19343954d19822a)))) (q (q (q (w 0x9dc0ff4d1b8d8e 0x347e1b1870e9a3b 0x1c2a690c2bd1611 0x7e417c4d2386c6) (w 0x349e1e684b29a4b 0x34a6329857d0e61 0x1c22016c02d080d 0x101e31d86eb06c2)) (q (w 0x260242bc8570ff1 0x1d3c40d4d2b8c0e 0x20dc3d182e89a5b 0x414190830a9a5f) (w 0x13d436b4d31858a 0x6d403a814c9a67 0x12c421c84b280eb 0x324664884b0836b))) (q (q (w 0x26620a7c1b7029d 0x34c269ac9811882 0x18344cc4d3186f2 0x34e636186d29a6f) (w 0x1b4a69dc7750f6d 0x173a69ec6c309ca 0x168a59ccb3907aa 0x6cc2d14d3f838a)) (q (w 0x1abc06684a29a83 0x1cba6a1c3b1076a 0x1afc43cc72b10f2 0xd746208c329a8b) (w 0x34de69b86d29867 0xed41d984db1a09 0xafc33a4d478d7a 0x2b0627e8ac09a93))))) (q (q (q (q (w 0xeaa072c0e515a1 0x34ec18546658cca 0x306c3874ad18306 0x34ee16287d49837) (w 0x5e22d0c4710b41 0xa541d64d4b86b6 0x18c46514d4d848a 0x353e2498d269947)) (q (w 0x1ec26a8cd150945 0x10cc2d44d538faa 0x35560dc85848867 0x351a31fc27b0c7d) (w 0x26144498d0b14da 0x19fe53d867e94db 0x29ee27386c31a6d 0x135427e84f114d9))) (q (q (w 0x262469a898d12ce 0x2a744cc4a6d94f6 0x355e30686d49a6f 0x29b436d4d599332) (w 0x2a5a536c9990c1a 0xd6c17a850f016e 0x34444a688b9158e 0x1a4434b89851a86)) (q (w 0x267469b8d5909e2 0x136c3f88a8d14da 0x26344b383b11a8e 0x22e653d89891a6a) (w 0x183445c8bb51125 0x164245cc9811332 0xfb426649678aa6 0x6d42a384190a12)))) (q (q (q (w 0x173c68e85ca899b 0x102623c840894db 0x55253dc0db1a9d 0x2abc45c4a9780d2) (w 0x236a557cd131a56 0x154c07d82071512 0x143c63f48db9342 0x1bac35587bf0b7a)) (q (w 0x34cc4c28d0b133a 0x22e436283b70762 0x1f52544c8110fc6 0x1c1c4a686dd05be) (w 0x267431381e11666 0x16f42e0850f016e 0x1aac3df84a31a16 0xec41da8d33130a))) (q (q (w 0x1fc445c86c5076e 0x204454489a1166e 0x1ae41da83b30fc6 0x130446d85de85bf) (w 0x289c57a8b370976 0xedc1da83b305be 0x2eca16fc6b91172 0x135c4c289810c1a)) (q (w 0x29a22dec8b90d8a 0x260449887bf89fa 0xb7e2de82df0bea 0xb7c68988351325) (w 0xb7e55789911332 0x262445c86cf18f5 0x34d44c642df85be 0x14d425742df85be))))))) (q (q (q (q (q (q (w 0x1b3e07582f68b7b 0x236e0fc80d905ed 0x24c64e686b913d1 0xc324a6c0cd0ef9) (w 0x543fd498d9486 0x1fee4e180110016 0x26460fc82d305e5 0x2a824c9c3dd1749)) (q (w 0x1b043f74a898552 0xcc25683d89543 0xdcc1bb8ab6895b 0x2cce27786d2955f) (w 0x1cd428d86df146d 0xd40ff4bb38d4e 0x17342e5827318f7 0x18c455887070d32))) (q (q (w 0x146c36f8b0298ff 0x19f433c830a9a17 0x30406987449a23 0x4400a883a9a27) (w 0x4268ec8a50016 0xc2a695c46908e2 0x28a408686bd1486 0xcd412e4d35944e)) (q (w 0x34de385870704f6 0x351e17c8175075d 0x16c6500800b0b61 0x12ca6a7c1971a1d) (w 0x36e34a84f501b6 0x2c3636f83471619 0xf8a6acc3450e01 0x204c50c4d5b888a)))) (q (q (q (w 0x135c35a85510d1e 0x35760eb81d50906 0x240a6afcc411205 0x181c4814d618c26) (w 0x314e1c18c529ac7 0x24846b2c60d1205 0x240a6b4cb571acf 0x13ec57b4d6b89fa)) (q (w 0x3c607889009adb 0x12fa480c4f3079d 0x12fa6b7ca270a92 0x17c0a24a95952a) (w 0x35ce31e87089ae3 0x13dc6194d758a72 0x434186491b9236 0x246e48d89029867))) (q (q (w 0x24826bbcd6111e5 0xc441b7835d1586 0x154425f87f90f72 0x241c08689290906) (w 0x1354278890b0d7e 0x184c5348ab90daa 0x23ec0ea81d31206 0x35e648d890f1ad2)) (q (w 0x1aec36a85ff122d 0x35ac36d4d7b8d62 0x35e44448d611ad7 0x35e66b488fb1af6) (w 0xc8c0868b5d1431 0x13f42788889120e 0x24a448585511206 0x135435886bf0d86))))) (q (q (q (q (w 0x7540e986db0daa 0x246c4878d6911f6 0x246e6b38d7911e6 0x349a6bcc1b70751) (w 0x12fa247c48f09be 0x1b1c5d144df8cf6 0x30626bec64d1af7 0x1b5260cc1f90c16)) (q (w 0x10ec1ea4d7f8c1e 0x133e34d84ce9b03 0x1b5c6c1c4e71205 0x357c4904d858d86) (w 0x1b7c2a8871c9abf 0x1b7c0868d5c9b0f 0x241c49488890d4e 0x1b6c64f86bf09fa))) (q (q (w 0x24946b488fb0daa 0x243c6c2890b1236 0x240c4908d671abe 0x18de28d86369237) (w 0x20aa1f8c3f10b9d 0x19345b344938926 0x24a61a689909057 0x308c3f98a1b17a9)) (q (w 0xe1c57f47218e42 0x259e0cf896695ff 0x240a5eac4f1175d 0x10dc2e54d5d89e2) (w 0x241c64f89029abf 0xc846194d859242 0x246c47b81d503a6 0x318e3268c629867)))) (q (q (q (w 0x30ca6b3cd671ad5 0x23dc0e88b71150e 0x22246c28a879236 0x181c5ab4d6b9ace) (w 0x36266b588fb1206 0x240c27b85f30da5 0x146c37c890f18be 0x20dc40b8ae90942)) (q (w 0x2e7c3d187a90f56 0x1aa40eb81d5064a 0x1be648d88f7019a 0x2d5a481c4f70db5) (w 0x362437c88f31ac2 0x222426c84830d8a 0x35ac47d8d851ace 0x13e627c8aaa8df3))) (q (q (w 0x18f2487c33b15e5 0x2222555c44104fa 0x35a447d8a871ace 0x2bce29e870a950f) (w 0x1b6a457c541115d 0x2e7e54389071aba 0x22bc3874c5f9ac2 0xb9c31380c50676)) (q (w 0x35da457c5bf05d6 0x357648d88f7063e 0x14c05b814f11a1 0x31bc17580fb022a) (w 0x1ee43c6874f061a 0x23dc0e881d503a6 0x23ec6ae85f31236 0x317c4798b9f1ad2)))))) (q (q (q (q (q (w 0x53e543890709ea 0x2a1c48386951a65 0x23440db83ac98df 0x31241b781150542) (w 0x28a45c58505061a 0x2dc17587a30f52 0x17041e08c6f0966 0x74c27a814f1036)) (q (w 0x35740eb81d103aa 0x317c4798a87120e 0x2e7c2f98d6911f6 0x53e48d88f70d5a) (w 0x1ec456a8a21115d 0x1ab40a788891866 0x23dc0eb81d103aa 0x2a1c4838d5d1236))) (q (q (w 0x1be44928d6911f6 0x244a0a7cb9f0be6 0x53e5cf814f1ac6 0x16a20e8c6550161) (w 0x9c431e41d388a6 0x1ac45f9892083ab 0x53e0a786b9122e 0x242a0ebc5f918c5)) (q (w 0x1b0c369814f1b06 0x24846b2814f1216 0x141628d874a829f 0x19c433b8455052d) (w 0x1d2e01a83d48df3 0x2fa2444c5391835 0xd8c56b48af86c6 0x23ce19d83ae91a3)))) (q (q (q (w 0x16b216fc2df1125 0x10e425643b7876e 0x16b66a182de895b 0x2fca279c4f314f5) (w 0xb0463848938d8e 0x23ee3638cb091ef 0x1cba2f2c6c10bc9 0x17f455049078d7e)) (q (w 0x211629788449217 0x2e82249c0130925 0x1cd45df49138646 0x246e3758982922f) (w 0x2532490c6bd1a09 0x1aa458649258642 0x260e39a8d86929b 0x142a3a3c6a70e8d))) (q (q (w 0x248c263450b922a 0xb862a882e0898f 0x88253dc2a91a99 0xd6c6a342218d9a) (w 0x211e3568846950f 0x263240ac5231029 0x1ad454a498d8d7a 0x2a860d28cb6952b)) (q (w 0x3e204dc59b0135 0x160a003c0f7000e 0x17ba07bc5810832 0x339a07cc5eb0d26) (w 0xb5446d45818d7e 0x17ae2fa87228b07 0x260a2f7c7351299 0x148c3a347238d6a))))) (q (q (q (q (w 0x8861cb82208e8f 0x2a821cbc60118fd 0x52404d48db89ba 0x253639a8c868137) (w 0x203e002800d101d 0x260e2888519081d 0x16ac0f486ad0b81 0x2b5e00a8cae9543)) (q (w 0x3bc1b48bb11599 0x300c44b4acd8a82 0x1c3c555817a961b 0x2ac01e8b269557) (w 0xbac17382830652 0x1d3c59d830d0462 0x1aec16287b90f1a 0xb9a141c14f041e))) (q (q (w 0x1d3c141823104c6 0x98e10782c50f1a 0xa1414487410461 0x17ac10786bb0bea) (w 0xf405587428507 0xbac2e0830d004a 0x1e1456a8a211452 0x22e416286ad0f0e)) (q (w 0x7a435d85ab05f6 0xf60a7820f0bea 0x1d3c131801b05d5 0x98e17d88b9058a) (w 0xf1c37084870fb5 0x7c2168c650e86 0x206c2e085bf112a 0x8d4118803904c6)))) (q (q (q (w 0x1cf43e48827007a 0xbec45c86ad0f2e 0x83c2fa85df192a 0xb1414185ab0d76) (w 0x53c2f5861903d2 0x1ba424687da807b 0xf1c4c787da8507 0x1f5c3e087c30dc6)) (q (w 0x262a142c14f085a 0xa0c3ed8739090a 0x99401e82850dd2 0x206c2e085bf085a) (w 0xbec45c86ad04c6 0x8c42f58619192a 0x17d42ef82350072 0x53c2d586bb041e))) (q (q (w 0xa0e1db883684c7 0x337a142c1ef05d5 0x2b6c1724485829e 0x1c24287833b0942) (w 0x83c186448d8e0e 0x1d0621d870e8dd3 0x1a5c6088ca10d9d 0x13d407586d70d2a)) (q (w 0x28a4513898c8d9f 0x173421c874a8f83 0x1f0e3188a550b96 0x17023e4c60f16ad) (w 0x262e35682eb1a5a 0x28624c6c6cb18d5 0x2faa56dc13f147a 0x1a1c346870116ca)))))))) (q (q (q (q (q (q (q (w 0xcac1844b278d4e 0x17241eb4b658652 0x3ac60881b5006a 0x50c0558c66806b) (w 0x2c922e4c14f028a 0x33b425d810107ba 0x1ffc2b04b25829e 0x145424e45618f36)) (q (w 0x53c3a28485081e 0x444166830c8fff 0x148c5b6849c973f 0x3525b6ca31151a) (w 0x3560a787390eb2 0x90c3f9821d0999 0x6dc1d1841f1862 0x55c68381531922))) (q (q (w 0x1a5c03780050012 0xbe41ad835d05a2 0x1a8448080eb03ee 0x12d2078c4f501e2) (w 0x104c20e83b90a8e 0x155c2a989d8843b 0x238c2a888f08827 0xde458044138826)) (q (w 0x90a20ec1150abe 0x1a5401a44cd8436 0x9241218d3314d2 0x2b041eb40358746) (w 0x1a5c35081b50966 0x6d60758d2505ea 0x8f4120803502ad 0x3c427a81b501d6)))) (q (q (q (w 0x97201ac4f50db6 0x107c0338a89099a 0x1a8416a8c91043a 0xd6c01a82f703ba) (w 0x6d41ac835d069a 0xd627a80f101d6 0x3c643281a71159 0x3c40cd81a110c5)) (q (w 0x2c00a801681e3 0x168a0d0c87d0022 0x29e450c41b583a6 0x74e28d84d70b1a) (w 0x87623a853b0b49 0x87a259c3850625 0x45418344cd871a 0x156c25f454786f2))) (q (q (w 0x1f441f14759820e 0x1654213859090cb 0x24060a78a1e884f 0x22a50fc14f17d9) (w 0x53c60e408b829e 0x2e760a78b9c94f3 0x2252105c14f0415 0x53c39c4895829e)) (q (w 0xe0a780028e73 0x1d124c7c14f131d 0x53c39f4745829e 0x1d0e0a787428e7f) (w 0x247a3cbc14f0f2d 0x53c3cc491f829e 0x1e4e0a787928f33 0x1e3a39ec14f0e79))))) (q (q (q (q (w 0x53c63a478f829e 0x2ade0a78ab69743 0xa9a197c14f065d 0x53c63342a7829e) (w 0x9360a7824c977f 0x274a5bac14f16e9 0x53c55749d3829e 0x53e0a78d12955f)) (q (w 0x25d25f6c5090afd 0x1e0c10a4bf38d82 0x1d0c3cb42158e86 0x183c30989b28f07) (w 0x27340f489389837 0x1ce639c8752983b 0x1afc4bf406380c6 0x28723a9cb570daa))) (q (q (w 0x1d7a619c55109ae 0x27f2624c54b0a22 0x2b6a62fc6bf0d82 0x31c631c6bd021a) (w 0x2c008883c98cf 0x3524f0c9e1002a 0x2ac01f87d505ba 0x2864012816b0b6a)) (q (w 0x127438086fd0976 0x2a345188b190942 0x342c391885910b6 0x1aac24182df0dbe) (w 0x103a2dac6b50aa2 0x14c468e47238e8a 0xb5441d4c6b8a86 0x2232014c2f30052)))) (q (q (q (w 0x116c68e4c6f9586 0x10f43928ba30a12 0x1f341ae8a9914ee 0x1afc1b388a51116) (w 0x10e43a04367914e 0x1f360f482ea8e83 0x20ea0e8c1d11745 0xac1224c7180e6)) (q (w 0x9ec0bd402b8492 0x48c18b417b84fa 0x286213ec6a10d2a 0xc8c0524c7589b2) (w 0x139468e89e118ff 0x106c20b84b709d6 0x17e45004c87883e 0xc84086830a9923))) (q (q (w 0x179264ac2c50d7a 0x324631186211922 0x328650082bd1285 0x105c2e5874b0b99) (w 0x2822657c6230c3e 0x3042658c979070e 0x337417a8d0d0d42 0x1f1c1f140eb81d6)) (q (w 0x13f44d846a18fae 0x304603f86da9363 0x2cea65bc2bd1401 0x2e7438f4cdf841e) (w 0x18841608aa88e3f 0x2aa630f841b082e 0x304427e84fb1402 0x4141834d0580fe)))))) (q (q (q (q (q (w 0x32c2689c20f1a1b 0x1c22658c6bb0d66 0xbca696c61f0c4a 0xb0c4af88070402) (w 0x1e14514830919be 0x94c191820f046e 0x1fc36a42539286 0x94c4bc8d438d8a)) (q (w 0x17c2d98cb106de 0xb0415e81a11286 0x341468e82a11402 0x27dc20b841b083e) (w 0x3282129c39f1922 0x32444fb82530bea 0xe7e2778cae84a7 0x1b6c2e583f70902))) (q (q (w 0x280416086010cde 0x105c310825313da 0x94e311861f0836 0x1b6c1fb839f1551) (w 0x188430085cb0cde 0x5021cfc6230c3e 0x1b0c67b44818eca 0x27b41cf8a008c47)) (q (w 0x19be3038902873f 0xc52481c6bf0e59 0x189448149ed844a 0xf2312c2530c42) (w 0x337c173837304d2 0x28a456a86b3058a 0x28842df878515ea 0x17d42d581e90f0e)))) (q (q (q (w 0x13740668d709553 0x7140df89e11a3a 0x2b3c1d489c3032a 0x280446482c10342) (w 0xcec6968a05068e 0x94c20f841b082e 0xc5460583169193 0x232417382c31387)) (q (w 0x2b543b18aa912f2 0x94c12c87870f16 0x1b0c3128a090ba6 0x105c20d841f0f42) (w 0x1e2e1cf894303d2 0x17c43e82c11401 0x25e418981231a3a 0x8e41188207041e))) (q (q (w 0x94c15081e90f16 0x1e844a1839f0bea 0x1e2e20b841b083e 0x2f9468e80a513c1) (w 0x107c3d085b31906 0x1e2a43ec4170836 0x250c43e895f0d5a 0x144112478b873e)) (q (w 0x48c13e831309a2 0xc7c452897909d6 0x1b0c4a18259064a 0x178c16889ec80a3) (w 0x1b5c64389790247 0x1b0c3c5805112be 0x106c20b82590f42 0x250c2e98253083e))))) (q (q (q (q (w 0x48a028c39f0b66 0x26c460841238d8a 0x9f64a18323114a 0x1f04183871b185d) (w 0x8dc3c28a2915ea 0x1acc2fa810d00be 0x26c445244d1841e 0x68460884d509a2)) (q (w 0x25e413e8a010582 0x105c12c82a10246 0x174c129841f0836 0x1894504839f1286) (w 0x1d8c6a7405180a2 0x68655482308247 0x350c4bc820f063e 0x1444af86ad03d2))) (q (q (w 0x250c1cf85f50542 0x14665b86251412 0x27da129c1cd0b51 0x1cb2028c0511922) (w 0x4343e042598d8e 0xe7e08684bc84fb 0x12fa20bc74510c9 0x84434441b8222)) (q (w 0x13e02783ee883f 0x134613382690b7d 0x83c0f486ad0341 0x1ce403041a18bea) (w 0x1b2c1cc821e80c3 0x1c6e34b82f28c4b 0x164628d84d70b21 0x1c0e59f8703185d)))) (q (q (q (w 0x187c31086711401 0xf14592405180a2 0x14603f80508c3f 0x219a03fc5510b19) (w 0x1ce652086219486 0x1e2e0f486ad05cd 0xb9a1cfc551073d 0x1cf441342c7858e)) (q (w 0x7ac1e285c08f43 0x209e2ae840e83d7 0x21963c9820d0e7d 0x219e080810b0e89) (w 0x2db243ec5211729 0x11fc33948a58906 0x23262a58ab68ce7 0x17724a1c1170e7d))) (q (q (w 0x1cfa4afc2870512 0x42c0a0497981a6 0x15cc4c649b180ae 0x27b608b8744931b) (w 0x219c3a283df0981 0xf0c218849c93ef 0x2e7c30c87228863 0x85a500c20f0bd6)) (q (w 0x85e11a82390502 0x8d2502c8671305 0x42c02b84c10082 0x1c7636e871c9413) (w 0x2c960d881c511c9 0x2cc25b6c01f0909 0x13040a0844b003e 0x128c2158c750a06))))))) (q (q (q (q (q (q (w 0xb3a5cac4830942 0xd7c60342cf8e86 0x11c42d843e987d2 0x18c430186769817) (w 0x121401382349823 0xeba5b6cb6d041e 0xcb441b4c8386ba 0x22a41b388aa865b)) (q (w 0xe1c18b4367911e 0xe0c0ed825c990f 0x14418b831906fa 0x321600d8c849923) (w 0x328630e861b106d 0x18ba657c2a30f25 0x7a442382e504d2 0xb140f181f29963))) (q (q (w 0x26344734cb783d2 0x26364b989db13e6 0xc72643c6cb190d 0xd8c45b431d8d96) (w 0x1b2c1c38ba299ef 0x148c28a87d69a0b 0xc761c3831c9a5b 0x230a657c2a5195d)) (q (w 0x22ea6a1c9db0a7a 0x8d26a3c9a90a7a 0x1e4c657828100c2 0xb1a140c2df0e7e) (w 0xa0411842c7867e 0x1212140c2df0416 0x353625084a30856 0x20da6aec3630751)))) (q (q (q (w 0x2582198c3090662 0x25ea457c8b5115e 0x358e1ae8d6197d2 0x283c4b28c7712fd) (w 0x1b2c1c382109acb 0xc526b4c9731acf 0xb926b5c1dd03b6 0xa0a6bbc1e30686)) (q (w 0xc34185820f0e32 0x1b2c1c3872e8507 0x178610785e09b07 0x36164b28d671295) (w 0x312a38cc719106d 0xb3438c8c4b8222 0x7fe31d81fe8e33 0x97250dc0511435))) (q (q (w 0x14457d425d80a2 0x29660288a5895f7 0x2102565c0511595 0x1445b0484180a2) (w 0x2d9e0288b6696c3 0xd4a1abc05106ad 0x144594435380a2 0x1fce02887f29653)) (q (w 0x2f820fec05103f9 0x1446044be180a2 0x1ebe02887ae9813 0x2b4a610c0511841) (w 0x1441c84ad380a2 0x2ff60288bfc8723 0x4ba12dc05104b5 0x144058412f80a2))))) (q (q (q (q (w 0x2cae0288b2a8163 0x2f6a1c9c0510725 0x1440054bdb80a2 0x261e02889868017) (w 0x2f8a148c0510521 0x14451d4be380a2 0xad602882b49477 0x52008c0510021)) (q (w 0x144233401580a2 0x1d5e028875688cf 0x1c92654c0511951 0x1441b2472580a2) (w 0x33be0288cee86cb 0x24a66cc05119b1 0x144084409380a2 0x1c8602887208213))) (q (q (w 0x332a666c0511999 0x1441b64ccb80a2 0x2d260288b4886db 0x33ca66dc05119b5) (w 0x1444b44cf380a2 0x34de0288d3692d3 0x34aa544c0511511 0x14456b4d2b80a2)) (q (w 0x20ae028882a95af 0x20da028c05103a1 0x1f7c65741d18596 0xb7c39f8061045e) (w 0x8be165833080c3 0x742196c2cb0659 0x2c444e141d18dc6 0xcc616886cb070e)))) (q (q (q (w 0x2302371c35b18d1 0x20fa3efc1bf0396 0x1cf41a5483f8016 0x1cf609389868697) (w 0x2c4600580151061 0x4441c4caf9a56 0x232a41cc00b002a 0x6c44314d878362)) (q (w 0x190c33a4d898376 0xd6c0e28aa69b17 0xebc1ac8a1a9b1b 0x286c1d44d8f875a) (w 0xaa415887f31b23 0x6f44564d8f9b1e 0x20fa592cb251182 0x286a41fc0150022))) (q (q (w 0x364e1d483af0562 0x1f7e57680d10fbd 0x29ee0fc8a7b0fe5 0x2d3c46c8cf70f4d) (w 0x2a241d247a7916e 0xb4c0d88aed94b2 0xbe417a88cf03ea 0x365649580b7018e)) (q (w 0xbd456582d31511 0x2b2e1ae812705f2 0x1f3e00580150f9d 0x286c6cbca890759) (w 0x364c1b083511b33 0x2a6e0db8a9a9b37 0x28ec49486ef1ae9 0x2a9c1548be71512)))))) (q (q (q (q (q (w 0x2a225f3c35d1906 0x320e1d783a906fa 0xd440588a89129d 0xe6c68b494f9906) (w 0x320e2d585be8737 0x345e4a580cd1121 0x35d644380cd11ad 0x367644e80cd12ad)) (q (w 0x367e0ee81d905ed 0x2d8c44280d1111d 0x4c00488dc9b43 0xafc308824891bb) (w 0x76c5ec8318857f 0xd3c1af8d989b47 0x41c6a74d939b26 0x36960de88d89b33))) (q (q (w 0x369e4a38d67125d 0xe3e1ca838f04b9 0x8445d1845b0afd 0x36ae0fa8b6e9b53) (w 0x141a5eecbdd1121 0x10c12145078dc2 0x90e00887ce8087 0x4458846e1981e)) (q (w 0x2c461be825c8f9f 0x109c4338445081d 0x4dc0658595189e 0x25ca09bc3b30aa2) (w 0x1240c744278c3e 0x58c57640498322 0x58c52c804882c7 0x6460b181788093)))) (q (q (q (w 0xe9421f82bb0109 0x58c52c819102ee 0x58e6d28970810b 0x2eea0bbc35d1795) (w 0x92a0c8c50f0c4e 0x7e4494860b1512 0x19c08d814c8577 0x1116377825c887f)) (q (w 0xebc158c2b114b1 0x2a24097461f9af2 0x2c42494c36106a2 0x8fc1d24aed8706) (w 0x49c5f3423f85f2 0x494094883c874b 0x7c631581f09623 0x2f605e80cb0e89))) (q (q (w 0x10c25ddc06f0fb9 0x2f2e5108a8d0b56 0x15c62b38571107d 0x2e62627c0b10751) (w 0x12cc46e4b9986c6 0x912259c00f03b6 0x369601588dd840a 0x26d44d98d211175)) (q (w 0x36b623582969a43 0xeaa68ec5671a39 0xaa40fe4daf8212 0x149c1a38c129b63) (w 0x184c5e24c138f12 0x36d627b8a689b67 0x36de46780c71155 0x36e646080c71139))))) (q (q (q (q (w 0x202450c81370975 0x4de35a84831026 0x36ee1688b831921 0xa241a5c2690695) (w 0x2dac38086fd0652 0x36f636f851b142a 0x1fda6dfc61316ad 0x314c3f947f78676)) (q (w 0xb4436282f518a7 0x2d5c30989509b83 0xe3c1a98daa9b87 0x10c0964395872a) (w 0x86418a8395051e 0x10e36282d106a6 0x2c44230855103a5 0x8ec3ee8db3080a))) (q (q (w 0x32041dd8315047a 0x1ad43628129071e 0x86422241d381f6 0x1ff41de83150d46) (w 0x8ee094838f077e 0x10e06e82f10085 0xc54351821916b5 0xe3c40083bf077a)) (q (w 0x2b043ee423d8252 0x3d21c7c49901ea 0x47e0578005023e 0x8ea1cac1f515d9) (w 0x2bb42f1812d03a6 0x7d436282d1096e 0x2bb42f1812c83a7 0x2dbc0fa81d3047a)))) (q (q (q (w 0x1b1416884b70086 0x10e07680dd01c6 0x30b41a9839516dd 0x1b8c1d080430cbe) (w 0x314a021c1690d8a 0x2e041c740ed85a2 0x3704057811f01da 0x1b5a08fc6c50932)) (q (w 0x246cf80f5028e 0x1b1424c811f0026 0x3b46d58c90823f 0x1b1408f831903b6) (w 0xaa021c2d10086 0x2542076c60f0556 0x21446de411f9b6a 0x12843f18ae91492))) (q (q (w 0x306c5ab41478a36 0x10e0218dc283a7 0xafa11dc5ff1695 0x5ac6de423d80f2) (w 0x204c518885d0e02 0x300450c8cd30fe2 0x1b7c24185510a36 0x284c56280848557)) (q (w 0x2e343be408586b6 0x248215fc4830946 0x86c124438f950a 0x4542af89328437) (w 0x1d8c4098b948493 0xe563d887b7151a 0x2f1a1d0c0e30109 0x1a7c17985d105aa)))))))))) (q (q (q (q (q (w 0x1c04313833b05f2 0x17321ddc49916f2 0x972222c6310c0a 0x10e41ea45d19712) (w 0x178e0e58be687ab 0x2cac4c8869f0ba1 0x91e123824b051a 0x25ea2e8c1191061)) (q (w 0x46c52b45ff8c1e 0x183c36d460580ce 0x1a7e16a8bba8cbf 0x13ec4c8c65f1365) (w 0x2a1652c8d7894af 0xe82560c04312d5 0x2b0450b88df035e 0x26ca1d0c0e31b3e))) (q (q (w 0x26dc35f8ac59afe 0x5321d0c3a11623 0x10fe17b843f0d3e 0x26cc60d806715dd) (w 0x10fc06c80e70fba 0x1fdc11f40e7836e 0x6dc03a814d10e2 0x1d4178861e80eb)) (q (w 0x39c0ec81f514b2 0x154415580fb036e 0x22ec4d488df0a3a 0x2c4435e86df142e) (w 0x26d45608a570742 0x1d435389b480eb 0xd7417c40758f7e 0x16a46aa859e81cf)))) (q (q (q (w 0x1c1c2088415086e 0x181446f423f90de 0x26dc4b5841d0fba 0x12843f18a271492) (w 0x1a44358823f0a1e 0x13ec6b6865f0f7a 0xe863558483096e 0x52c1698a89075d)) (q (w 0xd7436b812705e6 0x10441ae871a8823 0x105635f89b68823 0x2a62208c41101cd) (w 0x346220ec91b0c7a 0x22ec46f843f8d7a 0x2c3c28781bf036e 0x1ef424189a902ee))) (q (q (w 0x1d420881d912d6 0xd7454f459f8086 0x237a2cfc0750b3e 0x26a428e843f150a) (w 0xe84241896b1176 0x2dc07180d905e2 0x7dc0fa81d90b3e 0x26ac02180750822)) (q (w 0x7e4578824683ef 0x19c1df8b38848f 0x7e42c1824700de 0x1d424c81f70c12) (w 0x13544c840678f7e 0x19e03384d514d2 0xaaa037c6ab1a01 0x225c4da89a9021a))))) (q (q (q (q (w 0x25ac4d586b50d56 0x7de57b89b680eb 0xbc624c84b709fe 0x76c097407580ea) (w 0x237c15e8359048a 0x25ac4da89b7142e 0x26cc38d86bf0c1e 0x10c03a8ac50086)) (q (w 0x12043fc407580ce 0x2a7c1ad88ba8743 0x22ea1dfc0b7018e 0x1f8c208cbeb1b1a) (w 0x103c4fb82cd106e 0x248463a83dd0ab2 0x10fe36f810d0906 0x10fc3f88a8d0821))) (q (q (w 0xefc57283c3078a 0x26d44db89ad0b56 0x1aac4d9896b112e 0x19c02188b90906) (w 0x1afc358807503c2 0x1d64d58ac50d82 0x1af408682ab03ed 0x25ac44b89b51352)) (q (w 0x1d427f80430d56 0x26ac0338499096e 0x2be41b48bb080eb 0x7de05b80c71176) (w 0xd741d2859d158d 0xda632f8d7f0d22 0xefe1d2859d14ed 0x26421b4c3691365)))) (q (w 0x12641b4841189fe 0x1d603a8067096e 0x173c2e680331b01 0x1b54349869705ee) (w 0x1d4019c60903f2 0xda66da80758932 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1769950938648330244),(3,954862087519273109),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(16,15099961385),(20,56826191981916165036359704),(21,1044931881915957381),(22,574473094970082798742581878982),(23,125355601207437),(25,1031440876323643561),(26,1008923426667438233),(30,7261357684282907819923501408944169),(33,6752269509689304850484),(36,4503160449455488109696731432853639),(37,113260906135695),(39,1035945575865442455),(40,77078356160951919157158050),(48,28318010481237241328344112061686053788956447784964),(49,19948751844240868136501252),(50,62871559003799854343397511),(51,448185376982466583183495962676),(54,62871559003799854209179781),(55,2190757759251544668354817846444052),(56,7969898762884168753285),(58,33234371429223580590806278381008232500),(61,905316444572688532),(63,871548477969045276132096270416),(64,1148521270884958367),(66,54710129066729995219738772),(69,38365811920806453636391324482660539411576364630033),(71,14462598659849064669190),(73,99516675252369),(74,8892371093253319286929),(77,37056632180424777868648959363538632844),(82,68915449876284992429301785),(86,841834288957424684238159142931),(88,139100905914530),(89,963870386419859607),(94,15089819494548301324294),(97,693273020434023943173495128069),(106,163423802254450952530827460612),(109,1112506219103461523),(114,9335025395928627650713),(115,139100368961684),(116,9113664467040757555333),(117,7969952809929397239961),(118,1085463728806477957),(120,711654512695975969),(123,1144037465621446814),(124,1071984270166769830),(127,1067478469435760772),(132,132503634845858),(143,123707139104820),(145,1062179152141161841785389129750),(147,12617949347),(149,118209782390943),(151,1013406684725657759),(152,132501352480792),(155,583945811860391454229127441630674815229973),(163,95792573367321575150616674734038973632536026231832596),(167,15089819494550180372486),(177,819743649310359582),(183,15637839924),(187,139102986346644),(189,8744747577974843482260),(197,109963309727760),(200,322624406117450257745026127261752365449236),(208,314467903544836201234215338025),(218,1013430876934627488),(232,1022576255735541137062188507191),(233,1499305),(234,1080994217999302833),(235,140203907670242),(245,881448370657337264749968433157),(248,722994765896370137923831767044),(249,231981141728482844655400983932343267865469223761395716),(251,76472860026277901579264021),(254,103915527094429),(255,76473302878739515617616004),(256,1026915284316102788),(257,2924825),(258,1026919682631049348),(261,2150190453584585897409895756611588),(264,1148557009710989502),(266,252559716987521837668862312452),(267,49187399129987718734583325122975825926),(269,8560081979954259099783),(270,8892344075503711551645),(271,9408965512753745215647),(272,140203236188335),(273,819750800968704134),(274,1035923583082487942),(275,1035927981531652230),(279,68627683121562325692540198312999313446),(281,19275672138467955724088101795205906440),(285,1892521),(286,1085478022457639057),(287,42208120934843366441908876507011006617),(289,981897982156013608),(291,9335097462316812542088),(292,21270224090758766578102329865843171359),(294,38085074311364760144543774),(296,1026924081684324520),(297,1013430876934635665),(299,1135011022027219100),(300,1148555359906750654),(301,103364965949585),(302,102266259734690),(305,487333532955966191557898434356806246760452),(309,126034501461787381667758092),(314,954862632442249232),(318,1022566885453503851782761398297),(320,27038962371691805735869221986840817531787568791556),(321,309080561971983734319200942585819923892931820198895638),(322,762606126775057607192802918405),(328,846777346132541585),(331,1144045712428351662),(339,3910970979345934680080),(341,1427420576919936763504396002474807918214938646),(344,860284846949548191),(345,9335137996364538290345),(346,102266460979345),(349,8449514108801221148808),(351,19275591006353660522434914276937506836),(355,93091900318794869966807076),(359,163425616602537183589726994436),(367,548888),(368,314474552489409757186391203893),(370,11363464596172608667668),(375,16576921686),(376,8265042148518693363797),(383,7969714103204348756103),(387,11437260579666835849238),(391,6715326459403781218327),(393,104465886920854),(397,1107989974220185750),(398,1148518522240155798),(406,1022574140041488761575499587639),(407,262462330902642123870004674578),(408,9408875406123628560544),(409,8302007728900270194847),(416,114852675792886372512522269),(421,32947139568993738032529436),(425,851279847053607069),(427,1139514621251829917),(434,5172623588276476202631780512293021),(435,684616420914790424),(436,37388208916051442693630675444384309300),(437,21270224100671354205007912149505785888),(438,1148557005482639520),(445,103365905481791),(453,140199545135264),(455,160630559239959010684460686724348699263001),(456,1148522920622260386),(457,77078097798411661318832287),(458,28409253977494771330067935834976720441966164361236),(459,9335137994716076212392),(461,1148550411030225055),(462,1908965),(463,846789373845037587407613386777),(464,103668635911126749116792840),(466,9335065914579432579232),(475,224307217989731),(476,887298196832829572),(477,2329564596795190984183614687227992633336924866381116751892),(478,950348591616016516),(479,77078356066363132708561065),(483,1459212463857246212),(484,1459221259950268420),(487,7969952822025367494789),(490,995412079304810628),(491,1026932878649892996),(492,1026937276964839556),(496,1468220762757849094),(497,1468229558850871302),(500,631423777865780787002555490461),(501,963883583378350214),(502,1035941177416278150),(503,1035945575865442438),(504,70126147164367077395456164),(515,140204712960173),(516,72846340934460285912645768),(517,184724061036560),(518,140200350507184),(519,15053020595190753755202),(520,8265105231903792111768),(521,1144031963700273247),(522,16577527934),(523,30830486412040401280090116),(525,846786653651262990050518294547),(526,9408979020254293754028),(527,15100870713),(528,119860593524899),(531,1152631522920640703912739946170170990853827893286704248870499021692934),(536,59157542118927522824365464420080042061),(537,8302025743848334467232),(546,9335137994716478775460),(548,108203214755541699263078479),(552,72846562326915467196104877),(556,1144045712428294318),(558,1035950524204638342),(563,626470506219228777598032273553),(567,269902968788186869195566759980),(578,30225949706249592599789572),(582,344407298485793898796376122307242885414932),(583,1031442526463664276),(585,7969952817076222886035),(586,1139531116677685405),(587,103366241173525),(591,12544200349672429617172),(594,103065206253218178899132484),(595,140199545004185),(598,125359158239381),(601,100616253915166),(606,12617996333166656798742),(609,29319661174406345270697992),(610,2535603289261842429467073706270749),(611,131953543340048),(612,135256104828968),(614,1148555360443572383),(615,9261373532570816012438),(616,107598678058756990325727277),(623,103367511535625029246705686),(630,8449622216635707965641),(633,1031441426146336915),(636,8892344074403931488409),(640,132506789003318),(641,102762974739760578751537172),(642,2596457943596933294784660747231252),(643,126035128804232467466305562),(645,1026920231513915408),(646,108202698242201285109932073),(649,2596457949944125916191783693582358),(675,93696436884972440863948831),(688,2555846082366163931527589801771038),(696,8302039248048468779060),(698,6896306496650638555758106291478548),(700,74357830281905344559374511),(704,17114734821),(712,871548477895258300936702566432),(713,21270224108092647469477738754936668191),(720,68010268698602297154412704),(726,1531272257522393141),(728,131956026753228),(730,174245675893527156626787761595267876036632),(732,4237604393010014409053639395205983208064327762),(734,9335065929974743187652),(737,21270183535851542254262790756862754836),(740,46524764912514075635050019950212218886),(744,55011991546214832195797046),(752,886400735498763035595321565225),(753,9335065910730336518297),(754,130857454854370),(757,13208364209366676987945),(758,127008962560166),(759,14020097521897922011165),(767,128105319833654),(783,6936736969122997592217),(784,63643727174469558561684245861741551638),(785,15369691337),(786,1148555359033942175),(790,1639370194458083372),(791,1639378441399271468),(795,841837009926003066741935742996),(798,1080994217999302828),(799,1135039063399170237),(800,1135037413527748780),(804,1648378493358686254),(805,1648386740299874350),(813,1144046262788341934),(814,1080995317645164718),(815,16175005865),(818,8892407134143825543328),(823,15369773257),(825,8892402629996791070865),(831,2596462899286431431994423353262112),(839,129359564235807841105625138),(848,262474119257666047147430658054),(871,1049455823313764505),(880,5132006768635978128671527161561128),(881,100617461932180),(884,767558491468895913001336774678),(890,15571017941),(892,76775681939149551442460846),(897,19608344260406572546786495825784938534),(908,4605525854735443687072302089335079348677828627),(909,135802303979684),(910,115461676615252667590885470),(911,4259616578595181719768782855975565464460279852),(912,1148550408278655136),(913,262470492037476332790507159556),(914,9408947495606255190178),(916,77077913358019462908272821),(920,140203706269886),(921,8486322015906839584791),(924,521333856346968486605893632832625179025430),(925,93696436745360301518741529),(926,9335079425378314682528),(927,1787965337157812228),(928,139101979844796),(929,1823994134176776196),(930,1842008532686258180),(931,126035128849273411341033549),(932,126034796753829742013726740),(933,954875284611965093),(934,765085634516693075998571724820),(935,3547445),(936,124825944559043676800860182),(937,15570288694),(938,15638102100),(939,9408947495607328972962),(940,846786653540582525608260788249),(943,21270000932261458332952081026183856148),(945,3514649),(946,3547417),(948,128105319268406),(949,10737934397),(950,3514653),(951,3547421),(954,3514655),(955,3547423),(958,693272719272588296476533399572),(959,3252517),(961,262463237744553761983627837444),(964,102763306749625409194074141),(965,93091014622876103306788905),(966,3547433),(967,1769972931565568044),(968,9408924967160140701858),(969,1783483730447679532),(970,14352044320389790793794),(971,1819512527466643500),(972,1842030525603495980),(973,14499618272979467206722),(974,32039854998555396720312336),(975,14794766178158820032578),(976,1643872141999194156),(978,2531609),(979,9334872225702071222300),(982,1026930671908069381),(983,1085470875162247327),(985,3481959),(988,3547447),(989,3252537),(990,16510623897),(991,13490266265),(992,1022566885453503851782761398294),(993,76473450466229846103720136),(995,3252551),(996,16174735529),(998,762606126775057607192803090452),(999,981897982156128310),(1001,124826092304153396034289690),(1002,126035018231867610875183154),(1003,14610298737421724516418),(1004,127243944051482240049889330),(1005,130568490055422470280331314),(1006,109960961769604),(1007,6641553030194527903765),(1010,103915996545052),(1011,314474552673922235021151223861),(1013,12617900199),(1015,135255501119641),(1017,103915996954786),(1021,981901280825409620),(1022,1134987379439861884),(1023,254429624301692745535431551915748568815979434134781956),(1024,1143994578694602878),(1027,103366241173637),(1028,3514721),(1029,131951194325124),(1031,8154415732221512163463),(1033,3514711),(1034,2596457945713033153018368516300877),(1035,3481957),(1038,7969898751339095335045),(1040,3449191),(1041,108505446165401113207676950),(1043,1010197459362780703868869771330),(1045,631425591254555267487008948396),(1048,819735405523927094),(1050,16175128792),(1051,124826092412252981700476978),(1052,1035947774888738918),(1053,684627416702812184),(1054,1008886589873487968),(1055,981897982156111924),(1056,1040435979809554582),(1057,38386973832974677473402909),(1058,9335137989218249908424),(1059,7221300422609028972431230869250068),(1061,69290715366361634087091191132642312261),(1062,8412530547011919970441),(1066,106692426519498125118128222),(1067,103669742742809814099181590),(1074,17613609726801645310645872814238875652),(1075,15089828501747556081668),(1076,11274756136),(1079,9335178533160573698252),(1084,77078245480486929828659406),(1086,871548477895258300936769216537),(1092,9335065929974206136480),(1097,17114734823),(1098,3969690553638714945877731433676775144420655140),(1106,8458081755156237015113465927999565),(1111,9335178527110037143580),(1116,1491011),(1124,17614238573116594006839822205619388460),(1128,139104395829405),(1133,2596462901099820161414716639649817),(1134,574473093641755076055350427780),(1145,11812470845),(1147,1148550408748392593),(1149,140203907670238),(1151,9371765743541136334889),(1152,389300641935207681905832873525591345864708),(1153,140204511707326),(1155,140204511576254),(1157,15503794329),(1159,139102985756733),(1161,84628054247701536751951879),(1163,38388006895680449608409117),(1165,140204712763580),(1167,3189150858733424164177580376726053472253952017),(1168,103366404595866019574505497),(1170,84628017489329076144701465),(1172,9335065915128383029407),(1176,1035953272983052388),(1177,174245675751510671390591056290328212856854),(1185,119989097627488584571437060),(1190,21104030021517404974869058380454166548),(1191,1139511322381402272),(1199,108203214755541699262930991),(1203,871548476862218111512295497753),(1204,1139534413065109649),(1212,119989023840511190087385094),(1217,123314344747336099095494722),(1219,9335079421529151520928),(1221,2109620692288900960889202582781972),(1222,76472970373431441928667166),(1223,262468981064678267941168398340),(1224,14497153193),(1225,103367843513969610435764303),(1226,1866199586675050582155596822396948),(1227,1866199586675050582155596822380552),(1229,108207678930658481849278502),(1231,1080994217999442085),(1233,9335165022361691324597),(1240,693273021577830168731614085127),(1249,74357424264358147099312296),(1257,28317776302989068642133190450579977017154502541316),(1264,1008926177124515936),(1270,123615875086332472095555588),(1275,556758779173054506858215528194726961496068),(1280,2194765594839553207262495396354352888779693438820270784516),(1282,17614238568164834107961725334996574212),(1284,3813830342879393474673381435535112461053272071),(1288,103366958043227526810714191),(1289,846776247090651269),(1290,115457138711705835902058558),(1291,316951038063912497879529742367),(1292,103367511432038939215175702),(1293,140200551743650),(1294,174245675710953281637096638110207630901268),(1295,2150128559605231334346751075393563),(1296,3416421),(1297,11363577188362450542617),(1298,99517748977812),(1299,3383639),(1300,3383607),(1301,1785005566613209172068741805162504),(1302,2393542236369772647757286555721750),(1303,14093884498192760234015),(1304,3416445),(1305,106692426510490925729022012),(1306,21270183535851542844599138460688384080),(1307,21270183535851542844599138460688384032),(1308,2596457951153199336783898911285280),(1309,9335043396581027332258),(1310,2810137),(1311,84931392682915844300881942),(1312,849265557261894903890207760406),(1313,12617996333166656643094),(1314,93694961032856553415680031),(1315,140204713017564),(1316,3383679),(1317,21270224108100204141402147512174231612),(1318,2596462903820604222816333502840863),(1319,1080963976730959895),(1320,762606125262424593148619759641),(1321,1067452076055625780),(1322,139104396026076),(1323,123708481282201),(1324,105014904504479),(1325,115461676610744119624187966),(1326,119309091897396),(1327,14563876948),(1328,14563311640),(1329,14563876960),(1330,14563409944),(1331,140204712886460),(1332,14497161385),(1333,810732052009091112),(1334,70126147164355531113824388),(1335,1062968271932735612),(1336,15287257897701094429302128057864323084),(1337,1769598),(1338,88520954478622),(1339,140204712886453),(1340,3166850113202627131669033295454382120826470417),(1341,70126146997714097825661088),(1342,135255434207433),(1343,15503917257),(1344,3121461),(1345,117110270763165),(1347,995395035263697053),(1348,102266461036706),(1349,118757859328030),(1350,3416405),(1351,2892117),(1352,128103306002456),(1353,3449173),(1354,7748727258272121498166378772488214),(1355,7969898751338826875015),(1356,140204713017532),(1357,88520953937948),(1358,16175005897),(1359,135802303979668),(1360,107598235332395619655786537),(1361,119309092462644),(1362,954868135906754644),(1363,132503768998048),(1364,6024190124117173855499940625031209),(1365,626470203840285489743847989396),(1366,1080950780511117399),(1367,2576128490155799620174094440783916),(1368,1139543212245614780),(1369,1031427680909017257),(1370,1080948033208352820),(1371,262470492037476332793191841836),(1372,1761481),(1373,14497153110),(1374,1769655),(1375,103366241001619),(1377,132503903371433),(1379,139104999932085),(1380,139104998891581),(1381,1148557005348479124),(1382,139102516584605),(1383,1761493),(1384,19608019637851744244579809760379093014),(1385,105015844151461),(1386,3416373),(1387,981897982156251301),(1388,84931429423264009921380372),(1389,19608019702233996569353263451172159508),(1390,103065206019002957306298388),(1391,1785062519713513823478733091405844),(1392,14563876950),(1393,15638257864),(1394,19275915559573569796066474858350149652),(1395,855784546259771542),(1396,3514709),(1397,2089192),(1398,105015642783906),(1399,1085495064887853192),(1401,1139548159779242141),(1402,3383655),(1403,2089176),(1404,1139548159779184797),(1405,8302007725051375820960),(1406,1044934630963486856),(1407,1148550408412930208),(1408,63477573699765219608126880083576602646),(1409,21270224100671354684636769964616515616),(1410,8892402610751847866504),(1411,1085478022457639048),(1412,139100033360025),(1413,15503990937),(1414,900803498021822473),(1415,1139510222399996052),(1417,8560320698775009566884),(1418,135255501217993),(1419,93091568128783305247465492),(1420,3449175),(1421,140200014921894),(1422,1148557009711120606),(1423,3449143),(1424,314474552489270129103993036825),(1425,2596462902913098066241086680350758),(1426,88517128732700),(1427,2596457942085776020266373943107604),(1428,76171182117838041390874820),(1429,1139514621721690274),(1430,21270183535851542438748247541600976928),(1431,93091568025198314727579684),(1432,262473514794756239832709087236),(1433,135255501316309),(1434,1139506924200648861),(1435,103367843486943064869191750),(1437,93696104730989123407880230),(1438,2810167),(1439,732891939054749636707565772838),(1440,9335079442970970595496),(1441,102762273731957281459183645),(1442,314474552489270129104798400543),(1443,93093376058319117262143508),(1444,1085468126383177885),(1445,1900775),(1446,103065648925530853865095200),(1447,105011816611870),(1448,21270183535851542438757256940415844384),(1449,1085498367650955437),(1450,2596462895357238023783994054197280),(1451,1900727),(1452,11474298200596664598550),(1454,103669742715787666243502102),(1455,232759326963731764562383650841),(1456,96767896182941),(1457,810733700538114069),(1458,93696104726487173115076646),(1459,76171219038349435975631020),(1460,693273020434064477219409018897),(1461,115457138711705835902189662),(1462,3300651863963010210226986475856163430744604678),(1464,11363577185613537116185),(1465,316950432235930101266975703069),(1466,14647012062339038109700),(1467,15637856310),(1468,2596457951153457568679633971986452),(1469,1020101282609553472421054029844),(1470,15571099801),(1471,900805693085523989),(1472,103366375415941),(1473,99517749108884),(1474,93090424309049696622772249),(1475,314463369482712331315556114457),(1477,3481897),(1479,84931318868916302095351828),(1480,89765988985562362099712008),(1481,215427259092119380839597547540),(1482,2096708343687157076980366556645598685327418915267044098068),(1483,1785067471473744751977227037753366),(1484,1139511321777397917),(1485,19275672138467955724196192034754838548),(1486,314470321470415540720478142508),(1487,93696104843579114092019731),(1488,462803294968600701273900144005811613515780),(1489,1148557009711120574),(1490,12618144956902162473030),(1491,693273020434118520414937350149),(1492,1148557009375371469),(1493,16107905237),(1494,9371909852130196578344),(1495,17114661080),(1497,314474552895283167754157989920),(1498,15570903193),(1499,309521885785468468857410125844),(1500,2548009),(1502,972863841443692692),(1503,3099395315889445421062),(1504,7896161325634938413108),(1505,93998262389909286474366996),(1506,135255501316297),(1508,69823731201487537983512728),(1509,8458052038247732569181269674049613),(1510,128106595008566),(1511,21103725755664602793293956060455157782),(1512,128106594992180),(1513,118760746156084),(1514,140203303542985),(1515,130304745775264),(1516,963859941059395735),(1517,855783445875654801),(1518,6715317487940734992405),(1519,1139536614303170741),(1520,9408979014203825471648),(1521,1148521269945434257),(1522,1843415),(1524,1139548160853319868),(1525,102763306749625409193877524),(1526,8265145769249180598430),(1527,21103969179244283185913056284169977878),(1528,16510623957),(1529,135801900679222),(1530,1974503),(1531,15570042904),(1532,963857191877664901),(1533,123709622239286),(1534,1085470876571549856),(1535,9076811514592278274246),(1536,2393611563733162676467502080507924),(1537,900799093062967305),(1538,128106594762776),(1539,77078097884006443725979810),(1540,824255499704991901),(1541,8855450585157538005193),(1542,1035945576267300947),(1543,9335065929974206242976),(1544,9335137994715271078064),(1545,2535603292888878097688151082835997),(1546,72846377823445384332738712),(1547,1148553160883462334),(1548,8707894637619112747177),(1549,1908905),(1550,8412679160296561352741),(1551,9408911461862038323366),(1552,1085468127658262688),(1553,132503299268768),(1554,15100993689),(1555,100617059303574),(1556,1108016912255041711),(1557,1148557005482770607),(1559,108203214782563847118823462),(1560,963870386419851397),(1561,21270224085809726688531402263026204692),(1562,132505648136244),(1563,140200014946454),(1564,9335165015761937146024),(1565,15638241480),(1566,1892552),(1567,9297978755151536250903),(1568,16175079625),(1569,15100969012),(1570,99517748977817),(1571,15503990985),(1572,21270000932260551491008913864999043092),(1573,93696104843582412694151187),(1574,1107986125593763990),(1575,1139515171007643808),(1576,140204712845471),(1578,157906306158329487247986210662206088093716),(1579,693273020434127527614594883592),(1580,1035913682980986908),(1581,102762421323925919113617413),(1582,767558489734897463723628347399),(1583,16576921702),(1584,88521222373392),(1585,1906764406487444022121956890583060),(1586,1639378441399271473),(1587,1906764406487444022121956890615833),(1588,103366375415956),(1589,9335047910074916995096),(1590,767558489734897463724165423142),(1591,8892186430821498159128),(1592,60754758119759446761586712),(1593,9408924972660920287408),(1594,103367511432038389324652566),(1595,139100503318676),(1596,107598678076773038438522948),(1597,887308094182588581),(1598,72846340826363998915141768),(1599,68915449876284992362192921),(1601,107598678076773038438522916),(1602,89464347826474012186419205),(1603,140200014921878),(1604,100067436838928),(1605,139649856028688),(1606,115457138711701987074228283),(1607,767558489734897463723427094553),(1608,1107986125593870486),(1609,1085471976418697361),(1610,11437373172956055117849),(1611,140204712902846),(1612,106393626023868793803636768),(1613,2542568099300901199494519804879232591740412044),(1614,2576083914037667158376979762454536),(1615,16174981321),(1616,15237542093418975084594),(1617,1139543212245352635),(1618,8412562074958963245224),(1619,84930876002919152781393928),(1620,76473782548131927001776290),(1621,21270224108098389977810386484313161760),(1622,2576175539736011340464119670374431),(1623,557138911847256997492134690870),(1624,495510283129988030049272807306374804742164),(1625,2941239),(1626,119688342092277903713206338),(1627,28318010464897041616727438137292993056726893772804),(1628,1004420927826411550),(1629,128452205509045803070816264),(1630,93996048654502607250948104),(1631,17281748935912820717348933904443293704),(1632,104465886920727),(1633,8302034751047723458720),(1634,8302007724501753921695),(1635,11275075624),(1636,1139548160853319900),(1637,1139543209158131872),(1638,1148550411634221218),(1639,2576153250166027710283027342082068),(1640,135255501234377),(1641,21270041497080665636292930020198055958),(1642,37222603058978762911321896711393214600),(1643,110512194134056),(1644,9408979023553701068962),(1645,7010609527005029589137),(1646,972865490711117959),(1647,767558491468922935149192454185),(1648,8412530547011919970436),(1649,1148550407741759641),(1650,19608465930102068645621777045735596052),(1651,16510755045),(1652,115457138711705834291388478),(1653,9408830369026970452008),(1654,103366958029716727928627222),(1655,9408979023553700995234),(1656,119308286689320),(1657,89071113445521),(1658,140204712829085),(1659,1139514621787815964),(1660,21103888044648668034536139977004335124),(1661,1892581),(1662,1085497817962102972),(1663,130304880115885),(1665,8892344075504450085024),(1666,140204713033911),(1667,990910679573217413),(1668,314474552489265612859512143894),(1669,21270224108098994920349051613742800928),(1670,93694038668630719277031449),(1671,693273020434118520415205924886),(1672,11437508280944943357974),(1673,767553956484439344097144332313),(1674,103065206037019005284663316),(1675,6715425574331791884309),(1677,1148555360108077278),(1678,68010305529033449633153048),(1679,139104060407965),(1680,900812844475318300),(1681,139104999932061),(1682,1031427680908943508),(1683,8449581680390569533588),(1684,1148550410023714975),(1685,1013429776953188487),(1686,119688268305299409180672066),(1687,20273120547284908781218140492195577876),(1688,93696437024583479422345241),(1689,16510525593),(1690,1022566885453503855081363529753),(1691,9335178522162974015650),(1692,15571026135),(1693,1032478869355459468289500438581),(1694,15571099863),(1695,1013431976714764445),(1696,8302034753247350349981),(1697,9335079443514820132892),(1698,9408965509455546138830),(1699,1139532215182163996),(1700,8892402627796626907281),(1701,8117382631936224346260),(1702,462803294846874055095127070720216266752004),(1703,693273020434118519865450110998),(1704,19275591001400993670946697155134767124),(1705,93998484012079937745469490),(1707,16510755017),(1708,940873120095352198416700973101),(1709,1468229559052197894),(1710,139100972908701),(1711,8560320698774741164228),(1712,9335178527110575079478),(1713,9335178527110172418102),(1714,9371612591466857545780),(1715,140204712902839),(1716,9408979013656820613174),(1717,135252682399907),(1718,17114603673),(1719,124829818654540477128917014),(1720,693273020434064477219409002513),(1721,76473782543651418662207660),(1722,6641539518845151330325),(1723,93089354384378223936118804),(1725,1148557009174192318),(1726,1148557009375518910),(1727,16510754985),(1729,140204511576247),(1730,9335052399378812026932),(1731,131952201162780),(1732,88521356574736),(1733,1085495067505197167),(1734,1085491217402503325),(1735,1148517422124515488),(1736,1148521270616539296),(1737,1148510824584970397),(1738,5152197559492424643866463570173973),(1739,855786195124502688),(1740,693273021577830175329086578713),(1741,1148557004543115424),(1742,8264952076524132671509),(1743,12148039828),(1744,810733705034899477),(1745,74356833937019841216233624),(1746,70126110063690805182537894),(1747,9408839369076446249000),(1748,631425893670441575936614187166),(1750,76775681952659249403863214),(1751,8892186430823780860064),(1752,851277647694807197),(1753,135255031357609),(1754,15101141161),(1755,9371648634557662142485),(1756,8264843990133075779605),(1757,1107986125795016852),(1759,13490380969)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1399935,get4 s1399935 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1399935 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d9c33a83fd15f9 0x190c45382bd14d2 0x227c03a86130b6a 0x19c44e88a90a36) (w 0x2bac455443f86d2 0x1d4309843f0903 0x65450e443f80ce 0x31bc553850f06de)) (q (w 0x2a7c4d1870b016e 0x15441ae86d50d22 0x227c35586130452 0x19c44e843f0902) (w 0x10fe1b480750c26 0x2dc5ee835b153d 0xa2419788368b07 0x1f8c080862b1a16))) (q (q (w 0x30045bc81a511b6 0x16ac2c181470942 0x154436a823b12ea 0x25c4353851b0dbe) (w 0x1ad4241897d12e6 0xb4c0fa825c828f 0xd4c197c2f505f2 0x36e4592808486a7)) (q (w 0x239448880b7018e 0x744557871e8b07 0x156431586291492 0x30045bc87e30aba) (w 0x23042d5852717d6 0xaf411d8b6113ba 0x1a9c48886b50906 0x278c50b88e50dbe)))) (q (q (q (w 0x27944ed8a170b06 0x1a9c15541d1821a 0x1ac10d42ab8d6a 0xd4c16a82a90ffa) (w 0x1f9446682f51426 0x86e05b80c71b3e 0x2d9c103899b13f5 0x184c15e8b070476)) (q (w 0x2bf450582a993e2 0x284c55f87fd00d6 0x300428e87e5119a 0xaac4f886ab0436) (w 0x154463a87f50f66 0x1ad40a3810d03a2 0x184c03380431172 0x51e21f836900ea))) (q (q (w 0x184c0e8caeb13cd 0x51c309875286a7 0x146c5cd458380ea 0x67c669459f8d4e) (w 0x365420988f10b6b 0x120c25b88cf06b6 0x146c5758605818e 0x86c08686bd0c26)) (q (w 0x317c36a469f8c26 0x2bf4024471f8c26 0x284c55f880100d6 0x126495835b0362) (w 0x2b94037801d03e1 0x10143eb83c10efe 0x165c0298461102a 0x12446781a50466))))) (q (q (q (q (w 0x27cc209871f0b56 0x15243098229096e 0x434600854b0a9e 0xf6c54688050d7a) (w 0x12843f18a271242 0xda41a9869f0a36 0x10c45c8075028e 0x120c2c1843f0d4e)) (q (w 0x7603a861315d6 0x51c00e8aeb141d 0x64200ec0750c26 0x1c2456381e1016e) (w 0x1a4438d8a9f0b56 0x8ec36a835d13ba 0x1b52024c9db0d56 0x184c05b835d153e))) (q (q (w 0x6541b78c3280df 0xaf4553850f074e 0x1b5434889a30e16 0x51e4b986ab06ba) (w 0x64656386910da9 0x153e30981f18a1e 0x1aac0d4850b11cd 0x120c2508cd312ce)) (q (w 0x289c40187f1151a 0x51c086854f18ea 0x184c35a855100de 0x104c52c83a680df) (w 0x181460082bd03ea 0x1b5428789a30e36 0x1af4086835d0322 0x27cc4bf892b0d56)))) (q (q (q (w 0x74575804900de 0x120c25b8369087e 0x7603a86130086 0x173c2e683cb0c7d) (w 0x36cc62086930e36 0x1b52037c1f90c26 0x7e417b86970c26 0xda603c8880828f)) (q (w 0x1b7c42880dd0775 0x1cc4558ae91076 0xaec57584a100d6 0x22a444e86a70a36) (w 0x1bc0fc86131116 0x8ca1ddc147016e 0x37446085270346 0x1cc03c883d10ee))) (q (q (w 0x43415d805300d6 0x27944b889110d4e 0x1ff206ec0b70906 0xaec5098abf00d6) (w 0x147449387e5119a 0x6a42c8443f8a36 0x2a344368551100a 0x2bac250807912fe)) (q (w 0x23f44be86a70576 0x10fc05b86130906 0x142e037814701ba 0x334c15d81a906d1) (w 0x120c1558551124e 0x220a1b4c10d0d7a 0x14c03c82330352 0x283c49586a70576)))))) (q (q (q (q (q (w 0x4341b48aeb0a9f 0xeec06e843f0a16 0x120c0378147016e 0x1d430980670086) (w 0xd74014406f803a 0xd74179402983f2 0x7e441e836985aa 0x10fe1b488308777)) (q (w 0xd744318abf002d 0x200200bc1a50352 0x5c669855106d2 0x7c421f86bd021a) (w 0x1e46da80290776 0x91c575806b00e6 0x184c00e81f900de 0x19c021848300ea))) (q (q (w 0x22746da8896802f 0x19c00b84d909ae 0x127200ec951002f 0x2a8c5344029894a) (w 0x72033c01d002e 0xe34483406f9b6a 0x16d203ac8d700e7 0x2bac4b241f18aa6)) (q (w 0x43403789570556 0x743098067111e 0x10c00b894b12c6 0x5c033888e848f) (w 0x172c0fd83d480cf 0x29546738693088a 0x16cc37b896114a6 0xd8c45a41fb8c12)))) (q (q (q (w 0xaae287851d0e16 0x36840d48cf310d5 0x7c46678cd311ae 0x120c6bf86910556) (w 0x1544355813511f2 0x25944b0810d0d7a 0x256400e861315d6 0x19c0378957048e)) (q (w 0x7602180171296 0x22bc28781a519a5 0x1b54348896114aa 0x182457589650aa2) (w 0x255c033810d003a 0x1af4241824700de 0x7602180171296 0x7426a865f12c1))) (q (q (w 0xa7469b4017802e 0x10e29e8d40803b 0x19e083855f199d 0x1be4b88db512d5) (w 0x17fc3a9424783a6 0x41c60043698e6a 0x224452c86ab11b2 0x2dc0a581f512e6)) (q (w 0x2a7c38d850f17d2 0x2a9c0c883a70d22 0x183c15e865f1afe 0x23f426b855112f6) (w 0xd7411d89750d72 0x13fa1ddc36912fa 0x2bdc6c78acb0296 0xeec3a9897f0c26))))) (q (q (q (q (w 0x74c47e836912fa 0x12dc24c82470b0e 0x2343914369802e 0x61402c805502b6) (w 0x1d943bb813d0306 0x333c3fc85170a4a 0x1af41bc855f1432 0x43426c82fb1172)) (q (w 0x278c6b68a0c80ab 0x279c6da89b680b3 0x22aa046c6d50d7e 0x60e26a84d915ee) (w 0x1b6a1ddc61309fd 0x2e6a1eac60f14c6 0x30bc17e843f8346 0x1c5457a88370316))) (q (q (w 0x128466787e30abe 0x1b7c45d8527018e 0x4342d58d8d0d4e 0x225c4d689b51356) (w 0x120c24c8db50066 0x1b6c26a823b0d7a 0x81c5e744a58c1e 0x2d9c0358643160e)) (q (w 0x7d441e836f0abe 0x1c6c55f83a711ca 0x1a5c1ad8b61100e 0xaf4488860f0daa) (w 0x8ec4ee85ab0b66 0xbf421f88768a17 0x20dc4728c2f0126 0x1f8c2af871515ea)))) (q (q (q (w 0x36e42938beb199e 0x120c2d5850b1182 0x277448884d50d7a 0x126425b84ff0476) (w 0x279436f86a70db6 0x2274086860f011a 0x276c06e814685fb 0x129444e84ff05fa)) (q (w 0x1b6c26a83d5011a 0xbec25b84990c1e 0x278c6da89b2811b 0x23600b8369011a) (w 0x3764f384ff15ed 0x2a9c5f4859d0091 0x1354348835d0322 0x126307865f1afe))) (q (q (w 0x1244f18db514ad 0x21c20a3c483011a 0x73445d88df00aa 0xe940ca81c5037a) (w 0x26ac0fb835d0d56 0x12646da8033112e 0x7de0fc871a80ab 0x120c024805513c5)) (q (w 0x1560468369028e 0x126241804900b1 0x26dc1ae83bf15ed 0x16625b849901ba) (w 0x1643098db503a1 0x12604680550092 0x5c39a87bf1369 0x2bf415440558092))))))) (q (q (q (q (q (q (w 0x333c2c5813d00a6 0x86c26b89f10d56 0x1d9439a8a0b0c1e 0x31d43fa87b30ff2) (w 0xfec15d40598aa2 0x43402c81f90b9e 0x1a4c02a88a909fe 0x249c30786d50db6)) (q (w 0x12dc24c87351416 0x161c1b486bd002e 0x1afc6bf40558092 0x183c20a86d480b3) (w 0x2363df89b30f7e 0x51e20980b71801 0x12dc1ad8b61153e 0x266c5b341d189ae))) (q (q (w 0x2bf4103854f13e6 0x1f8c0298af5160e 0x31c0d28beb0466 0x283415e81d1119e) (w 0x22ac353851b021a 0x1afc62f8a0f1256 0x23417886130daa 0xda435e848300aa)) (q (w 0x15602484d70b0e 0xd74553814b153d 0x26cc046c65f1afe 0x1e463e41d18f7e) (w 0x296420c81cf07de 0x18d440784ad0a8a 0x2a7c5f48175087a 0xebc1d38709024e)))) (q (q (q (w 0x64427f869106ba 0x183c32f8d7f057a 0x7dc4d140798476 0xd744d986130daa) (w 0x12dc24c81d100f2 0x12602a80490b0e 0x255a02ac35d1345 0x2d9a0e8c735023e)) (q (w 0x7de0fe835f0caa 0x1d62a4855300e9 0x259435f8d7f12c1 0x12400b896303a2) (w 0x2d8c28e8b9a802f 0x1244a841d1916a 0x1143f582268437 0x16fc0f082450496))) (q (q (w 0x36841b187090c4e 0x1fc451082ab199e 0x13f4447810d18ea 0x47c4ab85510436) (w 0x1af44ac86ab0b56 0x256c15e87c91296 0x135436a86910476 0x5c57589650cbe)) (q (w 0x172a08fc0490c1e 0x18c410dc67707ee 0x197c349811f03f6 0x126430782bd0daa) (w 0x20fa00bc049002e 0x296208fc52b0a72 0x7ee38483a90c76 0x5e024801712c1))))) (q (q (q (q (w 0x13042ae80390d41 0x1d743f8814118ea 0x27dc41340398906 0x126241803918ea) (w 0x2e52125c64301f1 0x1eac513876315d2 0x43451182a98f46 0xbf634985ce85e3)) (q (w 0x4fa08dc11b0ba1 0xa1c12643698f4a 0xefe3d0862c874b 0x2d0c28e81a51699) (w 0xfbe3578d5087ab 0x16321fbc0fb1801 0x16a21fdc4a1151e 0xcec511441588ea))) (q (q (w 0x11d627b8d02887f 0x25d2252c60916ad 0xbc2285c6b90d7a 0x1b52178c0cd0d5e) (w 0x36d44d645178c12 0x36c45b0453993ba 0x160e0e28d928a9f 0x165e0df81fd075d)) (q (w 0x7660ec81db0489 0xeba2dac46d052d 0x1d6c19d8925032a 0x1abc24188371a5e) (w 0x174619082c5019a 0x26aa2ffc1e105d9 0x1b6a302c89f0f7e 0x18fe53286050c12)))) (q (q (q (w 0x1a7e1ef83dd0e45 0x128a125c3db0495 0x2a341758d4d004e 0x286238ac6af15aa) (w 0x7bc3c1471f90ae 0x12841e28a0483df 0x2e5a391c4830946 0x365a3bfc21307be)) (q (w 0x187c1b0835114b2 0x154c67247a1836e 0x14740d28b9a8fef 0x1d263a487b08ffb) (w 0x8fa400c4fb0b4d 0x26a46a385b30d22 0x29943df863f0dae 0x20565328990900f))) (q (q (w 0x209e45c87c91331 0x22421dbc745076d 0x26b241dc96b0f7e 0x4fa42bc8a10f7e) (w 0x15f43e748638eb6 0x344467457d8aee 0x236e53286d69107 0x34820e9c1d31075)) (q (w 0x12fc3f88a8d1686 0x1e8446f81150aa6 0x1bdc24187bf120a 0x29641d449078d7a) (w 0x266e5f488a692cf 0xcec2ff49f786c6 0x1a4c3488be9088a 0x2d0c3f6874f114e)))))) (q (q (q (q (q (w 0x120c4fb88851b42 0x1a4416286af05b6 0x19d414e80b0888b 0x65423083af075a) (w 0x9122ffc75f0b1a 0x17741038301168e 0x1abc15e85ff0e26 0x20dc40288a7058a)) (q (w 0x1f8c546874f15ea 0x14745a18c010fda 0xb6c24188851b42 0x5c16286bd0d5e) (w 0xc062d585511116 0x2d4202806b18e1 0xa740b9817508b2 0xe9c1d786750166))) (q (q (w 0x222c15e846b16c2 0xa41e088a70167 0x1c242878c6b0c4e 0x16ac18083630e16) (w 0x1a5434b84450c0a 0x2bac36a88ab0d22 0x215c48388970c26 0x5c3578483096e)) (q (w 0xa60e982fb0476 0x143c46f811519f1 0x201c11f87a101a2 0x225c4d48905136e) (w 0x2bdc32f85b30d22 0x299431f88db14d2 0xa435e86af096e 0xea2014c01703a6)))) (q (q (q (w 0xdbc3a78a230676 0x12fc38f81950ff2 0xb14066848315b6 0x2baa05ac321021a) (w 0x5ce45d88cf0c26 0x2d840e9c2b10751 0x24ac20982b18362 0x2bdc1dd8aea8603)) (q (w 0xc062c383630602 0x1ff405a855102e6 0x12dc24c810d0642 0x33409a86af0906) (w 0x3b446e44458d72 0xe9c31880b10532 0xaf452c86750cee 0x23f44bd88d90566))) (q (q (w 0x306c2c78b5708c2 0x30045468107100a 0x120c28e8b43034a 0x154406686af05b6) (w 0x22dc6df88ba81db 0x23646df88de8567 0xac425988fc8bff 0x12ce07d81070bfe)) (q (w 0x1a4436b83bb0da9 0x12cc600850f0e16 0x126407682b306c6 0x33409a86af096e) (w 0x111435c85510b0e 0x2bdc55e897e81db 0x3b43a9861309fe 0x4d425b8499088a))))) (q (q (q (q (w 0xc0446242b38b0e 0xc8405a87fd0aa2 0x12dc24c86bd021a 0x33409a86af0906) (w 0xeec55e43018476 0xc044ba43bb96ae 0x161c1dd823b0566 0xace24c84b7026a)) (q (w 0x99c3858b9d0e39 0x21745118b710676 0x14643fc88130e9e 0x162c1b9850f0a22) (w 0x318c38f8c01097e 0x33435784830aa2 0x10fa133c2c50d7a 0x143c3fc870b0e9e))) (q (q (w 0x1abc2418c01097e 0x1d22180c6bd019a 0xdbc5168c950b12 0x1afc18085490e5e) (w 0x33435784830dd6 0xcec12d443f8d7a 0x68c3a788771446 0x1abc2508b9b0fda)) (q (w 0x96e4888321019a 0x28a451387190091 0x2b542d58049878a 0x288c17883ef0f46) (w 0x143c292870b0676 0x120c47288c104b6 0xb1435e80cd0d5e 0xbec45c8321021a)))) (q (q (q (w 0xeba12dc5590abe 0x237c0de892903a6 0x12ce27b81d3920a 0x239412d83630561) (w 0x1b5434884b31222 0x26a212dc55f0db6 0x157c12d861303a6 0x2d4159801703a7)) (q (w 0x96e00b80290d7a 0x72158c35301b9 0x366c3978b1d0b3a 0x241437586bf15ee) (w 0xac400ecdb5136e 0x4d425b849904b6 0x1af405a85490566 0xacc29c80170052))) (q (q (w 0x91c11d80170052 0xa601480170566 0x1e8c56a83c30091 0x1abc2418a2307de) (w 0x156416286bd019a 0x24d466b888c8093 0x91e57a8262816b 0xbac4c587a3078a)) (q (w 0x1abc0f485ab1552 0x128212dc31f058a 0x1eac5b68ae90a32 0x1abc24182e907de) (w 0x32da158c31f058a 0xa8411882b383ce 0xdcc158833b074e 0x1ec43c38cdf06de)))))))) (q (q (q (q (q (q (q (w 0x120c08881170e2a 0xc7c10782c50d6a 0x2d7425f435384b6 0x98c659806087df) (w 0x7a40d08aa9046a 0x18618f820f058a 0x22ec27e8a9b02a1 0x27da259c0b71b42)) (q (w 0x227c54886d50d22 0x8dc5dc8cde8a4b 0xa841d4805306de 0x149458481bf029a) (w 0x34c03084b306c6 0x45c1a980b701a2 0xfbc07d8111022a 0x154405a820f063e))) (q (q (w 0x1abc16d82df0906 0x331c05ac2c50d6a 0x9840f381f286a7 0x337c11b823506e6) (w 0x5543d8878700a6 0x45408b8a750e2a 0x1ad424180fb0222 0x96c18f820f058a)) (q (w 0x42158b3084c3 0x2a3438a84a10946 0xfbc3d883dd0ab2 0x9843bf830d172e) (w 0xb7c241825b1522 0x299416286b50d5e 0x1dfa000c31f041e 0xd840974261822e)))) (q (q (q (w 0xebc46088b1115a 0x2e2c11b82a11612 0xc341f787b50abe 0x5440ab80fb00a6) (w 0x9840308a910fbe 0x2dc06880d30182 0xd4c107831f0002 0x120c05a8a650db6)) (q (w 0x1ad435782db0052 0xa3c51d4001858a 0x2234585893a816b 0xd8c5794237927e) (w 0x1a4436088c506a7 0xcb415944b38f7a 0xc7c3f687e30f72 0x231467d88c2865b))) (q (q (w 0x7a456e84a08a4b 0x21bc06889e90a1e 0x303c2598c410cde 0x22844ee89ad0396) (w 0x1b5c18f86910d82 0xb143578a65046e 0x24d4485888c846f 0x2ba45a144b3927e)) (q (w 0xd8c17485250f56 0xcb2292c6af0676 0xba417581e7076e 0xc7c16287ed0e9e) (w 0xebc1508238865b 0x128c54d801f004e 0x14941968b431a9a 0xb1435787150f0e))))) (q (q (q (q (w 0x242c4624027863e 0xdbc52d432d9176 0xcb41b183a90e16 0x144428c86a1089a) (w 0x2d0c2508a9b0a1e 0x289c5248ae9166e 0x7a417587a30f56 0x1ad43578483004e)) (q (w 0x44418f8551058a 0x2d2a013c117022a 0x225c45083b78bfa 0x2a6c6ae832c8a23) (w 0x1c7c28e836f06f2 0x1ad435780271802 0x9e18f8551058a 0x241446f87af1365))) (q (q (w 0x3ec08a8bbd09fa 0x6fc1d4836f0e3e 0x2dc068832d06c6 0x12cc18f8511004e) (w 0x120c00082370aa2 0xb1435a82df0052 0x81c1ed8b968003 0x13fa013c5e90bce)) (q (w 0x1b5c24c8587180a 0x299425b86c50daa 0x8de44886c50dae 0x1b545a586c512e9) (w 0x25d4485896a8967 0x14966138c4e8a23 0x1b5c27e8ae31359 0x8dc25985110d8a)))) (q (q (q (w 0x1b144b544b38002 0x14e636d86d509fa 0x196c07b845f0029 0x20c404c85310a86) (w 0x46c1fa83ff00ee 0x55c66e8aab051e 0x18341d48bbd103a 0x25ac58481bf09fa)) (q (w 0x26629c88b719ee 0x18541b181bf17f9 0x1b5c27e89051176 0xe7429c80990d8a) (w 0x174c38884b70a72 0x411b80998b0e 0x34405b84b30052 0x22dc67b8af281ef))) (q (q (w 0xe7634886c512e2 0x3dc1ce8a630dad 0x3de000823701a2 0x28ec0aa850f07ed) (w 0x13f4418828f00d2 0x6fc07080d70752 0x22dc67b896b1612 0x332c30a40d791fa)) (q (w 0x1b5c27e814b120a 0x1ad404c80d70d8a 0x26629c85510ba6 0x1a7c372815f0fa5) (w 0xf0c0db88df021e 0x185455081eb1996 0x1b5c27e8935120a 0x1fa440b8b770d8a)))))) (q (q (q (q (q (w 0x2d0c4218c010fc6 0x16cc2d580990a3a 0x1ad435780290906 0x26629c85510ba6) (w 0x1b5c27e8c3b1355 0x14e404c87690d8a 0x12cc000823705be 0x1c145eb409981ee)) (q (w 0x303c246823f0c7a 0x72c0108c410c0e 0x25c44b5876903d2 0x1b5c34886c5125e) (w 0x120c25b8a650a72 0x8dc07b80990d5e 0x600087110052 0x206c408878d048d))) (q (q (w 0xb142d581e90b7e 0x225c6028aea8133 0x2a6206bc0011156 0x24144db8a1b04e2) (w 0x2c240df84fd0752 0x317c19686d706c6 0x3de334875681c3 0x26dc45d86151612)) (q (w 0x1b5c36a84fd120a 0x3642070c0e10ba6 0x22ec2038363037e 0x38427e8905136e) (w 0x150c31e40e18dae 0x1c2c33682710c0e 0xd8c5848a6f0db6 0x1afc4db88cf09fa)))) (q (q (q (w 0x38637b80e10d22 0x2c450d86590e59 0xd8c46288b1046f 0x382123c6eb06c2) (w 0x1442196c02901a2 0x211c284831f1b06 0x246c53386270a8a 0x8da1fac6eb1532)) (q (w 0x17dc4d583f506c2 0x24143de86d5135a 0x8de37586d709fa 0x142439586611a89) (w 0x246c53385450832 0x1da21fac6eb1532 0xf7c08782b10626 0x30042d988df0292))) (q (q (w 0x185425383ad0976 0x336414c82930a92 0x2c450d872d0422 0x1ae41fa833b06c2) (w 0x289c40b82370ba6 0x1f8c3f4878d0e9e 0x2d0c28e86eb0fda 0x298c49a8905136e)) (q (w 0x1b5c36a87bd09fa 0x5a435784830932 0x189c04c410f81c2 0x7a4572848d078a) (w 0x1b6c30389f30b56 0x26dc4bf88ff09fa 0x1afc3628c5f1292 0xb6c241810f0d22))))) (q (q (q (q (w 0xa406b832d0d5e 0x8ba000c00105be 0x116c10840d79452 0x267a087c6eb0e5a) (w 0x1b5438486070c1a 0xbe417a8a9f0d3a 0x8be44b835d02ee 0x83c1884237911e)) (q (w 0x1fe42fc87b9135a 0x10f413b8a190c7a 0x1c241bc81150b8e 0x25ac161869d11be) (w 0x154435a82f5036e 0x2c3c63b817705f2 0x24d448289b706ba 0x1b5427e8aa314c6))) (q (q (w 0x2a8c5e941778dae 0xcb61ae82b192a2 0xfde44b8c050da9 0xfdc348899b1871) (w 0x26ca1fbc88f06ba 0x24144c383ff99ce 0x5dc27e8aa30296 0x30e415841778dae)) (q (w 0x13f430386da8563 0x2fa4259c9b308bf 0xcb40bb86910562 0x5de000802907ee) (w 0xd744c3859d1681 0x9dc0a580e68563 0x2a642fb841d0e7a 0x5a41ae8cef07ea)))) (q (q (q (w 0x1c440708aa3120a 0x1afc36b84fd09f6 0x1c441b380e195d6 0xa437b849902ee) (w 0xde412440018002 0x162c66740e78d6a 0x15440868c6302ef 0x2da2124c0cd0d5e)) (q (w 0x67c56d432d8352 0x1ff445a4367820e 0x1d94196886a87ef 0x286445a87f90386) (w 0x6544a5810d18ce 0x150e2fe86d48a73 0x162e4bd824912c1 0x128c11585b71279))) (q (q (w 0x1d3c546814116e2 0x1fc4409868f0eca 0x28641f786dd0ff2 0x120c08682c50602) (w 0x25ac2dbc0cd0d5e 0x17fe27f86d68bd3 0x4d425b84990a86 0xeaa302c5870002)) (q (w 0x21ec48c8363056a 0x99c377836f118a 0x24cc3fe81950352 0x92463188b90602) (w 0x120c17d810d0642 0x33435785510d6a 0x1ad40bb8ada8493 0x5de06686af0aa2))))))) (q (q (q (q (q (q (w 0x99e56a8a211961 0x1fa43a788171961 0x1fc44c987230fda 0xf14433882d04ce) (w 0x16ac0f48ae50786 0x5dc06686af0906 0x6a46b84177864a 0x13fc23e867684cf)) (q (w 0x21b464487690da6 0x12843f6876504ce 0x25cc31883970a1e 0x12dc24c858b02ee) (w 0x161c09a86f70906 0x22e406686af05b6 0x128a31fc92f064a 0x2a345138397084e))) (q (q (w 0x1d6c28785190216 0x31243af8adb0eba 0x119c43681a904ce 0x23f449788b90906) (w 0x13fc213c36711b2 0x4d425b84990da6 0x33dc4bd85010b0e 0x24bc192863f07aa)) (q (w 0x1ad4014848312ea 0x33435782db0aa2 0x119e00086050492 0x27e44a2817713dd) (w 0x361c5cc45019332 0x1ad41b388ed1196 0x1bdc28083d5019a 0x21a2280c4830aa2)))) (q (q (q (w 0x18342808519864a 0x1b5c36a84ff0c0e 0xa425b849908ce 0x18142c38001026a) (w 0x1b5460a86d688cf 0xb0423e8d8a8a03 0xcb4306886b0bba 0xfbc3ad868b12a2)) (q (w 0x18fe086820f0f82 0x4d425b84990a01 0x151c476465b8b0e 0x1fe419687b9098e) (w 0x4343e08a190eb6 0x162c4fc897b041e 0x25ea330c5510d6a 0x6542878cd3021a))) (q (q (w 0x13fc303873d1682 0x25841ae86d50dae 0x120c25b84990cc2 0x154432d8587026a) (w 0x196e32d89450d6a 0x1b541918bcd09fd 0x126432d88690dae 0x196e2c38135096e)) (q (w 0x2be11280af0631 0x5d4407824f01ea 0x261c6528b811682 0xd7409382d118ee) (w 0x183430389610633 0x196c36b86d509fe 0x12642c3860508ce 0x409a8029096e))))) (q (q (q (q (w 0xe41e184a288cf 0x2dc43d58ad515d2 0x7a45b8403983d2 0x18163d8839515aa) (w 0x334357810d192a 0x1ad424180388cb7 0xe608680cd0d5e 0x22e44b585591356)) (q (w 0x17a427b89708cc3 0xa4c51d46698b6e 0x65419d850f0756 0xbc4667802706de) (w 0x434162865b18c6 0x1ad4241891112e2 0x9e45c80cd0d5e 0x2dc43b2822b0281))) (q (q (w 0x286415483ef0ff2 0x1abc241810d058a 0xe8450c4293819a 0x13dc149896a8743) (w 0x19a42d985af004e 0x9e36988b90d6a 0x13dc4b8803913b5 0x19a62ac88b90cc2)) (q (w 0x81c0f083f10bd9 0xe54154830d16e2 0x13dc4b8810d058a 0x16cc45c80cd0d5e) (w 0xa0c3ad43f18b5e 0x78c11587990282 0xdcc1bb830d16e2 0xb1432d83950552)))) (q (q (q (w 0x1abc35a8483021a 0xfc44b58283819a 0x1b4c01386690b66 0x9e45c85d30d6a) (w 0x17f42fb86610bd1 0x9e2e986b5004e 0x9c49d8a7d1269 0x300c4828968804f)) (q (w 0xea41b0884087e3 0x41c46f8385037a 0x282410b45af81f6 0x85c0f489ee842f) (w 0x1284215879b0f02 0x289c5c585ad0946 0x1d842ae8559151a 0x5041d0875d0eb6))) (q (q (w 0x1ad424183f10b5e 0xbec2e980cd0d5e 0x17dc2fc84ff128a 0x9c36b86d50bfa) (w 0x146409a84b70932 0x85e1418292804f 0x1ad44b889dd04b6 0x25ea2d7c8b9019a)) (q (w 0x183428c86b50b6e 0x96c01c45e98c0e 0x32ba330c0cd0073 0x168c2d38cc50a56) (w 0x58c46c8c0f0cd3 0x1a3c01c82828d1f 0x17a42a4855f0ab2 0x22e406684f70da6)))))) (q (q (q (q (q (w 0xe628c80270b5e 0xa0e4b5825b1359 0x25ac10bc6b5042d 0x33401c82830bd3) (w 0xe645c80270a32 0x168c141c52b0485 0xcec0de8cc51112 0x157c2d5804911aa)) (q (w 0x181c2db893d0a92 0x146435a84f70da6 0x24ec4978935021a 0x9c45c8039127e) (w 0xa4419d82e48073 0x1fe40ca88770e9e 0xe8450c8adb00be 0xad236ec911019a))) (q (q (w 0x6ec14883ad06a2 0x18344f142b5870a 0x1c1636a86d709ee 0x1ad4083855f0741) (w 0x237c0de8cca8e27 0x1c562d98615120a 0x237c1c281bd0a49 0x1c6607d8525920a)) (q (w 0xe8638986b50742 0x49409480190fb9 0x1f1446f85250792 0x128c250842b0f2a) (w 0x5043ae8a8d0b5a 0xfc438986af0906 0x1c642ac855d019a 0xfc438987150742)))) (q (q (q (w 0x12dc24c870509fe 0x9c28c80cd026a 0x33c401c86d50dae 0x14044f140278dae) (w 0xe609a84b70932 0xe4092c4f70dad 0x4a615886d68073 0x16cc4a8835d024e)) (q (w 0x1b5c1ff82b08743 0x17fc4a8835d024e 0x4d425b84990072 0xc8c4b84027804e) (w 0x181c18c4039883e 0x1b5c4ab84ff0a86 0x49c15843c98daa 0x1b542fb895106ba))) (q (q (w 0x9a1f8c6d709ee 0x9e000802908ce 0xf5467b842712f5 0xb6c2a886b50906) (w 0x25d428c80cd0d5e 0x1b1400086c10492 0x31ea1eac029004e 0x2fa42e585cd06c2)) (q (w 0x25cc213c63107ff 0x1bdc1ea858b02ee 0xb6c45c86930d22 0x92449789750a32) (w 0x9c36280010d82 0x9244bd860d0052 0x401386c50d82 0x1b04000824912d6))))) (q (q (q (q (w 0x18fa0bbc0270d8a 0x252c4b0810d1046 0x154435a848312b6 0x318c0ca81fa87ab) (w 0xfba233c97511d2 0x4341078c010cfa 0x119c4bd85258906 0x143c05b8be906ce)) (q (w 0x49c56382f51872 0x1a4435a83d506ba 0x154436286c10d2e 0xd746b08c3887ab) (w 0xa41ea83231296 0x9c36286910002 0x7ec46a43d582ee 0x2dc56d8367032a))) (q (q (w 0xd7417a810d1872 0x24b443488f5125e 0xa42a8817707aa 0x1a5c34886b50002) (w 0x19820bbc0270d8a 0x1ad410b85b70ab2 0x2b2425043d58a32 0x20643a78ae905ca)) (q (w 0x123431385bf1036 0x25d44b981e90b56 0x1abc45c848307aa 0x23621eac519019a) (w 0x1f3a233c163198a 0x119c34785598ace 0x65c56d446791b2 0x157635a81070abe)))) (q (q (q (w 0x17a2233cc0f08cd 0x13dc233458b9172 0xe742ae858b02c6 0x16bc1ea85b3042e) (w 0x1b1445c86c10d22 0x14640668177004e 0x1c2a10bc0290002 0x13dc6078cc50506)) (q (w 0x16ac02489350676 0xc042af88d50a32 0xcec0fd4049821a 0x6f4024893d05e2) (w 0x434180855f11aa 0x23d449d892f127e 0x40148519042e 0x22e436086910d6a))) (q (q (w 0x1260bb80270d8a 0x169a10bc35d1871 0x2e6c2348549032a 0x143c08f8b630a4a) (w 0x434241870b15e6 0x47c2d1428389ee 0x13dc6078571198a 0x22d42ae88d7037a)) (q (w 0x1ad4141836316c6 0x256c4ac86ab12a2 0x1b04348821712ae 0x17c653877c823f) (w 0x24c0fd8877032a 0x784292855f11ca 0xbd4179850f016e 0x255c107835d158e))))))))) (q (q (q (q (q (q (q (q (w 0xa0e35a891113ba 0xc062af83790e3d 0x2dc29281fb1559 0x2f7c5f4850f0b3a) (w 0xd740938ac705ea 0xa0c33789ad12a2 0x1a5c34886b5023e 0x7ec46c411f8d82)) (q (w 0x31c2ae8bdf0b3a 0x23f41ae8ac7042e 0x47c4a5839d12e2 0x1b1434880010052) (w 0xe40248177004e 0x9c36280010052 0x157446a403982ee 0x167445980b703f6))) (q (q (w 0x2be417a821717be 0x23d449d835d158e 0x12401c892d10d2 0x9c348869702ee) (w 0x2492013c0010052 0x1eac3b18ae90aea 0x10fc4f981e916e2 0x120c35e810d0b6e)) (q (w 0xe628c80cd0d5e 0x1fa43a78817108d 0x33dc53340498fda 0x1245a184a10a1e) (w 0x1bac0f4848d0c4e 0x47e357897f12e6 0x5de18a87eb1385 0x233a0fdc55306cd)))) (q (q (q (w 0x3ec59a82838ffa 0x23c418a83171386 0x27f435c81fb169e 0x1abc241869d0dd6) (w 0x27ca18ac519019a 0x9c402483a7070e 0x10f4313863d0942 0x1abc38587090a1e)) (q (w 0x2d0c62c85be86cf 0x189c3d48049102e 0x1abc0f4848d05ca 0x61c14c831287ab) (w 0x35ac05888e706da 0x34140fd89f3169e 0xf544f989311ad2 0xc541b3833b06c6))) (q (q (w 0x1b5427f860d0bfa 0x126401c811f0dae 0x9c09a8483096e 0x428c80cd0b0e) (w 0x78c126411f8052 0xc2c1788b710412 0x7ec1ca82a9061a 0x1af408682c51172)) (q (w 0xc5606686af05f6 0x1b541b3c60709fd 0x126408f83d58dae 0x42c38135096e) (w 0x10fe086843e823f 0x1ae414c8cc115b5 0x13fc2fe893f0cba 0x33640ca872d021e))))) (q (q (q (q (w 0xe1c2a486d70daa 0x10fc4978da706da 0x47c4a488f50dd6 0x12dc24c80cd0a32) (w 0x409a80290dee 0xbd208fc587004e 0x1a74375896506ba 0x259403a8538887f)) (q (w 0x9dc13882f9075e 0x1b5427f860d0c7a 0x1c2c384843d0dae 0x409a84b70932) (w 0x10fc35e82fb0b0e 0x119e013811f016e 0x12361b1835d16c5 0xa0a233c00108ce))) (q (q (w 0x23c44c386ab0362 0xa0e4b2892b13e6 0x1d44ac86ab1801 0x17f454383f48a73) (w 0x13fc13b82710ae3 0x140436b841d0aeb 0x299c28785390daa 0x161c25b84991532)) (q (w 0x147429c458b8dd6 0x162c1b1835d116a 0x119c0fd82830dd6 0x9c09a80290906) (w 0x408686bd023e 0x14c4087883e8507 0x259447c8b631436 0x1b542e382f888cf)))) (q (q (q (w 0x1c2421e863b08ce 0x123405b843f0e16 0x1b541b38bde887b 0x43c284883e86cf) (w 0x299c2038a1b0422 0xd9c4b288f91236 0x69403a8c62891b 0x1c45a8965087e)) (q (w 0x10f4246836306ba 0x4d425b84990506 0x47c2c380270002 0x119c1c38cfe80eb) (w 0x299c54c891b1296 0xa0e37b80b71aca 0x140417c82770839 0x2dc6b28a990506))) (q (q (w 0xa0e09a86f70932 0x14246d481b10a89 0x246c533836d070e 0x259447c894b1b0a) (w 0x7ec0b487a6887b 0xc644bf850b07ea 0x1b5436b84ff0bfa 0x12dc24c8283087a)) (q (w 0x742141c587026a 0x341435582991982 0x25640d280b10722 0x22d44b288f91296) (w 0xa0c1b0836306ba 0x126403a83d50906 0x409a8029096e 0x1d608f8587004e)))))) (q (q (q (q (q (w 0xfd413b817505f1 0xc644bf8a99083a 0x10f409389871682 0x13fc2fe86070c1a) (w 0x14e20e8c6d50dae 0x341435c82991982 0x10fc28e80b10722 0x23e44a58b6312b6)) (q (w 0xd7400388b512ca 0x17f40e8836106c6 0x1b5c36a84ff0c0e 0x12dc24c80750646) (w 0x9c00081350052 0x18f2003c11f0b0e 0x2a6436b83670aea 0xd7436a85011236))) (q (q (w 0x1c496894919d6 0x1bdc25b8499023e 0x9c00081350052 0x16cc18a40078b0e) (w 0x283201cc3230072 0x25941ae821717d2 0x1b144a4897f0072 0xa400386910d7e)) (q (w 0x27f2003c0270002 0x1e8c53e8a290dd2 0x27cc0f48b71136e 0x16dc2a4821113ce) (w 0xb1408686bd0a32 0x5fc1ed8b928073 0x8244fe824d0bda 0x8440f18207041e)))) (q (q (q (w 0xe542a48b71061a 0x16cc17882930552 0x22e432d836f0072 0xbec35e810d058a) (w 0x3343578007004e 0xe601480010a32 0x1d64f38125136d 0x1d944c68d991a85)) (q (w 0x143c25087ed0092 0x120c54c8a670c4e 0x25c208fc0cd0d5e 0x7a436e41d197f6) (w 0x27744ed80fb0d72 0x88414c859b0626 0x15246b580b106da 0x7446b383871a0a))) (q (q (w 0x1d603a811f0dae 0x279c08fc66f136d 0x14ac08787ce8443 0xa0e47e89711436) (w 0x1424087859913c1 0xa0c6b383870dae 0xdb2141c91b14ce 0x359c1c3859b1ad6)) (q (w 0x1b5430380dd0ed2 0x1d42d982210dae 0x12dc24c85190072 0x9c00081350052) (w 0x4a44b24039800e 0x280203ac92b13ce 0x256c5148af507be 0x112c2ad83c3078a))))) (q (q (q (q (w 0x318c15f85430eb6 0x65c1d0877d1726 0x235c1a988b516c6 0x255c4ac84cd0d56) (w 0x1bac17d88b90d7a 0x9c42b880dc8253 0x2a6420e859d04ee 0x2d0467789870dae)) (q (w 0x4a41ae81270daa 0x4d425b849900ea 0x339c33789b281bb 0x1524633412993ce) (w 0x235c45a8211032e 0x23e426683531436 0x2f82138c6eb12ae 0x29dc5ef83670b3a))) (q (q (w 0x101c138835d024e 0x12dc24c80dd0252 0x9c00081350052 0x25c206ec039000e) (w 0xac44a541298792 0x336430a427191fa 0x9c41c383f11ad6 0x1b5c27b86d500ea)) (q (w 0x23e42cd836c80eb 0xa0c3b4835d1ace 0x1d42d98221080e 0x37436b86d50252) (w 0x4d401484b70932 0xe400380270002 0x107c191812880eb 0x12dc24c803900ea)))) (q (q (q (w 0x1c00081350052 0xb14302830c8073 0x85a03ac10d0d5e 0x31c03a8965023e) (w 0x83c20f8353119e 0x317c4d089e712fe 0x1a4435886bf0d8a 0x9c00080290072)) (q (w 0xb0c6154039800e 0x2c451182e9125e 0x12842878a670676 0x2b5447a84830d5e) (w 0x65c09f875d151a 0xd4c45980c710d2 0x1afc26688d5020e 0xac206ec93b0dd6))) (q (q (w 0x29dc36b859d17c2 0x24ec35f80dd125a 0x1c01c894911ea 0x60008029004e) (w 0x211a003c0490941 0x2f12013c2e5121e 0x33403a40298c0e 0x12627e89ae8073)) (q (w 0x27fa03ac0010dae 0x161c25b84990a02 0x26ba03ac00100ea 0x1d44ef86d709ee) (w 0xc1439340758002 0x207c42c84bf0bba 0x1abc69d40dd8fe2 0x27ac22f89ae823f))))))) (q (q (q (q (q (q (w 0xbd405b84a10d56 0x143c1ae8a8d0d2e 0x25dc08f895d158e 0x187430d86b10d8a) (w 0x259a094c6910906 0x7ec63188eb032a 0x7e44a041fb923a 0x1aac0fd89eb0646)) (q (w 0x228c05b82770942 0x143c0948a9f0e36 0x25741ae8ac70e12 0x154406e8a8d023e) (w 0x186c30c861d0906 0x1afc50386b10d22 0x1b144bb86c113ea 0x13dc0de85a28253))) (q (q (w 0x12844d788eb0a1e 0x3743f185490abe 0xb1408f80d11942 0x186430e84830d5e) (w 0x2f7c39e40dd8c36 0xd740e584fb0bc6 0x8860de896683f7 0x23ac2af837917dd)) (q (w 0x7ec451810d0442 0xd7438d870904ee 0xd4c46380dd12ba 0x27d44bb812913be) (w 0x1afc36086c5140e 0x186403a86910d62 0x6000891d0c3a 0xbaa03ac64f01f1)))) (q (q (q (w 0x18d450d40dd8566 0x8862f986d48253 0x16ec25142718002 0x1fc43a78a8d16e2) (w 0x120c0868a190ff2 0x33c2141c0cd0d5e 0x8b45b842938bea 0x1af408680390552)) (q (w 0x26b201cc0cd0d5e 0x17cc45086db09fa 0x13f449a422d8d82 0xd8410242b1911a) (w 0xe9c122802b0567 0x1c7c1f7836f040e 0xf0405942bf8906 0x1c2c2878c6b093a))) (q (q (w 0x12dc5a1888506c6 0x18d452c40b38906 0x7ba178c709074e 0x2c4176827f03da) (w 0x2d846d082f10676 0xf7c08a8111110e 0x20dc59b84bf0dce 0x1fb43f1874f144e)) (q (w 0x229c2a882bd0166 0xb1444588ab09fe 0x12dc24c82db120e 0x1a5c34a86910906) (w 0x22e436086bf0d62 0x20ec2d585870d56 0x17d42f986db0562 0x9c43628001045a))))) (q (q (q (q (w 0x229c03c888e8167 0xd7404689a283db 0xac405981ed1546 0x161c11685f50db6) (w 0x42f984b70932 0x17cc5fb85b304e2 0xd7463d408d8002 0x2fa42e585cd06c2)) (q (w 0x1a4444f88a70c62 0x1f0c4d540b38d26 0x8a405984fd1366 0x7b62f986db0d26) (w 0x7be31882bd0435 0x126427f889f114e 0x1b6c2c38693096e 0x1b6c27e89aa8437))) (q (q (w 0x241c551422d8be6 0x42f986db1076 0x86c27e822d0066 0x126436d81ed0562) (w 0x9c436280010be6 0x42f98bf7011a 0x7b603c89a2811b 0x9244ad835d042e)) (q (w 0x4d425b84990b0e 0x1b14360897518be 0x1b6c27b89ac8437 0x42f9821b13ba) (w 0x16cc04682710d82 0x85c124892c8437 0x1b0435f8949125e 0x11144bf422d8d8a)))) (q (q (q (w 0x3b636286bf01da 0xdbc39d85d50e4d 0xd8c5b083a711ae 0x36841fb430591f2) (w 0x120c15f8687060a 0x1fe43dc81350be6 0x154450c881310ba 0x1b9439342bf821a)) (q (w 0x19d405e8643081e 0xf0c23084630112 0x12742c7818510d6 0x235c287836f0386) (w 0x2d8438583a7075e 0x1aac09c8b6306c6 0xaac600408991f2 0x258415e82bf0112))) (q (q (w 0x1aac2d985f30906 0x1fc454687f90eee 0x204c42e8a271006 0x22608685511432) (w 0x252a0f6c35d03d9 0x3b40f689650112 0x12dc24c8587045a 0x22e435f86b10d22)) (q (w 0x17d42d981350d8a 0x4138808d0436 0x74c00e89e68113 0x1b6c14982830a92) (w 0x310c4ab401d8be6 0x2a9c2ce81ec81db 0x74e1ae81911346 0xa4c0e8801d01da)))))) (q (q (q (q (q (w 0x16cc10d86db0112 0x42f984b70932 0x9c436286bf0d62 0x27e200ec08d026a) (w 0x9244ad835d17d2 0x1b144ba8c5f0d22 0x19bc4d640898d82 0x1b044f4808913ba)) (q (w 0x25cc213897a8113 0x17cc16d85190072 0x319a01cc2291172 0x25944578551034a) (w 0x1afc348895901da 0x13dc2a889e283db 0x2dc4d98a0d0a4a 0xbd410b8be90a1e))) (q (q (w 0xc8c0f6835d0322 0x1afc35886970d22 0x25ca0f6c2290db6 0xe40f6894b1ac6) (w 0x1b1434986910be6 0x6545c940398112 0xcec1b785d70752 0xaa41748c95061a)) (q (w 0x4341628321072a 0x1f0a0f6c0cd0d5e 0x25ec10dc6db03de 0x12640f6892f12e6) (w 0x1b1445c86b10d26 0x7401c85f30112 0x2260008271011a 0x24b41ae8be91289)))) (q (q (q (w 0x25620f6c691127a 0x2aca0e9c6db03a6 0x74c10d896106ba 0x17cc25b849903da) (w 0x4d434b86930002 0x23400e80390112 0x1b6a00ec2710002 0x257201cc5f30092)) (q (w 0x36d403c82bd0ba2 0x17d44d7894113fe 0x228c30d861d096e 0x25dc35c84990072) (w 0x1262f986d50d8a 0x1fc418685d71241 0xb14190811f0f62 0x22608686b90906))) (q (q (w 0x25741ae8be913fd 0x25dc02489eb0112 0x27d436a86910d8a 0x186c01c88a31696) (w 0x42f9801d0c3a 0x760948a988003 0xc0201cc64f0ce9 0x8341f74049822a)) (q (w 0xb140244089822e 0x172c0ff85ce811b 0x35f4094867083a7 0x19da094cccd0c9a) (w 0x4241e58ad708d6 0x1a642e685cb0dda 0x7b63188be91946 0x16320ffc6591af5))))) (q (q (q (q (w 0x7ac131421b900a 0x1ed45108b8b0f66 0x7a42d586ab0f62 0x1d94133422d858a) (w 0x286c0ff42498fda 0x7b20ffc0b106c2 0x11e460841ed8c06 0xa0e52c8dae84e3)) (q (w 0x5400580110fb9 0x43408381628527 0x47e08f895c82c7 0x3692154c3851ad5) (w 0x194405842198432 0xafe65181088557 0xe203ac3e500e9 0x18cc33b403988d6))) (q (q (w 0xc16298870a8603 0x1944327842104b9 0x1a6437686ef0bca 0x97218ac6330c6a) (w 0xa3433843198c6a 0xdb61168cde86cf 0xd9a1c8c5f51905 0x1a4c1ff43678532)) (q (w 0xe8630086310d22 0xf2637685310e19 0x1d2a125c2070495 0x1a642e585cd0e82) (w 0xf2e300863117d2 0xf564d9890b114d 0xf964d4890b1b39 0x25ec1f8c4fd1579)))) (q (q (q (w 0x96a1fac9b3114e 0x19745d143f78bea 0x6d42b3824287ff 0x14f40d98043181e) (w 0x23640dc8668880f 0x10764b88c0f12e2 0x50a213cb3d097d 0x43c1ff443d80ae)) (q (w 0x10fe51e8c7487ff 0x46a173c1e305cd 0x17ec03a411b823a 0x4762fa8aa080eb) (w 0x312a222c6bd173d 0x1b342bc44678d7a 0x13361da898e891b 0x1d62280c6a91ab1))) (q (q (w 0xb7c06a45258912 0xa16356828481ab 0x344a1d8c3b10909 0x1aec66f44858646) (w 0x68618f81a08a63 0x178220bc3b3082d 0x1aac0f545398d76 0xe7e26d839e83d7)) (q (w 0x2d222a1c1dd1b45 0x49c197455b838a 0xc562fc8314865f 0x2c9a01ec31f0079) (w 0x136463145718a4e 0x15e618f8aa88aeb 0x1a822c5c6a71149 0x1aa460945998766)))))))) (q (q (q (q (w 0x16760db861e8b37 0x15722d6c3b30d3d 0x18043e1455d89b2 0x12635e80488b5f) (w 0x8b2046c6b50119 0x1cd4685422d863e 0x16ee26c8ada8b6f 0x1c0a2e3c6ab15c9)) (q (w 0x1aac21845cd8bea 0xfa61c683e88863 0x167a04cc5f50131 0x1af41f7459f89ba) (w 0x7c626d81f087df 0x2e82044c6bd0111 0x7a413145cf8d56 0x17460cc891e84c7))) (q (q (w 0x18f2266c4cd0ffd 0xf5c385827b193e 0x10ec36d85c51a0e 0x1c1c2778695095e) (w 0x14d65f886910a6a 0x15e2298c31f0a61 0x6c404245798d5a 0x1576063855c810b)) (q (w 0x262116c5f50459 0x41c0f840998d5a 0x98e18f826283e3 0x13320fbc36303ed) (w 0x1a4c2d744cd8d4e 0x3405745af99ce 0xbd465280f5049e 0x3616886c51702)))) (q (q (q (w 0x2ed2057c6910da5 0x1bbc18c45c58c1a 0xd5c18cc70b0e1e 0x11ac32b867486af) (w 0x22ac5488bae8bab 0x26dc30389f28bc3 0x6d46078d1c8bc7 0x10e29e81b30086)) (q (w 0x10722f4ccc50dc1 0x6e46628c0f0ab2 0x1bb4295823e883b 0x14ae0dc85e8847f) (w 0x276a20ec17d0839 0x25c44f385f304b6 0x2bdc4ee86db08be 0x255c44e890b157a))) (q (q (w 0x212dc93b1352 0x2bdc4bf41838306 0x17a662f87bc8ab3 0x17de57a8b8b04c5) (w 0x262c3d187a9078a 0x16ac35581e905d6 0x2bdc4a445ff858a 0x17fc07089648c07)) (q (w 0x2df42f985e90c06 0x12640c18c250ab2 0x136426b825b083e 0x178a070c00109aa) (w 0x3842f08b7d1ada 0x135426c84d704b6 0xe18002 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139094127206485),(1,1769950938648330244),(3,1293590240779298684006729736963636860471812116),(5,119860593524869),(6,4665518773577803570518531733946520),(8,119860593524871),(10,119860593524883),(11,6235476935654773530676),(14,9408979020801566539938),(16,15099961385),(19,484613270905248446009908226648235730829332),(20,135255299989705),(21,1044931881915957381),(22,574473094970082798742581878982),(23,125355601207437),(25,1031440876323643561),(26,1008923426667438233),(28,8892375605649040023728),(30,886396201694690895436865437737),(33,626465669925654492779373592600),(36,314463369556634417250026536991),(37,113260906135695),(39,1035945575865442455),(40,77078356160951919157158050),(42,1139546511518761141),(44,17114734761),(48,95043462333967465282702058329360091313740981829943300),(49,19948751844240868136501252),(50,62871559003799854343397511),(51,2576153249561417222018420315463700),(54,62871559003799854209179781),(55,100066900312118),(56,7969898762884168753285),(57,140204511576223),(58,1085494517682479270),(60,626470505924139432409249947800),(61,905316444572688532),(63,871548477969045276132096270416),(64,1148521270884958367),(66,6678482552090996744340),(68,1906764406487333341657515841363975),(69,38365811920806453636391324482660539411576364630033),(70,314463369556634417250026561567),(71,14462598659849064669190),(73,99516675252369),(74,8892371093253319286929),(76,267426182051991750788048560132),(77,37056632180424777868648959363538632844),(82,68915449876284992429301785),(86,841834288957424684238159142931),(87,16846225624),(88,139100905914530),(89,76473671827125190546718744),(90,9335043398231032996002),(94,15089819494548301324294),(97,693273020434023943173495128069),(106,15717068780756244143063044),(107,8376927355219875934825392908984358),(109,1112506219103461523),(110,1900524955237865552257186933295277831304351161465650167814),(112,76471199675165843208708116),(114,9335025395928627650713),(115,316951036698848931723937767455),(116,9113664467040757555333),(117,7969952809929397239961),(118,12080382004),(120,711654512695975969),(123,9408947495606993428642),(124,1071984270166769830),(127,1067478469435760772),(132,132503634845858),(135,1148557009710866622),(141,716156463525953590),(142,13134545706772720951337),(143,8458210500013480715471594657038391),(145,1062179152141161841785389129750),(146,16510623945),(147,12617949347),(148,9408979020804318355618),(149,118209782390943),(151,1013406684725657759),(152,132501352480792),(155,583945811860391454229127441630674815229973),(163,2832485948174748750271705157234960057808625686),(167,15089819494550180372486),(177,6715339975152680247319),(183,15637839924),(185,92919202562076),(187,74357424264360896213958824),(189,8744747577974843482260),(197,109963309727760),(200,139103791972533),(208,38387195256937462955900969),(218,1013430876934627488),(232,119309226213430),(233,626467786025566774630070681732),(234,1080994217999302833),(235,140203907670242),(236,127555161366691),(245,107598235323386772274356229),(246,9335137994714801209506),(247,626470506219354899282010906793),(248,316948316947818711234459721753),(249,231981141728482844655400983932343267865469223761395716),(251,631422266376491896438263136413),(253,1139534412930891929),(254,103915527094429),(255,1148557008704086178),(256,1026915284316102788),(257,2924825),(258,1026919682631049348),(261,2150190453584585897409895756611588),(264,1148557009710989502),(266,252559716987521837668862312452),(267,1139546510713069736),(268,574473093752453557095543177385),(269,125733008043305150890836048),(270,8892344075503711551645),(271,9408965512753745215647),(272,2015337),(273,819750800968704134),(274,1035923583082487942),(275,1035927981531652230),(278,93997782959226897801060393),(279,1139510221728808984),(281,19275672138467955724088101795205906440),(283,1139494278540984344),(285,1892521),(286,1085478022457639057),(287,5152358509531364595707390000283801),(289,981897982156013608),(291,9408979023550210687004),(292,844304426490634183332369432593),(293,1044962114592628775),(294,38085074311364760144543774),(296,1026924081684324520),(297,1013430876934635665),(299,1135011022027219100),(300,1148555359906750654),(301,554662426235694077185341194260),(302,102266259734690),(304,255042247670922653255986462727),(305,7261835529744121302002566739337220),(307,693275741697817789794676277265),(309,126034501461787381667758092),(312,9335137994716411928752),(314,954862632442249232),(318,1022566885453503851782761398297),(320,27038962371691805735869221986840817531787568791556),(321,72844717445317222131302559),(322,93091014604860055328292869),(328,846777346132541585),(329,119860593524936),(331,1144045712428351662),(339,3910970979345934680080),(340,135252212474015),(341,9335138000214372622498),(344,119308286230552),(345,9335079425928003362948),(346,1139511321911615633),(349,8449514108801221148808),(351,9335137994713928704162),(355,93091900318794869966807076),(359,163425616602537183589726994436),(367,548888),(368,314474552489409757186391203893),(370,11363464596172608667668),(371,762606125262424593148619890729),(375,16576921686),(376,76473782548133026177761439),(382,1112516666678870180),(383,7969714103204348756103),(384,9335137996364538552496),(386,1139548159376588957),(387,11437260579666835849238),(391,6715326459403781218327),(393,104465886920854),(394,1139548710609199335),(396,9335137989766126354594),(397,1107989974220185750),(398,1148518522240155798),(406,693275741697817789794676293649),(407,846776247426293908),(408,9408875406123628560544),(409,8302007728900270194847),(416,114852675792886372512522269),(421,32947139568993738032529436),(425,139104999973021),(427,9335137989765186732189),(434,5172623588276476202631780512293021),(435,1085497268139057319),(436,93392766444406249623830548),(437,21270224100671354205007912149505785888),(438,19608222563472465505014597166687494185),(445,103365905481791),(453,140199545135264),(455,160630559239959010684460686724348699263001),(456,107598678076772488547999780),(457,77078097798411661318832287),(458,28409253977494771330067935834976720441966164361236),(459,9335137994716076212392),(461,1148550411030225055),(462,1139546501853659164),(463,103367843486942513972305945),(464,9335165022911514181800),(466,38085074311364760010285086),(472,3689691126247949647876),(475,1892553),(476,887298196832829572),(477,8265105231902651261080),(478,950348591616016516),(479,32947139744644019507281964),(483,1459212463857246212),(484,1139540462795194525),(485,9335137994715539505340),(487,7969952822025367494789),(490,16108019736),(491,1026932878649892996),(492,1026937276964839556),(496,1468220762757849094),(497,1468229558850871302),(498,8523404667332833484821),(500,77078097884006441846825117),(501,963883583378350214),(502,1035941177416278150),(503,1906764406487333341657515841339414),(504,13490380953),(506,16106569752),(507,314467903544966805623409025044),(509,21270000932261458332952081026184249364),(511,77078356160951372085706926),(515,626465669925654497727310176296),(516,72846340934460285912645768),(517,184724061036560),(518,140200350507184),(519,15053020595190753755202),(520,8265105231903792111768),(521,1144031963700273247),(522,8892344074404938490016),(523,3763487110841554223108),(525,846786653651262990050518294547),(526,5132006768030961708432519479427126),(527,15100870713),(528,119860593524899),(531,93998336330025563111178262),(536,7221379649562506723196548432937037),(537,8302025743848334467232),(542,693273020434064477219409018887),(543,84931392682915294410383382),(546,11437373169657520111635),(548,108203214755541699263078479),(552,72846562326915467196104877),(556,1144045712428294318),(558,1035950524204638342),(559,15369576601),(563,11437373172956122243091),(567,269902968788186869195566759980),(570,1085491220154228896),(576,127553550401560),(578,93695551328666361425813529),(582,8892375605650314944687),(583,1031442526463664276),(585,7969952817076222886035),(586,1139531116677685405),(587,103366241173525),(591,12544200349672429617172),(594,15369429161),(595,140199545004185),(598,125359158239381),(601,16108003481),(606,12617996333166656798742),(609,29319661174406345270697992),(610,2535603289261842429467073706270749),(611,131953543340048),(612,135256104828968),(614,3791296842547965806306443742599900221635870724),(615,9261373532570816012438),(616,107598678058756990325727277),(623,103367511535625029246705686),(630,8449622216635707965641),(633,1031441426146336915),(636,8892344074403931488409),(640,114852675792889671047356461),(641,102762974739760578751537172),(642,2596457943596933294784660747231252),(643,126035128804232467466305562),(645,126456051982423),(646,108202698242201285109932073),(648,100065826619446),(649,2596457949944125916191783693582358),(651,16510656681),(652,92362802372633),(658,103367511418528140332621849),(661,5132006768635978106135386478813224),(664,11437445230550093045801),(666,16980386005),(668,108202919607636518030991401),(673,9076761955201610662040),(675,93696436884972440863948831),(679,851273249178509469),(685,1085491217536663709),(686,38386604889070058491584537),(688,2555846082366163931527589801771038),(696,316950432235930103465864568852),(698,232759024658426834214059188244),(700,89767428043307229095829545),(702,9408843892471176093750),(704,17114734821),(705,1148541611380326557),(709,1032480683002470323365738094669),(712,871548477895258300936702566432),(713,21270224108092647469477738754936668191),(715,792729202801746073),(716,32040297760945562395926534),(717,309521886043736398337828888605),(718,846769649551138969),(719,2535541386516779351824868166516756),(720,68010268698602297154412704),(726,262474421489161483201370275844),(727,1139543212245549256),(728,131956026753228),(730,76775681952659250477670574),(731,2576175540340953888138649257287712),(732,4237604393010014409053639395205983208064327762),(733,2393557092255555536847344857432084),(734,9335065929974743187652),(737,21270183535851542254262790756862754836),(738,16174882969),(739,2109620692289638961272484285153300),(740,46524764912514075635050019950212218886),(742,2393596711173106243296563449634854),(743,56494340006368608151984496294695583748),(744,389300641935232441916208542080267184160785),(746,8892375592454497632431),(754,130857454854370),(757,13208364209366676987945),(758,127008962560166),(759,14020097521897922011165),(763,8621046651157975999391358970568708),(784,63643727174469558561684245861741551638),(785,15369691337),(786,1148555359033942175),(790,1639370194458083372),(791,1639378441399271468),(795,841837009926003066741935742996),(798,1080994217999302828),(800,1135037413527748780),(804,1648378493358686254),(805,1648386740299874350),(815,16175005865),(818,8892407134143825543328),(823,15369773257),(825,8892402629996791070865),(831,2596462899286431431994423353262112),(871,1049455823313764505),(881,100617461932180),(890,15571017941),(892,76775681939149551442460846),(909,135802303979684),(912,1148550408278655136),(914,9408947495606255190178),(916,77077913358019462908272821),(920,140203706269886),(921,8486322015906839584791),(924,521333856346968486605893632832625179025430),(927,1787965337157812228),(929,1823994134176776196),(930,1842008532686258180),(931,126035128849273411341033549),(934,765085634516693075998571724820),(935,3547445),(936,124825944559043676800860182),(937,15570288694),(938,15638102100),(939,9408947495607328972962),(943,21270000932261458332952081026183856148),(945,3514649),(946,3547417),(949,10737934397),(950,3514653),(951,3547421),(954,3514655),(955,3547423),(958,693272719272588296476533399572),(961,262463237744553761983627837444),(964,102763306749625409194074141),(965,93091014622876103306788905),(966,3547433),(967,1769972931565568044),(968,9408924967160140701858),(969,1783483730447679532),(971,1819512527466643500),(972,1842030525603495980),(974,32039854998555396720312336),(975,14794766178158820032578),(978,2531609),(982,1026930671908069381),(983,1085470875162247327),(985,3481959),(988,3547447),(989,3252537),(990,16510623897),(991,13490266265),(992,1022566885453503851782761398294),(995,3252551),(996,16174735529),(998,762606126775057607192803090452),(999,981897982156128310),(1002,126035018231867610875183154),(1003,14610298737421724516418),(1004,127243944051482240049889330),(1005,130568490055422470280331314),(1010,103915996545052),(1011,314474552673922235021151223861),(1013,12617900199),(1015,135255501119641),(1017,103915996954786),(1019,19608465937529708881334058695130341396),(1021,981901280825409620),(1024,1013431975908999321),(1028,3514721),(1029,131951194325124),(1033,3514711),(1034,109962504962072),(1035,3481957),(1040,3449191),(1043,1384515),(1045,631425591254555267487008948396),(1048,819735405523927094),(1050,16175128792),(1052,1035947774888738918),(1054,1008886589873487968),(1058,9335137989218249908424),(1061,69290715366361634087091191132642312261),(1062,8412530547011919970441),(1066,106692426519498125118128222),(1073,124522606299482950872514580),(1074,17613609726801645310645872814238875652),(1075,15089828501747556081668),(1076,11274756136),(1079,9335178533160573698252),(1084,77078245480486929828659406),(1086,871548477895258300936769216537),(1089,9371648620261259255829),(1097,17114734823),(1098,3969690553638714945877731433676775144420655140),(1116,1491011),(1124,17614238573116594006839822205619388460),(1128,139104395829405),(1145,11812470845),(1147,1148550408748392593),(1149,140203907670238),(1152,389300641935207681905832873525591345864708),(1153,140204511707326),(1157,15503794329),(1161,84628054247701536751951879),(1163,38388006895680449608409117),(1165,140204712763580),(1168,103366404595866019574505497),(1170,84628017489329076144701465),(1185,119989097627488584571437060),(1190,21104030021517404974869058380454166548),(1191,1139511322381402272),(1199,108203214755541699262930991),(1212,119989023840511190087385094),(1217,123314344747336099095494722),(1219,9335079421529151520928),(1221,2109620692288900960889202582781972),(1224,14497153193),(1226,1866199586675050582155596822396948),(1227,1866199586675050582155596822380552),(1233,9335165022361691324597),(1240,693273021577830168731614085127),(1249,74357424264358147099312296),(1257,28317776302989068642133190450579977017154502541316),(1270,123615875086332472095555588),(1288,103366958043227526810714191),(1290,115457138711705835902058558),(1291,316951038063912497879529742367),(1292,103367511432038939215175702),(1293,140200551743650),(1294,174245675710953281637096638110207630901268),(1295,2150128559605231334346751075393563),(1296,3416421),(1297,11363577188362450542617),(1298,99517748977812),(1299,3383639),(1300,3383607),(1301,1785005566613209172068741805162504),(1302,2393542236369772647757286555721750),(1303,14093884498192760234015),(1304,3416445),(1305,106692426510490925729022012),(1306,21270183535851542844599138460688384080),(1307,21270183535851542844599138460688384032),(1308,2596457951153199336783898911285280),(1311,84931392682915844300881942),(1312,849265557261894903890207760406),(1313,12617996333166656643094),(1314,93694961032856553415680031),(1315,140204713017564),(1316,3383679),(1317,21270224108100204141402147512174231612),(1318,2596462903820604222816333502840863),(1319,1080963976730959895),(1320,762606125262424593148619759641),(1322,139104396026076),(1324,105014904504479),(1326,119309091897396),(1327,14563876948),(1328,14563311640),(1329,14563876960),(1330,14563409944),(1331,140204712886460),(1332,14497161385),(1333,810732052009091112),(1334,70126147164355531113824388),(1336,15287257897701094429302128057864323084),(1337,1769598),(1340,3166850113202627131669033295454382120826470417),(1341,70126146997714097825661088),(1343,15503917257),(1344,3121461),(1345,117110270763165),(1348,102266461036706),(1349,118757859328030),(1350,3416405),(1352,128103306002456),(1353,3449173),(1354,7748727258272121498166378772488214),(1355,7969898751338826875015),(1356,140204713017532),(1358,16175005897),(1359,135802303979668),(1361,119309092462644),(1362,954868135906754644),(1363,132503768998048),(1368,1139543212245614780),(1370,1080948033208352820),(1371,262470492037476332793191841836),(1372,1761481),(1373,14497153110),(1374,1769655),(1377,132503903371433),(1379,139104999932085),(1382,139102516584605),(1383,1761493),(1384,19608019637851744244579809760379093014),(1385,105015844151461),(1386,3416373),(1388,84931429423264009921380372),(1391,1785062519713513823478733091405844),(1392,14563876950),(1395,855784546259771542),(1396,3514709),(1397,2089192),(1398,105015642783906),(1399,1085495064887853192),(1402,3383655),(1403,2089176),(1405,8302007725051375820960),(1406,1044934630963486856),(1407,1148550408412930208),(1408,63477573699765219608126880083576602646),(1409,21270224100671354684636769964616515616),(1410,8892402610751847866504),(1411,1085478022457639048),(1412,139100033360025),(1413,15503990937),(1414,900803498021822473),(1415,1139510222399996052),(1417,8560320698775009566884),(1418,135255501217993),(1419,93091568128783305247465492),(1420,3449175),(1421,140200014921894),(1423,3449143),(1424,314474552489270129103993036825),(1425,2596462902913098066241086680350758),(1426,88517128732700),(1428,76171182117838041390874820),(1429,1139514621721690274),(1430,21270183535851542438748247541600976928),(1431,93091568025198314727579684),(1433,135255501316309),(1437,93696104730989123407880230),(1439,732891939054749636707565772838),(1440,9335079442970970595496),(1441,102762273731957281459183645),(1442,314474552489270129104798400543),(1444,1085468126383177885),(1445,1900775),(1447,105011816611870),(1448,21270183535851542438757256940415844384),(1449,1085498367650955437),(1450,2596462895357238023783994054197280),(1451,1900727),(1452,11474298200596664598550),(1455,232759326963731764562383650841),(1456,96767896182941),(1458,93696104726487173115076646),(1459,76171219038349435975631020),(1461,115457138711705835902189662),(1464,11363577185613537116185),(1465,316950432235930101266975703069),(1466,14647012062339038109700),(1468,2596457951153457568679633971986452),(1469,1020101282609553472421054029844),(1470,15571099801),(1471,900805693085523989),(1473,99517749108884),(1474,93090424309049696622772249),(1475,314463369482712331315556114457),(1477,3481897),(1479,84931318868916302095351828),(1480,89765988985562362099712008),(1483,1785067471473744751977227037753366),(1485,19275672138467955724196192034754838548),(1486,314470321470415540720478142508),(1489,1148557009711120574),(1490,12618144956902162473030),(1491,693273020434118520414937350149),(1492,1148557009375371469),(1493,16107905237),(1494,9371909852130196578344),(1495,17114661080),(1497,314474552895283167754157989920),(1498,15570903193),(1499,309521885785468468857410125844),(1503,3099395315889445421062),(1504,7896161325634938413108),(1505,93998262389909286474366996),(1508,69823731201487537983512728),(1509,8458052038247732569181269674049613),(1511,21103725755664602793293956060455157782),(1512,128106594992180),(1514,140203303542985),(1516,963859941059395735),(1517,855783445875654801),(1519,1139536614303170741),(1521,1148521269945434257),(1522,1843415),(1524,1139548160853319868),(1525,102763306749625409193877524),(1526,8265145769249180598430),(1528,16510623957),(1529,135801900679222),(1530,1974503),(1532,963857191877664901),(1534,1085470876571549856),(1535,9076811514592278274246),(1536,2393611563733162676467502080507924),(1537,900799093062967305),(1539,77078097884006443725979810),(1540,824255499704991901),(1541,8855450585157538005193),(1542,1035945576267300947),(1543,9335065929974206242976),(1547,1148553160883462334),(1548,8707894637619112747177),(1550,8412679160296561352741),(1551,9408911461862038323366),(1552,1085468127658262688),(1553,132503299268768),(1554,15100993689),(1556,1108016912255041711),(1559,108203214782563847118823462),(1560,963870386419851397),(1562,132505648136244),(1563,140200014946454),(1566,1892552),(1567,9297978755151536250903),(1568,16175079625),(1570,99517748977817),(1571,15503990985),(1574,1107986125593763990),(1576,140204712845471),(1578,157906306158329487247986210662206088093716),(1579,693273020434127527614594883592),(1581,102762421323925919113617413),(1582,767558489734897463723628347399),(1583,16576921702),(1584,88521222373392),(1586,1639378441399271473),(1588,103366375415956),(1590,767558489734897463724165423142),(1593,9408924972660920287408),(1594,103367511432038389324652566),(1596,107598678076773038438522948),(1599,68915449876284992362192921),(1602,89464347826474012186419205),(1603,140200014921878),(1604,100067436838928),(1605,139649856028688),(1606,115457138711701987074228283),(1607,767558489734897463723427094553),(1608,1107986125593870486),(1609,1085471976418697361),(1610,11437373172956055117849),(1611,140204712902846),(1612,106393626023868793803636768),(1613,2542568099300901199494519804879232591740412044),(1614,2576083914037667158376979762454536),(1615,16174981321),(1616,15237542093418975084594),(1620,76473782548131927001776290),(1621,21270224108098389977810386484313161760),(1622,2576175539736011340464119670374431),(1625,2941239),(1626,119688342092277903713206338),(1628,1004420927826411550),(1629,128452205509045803070816264),(1630,93996048654502607250948104),(1631,17281748935912820717348933904443293704),(1633,8302034751047723458720),(1634,8302007724501753921695),(1636,1139548160853319900),(1637,1139543209158131872),(1638,1148550411634221218),(1639,2576153250166027710283027342082068),(1640,135255501234377),(1641,21270041497080665636292930020198055958),(1642,37222603058978762911321896711393214600),(1644,9408979023553701068962),(1645,7010609527005029589137),(1646,972865490711117959),(1648,8412530547011919970436),(1649,1148550407741759641),(1651,16510755045),(1652,115457138711705834291388478),(1654,103366958029716727928627222),(1655,9408979023553700995234),(1658,140204712829085),(1659,1139514621787815964),(1661,1892581),(1662,1085497817962102972),(1667,990910679573217413),(1668,314474552489265612859512143894),(1670,93694038668630719277031449),(1671,693273020434118520415205924886),(1672,11437508280944943357974),(1674,103065206037019005284663316),(1675,6715425574331791884309),(1677,1148555360108077278),(1679,139104060407965),(1681,139104999932061),(1682,1031427680908943508),(1683,8449581680390569533588),(1684,1148550410023714975),(1685,1013429776953188487),(1686,119688268305299409180672066),(1688,93696437024583479422345241),(1689,16510525593),(1690,1022566885453503855081363529753),(1692,15571026135),(1694,15571099863),(1695,1013431976714764445),(1700,8892402627796626907281),(1701,8117382631936224346260),(1703,693273020434118519865450110998),(1705,93998484012079937745469490),(1707,16510755017),(1709,1468229559052197894),(1711,8560320698774741164228),(1715,140204712902839),(1717,135252682399907),(1718,17114603673),(1719,124829818654540477128917014),(1721,76473782543651418662207660),(1722,6641539518845151330325),(1723,93089354384378223936118804),(1727,16510754985),(1731,131952201162780),(1732,88521356574736),(1735,1148517422124515488),(1740,693273021577830175329086578713),(1743,12148039828),(1744,810733705034899477),(1750,76775681952659249403863214),(1754,15101141161),(1755,9371648634557662142485),(1756,8264843990133075779605),(1757,1107986125795016852),(1759,13490380969)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1399935 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14e2092c6c50249 0x1ec440f830d0972 0x2cc0144183841e 0x22441fb889f1522) (w 0x225c62388a1024a 0x12dc24c8bc1111a 0x135426c84d704b6 0xeba059c0e10002)) (q (w 0x21b20eac70903aa 0xf0c2018a7900ee 0x205c3b6811d0782 0xb9413f87a90f56) (w 0x115c0ea833b0162 0x1f3c22184691002 0xe74437823f0a1e 0x2364607860d0d22))) (q (q (w 0x7a40e58b7d0dae 0x23f44bb8511083a 0x16cc612841f125e 0x23a41bc8a44823b) (w 0x28a46078839198a 0xfdc17587a30396 0xe7616286ab03d2 0x754522833b1785)) (q (w 0x2a2c607869106f2 0xe7429581cb0dae 0xb145be860d047e 0x107c16f84b7023a) (w 0x16cc05980e10e22 0x135c12d8c470d56 0x47600084d509b2 0x2cc08e8bd116f9)))) (q (q (q (w 0x135426c84d704b6 0x1b044d6411d8002 0x25444b583f70dae 0x3094070811d126a) (w 0x136426b825b0166 0x96a070c00109aa 0x135426c84d716fa 0x183430389ee823b)) (q (w 0xe844d9411d823a 0x38408e89ab0dae 0x2ce00084d50166 0x207c18384b90bbd) (w 0x268a070c6b90f62 0xd7436b8c410cde 0x136426a8897113a 0x476059800109ae))) (q (q (w 0x1b6c30380550dad 0x135c26a89a90b8a 0x1b5c337821680ab 0x75448281fa83ab) (w 0x1354059811d00aa 0x197c4f140b38002 0x426b80b309aa 0x4746da8814823b)) (q (w 0x2cc00084d909ae 0x26446da89e28167 0x32cc2ef411d8cbe 0x96e3a8875a83ab) (w 0x88a1cec1e705d5 0x17ec03a8039051a 0x55c25684028073 0xa361b785d08447))))) (q (q (q (q (w 0xfde00280390015 0x1d401c80450809 0x11ac1fb83d91792 0xe3c3458b968073) (w 0x227203ac10d0d7a 0x41c7c4d909ae 0x276a1f8c3f107b3 0x117c4ee82a10342)) (q (w 0x34446083e51612 0x24ec4f3897112ae 0xfc400084d700aa 0x26a202ac3d90166) (w 0x15400083d989ae 0xf9632185ea80ab 0x1b5a1aac35504a1 0x15435f800109aa))) (q (q (w 0x8040dc8c3080ab 0xbdc5c1815702a6 0x309436b8697109a 0x2dfc44b415389f6) (w 0x454213854682af 0x1692100c6bd0abe 0x49444b43f18366 0x345c1bc836c87ef)) (q (w 0x22846ba85f507ee 0x368435a8c470086 0x223444b889f111e 0x1612021c41f1156) (w 0x13e420e83f7847e 0x6d42d1858712d6 0x16c220ec53d0382 0x12dc27c8c0f047e)))) (q (q (q (w 0x14f426a81c1036a 0x18408b830c847f 0xb14116820f00c3 0x26b42fa80c101a6) (w 0x26dc4d789ab12a2 0x8fe24d84d9047e 0x24d427c840707ed 0x2c2c285841d047e)) (q (w 0x14f40e085a3036a 0x10c612841f096e 0x22da0e0c4d509b2 0x254211fc94b01a2) (w 0x25921fbc8bb01a2 0x34446244079106 0x344461441d92b6 0x231c030442792b2))) (q (q (w 0x30406982c5045a 0x1af424d84d901a2 0x31044b085f5041e 0x242c20e8c25047e) (w 0x29aa030c42707ee 0x101c03088b301a2 0x161c05980430382 0x136426a8055083e)) (q (w 0x1bac1a940438002 0x1843de8da080c3 0x2cc02a80430d7e 0xb6c0a982368087) (w 0x15405b84b70086 0x10e059800109b2 0x225c014869106a5 0x14f41cb89b308be)))))) (q (q (q (q (q (w 0x368422f83f680c3 0x10c05984d900c2 0x8ba021c00100aa 0x367c0fd4061816e) (w 0x426c804300c2 0x10e02a80b3016e 0x426a84d70239 0x2cac19740018086)) (q (w 0x24ac3268c1e8087 0x16c202ac1db03be 0x288401340618aca 0x4fa013c1e915aa) (w 0xda417540b3947e 0x2ca08ec2c90202 0x26ea059c48b0202 0xe1c0874101988e))) (q (q (w 0x7061db8c3c82a7 0x30220fdc5411a3d 0x7fc533422f8386 0xea405a83ae83ff) (w 0xac13b8204816b 0x15446694237848a 0xa3e147825c847f 0x972164c3150e15)) (q (w 0xaa42a1427384e6 0x84429f857c8553 0x25fc5a786c703fe 0x852108c8d911fa) (w 0x92c54a42158916 0x852125c39f0f82 0x34d43e084bf06ee 0xbec45c86bd144e)))) (q (q (q (w 0x29241254215821a 0x92e2a8810d144e 0x2c5218ac6ad0f99 0x122c06e432f8bfa) (w 0x15441b984bf0cf6 0xc3410682fb1172 0xcba06ec2c50d7a 0x14243fd420d8d82)) (q (w 0x4400a83b8865f 0xd4e1e983d10842 0xe7a085c10b0879 0x289c3e082150082) (w 0x26ca020c551021a 0x1ad45804215841a 0xd8c16481fa872f 0x43418742c98a82))) (q (q (w 0x4a62fc8128861f 0x2cea1dbc48b0835 0x20d21dcc3770412 0x45c62e43d194c2) (w 0x1bbc31a8282822f 0xf52141c70b0e1e 0x2b5418a43d3906a 0x136c26a83d287ab)) (q (w 0xebc14a80b087a7 0x1c5c0704407875a 0x16ac3c58ad50306 0x60e10782c50bea) (w 0x29ca20dca691289 0x1ee4298441d89aa 0xf41d3882506de 0xd0c19e82a10676))))) (q (q (q (q (w 0x232c0c1c1a10306 0x1a5422f80e513de 0x27e4453831f0dae 0xf4c20e86b507ea) (w 0xfd626a84db0836 0x106e3138a210721 0x22ea1facc9f07e9 0x3944d5831f0306)) (q (w 0x29cc34a83a1126a 0x1ae416d86d70cbe 0x26cc26a8abd12d6 0xf4c1fa89ad112e) (w 0x1b3c4b0418389b6 0x1efc4d943d38db6 0x1b6a1e9c8a707a6 0x254432f83f58d9e))) (q (q (w 0x327c44b4427993e 0x60c1e98427087b 0x2b9a0c1c4d509b6 0x253c6b383ff030e) (w 0x1f021e9c38d0d96 0x96c09f4427841e 0x96e08682c5041e 0x1ecc18a80cf04c5)) (q (w 0x1ec43da8ad51716 0xba2234c31f058a 0xdc433d87990686 0x289c69a84bf06ea) (w 0x36643ae875b15aa 0x41c06282c50642 0x2f6418e449b8aa6 0xc760ee81db11fa)))) (q (q (q (w 0x17c42fd845707d5 0x3c0ed81df00aa 0x289c26f82e8801f 0x4fc3ae875b15aa) (w 0x43419081a5018a 0x19ec1744055858a 0x2b5451384bf1486 0x76e09f875d0eb6)) (q (w 0x35da1f5c76304cd 0x20bc001878f019e 0x1a14393828b0c92 0x12f425f844f0076) (w 0x1dd4409885f030a 0x1ee40ad815d15aa 0x291456887b10f6e 0xb141bc8115063e))) (q (q (w 0x33e08a84268077 0x325419081230f6d 0x69412d4123822a 0x33c49a425b818a) (w 0x19340078d1a8517 0x1b1c37587110252 0x4545ac8a44801f 0x66c01d412986f2)) (q (w 0x434196403b8aa2 0x7d60fa82f28337 0x2b0c1788a590d3a 0x23a213c35d057a) (w 0xc0c286470c8a 0x17c3ba885f0e4e 0x1a14245805d00ae 0x80464e87b70f72))))))) (q (q (q (q (q (q (w 0xde4191820f090a 0x286c028408f820e 0x1244351405186c2 0x7760ee81df0842) (w 0x14bc50d857f180d 0x14454c8a670c6a 0x2ea435f86eb03ba 0xc7424d888a83bb)) (q (w 0x12dc48e88d31162 0x1afc028801c83bf 0x740ef88f8803b 0x7740a9810f0a16) (w 0x33d439b88611a66 0x161c25b86f7001e 0x3e35f87110306 0x22320a9c7a30f15))) (q (q (w 0x221a0eec8b300aa 0x22820efc8ad00aa 0x2bda18ec8c500aa 0x21a2227c9b309e2) (w 0x1a0c56c449b863e 0x113a0edc1db027e 0x108466c400f801e 0xe3464b8d290aee)) (q (w 0x113e0078ba90d7e 0x43446187c102a5 0xb140ee8055041e 0x1464453897b02a7) (w 0xc744ba44b9914e 0x15225cc50b0972 0x91c44584df8d7a 0x12e42e981ff0422)))) (q (q (q (w 0x299c19d8cf50e22 0x13c40ff86148423 0x84457b8aeb1ad6 0x325c2a486bf1a66) (w 0xef407984b483ff 0x108400a800b0022 0x25aa005c63906a6 0x4530817300aa)) (q (w 0x13c412a83d30a16 0x7fc11d8af707fe 0x291c533833b0016 0x34cc67a817d0e22) (w 0x15dc2a486bf021e 0x16c2005c38d192e 0x1afc087800b0a7e 0x25841c68c970aee))) (q (q (w 0x2e0c1800f089e 0x1c1c68380ff095d 0x1e8c14588de801f 0x4624d82c50f16) (w 0x23144fa803b127d 0x563588c5f11d2 0x26aa02accfd0e11 0x104c00a89350022)) (q (w 0xcec4b58011896e 0x1a4409a82df00aa 0x1c2420d87b081e7 0xcec29886ad03d2) (w 0x5400889351356 0x3cc1b7896b0d22 0x2af441a813505be 0x34cc34a80e50db6))))) (q (q (q (q (w 0x2462008c4f5193e 0x24ac47a89150342 0x14c2079c2a10212 0x23d448a891908d2) (w 0xeb41b78a591162 0x3fe1b0835101e6 0x5ce384866d075d 0x296405880970319)) (q (w 0x59c47e811b1062 0x5cc1b0835101fe 0x6dc07483d701b6 0x394007853f0022) (w 0x1a4434a83a1108a 0x20d455e8c9f0db6 0x151a007c4f51a66 0x221444f801188d2))) (q (q (w 0x77c0a9820f1156 0xcec1b1831d03ba 0x25e24d84b70826 0xc5206dc3790245) (w 0x206c3c6874f190a 0x17d40f480990722 0x26610782c50d5a 0x5464f89351356)) (q (w 0x1c2c38485410c4e 0x1ac4348849b012e 0x5636288b90d82 0xcec67b80c503b5) (w 0xe441018d4e81cb 0x1c242a08627116e 0x1ab40f480e50e16 0x24bc083819f0a32)))) (q (q (q (w 0x2364448897312ea 0x1a4436286c1002a 0xaaa00ac4b70826 0xde41ed80f91256) (w 0x1f0452284bd040e 0x39608a8a29144e 0x3a646189eb0075 0x3943d1878b13e6)) (q (w 0x7740ef85d30bf2 0x104c19d8363012e 0x126c16286bd096e 0x223204bc2fb1172) (w 0x252446a88b301b6 0x221c008888481b7 0x23a008c20f1156 0x233c456808f833e))) (q (q (w 0x1af425b841304b6 0x227a072c2fb1172 0xea008c0e50022 0x27f447488c513ea) (w 0x39617d88b90d7a 0x22ac443803b1109 0xbec45c86bd1146 0x353c3d283148077)) (q (w 0xb1445d80f9818a 0x239a07fc8df021a 0xec07f89f301d2 0x36c00880e5041a) (w 0xbec45c849b0d7a 0x24d430685d48023 0xee47a824306ae 0x27cc473808f113d)))))) (q (q (q (q (q (w 0x1af425b84130132 0x105a047c2fb1172 0x4fc48980bb0192 0x67c2218d350eb6) (w 0x1ccc41c812906f2 0x23c4fe88e91142 0x1bbc37680f30076 0x234468f870b0c4e)) (q (w 0x25c00885410592 0x12dc20982fb0936 0xee6ab88968023 0x1d6c07c8a271485) (w 0x22ea047cd99020e 0x237a047c08f193e 0x12dc209808f1aae 0x23c6ab89aa811f))) (q (q (w 0x146401d408f8076 0xee00a84c9011e 0x5da047c60d1629 0x23c4b5854315da) (w 0x347c38586350d3a 0xec2a082c906c6 0x4625b80150022 0x4400ac3a119cd)) (q (w 0x274c0204011801e 0x1f0469a8285050e 0x1d743ad8ad51452 0xcf408680b3027e) (w 0x77406281a50686 0x2504459893d111a 0x1af425b8949175a 0xbec45c849b058a)))) (q (q (q (w 0xa9c02d873e8077 0xee413283730f26 0x2cec11a8445022e 0x6842fa84690132) (w 0xb1435e820f0af2 0x1060f482fb1172 0x227c02083d11141 0x445188ab110a)) (q (w 0x8d402e826280b7 0x15e40f485f50f66 0xc3446788c30f6a 0xb1435e820f04b6) (w 0xda418a4097821a 0x2314059c0c5034a 0x2cc45d40db93d2 0x37469a40e5841a))) (q (q (w 0x1d6c56a8a29144e 0x3140d2813f0eba 0x27cc4f588c30aa2 0x43404b80db01ca) (w 0x126c162803b00b6 0x245404c89188077 0x347c141862711ea 0x150416481b106c6)) (q (w 0x24d201dc49b0076 0x16e49786c5011e 0x44488a611579 0x36e64f896a812f) (w 0x300c0a240dd8d8a 0xaa43d582b50ec6 0x12dc19d80db05ca 0x36e0d280c5011e))))) (q (q (q (q (w 0x1b5402a869d02ed 0x174c06d896b070a 0x23c45d808f03d2 0x26aa02ac05b01ba) (w 0x1544b986c5011e 0x2fca02ac03b012e 0x2fd44d6405b8d8a 0xec02a805b011e)) (q (w 0x15428c843c80ab 0x23f434882a880ab 0x6c41b182830e16 0x12dc01d80550a82) (w 0x3e00a800f0022 0x60c0078c9f12a1 0xacc38440118016 0x5611b82450056))) (q (q (w 0x348a015c00114c1 0xac32f403b8a82 0x1d6c68788ba8057 0xac4b5810d0f82) (w 0x327c3e489b70aa2 0x81c6bf86910076 0x183c0ec8407032a 0xc844b54055857a)) (q (w 0x1f2400a80550056 0x1a4430782bd193e 0x12a42e5402b9afe 0x16e3188a5500ab) (w 0xaa047c7c110c5 0x35fc32f869300b6 0x4464f89510c1e 0x752008c00b0306)))) (q (q (q (w 0xae5cb830d0d12 0x2e00580111419 0x232c02084b313dd 0x1a44360803b13f2) (w 0x25e4ff88a71a66 0x26406dc21513f1 0x2cc46581fb0c4e 0x37608682c513de)) (q (w 0xec2788607015d 0x37412d88cb1366 0x1ad424d809701b6 0x2eac36b4097928a) (w 0x2c04b897b0d8a 0x29a2005c0110306 0x2c4d9809789e2 0xfd2005c01112c2))) (q (q (w 0x1a34015401189ea 0x2f7c10b402b80ea 0x73a057c35d0dae 0x32a431a866b1936) (w 0x1a74017870905e2 0x12ac1d382f505f2 0xd545a086d50212 0x445668987042e)) (q (w 0xbe1ae8127015e 0x1804673869300b5 0x2ba017c0af005e 0x2c2c3802f1756) (w 0x64425582f480b7 0x197c6bf869706ba 0x36e02d800b0c1e 0xa6c220843719a9)))))))) (q (q (q (q (q (q (q (w 0x18f412083a70712 0x7d41798a8904ba 0x1c3c05a869d0dde 0x268c36a8127158e) (w 0x12ac0c840dd86ba 0x396692860917be 0xbd4127869d1ae5 0x1b5c29f84ab0086)) (q (w 0xd7456689a301ba 0x248c1ae80e5006a 0x161c005805b01b6 0xd605883188017) (w 0xaa021c10703b5 0x16e107802b821a 0x16a06dcbc31929 0x26a202dc6b90646))) (q (q (w 0x327c4f140dd8016 0x2e29a800b01ba 0x37649a809912a1 0x43c533891b065d) (w 0x1afc00e8051192e 0x1a4400a40e59212 0x5630782bd1afe 0x3a600580011349)) (q (w 0x400580e51389 0xf2423587fa81e7 0x22f433b836311a2 0x26402082a10c4e) (w 0x3a44e0849b0342 0x2c00089c5126e 0x3fe10b86d481f3 0x1fea087c6c51aad)))) (q (q (q (w 0x1bb418240398072 0x22f41b188d10072 0x226426a810d0166 0xb144df890b106a) (w 0x43c4b680f90936 0x27143aa80ff12a6 0x3a44de80f31392 0x2c00089371376)) (q (w 0x135412d8a608073 0x254c1d0849b0da6 0xd8c1ae896d117a 0x24dc48481ed021e) (w 0x3a4000800b0c0e 0x400589c50d72 0x3cc5a589be81e7 0x26ec07480390c0e))) (q (q (w 0x1c2a01cc00b0002 0x18c1b184651932 0x31406488bd0b5a 0x12242458143027e) (w 0x6541ef875b1006 0x101c5af87c107de 0x5419082c5040e 0x271415e807912a6)) (q (w 0x25b408689c90aa2 0x226457584d50d22 0x29a436a89bf0776 0x12dc11d87bf0c26) (w 0x3a448489c1130a 0x8a400580011376 0x7bc4e240158072 0x182c28b8a690d26))))) (q (q (q (q (w 0x2c00080e9002a 0x407240158072 0x3e44a940398016 0x40430680ff137e) (w 0x26f400a858701d2 0x2c00080391392 0xe4092896c8073 0x54005800101d2)) (q (w 0x9c415780b08073 0x2c484803903da 0x271400a80e90002 0x3a2005c00b0002) (w 0x2e00580151b6a 0x4545208621072d 0xed425d401586f2 0x49c47c40398766))) (q (q (w 0x1e602e886680c7 0xe601c83b713d9 0x336a061c05d0185 0x3a61b780e585a6) (w 0x343a079c1111285 0x3bc04240f9821a 0x3fe1b38b06810b 0x182080c1fb1175)) (q (w 0x3744d540618ade 0x189c08040dd935a 0x24d44db80dd0082 0x2bdc4d689ab135e) (w 0x25aa020c95109ea 0x2542088c4f5157a 0x10608880410936 0x189c26d825b0201)))) (q (q (q (w 0x26b44d480dd112e 0x254435e8041126a 0x40600e8cd881bb 0x136c36a8615001e) (w 0x24144b588970d8a 0x254406e80411352 0x21a41928896801f 0x14d44a88041001e)) (q (w 0x3c01789b2801f 0x3c27780ae805f 0x52007c1c1005e 0x114412e40158abe) (w 0x1bc4379848d0bce 0x193466682590d32 0x13945d7402f870e 0x5fc0c0813e8083))) (q (q (w 0x1374066813e81bb 0x46e1a38b508223 0x34c2091c20910c9 0xd3408441298d6e) (w 0x308c3d7812f02a7 0x34468a8788825f 0x44aa41678d4e 0x1b14154417392a6)) (q (w 0x606062804282ff 0x60e29a81251349 0x60c0008125134d 0x2c3449a418397ca) (w 0x138c2b48cc2831b 0x84c1ef802a83ab 0xae4053402b8d7a 0xdc2e740a788fa)))))) (q (q (q (q (q (w 0xde62d813f028a 0xa4c1a98533095d 0x7761a282e683b7 0x77e4b7800112d9) (w 0x52e0a4814b1b75 0x2d220f7c6c51899 0xb5c08441fb837e 0x36a0ffc9c3075a)) (q (w 0x120c5cd40db858a 0x4d41c785270407 0x84e3078aee8423 0x3d210ac60114d9) (w 0xaf40ec40f586b6 0xf843e3879283b3 0x8a629d85a0842f 0x134a120c0c112f1))) (q (q (w 0x1cc434d865307da 0x18a121c6c90e5e 0x3232031c8f906ba 0x17dc3d4424786e6) (w 0x168a12ac2c50f46 0x14dc2574259886a 0x10046af8b2884b7 0x94e23f825284e3)) (q (w 0x2c6a141c1050659 0x1361688c37009a 0x6d42d485651815 0x10a142c4f70b46) (w 0x170a021c4d9019a 0x1d3417686870d1a 0xd1c0b342878d4e 0x14640f4811c82cf)))) (q (q (q (w 0x146c507411d8176 0x13c44db428b8002 0x8e65c882388537 0x93c13682770df1) (w 0x9de14d8a7284db 0x7f214dc6c519cd 0x184c58a42ab855a 0x74e01881d2855b)) (q (w 0x1052159c5ab1315 0xd1c17242b98a66 0x112c2cc42c9818a 0xb9e30086da85a7) (w 0x1b62159c1e90565 0x17144db42f189d6 0x15c21783b085f3 0x5140b8849f015a))) (q (q (w 0x1db4574813f0186 0x34e202bc0c70ec6 0x5c627380ad8c1a 0xc1639a85511955) (w 0xb34222848b1aa5 0xc7614e825c8633 0x12640b9817112c1 0x25820b9c95112c6)) (q (w 0x25440b98953193e 0xc0623b830082e7 0xc72197c33b02ed 0xcd433b867504f6) (w 0xcf66da841e863b 0x89402580450145 0x199c13c809b0626 0x2bdc36a825d08b6))))) (q (q (q (q (w 0xb5c16c872f0e5a 0x95c0dd89c30d3a 0xb0411783ad074e 0x12e1c388930d7e) (w 0x154435384d7199d 0x1a9c241875e8137 0x36840d280a38a36 0x89644784d7116a)) (q (w 0x5be35f816f0da9 0x1a9c28d8a330b19 0x1afc60b85e4845f 0xb5e165812284f3) (w 0xb660df838b0b2d 0x29a21a1c0b70275 0x1804369434d89ce 0xd5661a896086a7))) (q (q (w 0x8940f88b6111ad 0x25542a886b50906 0x2a8c273851b111e 0x1cd447c895114ba) (w 0xd540b9816f12ca 0xd9e19d830486af 0xda635a87391429 0xe263d782af03f9)) (q (w 0x235c0d888f906ae 0x223c35a848303e2 0x297439a82250a36 0x139c4aa85511546) (w 0x5bc4b2835512a2 0x4341b4416f82e6 0x5bc4b042258aa2 0x3024155829082df)))) (q (q (q (w 0xc1c12f82d68523 0xaae1b78a590616 0xafa076c16f01d9 0x164a0b7c2af0162) (w 0x18446a442bf8aae 0x120c0f842d788fa 0xb0433941f18a36 0xd5e378887886ab)) (q (w 0x148439a86a90235 0x2c5c5a1411b8dbe 0x2a34406874f01a2 0x9bc147438b900a) (w 0x6340a0426f866a 0x226c06288be831b 0x2e94530428f92aa 0xe5e58c85d9071f))) (q (q (w 0x2ac1958303059d 0x1f6438082e30046 0x286428d83df0942 0xb7c53085db0906) (w 0x1ad42a884d50dbe 0x2c6442c8a31151a 0x1cd442d83971042 0xe3e2eb838e85c7)) (q (w 0xcac18182dd059d 0x1f6438083c50156 0x146c1ef85c10942 0x176c17184831432) (w 0xb7c1cb838f14c2 0x135435287350dbe 0x288454686b50aa2 0x208458c88591462))))))) (q (q (q (q (q (q (w 0x352167c5ab10b6 0x2ac16e83c502d6 0x12843ec849d0e02 0x164450c851b07be) (w 0x1a9453085df0906 0x21645188a8d09aa 0x202442d88211632 0x16e2055c5ab10ba)) (q (w 0x2ac53084830a36 0x1a9439a86df059e 0x2a3435a855109aa 0xf1a055c8591462) (w 0x10ac1d840d5803e 0x226a0b5c4a30942 0x24e2167c8990002 0x15c216ec9370002))) (q (q (w 0x22fa171cb7301a2 0x26e44aa89d716e6 0x26d45b988ba8607 0x120c0b3432b934a) (w 0x271450588cb13aa 0xca6194834a871f 0x1cfa0cdc3230335 0x2daa061c0c30216)) (q (w 0x248a1a5cce90512 0x1b0c17841d983b2 0x26618f809885e3 0x96a0fac35903e9) (w 0x1adc123425b89de 0xc7e18f83b8848f 0x5208bc6bd022d 0x1b2c01740158d6a)))) (q (q (q (w 0x77635481dc805f 0xb8a137c26f0639 0x185c19442e3868e 0x66e26d819a863b) (w 0x2f2a131c2c504c5 0x93c10c43298d56 0x3e619080f88433 0x36a01cc6bd0071)) (q (w 0xc8c14140db8642 0x28e26b80a2849f 0xaca141c6bd0631 0x1cd415f42b38bea) (w 0xc6635d836c857f 0x23a059c3250165 0x4d40c6408f821a 0x4de26b8136831b))) (q (q (w 0x842125c4db0495 0x13641ca4211818e 0x186c08f897686db 0x3344b1411f8c3a) (w 0xdb418643959152 0x159c1f84397858a 0x333463943b18a5a 0x1cd42908a4c8767)) (q (w 0xc8435482e8876b 0xfe42d443b7858a 0x71429b825b0773 0xee61dc84ae84b7) (w 0x21c21decc6d0461 0x564048816d034e 0x2942048c18f0326 0x15820c7c6a9068e))))) (q (q (q (q (w 0x31d41b683290a06 0x22e435d86a70906 0x204c3d88a8d05f6 0x6c4c541938f6e) (w 0x2cbc11a8255003e 0x16ac162820f0af2 0x30944b5401b83d2 0x26b419d89ab0036)) (q (w 0x20d43d782e70be6 0x107c27d890516fa 0xf1e35481b9126a 0x6e41e3812f12a1) (w 0x131445d41b9920a 0x1cfc62287971a5a 0xb2c2ef83df0e86 0x28843ea87b303d6))) (q (q (w 0x1ec43da86450c8e 0x4542af8547179e 0x6e414188df06f2 0x424189b50dbe) (w 0x1a5c2f986ab0b56 0x1b6c4d5820f134a 0x24d400886d71576 0x26bc32f82e7083e)) (q (w 0x26dc27d86bb1302 0x1b044d689b31ada 0x13ec55e86d712d6 0x13645cd41b992a2) (w 0x5a429381570906 0x83c16942e7912e 0x248425f85230a2a 0x289c2508117061a)))) (q (q (q (w 0x1d743ad8a8d1452 0x43435e84d90906 0x45e06682c50d4e 0x26ac5748d2d0b9d) (w 0xf8c2f687ab0f8e 0xf6c22589ad16e2 0x12fc103820f0456 0x28a4513830d1242)) (q (w 0xb1435e84831302 0x45c0a0805d1362 0x4344d78001136a 0x1112169c4d9019a) (w 0xc540b5822b06da 0xb4c3d187e316e2 0x45c4d8814100ba 0x26044d782c5019a))) (q (q (w 0x43435e84d90906 0xb4e00089b50d4e 0x26b21b6c35b0751 0xc341e3c20f187a) (w 0x10421e4c6bd021a 0x24d409a84b70932 0x6546c743d18792 0x22ec0b382e712a2)) (q (w 0x1a9c24189050b06 0x26ca1e9c001136a 0x237c0de83ad057a 0xf441e989b70092) (w 0xc2c1b783c9126a 0x43426c81350d7a 0x17406581408793 0xdb40ab818c8197)))))) (q (q (q (q (q (w 0xdb609a890517b6 0x6540e68b0d0285 0x24d426c813506da 0x2dc512815687a3) (w 0x43409a84830b3e 0xf2416289510586 0xf5e00089b50f72 0x2bdc05b809b136d)) (q (w 0x69445d835b05ea 0x26a427f851b07ae 0x44da84b70932 0x2544161810d026a) (w 0xf5e3dc83c9058a 0xf5a1efc1bd11bd 0x1d94086836f07a2 0x1ee41e482c512a2))) (q (q (w 0xdb423382aa8793 0x1ee43b283c90196 0x1af44c089af120a 0xb4c4a8810d09b2) (w 0xaae0de89350646 0x24140de812f1365 0x24d419182d312a2 0x237c1e38200825f)) (q (w 0xc8c26c8483025e 0xb9c45d412f926a 0x24143908195038a 0x1aac169895106db) (w 0x269409a85811356 0xf1e08386bf17e2 0x22ec438819905cd 0x25ac1b6855b0096)))) (q (q (q (w 0x241409a8107078e 0x1aac46f841f126a 0x2fc44d285811356 0x6320ccc9b50d7e) (w 0x1d8c23f8179016e 0x1edc1d8852d02ca 0x194c10783070526 0x87c39589ad06de)) (q (w 0x87420f89351a36 0x64a0b2c5730366 0xdbc2f98307092e 0x11b4694820f16a6) (w 0xa4c4d684430ca6 0x1a6434e86f103ae 0xd941c9821d02ca 0x5f42b9839b0366))) (q (q (w 0x26d42c389af120a 0x13644db86bf0002 0x107c1698951021a 0x44b58199126a) (w 0x40cc4165936e 0x1bc4694829282f3 0x6cc3128399043a 0x26dc0b281790ae6)) (q (w 0x1a740eb89c282cb 0xe6c31283990d32 0xb9a0bcc6bf0ae6 0x26d43538107032e) (w 0x25aa0c6c1350002 0x63446f81790556 0x22ec0ab8beb0fda 0x107c09a84d902ca))))) (q (q (q (q (w 0x44da8483136e 0x15b412c833282cb 0x27e462f8d5682f3 0x1ac411f41938e6a) (w 0x2bac36a8c0d13fa 0x27e425b860d193e 0x6540a484ff0326 0x161c25b8c370662)) (q (w 0x1dac174419395ee 0x26d20d9c2c50616 0x115c027421d8c26 0x16a40aa82230996) (w 0x72423d80771002 0x13e623845f09f6 0x1de4da8c411415 0xb620084390059))) (q (q (w 0x2b5418a80c904c5 0x1ed43d98b8b0f62 0x171a10fc30d0393 0x13b2111cadf0d16) (w 0x173211fc4910a52 0x282a12cc20f0d76 0x2e3c5d342ab8f92 0xb9e355805d078a)) (q (w 0x282a053c083014d 0x83c1cb43339126 0xd9635786b9021a 0x17d4505858113e1) (w 0xcce4a3833313f6 0x25f21b6c5c51415 0x8821c9c5f316ae 0x251c2fa89fb0d82)))) (q (q (q (w 0xe542e289b48443 0x33ec4f843979416 0x171445443998442 0x27ec1cdc365136a) (w 0x251c4ce8a030732 0xe4c4b1849b0442 0x22021cbca0b072e 0x1d6c477819b0126)) (q (w 0xc8c13e82010733 0x83c4da85c51152 0x27c41cb8cfb13f6 0x120c4938a0b0442) (w 0x283c2a8894709ae 0xe4c03b89e50666 0x289c01c8a188443 0xc5456f87a3078a))) (q (q (w 0x120c04486bd029e 0x2dc201cc1e9058a 0x1d943a781410456 0x33450c83ef0ff2) (w 0xb1435e8483021a 0xcce1e282548457 0x111411a801f02d5 0x1eac5148b8b15d2)) (q (w 0x2b7c17587a30f52 0xb14130820f0d5e 0x2ebc507416b8906 0xfbc4da855109fa) (w 0x1dc4f284d70906 0x26741cd4393841e 0x7ca1cbc1e91406 0x14c42c08a0f06e6))))))))) (q (q (q (q (q (q (q (q (w 0x27c40f182c51406 0x78e4ce81e703d2 0xf0417e87ef1369 0x204c5088983093a) (w 0x78c3d887b7151a 0xe5c1ca80c1029e 0x7840f489f10c02 0x282c357899d1406)) (q (w 0xb1424d8261128e 0x1dc4f284d712c6 0x6bc0a6414f8906 0x14c1c980fb187e) (w 0x180445480b7119a 0x2dc41758b43046a 0x2b545468b8b13e2 0x8843d887b5045a))) (q (q (w 0x83c50586af05f6 0x258c162849b128e 0x120c03b89e509ae 0xcec3d741e3829e) (w 0x532130c92703e7 0x1ea45c5823500a6 0x23340d78261165e 0x34635780b701a2)) (q (w 0x8d40b5801f04c5 0x1e8c3d48af51716 0x22a40688adf05d6 0xc3407d810d187e) (w 0x1af417d822103c6 0x251c1078a0b0d5e 0x135c4b182c50936 0x53c241807713ca)))) (q (q (q (w 0x3465fa89fa803f 0x282a00fca0b003e 0x1f041cc40d181a2 0x2bac50785510402) (w 0x135c24189270c0e 0x83c00f807713ca 0x251c4da8323021a 0xa94464401f81a2)) (q (w 0x2bd413e80d712be 0x1d6c5158cbf0652 0xcb40d4805f0eba 0x1d41ee810d0d7a) (w 0xc8c10784d70906 0x1d1206bc5ab0d56 0x28a40f5840f088a 0x1d743ad8a210652))) (q (q (w 0x5362d5820f0906 0x1d144af88330c95 0x2bd422283070bba 0x16ac10786bd1452) (w 0x12842c4877c829f 0x2044218840f017a 0x534065814f0fc6 0xac08685510a96)) (q (w 0x135c241807507ba 0x16ac3558323041e 0x16fc632823080eb 0x257c416879703ca) (w 0x32c18387450e86 0x20443dc83290f66 0xb34165875b0f0a 0x1f043fc87f10fea))))) (q (q (q (q (w 0x16ac03a8ced07de 0xac00f89f10d56 0x2674501810d0646 0x1dc4f284d70906) (w 0x34410786bd0442 0xdb44da401f928e 0x7e00f802b9152 0x1d635783251735)) (q (w 0x282c3628d571369 0x9e200fc01f12fa 0x41c2dd40bd8c9a 0x153c2ce40d1819a) (w 0x53e10e801e829b 0x5ae50587c9003d 0x27942a88059141d 0x6be00f8a0b00ee))) (q (q (w 0x6a4103823d1101 0xc840d7857507de 0x5ac4be82c5021a 0x53c50586db09fe) (w 0x12dc0158135019a 0x279426b84830932 0xeba015c01f00ee 0x53e0ca81a50fca)) (q (w 0x11641e0846b0809 0x1aac14c84a3052e 0x2c1c15d89f116ce 0xaf4493813d00a6) (w 0x31c3f282f482d7 0x2a340a7816b016e 0x31d43fc87f10eca 0x12dc09a810d09fe)))) (q (q (q (w 0x25f426b84830932 0x283c2a886b50556 0xaf403b89e515d6 0x5c2f986db0d82) (w 0x35fc34b81f51406 0x53e0158173003e 0x53c4548bb51369 0x7c01580170be6)) (q (w 0x2a5a00bca0b1406 0x12fa00fc12109d2 0xae33d86790aa2 0x1e609f80790289) (w 0x352090c5510695 0x2efc2e480790f96 0x30a44e140798216 0x42e3078bae81ab))) (q (q (w 0x147c2c684290df9 0xb0423e8064828b 0x53e20c835680cb 0x5ae46580c7114d) (w 0x5ce16a80d905e9 0x54e1d481530759 0xd740b782510211 0x2ac45a041af857a)) (q (w 0x8062e289a683c7 0xd6415e8a7b16cd 0x1ee43c683bc843b 0x121447142098412) (w 0x292110c36f071a 0x8041ae889b17d2 0x11e42fd83b28403 0x17c65e82208463)))))) (q (q (q (q (q (w 0x9aa110c38712de 0x13440f282a500fa 0x1e20f2ca210c56 0x1e62e085bf085a) (w 0x8f62998433095d 0xd7458784ab0169 0x22f428d87e4816b 0x148428e89c684c3)) (q (w 0xbe4506426184c2 0x23b42e288de84c7 0x301c67188de84d7 0x9e648285490aa6) (w 0x54c15781fd07ed 0x24140db87af075a 0x1d5c1f282b0854b 0x16b2155c6bf057a))) (q (q (w 0x14340f28a1f0a0e 0x9fc2d586b90892 0x163c43882b10be6 0x2fc6bf8aeb0fe6) (w 0x22ec1fb8195038e 0xaac16c83ad074e 0x1afc2c089ab0786 0x200c42e8a2f04c6)) (q (w 0x1fd451388130f66 0x4d416f8115097e 0x9435c89af120a 0xa941358553093a) (w 0x1a9c28d8a8d0942 0x13542418001002e 0x2b8427e8a5f1366 0x52418d402594c6)))) (q (q (q (w 0x1b140fd83f702a6 0x2a34250802512d6 0x13f448289b309aa 0x5c28d86a70906) (w 0x297c5318ae10002 0x30840a48dba804b 0x1b1452f80b707ee 0x2fe27e890503f6)) (q (w 0x526362814b1841 0x59c02c81e910d1 0x3ec64382c305da 0x98c1c382791432) (w 0x52407683470bde 0x2ba43a78a2710a2 0x2fc25087ed0fc6 0x7ec14d88bb1356))) (q (q (w 0x120c48284d50d8a 0x146c35384fd1366 0x298c5708001002e 0x190c12c40bf94be) (w 0xb644d682a10eae 0x339c4d589051126 0x52e1c48b608293 0x524131804911be)) (q (w 0x126c0b388bb037e 0x241426a81350562 0x2b842418001002e 0xb1427e89b314be) (w 0x39c0a688de8293 0x241439a82e10656 0x39e1628001002e 0x129c1fb87f704d5))))) (q (q (q (q (w 0xaf4073826305b2 0x13d426a80ed0292 0x1a9c27e89b3120a 0x298c00080170a36) (w 0x39e57086bd14be 0x943a381e50519 0x12fc3fc87f10eee 0x9ac45d8553022a)) (q (w 0x71c0db81bf10e2 0x26bc53184d505be 0x400b86a70906 0xac457086bd14be) (w 0x16ac2f981351afe 0x26ac36a85f9135a 0x9627e89b319ce 0x154439a80ab19d1))) (q (q (w 0x54c390836f04c6 0x1b542fc89ad004a 0x4d467389ab01ce 0x400b890514c6) (w 0x13f44d98a5f15c2 0x9bc15284a0804b 0x8bc42784611526 0x6dc3d7833b0e02)) (q (w 0x1b7c39a8a1711be 0x1afc36882630aa2 0x120c48284d5004a 0x146c35384fd1366) (w 0x298c5708001002e 0x224c4d6402594be 0x2fc35a86b904c6 0x2b844d9802512d6)))) (q (q (q (w 0x2ae55e802589fa 0x1ab415088f30035 0x840dc81cb0342 0x2cec23488ba8043) (w 0xe9c1d7836f037e 0x126c150801b0676 0x83c35d81a10d5a 0xd9c3d740bf926a)) (q (w 0x237c0c581b7034e 0x146c48283d9142e 0x22ec55d89a90e6a 0x26d434b86ab188a) (w 0x4405786d7134a 0x26b401080bf01da 0x183c49a85f3106a 0x29cc36d86011356))) (q (q (w 0x944d980ab12d6 0x860128af68023 0xdbc46584691675 0xa841d783a7037e) (w 0x83c00d81a10676 0x251424d89f90d5a 0x1efc2f985fd13de 0x1adc2e286db08be)) (q (w 0x2fe03482fe8157 0x17144bd80250155 0x2ae01082630022 0x39e05f81191015) (w 0xb5403d845f19c1 0x2c7c045407b81b2 0x83c4f78547176e 0x13c4a2845f10fe))))))) (q (q (q (q (q (q (w 0x120c4f1833d1b6a 0x2ad42af83b50a4e 0x7c66e89d5016e 0x4d416f807b1016) (w 0x171448589f913fe 0xde407d80ed00e2 0x2b4c38d404f8dbe 0x1b5c1d783a904a2)) (q (w 0x278c6da845f00f7 0x33744ea80b70136 0x27144058527003e 0x1c42e280eb02e6) (w 0x33742798132803f 0x271455a89ef091e 0x1c407386a70d4a 0x13c465408b81da))) (q (q (w 0x3b42e2833b06b6 0x232c0718cdc809f 0x13c0b9801f1016 0x1c42e2897b0116) (w 0x268a00fc0fb01da 0x13e36b835d17be 0x55400fc01f04d5 0x841318069017e)) (q (w 0x2ac076804f1416 0x1a600885c5004a 0x3640a880e7003d 0x98c03880691016) (w 0x3b40278a0b0042 0x442e280250156 0xc441078326803f 0x1c043dd867d1a22)))) (q (q (q (w 0x17440af83490fae 0x1b7c35b82df1a12 0x11941bc85570e6a 0x1ee429082bf08c6) (w 0x2164518885f0eee 0x85c2864069945e 0x16ac3238341098a 0x17cc4f785eb0d4a)) (q (w 0xd341788623128a 0x1a4527811313aa 0x216c2318a311042 0x148451782bf10b2) (w 0x21fc13588cb0e6a 0x71c0db81bf13c6 0x1b7c00f81950396 0x242c4fc804f1416))) (q (q (w 0x4d44bd80ab01da 0x442e289ff004a 0x9455e802104c6 0x2dc371816a8023) (w 0x5c28d809b003f 0x27544e28a0d0002 0x17f4198402193c6 0x7bc476402595d6)) (q (w 0x92034c0fb020e 0x275403480211b1e 0x13c41548c21114e 0xb4436284f709ce) (w 0x26cc4828c20804b 0x960088abd004a 0x35fc6738c7f1269 0x26a427f84b70d86))))) (q (q (q (q (w 0xa743f94071912e 0x183c0198aa716ce 0x269c000812f057a 0x308c4d2807117ca) (w 0x1c844db889702a6 0x22ec0778d4a8067 0xdac0ac850f0a42 0x67c36f87351a12)) (q (w 0x2d44d48413136a 0x135401984ef09c2 0x1c844db86b706de 0x54c52c88df020a) (w 0xbda019c8971846 0x8d409d81e1016e 0xd544388b0d033a 0x31d44d282b90c82))) (q (q (w 0x1d8c40989a90c86 0x1edc5908bcf1716 0x83c4da85ab0f6a 0x2bc4d58323090a) (w 0x183c300855f126a 0x1b6c55d86970be6 0x1adc08280330dae 0x25ac4d689b711be)) (q (w 0xdbc3908bf5112e 0xce611815314b2 0x24ec321821d154d 0x1ee442e84850e4e) (w 0x1b7c67687f91026 0x27944dd81150abe 0x22e4e589dd11ca 0x12141ad8aa7126d)))) (q (q (q (w 0x146c3dc88bd137e 0x28bc1b5885f0a42 0x2ae0cf86df0e6a 0x2d64eb8017138d) (w 0x216c58c830f19d9 0x285447188e111d2 0x104c05a87350156 0x6bc1d7408b8116)) (q (w 0x28946db40ab86ba 0x154c3538c01016e 0x272414588f1022a 0x2fd404589d913ce) (w 0x54c52c836f0e42 0x1b5435886971846 0x7c2045c0ab016a 0x25bc4b6897f0e6a))) (q (q (w 0x1c84045897111b2 0x1ac4611815314b2 0x22e05580b50daa 0x226c4438735142d) (w 0x22ac44e889114c2 0x135405580b50116 0x13dc27384f10c1a 0x1c8452c8033153a)) (q (w 0x3d2019cc2302a6 0x49c6cf8a9d09e2 0xcc0098009120a 0xc8c6c789448013) (w 0x69404d859f141a 0x43449188cb02d6 0x5c28d8483114e 0x35c4fc40138002)))))) (q (q (q (q (q (w 0x181c2fe887f13de 0x2bac5f189450be6 0xce4ff89231b1e 0x1bf438081210639) (w 0x4e4428885d06d2 0x15446678cd3026e 0xcc50686df0e6a 0x146c009816906b6)) (q (w 0x400b84830d4e 0x278c4ea86bd021a 0x3b426a84f709ce 0xbd2019c8a713fe) (w 0x2dc43f836901d2 0x333c47681a90272 0x146c2a881f119a6 0x1a9c35b89230e6a))) (q (q (w 0x22e24184d9021a 0xd343118c7f1289 0x2fe04589d50157 0x278c6da866f00f5) (w 0x282c57b8a0d017e 0x68c263407b809e 0x120c2ae8b9b11da 0x2f944ea810d09b2)) (q (w 0xc8c01b40bf867a 0x1d94549894513de 0x213c1a68623088e 0x27545968b5110a6) (w 0x1cd400981a50e02 0x149c05f89e309ba 0xcec1ad88cb02d6 0x282c36f86a700f6)))) (q (q (q (w 0xcc57b804f141a 0x4e45389ff01da 0xbd2019c4b70155 0x232c077835b01ca) (w 0x200c0cd887f10fa 0x248c107827d0eb6 0x17641cf407b89b6 0x2c0c4018a2704fa)) (q (w 0x232c0d2852110fa 0x23b403d8945010a 0x248c1b4801506de 0x43439a86df0d76) (w 0x27ba03dc55109b6 0x189c55b8c191472 0x2d4451b833b0692 0x19ec1bb83730c8a))) (q (q (w 0x144c669836b1606 0x1aec4ff81a50a42 0x136c08687350dbe 0x3bc51240858aa2) (w 0xab434b80851196 0x275403d8323128a 0x283410689f90066 0x13c40278a0b15ee)) (q (w 0x151c0cb8cbc809f 0x331420188ed00a6 0x34ac2d885a708ae 0x202c2568529016e) (w 0x8f41dc8ce11196 0x434107825b079e 0x124c36d86950d2e 0x2fc433789d5128a))))) (q (q (q (q (w 0x278c19e8be51b6a 0x2bdc4fc8a0d009e 0x4c4e284f1041a 0x244d988a712f6) (w 0x4407680251172 0x1a541e685bc8013 0x63c01489c500ee 0x72456a89ef06ca)) (q (w 0x27fc107830d0f62 0xb1406284f71332 0x7044fc4013821a 0x232c4538013004b) (w 0x1de55e897a8027 0xcf400880090026 0x26cc6da894509ee 0x4944d9407b8d6a))) (q (q (w 0x2ae29685b0810b 0x152466285a30452 0x1364024822b11da 0x7244f74049858a) (w 0x11c42d8830d047e 0x27e42d481b5041e 0x1244e2820d0a6e 0x2144bd82c5021a)) (q (w 0x229c00486b500f6 0x251427b833d0022 0x16c2024c9b31b6a 0x14ec29680611986) (w 0x4e35e801280c3 0x2834142806100ee 0xcf400480110092 0x26cc6da894509ee)))) (q (q (q (w 0x11c40a785b08093 0x15ac02085a70bfa 0x10636181d509ee 0x158c2d383f30db5) (w 0x18636184f717fe 0x57c5ce820b185d 0x7ac0b6815d02b6 0x1eac57a88170eda)) (q (w 0x65c26287a30f52 0x271436f83470592 0x5e42998a0b11da 0x1842d88423181e) (w 0x27fc35985ab0bea 0x75427b833d1332 0x1b0c01489ef03d2 0x1045068db5128a))) (q (q (w 0x302a020c50f018a 0x7542d185a90ac6 0x232c29d80aa80c3 0x311c4fc80610082) (w 0x13dc02489d503aa 0x4445389b30012 0xc5419982b28083 0x181c3694049858a)) (q (w 0x15ec267807280c3 0x323c18688ed01f6 0xb1435d820f0392 0x1dc039c6c30642) (w 0x17c1534077928a 0x9a411a831f00f7 0x15e40d081c916ca 0xb1410780990036)))))))) (q (q (q (q (q (w 0x28343598abd12f6 0x1ab44ff85f500ee 0x1de28c894503d2 0x1dc042ca7f13f1) (w 0x1b0c03089ef069a 0x2c4c0e9827080ef 0xf6c4e283cd1a4e 0x28342a8839f18ea)) (q (w 0x18434986950d7e 0x72440989ef0c0e 0xb6c107830d0f6e 0x1af41628519128a) (w 0x2af44bd8085021a 0x29a4453807713aa 0x1af408681b280c3 0x2d5c4bd40778642))) (q (q (w 0x842042c61300ee 0xe3c0d282c300d2 0x1dc4bd82911196 0x1fb43a787b91246) (w 0x400b851b0942 0x1abc4ea848313c6 0x99c43f89c5019a 0x1d3c04289450a32)) (q (w 0x12843f687b90eca 0x400b84830a36 0x27544e286af019a 0x18426a84e709e2) (w 0x1282030c9e3114e 0x18dc4e240858a36 0x2ae27384f113aa 0x136c4e286f513a9)))) (q (q (q (w 0x10403040bf89ba 0x10600480111366 0x2c1c109829504e5 0xebc19a826f07fa) (w 0xaf40ec8a69075a 0x6a45c340618c1a 0x238c4dc896f13b2 0x1cd452540d790ea)) (q (w 0x67c02140d98dbe 0x362071c8f1154a 0x137c45e40d98d52 0x2d41b181df0002) (w 0x35c07186b501b2 0xa7420986710c4e 0x2bb450d825d14b2 0x36619d833506de))) (q (q (w 0x1c4420980f10cfd 0x8bc0d4887281c7 0x39639a86df0cfe 0x154418182c512dd) (w 0x1cd4071838501ca 0x38e05a836f05b6 0x27644e480cd01b5 0xdbc0be838d169e)) (q (w 0x2d3c51688e081cb 0xdbc187850b0aa6 0xa3c082822081cf 0x24e4471896f139e) (w 0x224c1c380e710ea 0x3c428c82db0826 0x146c1c5858e81cf 0x3a635489b9117e))))) (q (q (q (q (w 0x33402180db169d 0x60445e404386de 0x39c074804311c2 0x190c07180e501e2) (w 0x9ec05a86710d52 0x11f406c835f06c2 0xebc19d826f08c2 0x18428c860d075a)) (q (w 0x10e54e84e7193e 0x400b851b0405 0x2a940d486af019a 0x67c06840d99916) (w 0x24da071c8d912da 0x31d44708873049e 0x32543ad87b71026 0x36435a80e31a6a))) (q (q (w 0xdfc06b830f0826 0x14641b7837d0702 0x366066850481af 0x22f42a881a90235) (w 0x1cd406c89b910e6 0x190c12c896c81c7 0x240c4de89c3137e 0x24dc35f85811126)) (q (w 0x1244e640e59392 0x128431b8c0d1272 0x14641db87ab15d2 0x39e28d80cd0d52) (w 0x24bc074c2490c6d 0x270c073896f1912 0x146435f85811126 0x39e06686a9055e)))) (q (q (w 0x276464580e91291 0x38c07280cd01ce 0xce419b80b50d52 0xea419d8351069e) (w 0x42416082b701ae 0x146402182a1055e 0x2a742738c9f00c2 0x1dc0bf88fc8087)) (w 0x18dc3f687b90e9e 0x1abc0668001002e 0x139c0218909121a 0x21cc9f153a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(1,1769950938648330244),(3,1293590240779298684006729736963636860471812116),(4,1310772),(5,16979599447),(6,4665518773577803570518531733946520),(7,9335079439123485098071),(8,153),(9,39881403913407347320849483352513093673),(10,38690312097027455539666975),(11,138546787311701),(13,21103847450122224813843838500354826281),(14,1148557009375191202),(15,8855261413628397133845),(16,5152326318254123329961073342349334),(18,1966182),(19,8458391268877382425671391185805332),(20,135255299989705),(21,103367843577020005286076438),(22,574473095154568256077478568134),(23,9408924972660920082594),(25,72543482182152483003359257),(26,1139543211641258146),(27,3791507817615477080467821953438103770822287380),(28,556718735692866517276420335481013297127465),(29,139104999874717),(30,886396201694690895436865437737),(32,1966240),(33,596747853361631631680043655193),(36,255046176605932330365764313108),(37,631425591254334563063694639249),(38,140200014946439),(39,594275601573283333449670123545),(40,9408979023553701060770),(42,71335183677961896854233301),(43,4783667752720286126204581742032765502728937497),(44,17114734761),(45,257522661258232982507327135769),(48,132504641413280),(49,16979877940),(50,8892235955024707068039),(51,2576153249561417222018420315463700),(52,8855261411974767124503),(54,62871559003799854209179781),(55,100066900312118),(56,596754806788293512809420095543),(57,42374010678804150384283335447965671449),(58,15287907014046245498747372174068334612),(60,17878902224198042742246364449789623624142953307831106202181650),(61,262460819560873139400050155529),(63,871548477969045276132096270416),(64,1148521270884958367),(66,841837009926003066741801500692),(68,1906764406487333341657515841363975),(69,39880653414725644929357253307135352857),(70,314463369556634417250026561567),(71,1906764406486374106452736260382740),(72,25944129717598029644514025624582751037335368081428),(73,99516675252369),(74,8892371093253319286929),(75,14295834793),(76,3984960646211910934569),(77,314474552489432276285918461972),(81,316950432568012044034971533332),(82,68915449876284992429301785),(83,72845197002109746018394248),(85,6896613542052066794899012590436372),(86,132505648423113),(87,139102717911208),(88,139100905914530),(89,2048763556934763688188181169250326),(90,138552828133500),(94,1148550411701772478),(95,1080991460428029977),(97,540414923435370218672915406966763999666194),(101,693273021504043192436775895045),(103,8376890210369236453171560085528607),(104,2393557092255555536858890199359513),(106,74357756485899307592335528),(108,2596457943596933294784660747231257),(109,287228385538451353318900047892),(110,693275137234939515924220420116),(112,69121965406459675224003245069211983910),(118,1474612),(121,14647106643980540108804),(123,9408947495606993428642),(124,693273021577825671729526317081),(127,72846488539929824898392200),(128,1148557009711145122),(133,140203907547305),(135,16174882999),(136,693275741587137331949958537238),(139,46691668915615212095825177211805442073),(142,27916140921087744438399645666351718419),(143,126037232120380733033979986),(145,2150098843603716459575852614696964),(148,11437553313092724842521),(149,118209782390943),(151,557133470168079868916887117849),(152,132501352480792),(162,63145469524914422841368397206182887501),(163,2832485948174748750271705157234960057808625686),(165,1085456581376860317),(171,900805697582309397),(177,6715339975152680247319),(178,596755108392360918888745705497),(179,309511609325692409056575504413),(181,1080949682677129237),(183,1139543212245262498),(184,16174997705),(187,74357424264360896213958824),(189,8744747577974843482260),(193,16980385975),(197,109963309727760),(198,60449501097037040929972249),(199,93091900048575593386844185),(200,139103791972533),(201,23295247219248953191424024493399127030747311562774),(204,5172638443557058357191970365562905),(205,84628386433217748785111057),(208,38387195256937462955900969),(215,1139543209024037026),(218,1013430876934627488),(224,231),(228,6308084432911205518516986419945497),(232,119309226213430),(235,140203907670242),(237,567044548113810799563835556040),(238,93091900048575593386975273),(239,1139528367697477686),(241,9335137989766126411944),(242,69288544868722721246115820953237954577),(246,9335137994714801209506),(247,100617260621974),(249,1085456581376860221),(250,99517749108905),(251,631422266376491896438263136413),(254,103915527094429),(255,4990069519117491692427112965488800),(256,5132068672589191960845924241440809),(258,1026919682631049348),(260,8782575543664582236356120462827556),(262,15503892681),(264,37220919470406487287093144759296008214),(265,132502493888648),(266,72846230258488446756913284),(268,70126110077203803356389545),(269,125733008043305150890836048),(271,160630393045790721424480726408645058961430),(273,17282012686477014779928353361143037972),(274,21270224108092647248094281976747843609),(275,1035927981531652230),(277,1906764406487444022121958300000281),(278,93997782959226897801060393),(280,9408924972110761762978),(281,19275672138467955724088101795205906440),(283,71637415128336662732808358),(284,17281748935912820717339926705188552712),(285,1892521),(288,14647097636781151133702),(289,5172611205551537461992838841680006),(291,14093889002892771680311),(293,68626101373391317588180642104852537369),(294,38085074311364760144543774),(295,693275741697813286195451600913),(297,1085491220020134033),(298,93393320049403090404974596),(299,1135011022027219100),(304,76170148906488736701489245),(307,693275741697817789794676277265),(310,9372031484513433788581),(314,954862632442249232),(315,17047396478),(318,1022566885453503851782761398297),(320,27038962371691805735869221986840817531787568791556),(321,302092432050355293726123016211),(323,2596457942085776020266374077382676),(329,119860593524936),(331,1144045712428351662),(333,16175112375),(346,1139511321911615633),(349,8449514108801221148808),(355,93091900318794869966807076),(356,93091900048575592447320089),(359,1139528367697231896),(361,495202312986927452494082940953),(363,1085498365570261137),(366,1139528367697362984),(367,548888),(369,38690238310050061189816349),(370,11363464596172608667668),(371,137488699468220628717557085822497501380613),(375,16576921686),(384,9335137996364336988305),(386,2576175539736011340464121482543136),(391,819741999438700567),(393,104465886920854),(394,93091014604860055328464916),(396,2109625644956379683443027552411689),(397,1107989974220185750),(399,93696437024583479422476329),(406,693275741697817789794676293649),(407,74357424264358147099263037),(417,84630304754977180672507912),(422,14430052521),(425,135256105328856),(434,1182079708474409180565062106234448201705005076),(436,21270224108091740553729571004866813974),(437,21270224100671354205007912149505785888),(445,103365905481791),(456,107598678076772488547999780),(462,762606125114837128110189740037),(464,9335165022911514181800),(466,38085074311364760010285086),(475,93091900066591091609247764),(477,8265105231902651261080),(479,32947139744644019507281964),(485,9335137994715539505340),(487,7969952822025367494789),(489,347125402853639073897608226649122225405974),(490,126034243189358700339208212),(495,123708481216542),(497,1468229558850871302),(500,77078097884006441846825117),(501,1062181873404861111714615296017),(503,1906764406487333341657515841339414),(509,21270000932261458332952081026184249364),(516,72846340934460285912645768),(517,184724061036560),(518,140200350507184),(521,1144031963700273247),(526,1032281),(531,9335137968324374446239),(543,84931392682915294410383382),(558,1035950524204638342),(567,269902968788186869195566759980),(570,1085491220154228896),(576,127553550401560),(578,93695551328666361425813529),(586,1139531116677685405),(589,92362802389045),(591,12544200349672429617172),(594,15369429161),(609,29319661174406345270697992),(614,3791296842547965806306443742599900221635870724),(623,1967626490881175717851449484615705),(640,114852675792889671047356461),(645,126456051982423),(651,16510656681),(652,92362802372633),(658,103367511418528140332621849),(664,11437445230550093045801),(675,93696436884972440863948831),(686,38386604889070058491584537),(700,89767428043307229095829545),(704,17114734821),(709,1032480683002470323365738094669),(717,309521886043736398337828888605),(719,2535541386516779351824868166516756),(727,1139543212245549256),(730,76775681952659250477670574),(731,2576175540340953888138649257287712),(733,2393557092255555536847344857432084),(759,14020097521897922011165),(785,15369691337),(790,1639370194458083372),(791,1639378441399271468),(795,841837009926003066741935742996),(800,1135037413527748780),(815,16175005865),(818,8892407134143825543328),(823,15369773257),(890,15571017941),(914,9408947495606255190178),(916,77077913358019462908272821),(920,140203706269886),(927,1787965337157812228),(935,3547445),(937,15570288694),(945,3514649),(946,3547417),(950,3514653),(951,3547421),(954,3514655),(955,3547423),(961,262463237744553761983627837444),(964,102763306749625409194074141),(965,93091014622876103306788905),(968,9408924967160140701858),(969,1783483730447679532),(974,32039854998555396720312336),(975,14794766178158820032578),(978,2531609),(982,1026930671908069381),(988,3547447),(992,1022566885453503851782761398294),(996,16174735529),(1005,130568490055422470280331314),(1011,314474552673922235021151223861),(1013,12617900199),(1017,103915996954786),(1028,3514721),(1033,3514711),(1035,3481957),(1043,1384515),(1045,631425591254555267487008948396),(1050,16175128792),(1054,1008886589873487968),(1061,69290715366361634087091191132642312261),(1066,106692426519498125118128222),(1076,11274756136),(1086,871548477895258300936769216537),(1097,17114734823),(1098,3969690553638714945877731433676775144420655140),(1116,1491011),(1147,1148550408748392593),(1149,140203907670238),(1152,389300641935207681905832873525591345864708),(1153,140204511707326),(1163,38388006895680449608409117),(1170,84628017489329076144701465),(1190,21104030021517404974869058380454166548),(1221,2109620692288900960889202582781972),(1226,1866199586675050582155596822396948),(1227,1866199586675050582155596822380552),(1240,693273021577830168731614085127),(1257,28317776302989068642133190450579977017154502541316),(1293,140200551743650),(1294,174245675710953281637096638110207630901268),(1296,3416421),(1297,11363577188362450542617),(1299,3383639),(1300,3383607),(1303,14093884498192760234015),(1306,21270183535851542844599138460688384080),(1307,21270183535851542844599138460688384032),(1316,3383679),(1322,139104396026076),(1324,105014904504479),(1328,14563311640),(1330,14563409944),(1332,14497161385),(1336,15287257897701094429302128057864323084),(1337,1769598),(1343,15503917257),(1344,3121461),(1345,117110270763165),(1350,3416405),(1353,3449173),(1356,140204713017532),(1358,16175005897),(1359,135802303979668),(1372,1761481),(1373,14497153110),(1374,1769655),(1377,132503903371433),(1379,139104999932085),(1383,1761493),(1386,3416373),(1396,3514709),(1397,2089192),(1398,105015642783906),(1402,3383655),(1403,2089176),(1405,8302007725051375820960),(1406,1044934630963486856),(1407,1148550408412930208),(1410,8892402610751847866504),(1411,1085478022457639048),(1414,900803498021822473),(1417,8560320698775009566884),(1423,3449143),(1424,314474552489270129103993036825),(1425,2596462902913098066241086680350758),(1426,88517128732700),(1430,21270183535851542438748247541600976928),(1433,135255501316309),(1439,732891939054749636707565772838),(1442,314474552489270129104798400543),(1444,1085468126383177885),(1448,21270183535851542438757256940415844384),(1450,2596462895357238023783994054197280),(1451,1900727),(1455,232759326963731764562383650841),(1458,93696104726487173115076646),(1459,76171219038349435975631020),(1464,11363577185613537116185),(1465,316950432235930101266975703069),(1466,14647012062339038109700),(1468,2596457951153457568679633971986452),(1469,1020101282609553472421054029844),(1474,93090424309049696622772249),(1475,314463369482712331315556114457),(1477,3481897),(1485,19275672138467955724196192034754838548),(1489,1148557009711120574),(1495,17114661080),(1497,314474552895283167754157989920),(1514,140203303542985),(1522,1843415),(1525,102763306749625409193877524),(1526,8265145769249180598430),(1528,16510623957),(1530,1974503),(1532,963857191877664901),(1534,1085470876571549856),(1536,2393611563733162676467502080507924),(1550,8412679160296561352741),(1563,140200014946454),(1568,16175079625),(1571,15503990985),(1576,140204712845471),(1578,157906306158329487247986210662206088093716),(1579,693273020434127527614594883592),(1581,102762421323925919113617413),(1583,16576921702),(1584,88521222373392),(1586,1639378441399271473),(1588,103366375415956),(1593,9408924972660920287408),(1594,103367511432038389324652566),(1596,107598678076773038438522948),(1607,767558489734897463723427094553),(1608,1107986125593870486),(1609,1085471976418697361),(1610,11437373172956055117849),(1614,2576083914037667158376979762454536),(1615,16174981321),(1616,15237542093418975084594),(1622,2576175539736011340464119670374431),(1626,119688342092277903713206338),(1628,1004420927826411550),(1629,128452205509045803070816264),(1636,1139548160853319900),(1637,1139543209158131872),(1638,1148550411634221218),(1640,135255501234377),(1641,21270041497080665636292930020198055958),(1648,8412530547011919970436),(1651,16510755045),(1655,9408979023553700995234),(1670,93694038668630719277031449),(1683,8449581680390569533588),(1692,15571026135),(1694,15571099863),(1695,1013431976714764445),(1707,16510755017),(1709,1468229559052197894),(1719,124829818654540477128917014),(1727,16510754985),(1731,131952201162780),(1732,88521356574736),(1744,810733705034899477),(1750,76775681952659249403863214),(1754,15101141161),(1755,9371648634557662142485),(1756,8264843990133075779605),(1759,13490380969)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1399935 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x12fc65080dd0749 0x32541a2809b061a 0xb141db810d0d7a 0x1d943dc84830a36) (w 0x1f8c51387ed0e9e 0x1de35780cd0c6e 0x1445d186651531 0x83c4df401d803a)) (q (w 0x154408687c10496 0x7743c583be80a3 0x1e8c40186ff028a 0xda41b980511092) (w 0x9fc35486df0e6a 0x22f41b181fd016a 0x24244e0833b09be 0x26e42a8810d058a))) (q (q (w 0x324c19688728137 0x1441b788e10eb6 0x43439a8369002a 0x83c10f40518aa2) (w 0x7b44df89bd01af 0x26c02880b50382 0x1af408682c51212 0x1afc00e40519372)) (q (w 0x2c4c0188214803b 0x13c430683cd1a4e 0x2402180408063 0x2d9403d40438022) (w 0x8d430b8265063e 0x6842bc81c90036 0x1acc0f485f50132 0x12200dc20f058a)))) (q (q (q (w 0x27244bf89f3019a 0xb140e4853080f7 0x21634680848137 0x28a4511834513a5) (w 0xf143ae875b15aa 0x4441ba8371090e 0x41462a8b9b132a 0x146c06682c5033e)) (q (w 0x38e3618cd081bb 0x39646f8917136d 0x392073c893136d 0x26d40ff8385070e) (w 0x332c5fa88bb04ae 0x1b145a48bfd0f92 0x66a072c90505b6 0x3a608687c10eb6))) (q (q (w 0x51423740eb8aa2 0xf7424486ff03ba 0xfbc42487a31006 0x154408687c116be) (w 0x3644d286f5134e 0xb1419089af1302 0x83c39a86df0d52 0x26ac46f860103e6)) (q (w 0x26b4107801b1642 0x3944b58321120a 0x24d400486a90082 0x8944d340d98086) (w 0x1045fa80d881e3 0x26dc2c089aa81b3 0x7f41bd809a81eb 0x24143268655135a))))) (q (q (q (q (w 0x15240c241098642 0x41405088fb010e 0x237c04189ad033e 0xdbc1c68a1b0136) (w 0x20e1608321120a 0x75c3c582551359 0x240c1d586990676 0xc84029805d0106)) (q (w 0x1761608109058a 0x26b43d4820f1975 0x7dc0eb878b0be6 0x240c1d586990676) (w 0x7a42d982c5120a 0x237c0cf8c568107 0x42402e8083071a 0xfa202ec3210582))) (q (q (w 0x66c46f89a71972 0x20e4db8905049e 0x23dc1b78d0d11bd 0x2ec06481230756) (w 0xc540ee82c70676 0x1dcc56a8b1f0f16 0x21c4160805d0ee2 0xc844d789810106)) (q (w 0x26dc35f86a9058a 0x2fb40bd405d83d2 0x19c437a808108a6 0x33344158c7311f6) (w 0xf44d685f90c9a 0xb1c4d2833b016e 0x2dc43c5831503ba 0x1d743ad8ad515ea)))) (q (q (q (w 0xc84482858700ba 0x26dc35486f7058a 0x90a01ec1e90b66 0x32e41c6809111f6) (w 0x4143b689a711be 0x2cc3d580fb021a 0x3141a38521031e 0x26dc07a803d1176)) (q (w 0xb14190893501b2 0x10c02080e512d6 0x1cd4078403d8012 0x1b544db836f0d86) (w 0xaf43078059075a 0x3944b58321007a 0xf600480430082 0x269c45d855109bd))) (q (q (w 0xebc361833b06c6 0x744db82bd1afe 0x1154149405d920a 0x14bc29f86710cee) (w 0x180452a816f0c62 0x241416989a5001e 0x15a040c9350642 0x288c45d87ab034a)) (q (w 0xf2c287833b06c6 0x24d419085b314aa 0x269c37a89a50d5e 0x2dd465a40578102) (w 0xf0c34287270616 0x316c24f84a106de 0xd4058850f0756 0x20e35b86430ca2)))))) (q (q (q (q (q (w 0x147401b85550b1d 0x125423088bb034a 0x20c04a82930cea 0x99c46f88710602) (w 0x1d8c57488090252 0x1e8c3d58a291492 0x26ac00d8315135a 0x269435780cd00ae)) (q (w 0xc844d789810dea 0x241400e89b7058a 0x17404089a7126a 0x3944b5803d136a) (w 0xde02180090082 0x26b44d586ad0035 0x20e19085f90c02 0xc5443883eb0f55))) (q (q (w 0x26944d582c1019a 0x20c37a8057006e 0x17449a8081134e 0xf44da801d136e) (w 0x3944b58321058a 0x1040048043120a 0x269456789a6806f 0x1b4c36189ce807b)) (q (w 0x1bd449c404394fe 0x6c20e405d926e 0x135402185190d5a 0x137426d860d00ba) (w 0x136c54e803c8087 0x10401b84d509ba 0x17626a8a9c806f 0x21e0ee8a810a01)))) (q (q (q (w 0x1fb4079874f0739 0x1abc12086371802 0x120c044851b0d7a 0x10a43164091858a) (w 0x25628d83fb16f2 0x18b42c584290435 0x2a4c266409b8a36 0x6ac427846308ca)) (q (w 0x26c5d986fd146a 0x20a404a80c101a6 0x21c04480910ef6 0x1b7c39a8551011a) (w 0x120c0b386af05be 0x22aa048c51b058a 0xb3c05a80910b02 0x126454e84e71136))) (q (q (w 0x126c02e888d1146 0x2444f829b1122 0x4401b889700c2 0x1a5401840918082) (w 0x298444c83530d26 0x2416d889f0122 0x4401b889700c2 0x298454e40918082)) (q (w 0xdcc1404095912e 0x15e4591828301a6 0x83c2d585f50092 0x26e16281e90d5a) (w 0x1f6a050ca9d112d 0x1e2c12686fb0412 0x34c1868255022a 0x12411683190c56))))) (q (q (q (q (w 0x83c2d585f50132 0xb1424181e90d5a 0x224c45040998d7a 0x18444688a30132) (w 0x95c0ff40999156 0x2ff401783870163 0x262017c6bf1692 0x22ac01788910936)) (q (w 0x184306888b05b6 0x113442a807e805f 0x26c3f383e31ab6 0xe404380890fa2) (w 0x120c16f82c50936 0x1ad439a86df0a36 0xcec14340398aa2 0x22445a48bfd1b42))) (q (q (w 0x146c01787350072 0x139c44d82cf016a 0x7a404a84990142 0x184446805d0122) (w 0xdc44588a3112e 0x10400482db0022 0x11740238408805f 0xd9201bc47915f6)) (q (w 0x25245038039819a 0x2ebc62f82ef1392 0x22e419085b30052 0x20d401b404785f6) (w 0x16a4023802d08ea 0x27f202ec60d08f2 0xf9c2b5894900f6 0x16a4023802d00ba)))) (q (q (q (w 0xc8417d847908ea 0x1244ed40478c1a 0x20d4066835313ba 0x279c4dd893b0d7e) (w 0x11e0308321008e 0x67402980a710ed 0x1c94492814111ca 0x152408b88c107d2)) (q (w 0x120c11589e502ce 0x1afc00e80cd021a 0x279c4dd893b1396 0x13dc273891113be) (w 0xc84030804709aa 0x4341e94047858a 0x135427289a702ca 0x197c49a405d936e))) (q (q (w 0xd4c4d689ab0092 0x33435f805d106a 0x11c4d289a9136e 0x11e16281310642) (w 0x24d408686bd01ad 0x42c01e89ad1356 0x13bc41a86bf06a6 0x4c419089a9136e)) (q (w 0xbc0238499058a 0xf600880090082 0xf43068bd504ed 0x24020802f008e) (w 0x13bc57b403d8022 0x11e64f89a9136e 0x2bfc1c388930161 0x1afc00e8b4917fa))))))) (q (q (q (q (q (q (w 0x7648289b712d6 0x16a42b580370059 0x11e423a82310052 0x43c4b888fd03a2) (w 0x279a014c60d0d7e 0x11c00e80291882 0x10400482db007a 0x31044b8401d805e)) (q (w 0xa6020802f021e 0x1a5401880391375 0x7244ed83530d26 0x146416d820f061a) (w 0x43449d89df058a 0xb441a89dc805b 0x1adc45c80ad1396 0x20f40548002805b))) (q (q (w 0x11f4032806d0ef2 0x17c43b81ad0582 0x32c49289b10282 0x27940b381171182) (w 0x334000848311ca 0x272c4dd810d011a 0xb426a84e709e2 0xb1462089df1276)) (q (w 0x146408788b90052 0x104017813100c2 0xe00e80110012 0x59c46f814b1175) (w 0x4241808d136a 0x13bc27289a5134e 0xb14190890509aa 0x159c0ce88de8053)))) (q (q (q (w 0x2c340ed80b70276 0x94c0da84b110e2 0x63c45d85371a7e 0x1edc4d58ad50ec6) (w 0x1aa4186801b0f62 0x1a544d689b5041e 0x269459988350102 0xb14190810d025e)) (q (w 0x197c49a80830d6e 0xc00e89a90052 0x104008802f0262 0x34f44d3402d8012) (w 0x197c49a8083005a 0x2402081310052 0xc4d4801d0022 0x7a41644029805e))) (q (q (w 0x19c2016c9350a32 0x183c11d86770b6a 0x189c3a7802d057a 0x120c3c4859b0fda) (w 0x2af426a84e5134e 0x22ec12b89a50dbe 0x2ff45f889b51356 0x1b140c1829b1692)) (q (w 0x24144d4802912d6 0x4c400e87110006 0x2416d8041005e 0x1f244b540038022) (w 0x11414a82268013 0xcec1098245074e 0xb1417582e903c2 0x1f2411d896b0642))))) (q (q (q (q (w 0x76062860f057a 0x3e44d386c30da9 0x1b6c26a87ab0ec6 0x7400480298c1e) (w 0x152004c1950d5a 0x26d466485af0c62 0xc841628029031e 0x145c4b586910d26)) (q (w 0x65400489ab094a 0x13fa004c60f0db6 0x1b5434886c30076 0x39c4d6401d8db6) (w 0x260419080dd170e 0x2872014c6a9135e 0x26dc1b787350aae 0x8640fe840d074e))) (q (q (w 0x145c4d5802912d6 0x13fc066851b0d86 0xaf448282db134a 0x1aa44d486db09aa) (w 0xa6307801d136a 0xc8439a837906d1 0x104c4b589b7021a 0x1bd43e48059134e)) (q (w 0x237c00e89b50052 0x22ec0e281b11352 0x183c36d84d50012 0x70c5864009832a) (w 0x1d8c0c781431176 0xc343d887b715aa 0x654162810d041e 0x149444a401d8d72)))) (q (q (q (w 0x2b545108a27058e 0x1d743ad83dd0546 0x41c19684c30472 0x70c46f8871161a) (w 0x1aa44c081950362 0xa60f485ab0d72 0x1eac40b876300f1 0xa445d802d0f52)) (q (w 0x17cc2d581e9023a 0x1b1414d86d51356 0x269c4d6801d12d6 0x13bc5678bf51352) (w 0x24d44c081950932 0x135435480090a32 0x13fc0c683de803b 0x21c2014c9a5134e))) (q (q (w 0x99c024896b0096 0x1eac4498763135a 0x26ac39a802d136e 0x1b0c2728ce71352) (w 0x241416d82e30052 0x1bdc0048519126a 0x744d280cd09aa 0x2a3404283148053)) (q (w 0x339c3ae89ab15aa 0x13fc43886c304ce 0x22ec0e281c31352 0x744d280cd0052) (w 0x2428c893509aa 0x20c4b5401d8d52 0x2449a8abd14e6 0x7436d80110006)))))) (q (q (q (q (q (w 0x26aa00ec0110006 0x15c014c75d07aa 0x31469c84d504ce 0x22ec4d488710106) (w 0x6c40de81bb136e 0xb1428c893518a2 0x744da8081134e 0xb600880030012)) (q (w 0x15c06680290221 0x1bd44d484d5134a 0x146449a8d3d1a72 0xa604089a7058a) (w 0xa40418101136d 0x1b0c01688df020a 0x24140ca8081134e 0x440018009126a))) (q (q (w 0x1d2014c01d136a 0x9c18a850f0d1a 0x334088875d15aa 0x143c3178006804f) (w 0x1cfc1e180351052 0xb9c111838304be 0xb0c34683171922 0x1e06681e90d5a)) (q (w 0x97c1038aed0625 0x20a4632862f167e 0x2e2c40b873f0722 0x262c3d487ad0786) (w 0x3f40818007170a 0x1ab4066802701f6 0x269a003c5ab03d2 0x2e12016cacf001e)))) (q (q (q (w 0x21c416182670f4a 0x3ec46f82b503de 0x26940668027000e 0x17cc4d681e9005a) (w 0x2fd44d484d51356 0x60c55e829b0daa 0x26d4014896b0d8a 0x2449a8519003a)) (q (w 0x65400889051302 0x2fd44e740078006 0x77c16e89cd0092 0x146424c80cd0002) (w 0x26fa004c10f02e2 0x70408686bd01ae 0x24dc4dc89bd058a 0x2464f851903be))) (q (q (w 0x355a004c10f02e2 0x2616d80090742 0x24e44978077126d 0x21b200ec5191276) (w 0x1d9418782670376 0x18dc24187ed00ea 0x65406680770a36 0x323c47140278d52)) (q (w 0x1a0424381230362 0x128419f81e7117e 0xedc5b8818f03ba 0x1d6c56a8a8d1452) (w 0xb144e886a90eba 0x99c6c44029819a 0x2d140148b7311c6 0xb1426e851b0e6a))))) (q (q (q (q (w 0x157c4bf4029819a 0x149c08f8b25022e 0x16ec09f80750eba 0x654066848309b2) (w 0x36a016c16305b6 0x2384062834706f2 0x27240e281bd117a 0x1aa401689bb12da)) (q (w 0x25b402889c8805b 0x1834001802d004e 0x83c014402f800e 0x26e417789cf1396) (w 0x2d400e802f12de 0x160431184d50d62 0x2a746208bf50daa 0x183414d88b9193e))) (q (q (w 0xc00380090a32 0x22fc2f789ca8053 0x4a447181b1037a 0xc444989d88063) (w 0x1245148853139e 0x2e1406687a30e9e 0x30744e689b9058a 0x45a018c51912de)) (q (w 0x1aa424189251942 0x272201ac6bd058a 0xde30689bf017a 0xd649280350eb5) (w 0x70c4dd819b10e5 0x1e8c0c788bd038a 0xba01cc2c50eb6 0xdc388802d0086)))) (q (q (q (w 0x3254186836f041e 0xd44de80391452 0x654162810d0d7a 0x2405a80310a32) (w 0xb60018029000e 0x1d40e28527116d 0x1364013816312e2 0xb44b680cd0906)) (q (w 0x14640ca80b50062 0xa400180070012 0x9e003860d01c6 0x740b381c51165) (w 0x146449c848309b2 0x38c49782c5126e 0x243068027128e 0x18345ab8003000e))) (q (q (w 0x260038c9f000e 0x58c4dd83210421 0x1aa40ca806f1396 0x1d3c1db896e803b) (w 0x17bc2908853060a 0x6540628347003a 0x6c4471401d8d52 0x25bc4dc88bf170e)) (q (w 0x2e1c5924027832a 0xa6190819500ee 0x1cd40d8801511c1 0xc8401489bb117a) (w 0x154406680a28053 0xa4037896d0e6a 0x760ca801d004e 0xa639a85510145)))))))) (q (q (q (q (q (q (q (w 0xb633b8dad0ce1 0xff43318b050c81 0x1f2400e402f88e6 0x13541a680971b6a) (w 0x814109401d94d2 0x29c2002c00500d6 0x21d43c9851d00fa 0x2dd44e889b91396)) (q (w 0xc2418680f906e6 0x1e8c3d58a290ec6 0xb1419080c505ca 0x9c00088bc8063) (w 0x78410280190062 0xb5c33a83fd0426 0x1fac14c833b06c6 0x81c002822704fe))) (q (q (w 0xb6c0ca82370c6a 0x135415e8db50c1a 0xd340ef823b14d2 0x35fc35887c9012e) (w 0xb41fe80fe800b 0x1200cc2bd0cee 0x209c11d80190c62 0xc388801d016a)) (q (w 0x29a41a680970c1a 0x2722002c0070012 0x35fc57582ef0002 0x1d944928752803b) (w 0x279c06686370fda 0x13546da89d91392 0x7405a86a914d2 0x761a680970c1a)))) (q (q (q (w 0x72013c43b0809 0x1c004800500b2 0x1e0a002c003032a 0xd1419f8289007e) (w 0x334c06080d306d6 0x2d5436f83050b6e 0x1cd42a880290d6a 0x120428d84830d5e)) (q (w 0x299444d82cf002e 0x2a7444c84d509ce 0x183445182df193e 0x140018195112e) (w 0xcec17a40058022 0xa43538305016e 0x1a5c00b80078a36 0xb3c26a8a651156))) (q (q (w 0x2bac36a889b1132 0x183455c8c9f153a 0x29645614009912e 0xc8c2af886911ca) (w 0x24442418b9b1802 0x1c9c3218b66803b 0x21a442e82bd03f2 0x16ec63a83231026)) (q (w 0x149c592855f06f2 0xbcc05b826d003a 0x1a9c36f819505ea 0xaec14c8b66803b) (w 0xc8c0298869160e 0x230429382110466 0xd6c1ac87f31b72 0x58c488801d0746))))) (q (q (q (q (w 0x120c353800703a2 0x2bac62081950012 0x2d5c2858a9d09aa 0x183436a869717ea) (w 0x1e25b8c9f016a 0x984182867b19a5 0x2d439a833b06b6 0x318200ec551096e)) (q (w 0x22f449b819b145e 0x14840fc876510ba 0x334c4de87f91026 0x65433d86a50056) (w 0xa62a88735021a 0x4f40c2809f0b29 0x21743b287771012 0x21cc1bc8a2f10be))) (q (q (w 0x6540d881c311c2 0x66c49b402b8e6a 0xde43b2801904ea 0x28dc1b5880d0c4e) (w 0xac45e852110fa 0xbd417980b70052 0x43439a8551003a 0x1b7c003896d1376)) (q (w 0x2bac62081950012 0x2d5c2858a9d09aa 0x183436a869717ea 0x1e25b8c9f016a) (w 0x190401783db004d 0xaec57e80190982 0x1f8c0298869144e 0x8445f582330646)))) (q (q (q (w 0x24ac26a88cf1b6e 0x279c28d86a70906 0x51c17a4027821a 0x434013835b0362) (w 0x279c4bf86a70a36 0x2405a80071392 0x310464f84b7032a 0x142c54e84d515d6)) (q (w 0x1b5434b8bf516ae 0x1a141b540078c1a 0xdbc013c55119a6 0x143c08689c91376) (w 0x77c000800b074e 0x18c1ae81af158e 0x13542858691000e 0x31045758b570daa))) (q (q (w 0x2fd43068c9f153a 0x12dc0ca80ed0012 0x78c3078190800f 0xe9c1b780270a1e) (w 0x2e1ae81af0016 0x546bf83231269 0x6c407788df153e 0x2c4da873506b6)) (q (w 0x26b435c84d5021a 0x26a40ca890517ea 0x2b0c49a401589de 0x2d440c5819b0676) (w 0x19ec1b783790eca 0x21f4669836b101a 0x1cd400a88bb0a42 0x43400589b50dbe)))))) (q (q (q (q (q (w 0x26b435c8905032a 0x26a42a884d517ea 0xdbc197400b89de 0x1484352836b16a2) (w 0x3c4da86df0e6a 0xa6c3e488bb1356 0x25ac36282d11506 0x13bc4d485510016)) (q (w 0x26b435c819509aa 0x3ac4d4400b97ea 0xc8c46f818b037a 0x26a40e68b0c801f) (w 0x6540078b21193a 0x8c09d400f8646 0x1d8c3ba8901046a 0x1ed43db81e51716))) (q (q (w 0x157c1bc854701c2 0x22ec46f8871161a 0x26a40e281bd039a 0x16ac352800f09b6) (w 0x26ac191820f136a 0x18040868935015e 0x1b6c4b585f30c1e 0x26040ca8009157a)) (q (w 0x3e5fa89ad135e 0x55c46f852700cd 0x1a9c0e281bd1176 0x269427f8001002e) (w 0x2400784d50016 0x662005c4b7032a 0x83c047400f837a 0x37c67040158646)))) (q (q (q (w 0x30dc0268bf9025a 0x109463c401785a2 0x1f84205879d0c52 0x27405c80c30b1e) (w 0x65445d81cf0a42 0x154c35289af1302 0x21c2011c9a911be 0x2044011819b0386)) (q (w 0x541ee875b1006 0xc8c107805b04fa 0x237c2a9801712d6 0x26d426a8bf5135a) (w 0x26ac49a8aeb0be6 0x3c27f89a90b02 0x241435f8cef00b2 0x12dc0ca8009136e))) (q (q (w 0xc003800b14e6 0x5600280ed0022 0x25ac103832301d1 0x61c0c4831b053e) (w 0x1fcc39286550a92 0xe340c583a706b2 0x3c4d4801502fa 0x16407b84d5126a)) (q (w 0x29cc35f8cef15d6 0x1c482800b136e 0x65400280ed0012 0x1e42003c0110006) (w 0x2e3618ce70e52 0xdbc0f1894d1369 0x31a40bb80b702ea 0x3e168819506b6))))) (q (q (q (q (w 0xcec1ae8cad1369 0x3c45d800d0a3a 0x237c00589b70aae 0x26ac4b586ab0256) (w 0x339c4d48071134a 0x2f9456784d51afe 0x24144d38abb0d86 0x1d72005cbf5032a)) (q (w 0x17c13389971096 0x24c45f8875018e 0x1cd459088e30362 0x2d436f86a70a36) (w 0xc8c1078201014a 0x2fd44e7890d032a 0x25bc57589d91372 0x1b54349869116ae))) (q (q (w 0x1d9c1238160801b 0x19d43cf816d0c86 0x121c23084650ede 0x15545968a4910a6) (w 0x2dec37e8b790a9a 0x1a9c39a8bb30676 0x2b0c063851d0dbe 0x296445f80b510ea)) (q (w 0x5f40d884270126 0x26244e8890d032a 0xa5a007c2bd1372 0x151416b8419053a) (w 0x2b0c17a8175039e 0x2d41ae81910c66 0x189c00784131766 0x3449c801903ea)))) (q (q (q (w 0x272c4ec896f0d2e 0x2d5c36a89b909aa 0x327c54e8c4115d6 0x1c005860d1572) (w 0x140768bf50012 0x1600181950022 0x4505801d0115 0x2fc0278a0d138a)) (q (w 0x36d430989e315d6 0x1e35e810d1332 0x21fc2a9843f0335 0x5ac0d881c311da) (w 0x42418a0b0b3e 0x4344cc804f138a 0x1c4a283230d7a 0x3382004c8a7032a))) (q (q (w 0x1edc1e787630686 0x157402f8485138a 0x27e434a869706f2 0x29cc46588ed10fe) (w 0x7343378c470dae 0x278c27b81c5037a 0x1c4a283230012 0x26cc0018195021a)) (q (w 0x1e0088005114e 0x27545f2803313c5 0x1445389b3000e 0x1ae46b740078022) (w 0x2ac0c987310fc6 0x146c1dd85fd01aa 0x282c57583870d4e 0x4241801f0042))))))) (q (q (q (q (w 0x278c4ea89c500d2 0x135427b84e709e2 0x25ec36282d1157a 0x1445389b3000e) (w 0x6ec47640078022 0x1d4133810710fe 0x1d946df89450a32 0x282c28d86370fda)) (q (w 0x1abc06680010906 0x2af2004c4db032a 0xc00489c509e2 0x4400288a71366) (w 0x1d2004c00701da 0x41c293848309b2 0x23b450589c5018a 0x60c5f889451196))) (q (q (w 0x278c6da81c5037a 0x26cc00181950012 0x3b40088005114e 0x2752004c6c5000e) (w 0x144d980091572 0x403b8a0a8013 0xd344ea8097138a 0x36d430989e3017e)) (q (w 0x71400940018642 0x229c00089450642 0xc3410780248017 0xc8407c875b1452) (w 0x229c08680ed058a 0x8344fc400d8d7a 0x3443ad89c5019e 0x23b443f85530336)))) (q (q (w 0x344658d870386 0x1af400589e309b6 0x44a28321032a 0x1c076800912f6) (w 0xc4d98011114e 0x139c53f4003800a 0x1cc00d8a0c8017 0x27bc356800b13f2)) (w 0xc4ea84e70c46 0x25ec1908001128a 0x229c00380ed0012 0x880051366)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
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
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1399935 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z932,(R Z4155 u56 56),Z932,Z932⟩,Z1865,(R u124 Z2684 124)⟩,⟨⟨Z284,Z3916,Z284,Z284⟩,(R u21 Z1130 21),Z2059,(R u57 Z2921 57)⟩,⟨⟨Z516,Z3992,Z516,Z516⟩,Z1349,Z2276,Z3181⟩,⟨⟨Z743,(R Z4079 u36 36),Z743,Z743⟩,(R u96 Z1583 96),Z2431,Z3500⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3787,(R u1 Z42 1),(R u1 Z42 1)⟩,Z980,(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z400,Z3933,Z400,Z400⟩,Z1182,Z2140,(R u121 Z2944 121)⟩,⟨⟨Z547,(R Z4009 u56 56),Z547,Z547⟩,Z1397,Z2345,Z3234⟩,⟨⟨Z786,Z4101,Z786,Z786⟩,(R u96 Z1635 96),Z2483,Z3560⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3854,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1031,(R u101 Z1941 101),Z2804⟩,⟨⟨Z469,Z3952,Z469,Z469⟩,(R u96 Z1228 96),Z2194,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨Z589,Z4028,Z589,Z589⟩,Z1510,Z2374,Z3322⟩,⟨⟨Z816,Z4118,Z816,Z816⟩,Z1712,Z2565,Z3610⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3892,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u21 Z1077 21),Z2011,Z2886⟩,⟨⟨Z496,Z3970,Z496,Z496⟩,Z1300,(R u124 Z2252 124),(R u57 Z3111 57)⟩,⟨⟨(R Z644 u5 5),(R Z4046 u56 56),(R Z644 u5 5),(R Z644 u5 5)⟩,(R u96 Z1541 96),Z2406,Z3436⟩,⟨⟨Z883,Z4136,Z883,Z883⟩,(R Z1787 u36 36),Z2619,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z941,Z4161,Z941,Z941⟩,Z1870,(R u124 Z2688 124)⟩,⟨⟨Z305,Z3920,Z305,Z305⟩,(R u21 Z1144 21),(R u57 Z2076 57),(R u57 Z2926 57)⟩,⟨⟨Z520,Z3996,Z520,Z520⟩,Z1363,(R u101 Z2304 101),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z759,Z4083,Z759,Z759⟩,(R u96 Z1587 96),Z2439,Z3512⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3813,(R u65 Z63 65),(R u65 Z63 65)⟩,Z989,(R u37 Z1908 37),Z2770⟩,⟨⟨Z406,Z3938,Z406,Z406⟩,(R u96 Z1213 96),Z2154,(R u57 Z2953 57)⟩,⟨⟨Z555,Z4015,Z555,Z555⟩,(R u21 Z1449 21),Z2356,Z3253⟩,⟨⟨Z795,(R Z4105 u36 36),Z795,Z795⟩,(R (R u96 (R Z1655 u92 92) 96) u128 128),(R Z2487 u128 128),Z3568⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3873,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1040 u92 92),(R u37 Z1961 37),(R Z2829 u56 56)⟩,⟨⟨Z473,Z3956,Z473,Z473⟩,(R u57 Z1245 57),Z2203,(R u121 Z3037 121)⟩,⟨⟨Z598,Z4033,Z598,Z598⟩,Z1520,Z2382,Z3331⟩,⟨⟨Z821,Z4123,Z821,Z821⟩,(R Z1735 u36 36),Z2583,Z3639⟩⟩,⟨⟨⟨Z176,Z3900,Z176,Z176⟩,(R u21 Z1085 21),Z2042,Z2892⟩,⟨⟨Z500,Z3974,Z500,Z500⟩,Z1311,Z2258,(R u57 Z3124 57)⟩,⟨⟨Z671,Z4052,Z671,Z671⟩,Z1545,Z2413,Z3451⟩,⟨⟨Z898,Z4141,Z898,Z898⟩,Z1808,Z2642,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3775,(R u65 Z27 65),(R u65 Z27 65)⟩,Z946,(R u101 Z1889 101),Z2692⟩,⟨⟨Z331,Z3924,Z331,Z331⟩,(R u85 Z1158 85),(R u121 Z2096 121),(R u121 Z2935 121)⟩,⟨⟨Z528,Z4000,Z528,Z528⟩,Z1367,Z2330,Z3211⟩,⟨⟨Z774,Z4087,Z774,Z774⟩,Z1592,Z2458,Z3519⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1011,(R u37 Z1913 37),Z2790⟩,⟨⟨(R u65 Z441 65),Z3942,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u96 Z1219 96),(R Z2166 u122 122),Z2999⟩,⟨⟨Z563,Z4020,Z563,Z563⟩,(R u21 Z1462 21),Z2365,(R Z3261 u128 128)⟩,⟨⟨(R u96 Z806 96),(R Z4109 u36 36),(R u96 Z806 96),(R u96 Z806 96)⟩,(R u37 (R u1 Z1666 1) 37),Z2537,Z3574⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3878,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1062 85),(R u101 Z1985 101),Z2839⟩,⟨⟨Z478,Z3961,Z478,Z478⟩,(R u121 Z1265 121),Z2220,(R u124 Z3086 124)⟩,⟨⟨(R Z614 u92 92),(R Z4038 u36 36),(R Z614 u92 92),(R Z614 u92 92)⟩,(R u96 Z1530 96),Z2388,Z3341⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4127,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1755,(R Z2592 u122 122),Z3651⟩⟩,⟨⟨⟨Z182,(R Z3906 u36 36),Z182,Z182⟩,(R u85 Z1106 85),Z2048,(R Z2907 u128 128)⟩,⟨⟨Z505,Z3980,Z505,Z505⟩,Z1331,(R u124 Z2263 124),(R u121 Z3143 121)⟩,⟨⟨Z697,Z4056,Z697,Z697⟩,Z1565,Z2417,Z3462⟩,⟨⟨Z904,Z4146,Z904,Z904⟩,Z1846,Z2646,Z3718⟩⟩⟩,⟨⟨⟨⟨Z35,Z3782,Z35,Z35⟩,Z967,(R u101 Z1895 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z347 u69 69),Z3929,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u85 Z1168 85),Z2117,(R u121 Z2939 121)⟩,⟨⟨Z539,Z4004,Z539,Z539⟩,(R Z1391 u92 92),Z2340,Z3227⟩,⟨⟨Z779,(R Z4095 u56 56),Z779,Z779⟩,Z1598,Z2462,Z3525⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3835,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1015,(R u101 Z1936 101),Z2796⟩,⟨⟨Z460,Z3947,Z460,Z460⟩,Z1224,Z2179,(R u57 Z3013 57)⟩,⟨⟨Z577,Z4024,Z577,Z577⟩,(R u85 Z1482 85),Z2369,Z3317⟩,⟨⟨Z810,Z4114,Z810,Z810⟩,(R u101 (R u65 Z1692 65) 101),Z2553,Z3579⟩⟩,⟨⟨⟨Z152,Z3882,Z152,Z152⟩,(R u85 Z1068 85),(R u101 Z1996 101),Z2850⟩,⟨⟨Z488,Z3965,Z488,Z488⟩,(R u121 Z1277 121),Z2227,(R u124 (R (R Z3102 u92 92) u122 122) 124)⟩,⟨⟨Z618,Z4042,Z618,Z618⟩,(R u96 Z1537 96),Z2394,Z3412⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4132,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1763,Z2613,Z3666⟩⟩,⟨⟨⟨Z186,Z3910,Z186,Z186⟩,(R u85 Z1110 85),Z2054,(R u57 Z2914 57)⟩,⟨⟨Z511,Z3984,Z511,Z511⟩,(R (R Z1340 u92 92) u122 122),Z2267,Z3166⟩,⟨⟨Z720,Z4060,Z720,Z720⟩,Z1572,Z2426,Z3470⟩,⟨⟨Z924,(R Z4150 u56 56),Z924,Z924⟩,Z1856,(R u124 Z2678 124),Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3758,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z933,Z4158,Z933,Z933⟩,Z1866,Z2685⟩,⟨⟨Z287,Z3917,Z287,Z287⟩,(R u21 Z1131 21),(R u57 Z2067 57),(R u57 Z2922 57)⟩,⟨⟨Z517,(R Z3993 u36 36),Z517,Z517⟩,Z1355,(R u37 Z2278 37),Z3183⟩,⟨⟨Z747,(R Z4080 u36 36),Z747,Z747⟩,(R u96 Z1584 96),Z2433,Z3505⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3789,(R u1 Z43 1),(R u1 Z43 1)⟩,Z983,Z1905,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z402,Z3934,Z402,Z402⟩,Z1188,Z2141,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z548,(R Z4010 u56 56),Z548,Z548⟩,Z1402,Z2346,Z3235⟩,⟨⟨Z788,Z4102,Z788,Z788⟩,(R u96 Z1646 96),(R Z2484 u128 128),Z3563⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3861,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1036 u92 92),Z1958,Z2806⟩,⟨⟨Z470,Z3953,Z470,Z470⟩,Z1235,Z2195,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨Z590,Z4029,Z590,Z590⟩,Z1517,Z2375,Z3325⟩,⟨⟨(R u96 Z817 96),Z4119,(R u96 Z817 96),(R u96 Z817 96)⟩,Z1729,Z2571,Z3620⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3896,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u21 Z1078 21),Z2020,Z2888⟩,⟨⟨Z497,Z3971,Z497,Z497⟩,Z1305,Z2254,(R u57 Z3112 57)⟩,⟨⟨Z647,Z4048,Z647,Z647⟩,(R u96 Z1542 96),Z2409,Z3437⟩,⟨⟨Z894,(R Z4137 u56 56),Z894,Z894⟩,(R Z1788 u36 36),Z2624,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z943,(R Z4163 u56 56),Z943,Z943⟩,(R u37 Z1875 37),Z2689⟩,⟨⟨Z308,Z3921,Z308,Z308⟩,(R u21 Z1145 21),(R u57 Z2080 57),(R u57 Z2927 57)⟩,⟨⟨Z521,Z3997,Z521,Z521⟩,Z1364,(R u101 Z2316 101),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z760,Z4084,Z760,Z760⟩,(R u96 Z1588 96),Z2451,Z3514⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3816,(R u65 Z64 65),(R u65 Z64 65)⟩,Z992,(R u37 Z1910 37),Z2771⟩,⟨⟨(R u1 Z408 1),Z3939,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1215,Z2156,(R u57 Z2954 57)⟩,⟨⟨Z557,Z4016,Z557,Z557⟩,(R u21 Z1452 21),Z2358,(R Z3258 u128 128)⟩,⟨⟨(R Z798 u32 32),(R Z4106 u36 36),(R Z798 u32 32),(R Z798 u32 32)⟩,(R (R u96 Z1656 96) u128 128),(R u57 Z2490 57),Z3569⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3874,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1041 u92 92),(R u37 Z1969 37),(R Z2830 u56 56)⟩,⟨⟨Z474,(R Z3957 u56 56),Z474,Z474⟩,(R u57 Z1248 57),Z2214,(R u121 Z3038 121)⟩,⟨⟨Z604,Z4034,Z604,Z604⟩,(R Z1521 u32 32),Z2383,Z3333⟩,⟨⟨(R u96 Z822 96),Z4124,(R u96 Z822 96),(R u96 Z822 96)⟩,Z1750,(R Z2588 u122 122),Z3641⟩⟩,⟨⟨⟨Z177,Z3901,Z177,Z177⟩,Z1102,Z2043,Z2897⟩,⟨⟨Z501,Z3975,Z501,Z501⟩,Z1312,(R u124 Z2259 124),(R u121 Z3132 121)⟩,⟨⟨Z683,(R Z4053 u36 36),Z683,Z683⟩,Z1546,Z2414,Z3454⟩,⟨⟨Z899,Z4142,Z899,Z899⟩,Z1813,Z2643,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3776,(R u65 Z31 65),(R u65 Z31 65)⟩,Z956,(R u101 Z1890 101),(R u124 Z2693 124)⟩,⟨⟨Z334,Z3926,Z334,Z334⟩,(R u85 Z1159 85),(R u121 Z2100 121),(R u121 Z2936 121)⟩,⟨⟨Z529,Z4001,Z529,Z529⟩,(R Z1388 u92 92),Z2332,Z3213⟩,⟨⟨Z775,Z4089,Z775,Z775⟩,Z1595,Z2459,Z3521⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3825,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1012,(R u101 Z1932 101),Z2793⟩,⟨⟨(R u65 Z447 65),Z3943,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1221,(R Z2167 u122 122),(R u57 Z3010 57)⟩,⟨⟨Z564,Z4021,Z564,Z564⟩,Z1470,Z2366,(R Z3262 u128 128)⟩,⟨⟨Z807,(R (R Z4110 u36 36) u56 56),Z807,Z807⟩,(R u37 (R u1 Z1672 1) 37),Z2541,Z3575⟩⟩,⟨⟨⟨Z141,Z3879,Z141,Z141⟩,(R u85 Z1064 85),(R u101 Z1986 101),Z2840⟩,⟨⟨Z479,Z3962,Z479,Z479⟩,(R u121 Z1268 121),Z2222,(R (R u124 (R Z3099 u122 122) 124) u128 128)⟩,⟨⟨(R Z615 u92 92),Z4039,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1532,Z2389,Z3351⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4128,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1758,Z2594,Z3661⟩⟩,⟨⟨⟨Z183,Z3907,Z183,Z183⟩,(R u85 Z1107 85),Z2049,(R Z2909 u128 128)⟩,⟨⟨Z506,Z3981,Z506,Z506⟩,(R (R Z1336 u92 92) u122 122),Z2264,(R u121 Z3144 121)⟩,⟨⟨Z701,Z4057,Z701,Z701⟩,Z1566,Z2418,Z3463⟩,⟨⟨Z906,Z4147,Z906,Z906⟩,Z1850,Z2647,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3783,(R u1 Z37 1),(R u1 Z37 1)⟩,Z968,(R u101 Z1896 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z352 u69 69),Z3930,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1169 85),Z2133,(R u121 Z2940 121)⟩,⟨⟨Z543,Z4006,Z543,Z543⟩,(R Z1392 u92 92),Z2341,Z3231⟩,⟨⟨Z781,(R Z4096 u56 56),Z781,Z781⟩,Z1599,Z2468,Z3528⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3837,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1018,(R u101 Z1937 101),Z2797⟩,⟨⟨Z462,(R Z3949 u36 36),Z462,Z462⟩,(R u96 Z1225 96),Z2191,(R u57 Z3014 57)⟩,⟨⟨Z586,Z4025,Z586,Z586⟩,Z1500,Z2370,Z3318⟩,⟨⟨(R u96 Z811 96),Z4115,(R u96 Z811 96),(R u96 Z811 96)⟩,(R u101 (R u65 Z1698 65) 101),Z2557,Z3583⟩⟩,⟨⟨⟨Z153,Z3883,Z153,Z153⟩,(R u85 Z1069 85),(R u101 Z1998 101),Z2854⟩,⟨⟨Z489,Z3967,Z489,Z489⟩,Z1288,Z2230,(R (R u124 (R (R Z3104 u92 92) u122 122) 124) u128 128)⟩,⟨⟨Z619,Z4043,Z619,Z619⟩,(R u96 Z1538 96),Z2395,Z3432⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4133,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1765,Z2615,Z3668⟩⟩,⟨⟨⟨Z187,Z3911,Z187,Z187⟩,(R u85 Z1111 85),Z2055,(R u57 Z2917 57)⟩,⟨⟨Z512,Z3985,Z512,Z512⟩,Z1341,(R u124 Z2268 124),Z3167⟩,⟨⟨Z723,(R Z4061 u56 56),Z723,Z723⟩,(R Z1577 u32 32),Z2427,Z3471⟩,⟨⟨Z925,Z4152,Z925,Z925⟩,Z1859,Z2679,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3759,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z934,Z4159,Z934,Z934⟩,Z1867,Z2686⟩,⟨⟨(R Z296 u69 69),Z3918,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1133 21),(R u57 Z2070 57),(R u57 Z2924 57)⟩,⟨⟨Z518,(R Z3994 u36 36),Z518,Z518⟩,Z1358,(R u37 Z2287 37),Z3204⟩,⟨⟨Z749,Z4081,Z749,Z749⟩,(R u96 Z1585 96),Z2434,Z3508⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3792,(R u1 Z44 1),(R u1 Z44 1)⟩,Z985,(R u37 Z1906 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z404,Z3935,Z404,Z404⟩,Z1194,Z2142,(R u57 Z2951 57)⟩,⟨⟨Z550,Z4013,Z550,Z550⟩,Z1408,Z2347,Z3236⟩,⟨⟨Z790,(R Z4103 u36 36),Z790,Z790⟩,(R u96 (R Z1653 u92 92) 96),(R Z2485 u128 128),Z3564⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3866,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1037 u92 92),(R u37 Z1959 37),Z2823⟩,⟨⟨Z471,Z3954,Z471,Z471⟩,(R u57 Z1239 57),Z2196,(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨Z591,(R Z4030 u56 56),Z591,Z591⟩,Z1518,Z2377,Z3327⟩,⟨⟨(R u96 Z819 96),(R Z4120 u56 56),(R u96 Z819 96),(R u96 Z819 96)⟩,Z1732,Z2579,Z3632⟩⟩,⟨⟨⟨Z174,Z3897,Z174,Z174⟩,(R u21 Z1080 21),Z2026,Z2889⟩,⟨⟨Z498,Z3972,Z498,Z498⟩,Z1309,(R u124 Z2255 124),(R u57 Z3117 57)⟩,⟨⟨Z648,Z4049,Z648,Z648⟩,Z1543,Z2411,Z3439⟩,⟨⟨Z896,Z4139,Z896,Z896⟩,Z1797,Z2630,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3764,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z944,(R Z4164 u56 56),Z944,Z944⟩,(R u37 Z1879 37),(R u124 Z2690 124)⟩,⟨⟨Z309,Z3922,Z309,Z309⟩,(R u85 Z1156 85),(R u57 Z2083 57),(R u57 Z2928 57)⟩,⟨⟨Z522,Z3998,Z522,Z522⟩,Z1365,Z2325,(R Z3209 u122 122)⟩,⟨⟨Z771,Z4085,Z771,Z771⟩,(R u96 Z1589 96),Z2456,Z3515⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3817,(R u65 Z65 65),(R u65 Z65 65)⟩,Z993,(R u37 Z1911 37),(R Z2776 u56 56)⟩,⟨⟨(R u1 Z421 1),Z3940,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u96 Z1216 96),Z2161,(R u57 Z2955 57)⟩,⟨⟨Z560,Z4017,Z560,Z560⟩,(R u21 Z1456 21),Z2359,(R Z3259 u128 128)⟩,⟨⟨(R Z801 u32 32),(R Z4107 u36 36),(R Z801 u32 32),(R Z801 u32 32)⟩,(R (R u96 (R Z1657 u92 92) 96) u128 128),Z2511,Z3570⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3875,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1970 37),Z2837⟩,⟨⟨Z475,Z3959,Z475,Z475⟩,(R u57 Z1251 57),Z2217,(R u121 Z3040 121)⟩,⟨⟨(R Z612 u92 92),Z4036,(R Z612 u92 92),(R Z612 u92 92)⟩,(R u96 Z1527 96),Z2385,Z3337⟩,⟨⟨(R u96 Z823 96),Z4125,(R u96 Z823 96),(R u96 Z823 96)⟩,Z1752,(R Z2589 u122 122),Z3644⟩⟩,⟨⟨⟨Z180,Z3902,Z180,Z180⟩,(R u85 Z1103 85),Z2045,Z2898⟩,⟨⟨Z502,(R Z3977 u56 56),Z502,Z502⟩,Z1313,Z2260,(R u121 Z3137 121)⟩,⟨⟨Z694,Z4054,Z694,Z694⟩,Z1551,Z2415,Z3456⟩,⟨⟨Z901,Z4143,Z901,Z901⟩,Z1814,Z2644,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3778,(R u65 Z32 65),(R u65 Z32 65)⟩,Z959,(R u101 Z1891 101),Z2696⟩,⟨⟨Z335,Z3927,Z335,Z335⟩,(R u85 Z1166 85),(R u121 Z2102 121),(R u121 Z2937 121)⟩,⟨⟨Z531,Z4002,Z531,Z531⟩,(R Z1389 u92 92),Z2335,Z3219⟩,⟨⟨Z777,Z4090,Z777,Z777⟩,Z1596,Z2460,Z3522⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1013,(R u101 Z1933 101),Z2794⟩,⟨⟨Z455,Z3944,Z455,Z455⟩,(R u96 Z1222 96),(R Z2168 u122 122),(R u57 Z3011 57)⟩,⟨⟨Z565,(R Z4022 u36 36),Z565,Z565⟩,(R u85 Z1475 85),Z2367,Z3267⟩,⟨⟨Z808,(R Z4112 u36 36),Z808,Z808⟩,(R u37 (R u1 Z1677 1) 37),Z2547,Z3577⟩⟩,⟨⟨⟨Z146,Z3880,Z146,Z146⟩,(R u85 Z1065 85),(R u101 Z1987 101),Z2841⟩,⟨⟨Z480,Z3963,Z480,Z480⟩,(R u121 Z1271 121),Z2223,(R (R u124 (R (R Z3100 u92 92) u122 122) 124) u128 128)⟩,⟨⟨(R Z616 u92 92),Z4040,(R Z616 u92 92),(R Z616 u92 92)⟩,Z1533,Z2390,Z3372⟩,⟨⟨(R u21 (R u1 Z847 1) 21),(R Z4129 u56 56),(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1760,Z2601,Z3663⟩⟩,⟨⟨⟨Z184,Z3908,Z184,Z184⟩,(R u85 Z1108 85),Z2051,(R Z2910 u128 128)⟩,⟨⟨Z507,Z3982,Z507,Z507⟩,(R (R Z1337 u92 92) u122 122),(R u124 Z2265 124),Z3155⟩,⟨⟨Z710,Z4058,Z710,Z710⟩,Z1570,Z2421,Z3465⟩,⟨⟨Z920,Z4148,Z920,Z920⟩,Z1854,Z2651,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3784,(R u1 Z38 1),(R u1 Z38 1)⟩,Z969,(R u101 Z1898 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z353,Z3931,Z353,Z353⟩,(R u85 Z1170 85),Z2138,(R u121 Z2941 121)⟩,⟨⟨Z544,Z4007,Z544,Z544⟩,Z1393,Z2342,Z3232⟩,⟨⟨Z782,Z4099,Z782,Z782⟩,Z1605,Z2474,Z3545⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3840,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1019,(R u101 Z1939 101),Z2802⟩,⟨⟨Z463,Z3950,Z463,Z463⟩,(R u96 Z1226 96),Z2192,(R u57 Z3015 57)⟩,⟨⟨Z587,Z4026,Z587,Z587⟩,Z1506,Z2371,Z3319⟩,⟨⟨(R u96 Z813 96),Z4116,(R u96 Z813 96),(R u96 Z813 96)⟩,(R u101 (R u65 Z1703 65) 101),Z2562,Z3593⟩⟩,⟨⟨⟨Z155,Z3885,Z155,Z155⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1999 101),Z2855⟩,⟨⟨Z491,Z3968,Z491,Z491⟩,Z1294,Z2236,Z3105⟩,⟨⟨Z621,Z4044,Z621,Z621⟩,(R u96 Z1539 96),Z2399,Z3433⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4134,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1782,Z2616,Z3670⟩⟩,⟨⟨⟨Z261,Z3913,Z261,Z261⟩,(R u85 Z1112 85),Z2056,(R u57 Z2918 57)⟩,⟨⟨Z513,Z3986,Z513,Z513⟩,Z1343,(R u124 Z2269 124),Z3179⟩,⟨⟨Z724,Z4063,Z724,Z724⟩,(R u96 Z1580 96),Z2428,Z3488⟩,⟨⟨Z927,Z4153,Z927,Z927⟩,Z1862,(R u124 Z2681 124),Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3760,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z936,Z4160,Z936,Z936⟩,Z1869,(R u124 Z2687 124)⟩,⟨⟨Z300,Z3919,Z300,Z300⟩,(R u21 Z1140 21),(R u57 Z2074 57),(R u57 Z2925 57)⟩,⟨⟨Z519,Z3995,Z519,Z519⟩,Z1362,Z2299,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z757,Z4082,Z757,Z757⟩,(R u96 Z1586 96),Z2435,Z3509⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3810,(R u1 Z45 1),(R u1 Z45 1)⟩,Z988,(R u37 Z1907 37),Z2753⟩,⟨⟨Z405,(R Z3936 u56 56),Z405,Z405⟩,(R (R Z1206 u32 32) u56 56),Z2143,(R u57 Z2952 57)⟩,⟨⟨Z554,Z4014,Z554,Z554⟩,(R (R Z1420 u32 32) u60 60),Z2348,Z3237⟩,⟨⟨Z792,(R Z4104 u36 36),Z792,Z792⟩,(R (R u96 (R Z1654 u92 92) 96) u128 128),(R Z2486 u128 128),Z3566⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3868,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1039 u92 92),(R u37 Z1960 37),Z2824⟩,⟨⟨Z472,Z3955,Z472,Z472⟩,(R u57 Z1242 57),Z2197,(R u121 Z3036 121)⟩,⟨⟨Z595,Z4032,Z595,Z595⟩,Z1519,Z2379,Z3328⟩,⟨⟨(R u96 Z820 96),Z4122,(R u96 Z820 96),(R u96 Z820 96)⟩,(R Z1734 u36 36),Z2580,Z3635⟩⟩,⟨⟨⟨Z175,Z3899,Z175,Z175⟩,(R u21 Z1081 21),(R (R Z2034 u36 36) u56 56),Z2891⟩,⟨⟨Z499,Z3973,Z499,Z499⟩,Z1310,(R u124 Z2257 124),(R u57 Z3118 57)⟩,⟨⟨(R Z669 u69 69),Z4051,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1544,Z2412,Z3446⟩,⟨⟨Z897,Z4140,Z897,Z897⟩,Z1799,Z2641,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3774,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z945,Z4167,Z945,Z945⟩,(R u37 (R Z1888 u5 5) 37),(R u124 Z2691 124)⟩,⟨⟨(R Z323 u5 5),Z3923,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1157 85),(R u121 Z2093 121),(R u57 Z2929 57)⟩,⟨⟨Z525,Z3999,Z525,Z525⟩,Z1366,Z2329,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z773,Z4086,Z773,Z773⟩,Z1591,Z2457,Z3517⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3820,(R u65 Z67 65),(R u65 Z67 65)⟩,Z995,(R u37 Z1912 37),(R Z2777 u56 56)⟩,⟨⟨(R u65 Z434 65),Z3941,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u96 Z1217 96),(R Z2164 u122 122),(R u57 Z2956 57)⟩,⟨⟨Z561,Z4018,Z561,Z561⟩,(R u21 Z1458 21),Z2361,(R Z3260 u128 128)⟩,⟨⟨Z804,(R Z4108 u36 36),Z804,Z804⟩,(R (R u96 (R Z1658 u92 92) 96) u128 128),(R u121 Z2516 121),Z3572⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3876,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1060 85),(R u37 Z1971 37),Z2838⟩,⟨⟨Z476,Z3960,Z476,Z476⟩,Z1256,Z2219,(R u121 Z3041 121)⟩,⟨⟨Z613,Z4037,Z613,Z613⟩,(R u96 Z1529 96),Z2387,Z3339⟩,⟨⟨Z825,Z4126,Z825,Z825⟩,Z1753,(R Z2591 u122 122),Z3645⟩⟩,⟨⟨⟨Z181,Z3905,Z181,Z181⟩,(R u85 Z1104 85),Z2047,(R Z2906 u128 128)⟩,⟨⟨Z504,Z3979,Z504,Z504⟩,Z1314,(R u124 Z2261 124),(R u121 Z3138 121)⟩,⟨⟨Z696,Z4055,Z696,Z696⟩,Z1553,Z2416,Z3458⟩,⟨⟨Z903,(R Z4144 u56 56),Z903,Z903⟩,Z1817,Z2645,Z3716⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3780,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z962,(R u101 Z1892 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z343,(R Z3928 u36 36),Z343,Z343⟩,(R u85 Z1167 85),Z2112,(R u121 Z2938 121)⟩,⟨⟨Z532,Z4003,Z532,Z532⟩,(R Z1390 u92 92),Z2336,Z3220⟩,⟨⟨Z778,Z4094,Z778,Z778⟩,Z1597,Z2461,Z3524⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3833,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1014,(R u101 Z1934 101),Z2795⟩,⟨⟨Z459,Z3945,Z459,Z459⟩,(R u96 Z1223 96),Z2170,(R u57 Z3012 57)⟩,⟨⟨Z566,Z4023,Z566,Z566⟩,(R u85 Z1478 85),Z2368,(R (R (R Z3286 u32 32) u56 56) u60 60)⟩,⟨⟨(R u96 Z809 96),(R Z4113 u36 36),(R u96 Z809 96),(R u96 Z809 96)⟩,(R u37 (R u1 Z1678 1) 37),Z2551,Z3578⟩⟩,⟨⟨⟨Z149,Z3881,Z149,Z149⟩,(R u85 Z1066 85),(R u101 Z1995 101),Z2842⟩,⟨⟨Z486,Z3964,Z486,Z486⟩,(R u121 Z1274 121),Z2224,(R (R u124 (R (R Z3101 u92 92) u122 122) 124) u128 128)⟩,⟨⟨(R Z617 u92 92),Z4041,(R Z617 u92 92),(R Z617 u92 92)⟩,Z1536,Z2392,Z3384⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4131,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1761,Z2604,Z3665⟩⟩,⟨⟨⟨Z185,Z3909,Z185,Z185⟩,(R u85 Z1109 85),Z2053,(R Z2911 u128 128)⟩,⟨⟨Z508,Z3983,Z508,Z508⟩,(R (R Z1338 u92 92) u122 122),(R u124 Z2266 124),Z3158⟩,⟨⟨Z718,Z4059,Z718,Z718⟩,Z1571,Z2424,Z3467⟩,⟨⟨Z923,Z4149,Z923,Z923⟩,Z1855,(R u124 Z2675 124),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3786,(R u1 Z39 1),(R u1 Z39 1)⟩,Z979,(R u101 Z1901 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z360,Z3932,Z360,Z360⟩,Z1180,Z2139,(R u121 Z2943 121)⟩,⟨⟨Z546,Z4008,Z546,Z546⟩,Z1396,Z2343,Z3233⟩,⟨⟨Z784,Z4100,Z784,Z784⟩,(R u96 Z1634 96),(R Z2482 u128 128),Z3557⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3841,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1027,(R u101 Z1940 101),Z2803⟩,⟨⟨Z466,Z3951,Z466,Z466⟩,Z1227,Z2193,(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨Z588,Z4027,Z588,Z588⟩,Z1507,Z2372,Z3321⟩,⟨⟨(R u96 Z815 96),Z4117,(R u96 Z815 96),(R u96 Z815 96)⟩,(R u101 (R u65 Z1704 65) 101),Z2563,Z3598⟩⟩,⟨⟨⟨Z158,Z3886,Z158,Z158⟩,Z1076,Z2009,Z2858⟩,⟨⟨Z495,(R Z3969 u36 36),Z495,Z495⟩,Z1296,Z2251,(R u57 Z3106 57)⟩,⟨⟨Z622,Z4045,Z622,Z622⟩,(R u96 Z1540 96),Z2401,Z3434⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4135,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1785,Z2618,Z3689⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z3914 u56 56),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1129,Z2057,(R u57 Z2919 57)⟩,⟨⟨Z515,Z3991,Z515,Z515⟩,Z1347,Z2271,Z3180⟩,⟨⟨Z734,Z4064,Z734,Z734⟩,(R u96 Z1582 96),Z2430,Z3491⟩,⟨⟨Z930,(R Z4154 u56 56),Z930,Z930⟩,Z1863,(R u124 Z2682 124),Z3752⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
