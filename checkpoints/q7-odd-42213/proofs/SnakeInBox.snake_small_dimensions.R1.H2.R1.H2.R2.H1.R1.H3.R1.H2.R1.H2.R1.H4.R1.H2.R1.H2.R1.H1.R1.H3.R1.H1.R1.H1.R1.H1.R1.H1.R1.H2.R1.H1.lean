import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2728370 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 26941189333009) (lf 8265145767599913156766) (lf 3219847)) (node (lf 1543675923) (lf 4228341787) (lf 140203773452495) (lf 136354475212896)) (node (lf 51131384569869) (lf 1441187619047604256) (lf 1153061709118554334) (lf 51131384569869)) (node (lf 125906229502117) (lf 123709085556881) (lf 3178801) (lf 125906229502117))) (node (node (lf 10134560903) (lf 12148170899) (lf 1603338648727093284) (lf 138548129792016)) (node (lf 86321931657349) (lf 68723839311917) (lf 2056403) (lf 86321931657349)) (node (lf 86441664369572614550765582) (lf 15503909063) (lf 9482770506747171569856) (lf 86441664369572614550765582)) (node (lf 1384489) (lf 999917328870719638) (lf 3277119) (lf 1384489))) (node (node (lf 84122371432581) (lf 9002857884217955877012) (lf 15638257893) (lf 138548935098396)) (node (lf 100615582834823) (lf 139100905906333) (lf 843863) (lf 100615582834823)) (node (lf 53330676293663) (lf 1794255) (lf 3162383) (lf 53330676293663)) (node (lf 483375) (lf 53332555702301) (lf 3342667) (lf 483375))) (node (node (lf 9961593097067841052678) (lf 101717107974297) (lf 68726792429645) (lf 126456051843126)) (node (lf 828750302635278484) (lf 140200686117047) (lf 1144052860663316666) (lf 828750302635278484)) (node (lf 106113677910161) (lf 8707854109071898083468) (lf 3359007) (lf 106113677910161)) (node (lf 1433647) (lf 105785658223678075989245982) (lf 3391845) (lf 1433647)))) (node (node (node (lf 1409392645) (lf 106114751783057) (lf 12986944728738600517664) (lf 3539325)) (node (lf 14161191059) (lf 12819325083) (lf 17248936145) (lf 139654620758136)) (node (lf 6936696433977169445004) (lf 9445602264933595545776) (lf 1148555359906676926) (lf 6936696433977169445004)) (node (lf 1368103) (lf 1712273) (lf 3391797) (lf 1368103))) (node (node (lf 11208417415) (lf 1387141674136010772) (lf 9003056068993060733092) (lf 1245208)) (node (lf 702645114753925252) (lf 95507501207548606221221916) (lf 16980582645) (lf 702645114753925252)) (node (lf 105014032031887) (lf 127008023044231) (lf 3227907) (lf 105014032031887)) (node (lf 10920940892388331929636) (lf 6376104027) (lf 3440961) (lf 10920940892388331929636))) (node (node (lf 11342520453) (lf 1396149973036613654) (lf 1908967) (lf 1294366)) (node (lf 118209782145171) (lf 35738356146207) (lf 206716307046488) (lf 118209782145171)) (node (lf 53330676293661) (lf 7315529805) (lf 3522833) (lf 53330676293661)) (node (lf 12483674284) (lf 139103053766813) (lf 3260753) (lf 12483674284))) (node (node (lf 96217938927759) (lf 136901614297257) (lf 15906676909) (lf 117660629778496)) (node (lf 10404369013426366930962) (lf 105015911309471) (lf 208915598770236) (lf 10404369013426366930962)) (node (lf 123705863938201) (lf 6375989263) (lf 3260711) (lf 123705863938201)) (node (lf 4228243495) (lf 140202833862871) (lf 3309933) (lf 4228243495)))) (node (node (node (lf 11074084997) (lf 11879686313) (lf 1153045214564942032) (lf 83572547584016)) (node (lf 7748434236364146507923) (lf 9224227824150620029082) (lf 1153052362329948336) (lf 7748434236364146507923)) (node (lf 8117414155484147122316) (lf 178125984538628) (lf 141304358969569) (lf 8117414155484147122316)) (node (lf 127005338443943) (lf 14698569875) (lf 3522871) (lf 127005338443943))) (node (node (lf 1122313) (lf 103916265447589) (lf 131407143297191) (lf 136349643374616)) (node (lf 30238247673875) (lf 139100906021045) (lf 16443547829) (lf 30238247673875)) (node (lf 8191210140627843072142) (lf 127557309087880) (lf 3293443) (lf 8191210140627843072142)) (node (lf 92919941079177) (lf 14967070931) (lf 3195205) (lf 92919941079177))) (node (node (lf 9887797121270329483268) (lf 105015642742935) (lf 15638257833) (lf 138549069316126)) (node (lf 118209782145159) (lf 96114251527134608856891422) (lf 140754200461496) (lf 118209782145159)) (node (lf 53330676293649) (lf 7315628109) (lf 3227927) (lf 53330676293649)) (node (lf 7315365933) (lf 1135030266232520860) (lf 3277149) (lf 7315365933))) (node (node (lf 82209907356971112272592904) (lf 136901614280857) (lf 1135037413527748780) (lf 1835104)) (node (lf 120407194837147) (lf 140200551833775) (lf 9445872513900345131196) (lf 120407194837147)) (node (lf 1351717) (lf 16040714439) (lf 3522857) (lf 1351717)) (node (lf 12819226791) (lf 140202833862815) (lf 3482023) (lf 12819226791)))) (node (node (node (lf 11074183301) (lf 11879653521) (lf 1153045214430625952) (lf 105562780467216)) (node (lf 10182836931262867980292) (lf 68723570860061) (lf 2007267) (lf 10182836931262867980292)) (node (lf 86440483642843358226989070) (lf 125907840311429) (lf 141304224751809) (lf 86440483642843358226989070)) (node (lf 127005875298439) (lf 122060220809414) (lf 3309885) (lf 127005875298439))) (node (node (lf 84122371432583) (lf 6936804533563976614036) (lf 1071984270166769830) (lf 105563585773596)) (node (lf 84023517546408279781031942) (lf 139101174472885) (lf 991287) (lf 84023517546408279781031942)) (node (lf 18144022437905) (lf 745551) (lf 3449251) (lf 18144022437905)) (node (lf 8560118005452542083208) (lf 1810525) (lf 3195211) (lf 8560118005452542083208))) (node (node (lf 112710479126669) (lf 855785096552431766) (lf 2040041) (lf 123157382692916)) (node (lf 10330573015638421454868) (lf 106115691405471) (lf 16980598971) (lf 10330573015638421454868)) (node (lf 123705863954589) (lf 14832738501) (lf 3473689) (lf 123705863954589)) (node (lf 12684992677) (lf 53332690034719) (lf 3318163) (lf 12684992677))) (node (node (lf 7674638256168252850316) (lf 9150449853405433495704) (lf 16040911055) (lf 2064508)) (node (lf 51131384569883) (lf 9371810785588751483038) (lf 2089087) (lf 51131384569883)) (node (lf 99517413531813) (lf 14027448465) (lf 3260715) (lf 99517413531813)) (node (lf 16040583343) (lf 140202699579599) (lf 3449251) (lf 16040583343))))) (node (node (node (node (lf 1106053) (lf 35737416605737) (lf 1843297) (lf 3391869)) (node (lf 1812111379) (lf 12819341499) (lf 140203773452463) (lf 139653010145376)) (node (lf 85835946946058649289785356) (lf 1441187618913386528) (lf 1153061709118554302) (lf 85835946946058649289785356)) (node (lf 125906229436549) (lf 14027432081) (lf 3211569) (lf 125906229436549))) (node (node (lf 11208302727) (lf 12550856883) (lf 13134568226422339960868) (lf 139647641436176)) (node (lf 99516339658901) (lf 68723839311901) (lf 2056371) (lf 99516339658901)) (node (lf 105014166282395) (lf 14430036103) (lf 3162371) (lf 105014166282395)) (node (lf 22542605918217) (lf 66526963769431) (lf 3350935) (lf 22542605918217))) (node (node (lf 9731907717) (lf 9002857885867424645268) (lf 136904835916005) (lf 139648446742556)) (node (lf 118209782161559) (lf 1564735) (lf 843831) (lf 118209782161559)) (node (lf 35736342732825) (lf 14631420108) (lf 3211535) (lf 35736342732825)) (node (lf 163831125229612) (lf 68725987057693) (lf 3178833) (lf 163831125229612))) (node (node (lf 9961593105863934074886) (lf 136901614297269) (lf 68726792429613) (lf 138550679928886)) (node (lf 828746454143238280) (lf 106115691307167) (lf 2072701) (lf 828746454143238280)) (node (lf 123705863954577) (lf 1695823) (lf 3522847) (lf 123705863954577)) (node (lf 3288719399) (lf 140202833862875) (lf 3178861) (lf 3288719399)))) (node (node (node (lf 4630683653) (lf 12953460911) (lf 12986944728738600452128) (lf 3359103)) (node (lf 10403111059) (lf 16845889723) (lf 1153052362330144976) (lf 139654889193596)) (node (lf 8117288054694580748428) (lf 9445602264933595480224) (lf 17249067261) (lf 8117288054694580748428)) (node (lf 30239724216359) (lf 15101206673) (lf 3424565) (lf 30239724216359))) (node (node (lf 13355901063) (lf 169328817643556) (lf 131407277777063) (lf 117657945423896)) (node (lf 810733704834072708) (lf 95509714816837451367415836) (lf 16712114405) (lf 810733704834072708)) (node (lf 105014031999119) (lf 127557309087940) (lf 3252619) (lf 105014031999119)) (node (lf 10920940888539839889416) (lf 6376087579) (lf 3522881) (lf 10920940888539839889416))) (node (node (lf 10268844169) (lf 105015777091751) (lf 15638257833) (lf 123155906297886)) (node (lf 100615985488007) (lf 69823350956079) (lf 141303956283577) (lf 100615985488007)) (node (lf 35736342700049) (lf 5436448781) (lf 3178773) (lf 35736342700049)) (node (lf 3288703013) (lf 123709890863261) (lf 3293521) (lf 3288703013))) (node (node (lf 113810124972175) (lf 136901614297241) (lf 16980484301) (lf 138551351017536)) (node (lf 10404369013426501148690) (lf 140200551866551) (lf 208915598639164) (lf 10404369013426501148690)) (node (lf 106113677893777) (lf 14027448519) (lf 3326247) (lf 106113677893777)) (node (lf 91277957943850287122137102) (lf 123710025162911) (lf 3342701) (lf 91277957943850287122137102)))) (node (node (node (lf 13221568645) (lf 106114751766673) (lf 1013431976714698912) (lf 85771570872336)) (node (lf 1220629) (lf 1548349) (lf 1153052362061512880) (lf 1220629)) (node (lf 8117414157133615890572) (lf 15369609413) (lf 17249067233) (lf 8117414157133615890572)) (node (lf 100616656707719) (lf 119861130453138) (lf 3178813) (lf 100616656707719))) (node (node (lf 22541666164743) (lf 103916265447573) (lf 1071984270166999238) (lf 139648178307096)) (node (lf 17044108140551) (lf 139100906021021) (lf 1040505) (lf 17044108140551)) (node (lf 1318945) (lf 127557309071496) (lf 3326211) (lf 1318945)) (node (lf 101716705222823) (lf 16846151899) (lf 3227973) (lf 101716705222823))) (node (node (lf 9887797121271134789636) (lf 855785096552530086) (lf 16712016101) (lf 139648580960286)) (node (lf 7895918115861830975622) (lf 96114251527134608588390430) (lf 136905574121656) (lf 7895918115861830975622)) (node (lf 88521357631641) (lf 14027432133) (lf 3277079) (lf 88521357631641)) (node (lf 11879686309) (lf 1135030266232406172) (lf 3293533) (lf 11879686309))) (node (node (lf 6493974569610265067656) (lf 136902151184553) (lf 1957999) (lf 1867876)) (node (lf 981886983952629915) (lf 140200551833759) (lf 9445872513900345000124) (lf 981886983952629915)) (node (lf 55528357437477) (lf 1712209) (lf 3162411) (lf 55528357437477)) (node (lf 11745419407) (lf 140202699612375) (lf 3252619) (lf 11745419407)))) (node (node (node (lf 13221666949) (lf 12953460881) (lf 15504023779) (lf 1179664)) (node (lf 86321931657363) (lf 35738221977629) (lf 2007251) (lf 86321931657363)) (node (lf 86441664234464075638292494) (lf 125358017388676) (lf 17249050817) (lf 86441664234464075638292494)) (node (lf 819750800968704134) (lf 122060220809366) (lf 3162431) (lf 819750800968704134))) (node (node (lf 92918464454791) (lf 9002857885867424759972) (lf 1071983720075411622) (lf 1277980)) (node (lf 100615582834835) (lf 103915996946589) (lf 1040487) (lf 100615582834835)) (node (lf 35736342749209) (lf 181425459019852) (lf 3547567) (lf 35736342749209)) (node (lf 8560118009301034107016) (lf 68725987057755) (lf 3244363) (lf 8560118009301034107016))) (node (node (lf 112711552966797) (lf 855784546461073558) (lf 16712016041) (lf 105565330604086)) (node (lf 10330573015638421454856) (lf 140200686117051) (lf 17114816731) (lf 10330573015638421454856)) (node (lf 88521357598865) (lf 15906480325) (lf 3522841) (lf 88521357598865)) (node (lf 11611185293) (lf 53332690001951) (lf 3408225) (lf 11611185293))) (node (node (lf 7674638256168252850312) (lf 1531963) (lf 16040911023) (lf 2080894)) (node (lf 33537050976269) (lf 1581121) (lf 1720444884026638398) (lf 33537050976269)) (node (lf 95119098552453) (lf 15101206733) (lf 3309867) (lf 95119098552453)) (node (lf 8781505959783715618958) (lf 122609976598687) (lf 3506553) (lf 8781505959783715618958))))) (node (node (node (node (lf 1204359) (lf 35737416572945) (lf 53332690051153) (lf 3416479)) (node (lf 1812127763) (lf 16845873339) (lf 1144045712428351662) (lf 138553901154406)) (node (lf 85837127537679366701088780) (lf 141300197744801) (lf 1153061709118423230) (lf 85837127537679366701088780)) (node (lf 810742502202318980) (lf 1843409) (lf 3244337) (lf 810742502202318980))) (node (node (lf 10134610055) (lf 12282388627) (lf 9003074085041039229124) (lf 85772107743256)) (node (lf 99516071190661) (lf 68723570810909) (lf 1859795) (lf 99516071190661)) (node (lf 122608365609119) (lf 15503777927) (lf 3187075) (lf 122608365609119)) (node (lf 26940786663433) (lf 53332287348761) (lf 3375425) (lf 26940786663433))) (node (node (lf 92919001325701) (lf 1499191) (lf 15638257893) (lf 100066161770526)) (node (lf 100615985488019) (lf 35738356244511) (lf 712759) (lf 100615985488019)) (node (lf 53328528777241) (lf 5436448837) (lf 3244303) (lf 53328528777241)) (node (lf 1433773) (lf 12839492372788972978204) (lf 3211601) (lf 1433773))) (node (node (lf 9961593105864873598982) (lf 136902151184567) (lf 1639378441399271468) (lf 139650191573046)) (node (lf 828750302635278472) (lf 140200686117039) (lf 68726792364093) (lf 828750302635278472)) (node (lf 88521223381137) (lf 6376005711) (lf 3162407) (lf 88521223381137)) (node (lf 4228259887) (lf 123710025195679) (lf 3195245) (lf 4228259887)))) (node (node (node (lf 9463472261) (lf 11879702673) (lf 12986944728738332016672) (lf 3383707)) (node (lf 14161207443) (lf 12550824091) (lf 1153052362330144944) (lf 14161207443)) (node (lf 8117414157133615939732) (lf 9445602263833815416992) (lf 141304359002305) (lf 8117414157133615939732)) (node (lf 10847144912193109417990) (lf 14698602707) (lf 3522869) (lf 10847144912193109417990))) (node (node (lf 13356032135) (lf 1387141674136010772) (lf 128108608413863) (lf 123155503644696)) (node (lf 1237015) (lf 106115557187765) (lf 16712114357) (lf 1237015)) (node (lf 8191210140627843104918) (lf 1044949476048404616) (lf 3260675) (lf 8191210140627843104918)) (node (lf 10920940892388331929608) (lf 14967087323) (lf 3547567) (lf 10920940892388331929608))) (node (node (lf 11342585993) (lf 105015777091735) (lf 16712016103) (lf 126454441230366)) (node (lf 118208171532423) (lf 69823350956063) (lf 140754200461544) (lf 118208171532423)) (node (lf 53328528744465) (lf 6241755205) (lf 3277077) (lf 53328528744465)) (node (lf 4094042157) (lf 139103053652125) (lf 3342673) (lf 4094042157))) (node (node (lf 927837191354310790) (lf 101716973658265) (lf 16980484269) (lf 139650862661696)) (node (lf 87421711769747) (lf 140200551866527) (lf 1711436585126035516) (lf 87421711769747)) (node (lf 123705863938193) (lf 14966989007) (lf 3408169) (lf 123705863938193)) (node (lf 11879702695) (lf 140202833862863) (lf 3162479) (lf 11879702695)))) (node (node (node (lf 11074117765) (lf 12953460909) (lf 9445746397716005126304) (lf 86871082516496)) (node (lf 15944596496403) (lf 35738222026781) (lf 1153051262549885104) (lf 15944596496403)) (node (lf 1302559) (lf 13758931077) (lf 17249067201) (lf 1302559)) (node (lf 127005875314855) (lf 1761367) (lf 3195197) (lf 127005875314855))) (node (node (lf 22541666164741) (lf 101716973625493) (lf 1071984270166999206) (lf 86871887822876)) (node (lf 30238650343447) (lf 106115557138605) (lf 991335) (lf 30238650343447)) (node (lf 35736342749213) (lf 647245) (lf 3350935) (lf 35736342749213)) (node (lf 6789194545579406164104) (lf 14698569883) (lf 3342661) (lf 6789194545579406164104))) (node (node (lf 86321394720901) (lf 855785096552530070) (lf 16712016101) (lf 1376296)) (node (lf 1253401) (lf 96114251522628260181950494) (lf 140754200363192) (lf 1253401)) (node (lf 88521357631633) (lf 14832771277) (lf 3375385) (lf 88521357631633)) (node (lf 12685025453) (lf 1826911) (lf 3162463) (lf 12685025453))) (node (node (lf 7674566190327676371080) (lf 136901614182553) (lf 1648386740300070990) (lf 1884262)) (node (lf 981886983952621714) (lf 140200551768223) (lf 9445872513899808129212) (lf 981886983952621714)) (node (lf 55528894308389) (lf 1513254010252525584) (lf 3195179) (lf 55528894308389)) (node (lf 16040452263) (lf 122610245099679) (lf 3408249) (lf 16040452263)))) (node (node (node (lf 13221798021) (lf 12282405043) (lf 1603340847951945796) (lf 123154966773776)) (node (lf 99516071190675) (lf 68723839311925) (lf 2007219) (lf 99516071190675)) (node (lf 86441664369572614550798358) (lf 14430101703) (lf 17249018081) (lf 86441664369572614550798358)) (node (lf 1035923583082487942) (lf 118211594469526) (lf 3211583) (lf 1035923583082487942))) (node (node (lf 9731907719) (lf 9002857885867424759956) (lf 66527500754985) (lf 123155772080156)) (node (lf 118207768879251) (lf 139100905971885) (lf 1040471) (lf 118207768879251)) (node (lf 53328528793625) (lf 1695949) (lf 3195149) (lf 53328528793625)) (node (lf 385069) (lf 53332555816989) (lf 3260747) (lf 385069))) (node (node (lf 918828892453707908) (lf 106115288719541) (lf 16712016041) (lf 1490998)) (node (lf 10330573015638421438472) (lf 106115691372719) (lf 17114816699) (lf 10330573015638421438472)) (node (lf 106113677910169) (lf 13758931085) (lf 3277083) (lf 106113677910169)) (node (lf 15906218149) (lf 53332689936415) (lf 3490145) (lf 15906218149))) (node (node (lf 7674638256168252833928) (lf 4228358203) (lf 17114718415) (lf 123159664394326)) (node (lf 51129237020685) (lf 11806208975238779502624) (lf 141304358756543) (lf 51129237020685)) (node (lf 99517145063557) (lf 1712333) (lf 3326251) (lf 99517145063557)) (node (lf 1450033) (lf 140202699579551) (lf 3539321) (lf 1450033))))) (node (node (node (node (lf 9798992004) (lf 11215908654132681342992) (lf 53332690051105) (lf 3441021)) (node (lf 10134659219) (lf 12819325107) (lf 17248936173) (lf 139653412798566)) (node (lf 103914386186381) (lf 7121298999747529801888) (lf 1153061708313116862) (lf 103914386186381)) (node (lf 1026915284316102788) (lf 15101206673) (lf 3309873) (lf 1026915284316102788))) (node (node (lf 11208351879) (lf 1482805) (lf 9003074085041039229092) (lf 86871619387416)) (node (lf 99516339626117) (lf 68723570745373) (lf 1126034062429536434) (lf 99516339626117)) (node (lf 87421577519247) (lf 127008023109831) (lf 3195139) (lf 87421577519247)) (node (lf 26940786647049) (lf 66526963769369) (lf 3408193) (lf 26940786647049))) (node (node (lf 10268778629) (lf 34638307581975) (lf 16712016103) (lf 105563719991326)) (node (lf 118208171532435) (lf 35738356211759) (lf 2039929) (lf 118208171532435)) (node (lf 35736342732817) (lf 6241787981) (lf 3260687) (lf 35736342732817)) (node (lf 1532077) (lf 123709890977949) (lf 3244369) (lf 1532077))) (node (node (lf 87420906365063) (lf 101717107875993) (lf 15906676941) (lf 1572928)) (node (lf 828750302635262088) (lf 140200686117023) (lf 208915598770268) (lf 828750302635262088)) (node (lf 106113677893785) (lf 5436465167) (lf 3211559) (lf 106113677893785)) (node (lf 3288719375) (lf 123710025162959) (lf 3244397) (lf 3288719375)))) (node (node (node (lf 10000343173) (lf 97318390276241) (lf 12986944727638820388896) (lf 3539327)) (node (lf 14161240211) (lf 16845856923) (lf 1071986469257216176) (lf 14161240211)) (node (lf 8117414157133615939724) (lf 1613893) (lf 17249067257) (lf 8117414157133615939724)) (node (lf 100617059377319) (lf 14430134419) (lf 3359031) (lf 100617059377319))) (node (node (lf 7305658333200028598407) (lf 1387141674136010772) (lf 127008828350631) (lf 126454038577176)) (node (lf 17044108140563) (lf 103916399665309) (lf 16980549813) (lf 17044108140563)) (node (lf 8191210140627843104910) (lf 127556637982856) (lf 3285391) (lf 8191210140627843104910)) (node (lf 10920940892388331913224) (lf 14832853147) (lf 3178821) (lf 10920940892388331913224))) (node (node (lf 11342651529) (lf 101717107859607) (lf 136904835915945) (lf 136350046027806)) (node (lf 118209782210711) (lf 96114251527134608856891438) (lf 1153058410180968632) (lf 118209782210711)) (node (lf 53330676293657) (lf 7315497029) (lf 3211543) (lf 53330676293657)) (node (lf 7315267629) (lf 1135030266232520908) (lf 3244381) (lf 7315267629))) (node (node (lf 82208726765350394861289480) (lf 136901614280873) (lf 15906480301) (lf 1753174)) (node (lf 102815008792731) (lf 105015642808479) (lf 9445872513900345131228) (lf 102815008792731)) (node (lf 7084274890716363292816) (lf 14966972615) (lf 3457321) (lf 7084274890716363292816)) (node (lf 12819243183) (lf 123710025097375) (lf 3285391) (lf 12819243183)))) (node (node (node (lf 13221601413) (lf 11879686289) (lf 1153045214564843680) (lf 100065222246416)) (node (lf 15944596496389) (lf 68723839311931) (lf 2056437) (lf 15944596496389)) (node (lf 52231030431767) (lf 15369543813) (lf 17249050873) (lf 52231030431767)) (node (lf 127005875364007) (lf 122609976533143) (lf 3277117) (lf 127005875364007))) (node (node (lf 22541666230281) (lf 134702591025317) (lf 1044962122311188646) (lf 100066027552796)) (node (lf 30238247673863) (lf 106115557138589) (lf 991319) (lf 30238247673863)) (node (lf 53328528793629) (lf 745549) (lf 3416479) (lf 53328528793629)) (node (lf 8560081976655523119240) (lf 9224371956933029675162) (lf 3162443) (lf 8560081976655523119240))) (node (node (lf 95118293082253) (lf 828762948696850582) (lf 136904835899561) (lf 1474612)) (node (lf 13745439023113) (lf 106115691405495) (lf 17114833147) (lf 13745439023113)) (node (lf 106113677910173) (lf 15906513101) (lf 3408153) (lf 106113677910173)) (node (lf 15906250925) (lf 69825498701915) (lf 3211615) (lf 15906250925))) (node (node (lf 7674638247921714299016) (lf 7084382990303170461848) (lf 17114718439) (lf 2031736)) (node (lf 1286173) (lf 7084410014100092207262) (lf 9445872510601273245884) (lf 1286173)) (node (lf 55528088969221) (lf 123709085573265) (lf 3244331) (lf 55528088969221)) (node (lf 12819226767) (lf 140202699612319) (lf 3424633) (lf 12819226767)))) (node (node (node (lf 2617434119) (lf 12550840499) (lf 1603340847951945764) (lf 136349106503696)) (node (lf 99516339626131) (lf 35738221912093) (lf 2056419) (lf 99516339626131)) (node (lf 86441664369572614550798350) (lf 15503843527) (lf 17249018049) (lf 86441664369572614550798350)) (node (lf 1035927981531652230) (lf 122060220711062) (lf 3244351) (lf 1035927981531652230))) (node (node (lf 10268778631) (lf 9002839869819446395028) (lf 66527500738601) (lf 136349911810076)) (node (lf 100615985504407) (lf 139100905971869) (lf 1040439) (lf 100615985504407)) (node (lf 35736342749201) (lf 1794253) (lf 3326221) (lf 35736342749201)) (node (lf 483373) (lf 68725987057741) (lf 3293515) (lf 483373))) (node (node (lf 17043571204103) (lf 101717107974313) (lf 1941613) (lf 123157516910646)) (node (lf 6789122479188201341064) (lf 106115691372703) (lf 16846119099) (lf 6789122479188201341064)) (node (lf 123705863954585) (lf 15906611405) (lf 3522845) (lf 123705863954585)) (node (lf 15906349229) (lf 69825498701855) (lf 3514795) (lf 15906349229))) (node (node (lf 1204243) (lf 4094124059) (lf 17114718383) (lf 139652339056726)) (node (lf 51131384569877) (lf 1441187619047702560) (lf 140203773386943) (lf 51131384569877)) (node (lf 99517413499013) (lf 15101206733) (lf 3440943) (lf 99517413499013)) (node (lf 35737416622121) (lf 140202699514015) (lf 3187075) (lf 35737416622121))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe8e33783a30ce1 0x8e611c849d0485 0x5fe053817f0576 0x8e2121c21d04a9) (w 0x422346c0a702fa 0x722347c1d903b6 0x1a16dc2db05ca 0x1782172c03f008e)) (q (w 0x125c27a45e18c0a 0xfe41cc44f589ee 0x13de306858e8733 0x176c2c7c6050c05) (w 0x1a4e25085008d23 0x1a56076809f0211 0x1a5e1f3831d073d 0x3922b4c5ef0ad1))) (q (q (w 0xb8c0e4469982be 0x57407242d985b2 0x135c28684f282bb 0x1a6e30285a685c7) (w 0x133234ec6010b71 0xc8c017469f8952 0x1a8623b8502805f 0x194432984d705c2)) (q (w 0x1352326c6450c9a 0xbcc12a46a388ba 0x1a9e19084368d4b 0x16222eec5df0bb9) (w 0x8a417e85df8d36 0xbf62ed840a8453 0xe6a205c3210739 0x135c27845db87d6)))) (q (q (q (w 0xff4191839e89e3 0x14be29785468d53 0x16922a3c60d0b49 0x116426a44f789ee) (w 0x1aae22e84d28b4b 0xcec2bd85d90b7d 0x5e411c45bf8386 0xee414984f28d5b)) (q (w 0x15f2357c1050206 0x7222bec1c30a6a 0x1ac617582f108da 0xc02344c4bd0d11) (w 0x17cc2a846b38586 0x1ad605186568aa3 0xd4c19846b78c76 0x74c0e44353865e))) (q (q (w 0x181630285888d73 0xf361e6846b09e9 0x8f2235c1950871 0xbac0e446bb857e) (w 0x151e2a3860a8d7b 0x17da2efc5df0605 0x16a62d485f78bf2 0x1aea2bdc57b0385)) (q (w 0x1a2fcc21d095e 0x13aa305c0c10176 0xc8433746bb8786 0xbfc27b82488d7f) (w 0x18a4135865c89ef 0x28404d80068d83 0x180a362c0e10d87 0x19ea301c2ff0d36))))) (q (q (q (q (w 0x12fc33d469b8a1e 0x66c0f885030d8f 0x1b041358275092e 0x1b2631484d5099a) (w 0x1974365c50f0d8d 0xb9405080e68d9b 0xb92050c0bb0c16 0x28407280e10136)) (q (w 0x199c31d81670137 0xbf2367c29d054a 0xccc2c483730a6e 0x39c049801b045e) (w 0x182c32482e507b6 0x186a172c0bf0176 0x24c11482fd840a 0x39407082c30096))) (q (q (w 0xf0c0a482e504aa 0x12e367809b0c76 0x169c29b85890455 0xb3434d409b85fe) (w 0xb0c12a80bf0c92 0x199c02581330136 0x19540ba86cf0a3e 0x195c33986cd032a)) (q (w 0x127425684ab0996 0x1afc1d286c90c52 0x12e016842d0862 0x12c26986cb0d81) (w 0x1afc1d286c90cf2 0x145c016842d0862 0x10c4216802d0d92 0x129a025c6bf074a)))) (q (q (q (w 0x504313422989be 0xe9626b850085cb 0x722364c5f30a51 0x16ea365c2b1057a) (w 0x1b2619d80010d92 0x722348c69109d5 0x14ca159c2b30582 0x88404845338a6a)) (q (w 0xba40ec81c88a6b 0x874121823f047a 0x1b3e11184a68d9b 0x722368c09f0bf1) (w 0x29c2fc46d38446 0x180e30184ea8dab 0x12341b5846f0685 0x1a4420446d78926))) (q (q (w 0x124c0eb848a8d23 0x122e13982f683af 0x140c36cc4970999 0x2d414e84f68db7) (w 0x9cc32e86570cce 0x7c4125819b04de 0x4f426a86db0586 0x123227bc02d0312)) (q (w 0xa1c25384ab08e2 0x9cc0d982f7038e 0xcfc1d884d503e2 0x66c280836f0802) (w 0x133a143c02d03e2 0xa1c24b84dd0916 0xa1e01681f10336 0x72426781b30dad)))))) (q (q (q (q (q (w 0xb40cd849709b6 0xec636b81c886df 0xfdc1d881b309a9 0xa1c176836f0a02) (w 0xb420181f10336 0x66a143c39509c6 0x1b6a0d9c1ed0366 0x92c26a4287850e)) (q (w 0x10c421682870db6 0x13dc3244287885e 0x125c280866f07fa 0xe5626e81c886df) (w 0x10b4143836f0999 0x1332143c6290862 0x12fc32e436f885a 0x156a217c1950763))) (q (q (w 0x9941d8448b8a76 0x7f422f848c89ef 0x169c303830309d2 0x16242c585370a72) (w 0x53c14e81750456 0x10bc32a84f70cce 0x12ac32b867b0ce6 0x10c4216836f095a)) (q (w 0x1352143c2870c52 0x2143c287085a 0x1092217c52b0a52 0xd5c23844f78956) (w 0x4b2238c48d0926 0xe34114452981de 0x8ee10e823a8453 0x1642295c53b0ae1)))) (q (q (q (w 0x14ec2c645378a76 0x14ee0c0823a8a73 0xcea2adc5770385 0xab40e445718b76) (w 0xaec15781c8855b 0x143c28b868a855f 0x6600c823c8aef 0x8ea0ecc1d90479)) (q (w 0x98c121458984c6 0x53c0a286388b17 0x149429180008b1b 0x14962f8856e8a47) (w 0x140a2b7c0b701b5 0x12f433d459189ae 0x145c254836e8b77 0x17c625e866886df))) (q (q (w 0x952303c50f0b75 0xa1a31cc49d0996 0x1afc1b786790c0e 0xdbe02b8078850f) (w 0x1a303c21700f1 0x12fc2bb4669801a 0x12a433c45778cc6 0xa1c13584d30d7f)) (q (w 0x145c26646d7885a 0x133436b8577085a 0x3822bbc6bf085a 0x1a4235fc6c302a6) (w 0x197236bc29d0282 0x52430146dd8d8e 0x1afc14e863b0786 0xb7c26586670586))))) (q (q (q (q (w 0xdd235fc0bf0c72 0x19ba36fc5d90b96 0x1b8e06186e1897a 0xa0c04886690221) (w 0x38c0b382f90512 0xf0c31d86c301c2 0x4dc34841118772 0xc143624137854a)) (q (w 0x1b5c09b86670c76 0x127424d86390222 0x19ec37183df0996 0x1b740cb86bf0c92) (w 0x15dc143804b005a 0xa3c14684a68097 0x4de13584d28223 0x10b4269826b0761))) (q (q (w 0x12e33d804b050e 0xf8419d869d0bad 0xa26102830282cf 0x134a025c50f0095) (w 0x195a138c271095a 0xad4156404b8096 0x10b4138804a851b 0x9d426a404b850e)) (q (w 0xa1c216802d0336 0x9ac26a428f8096 0xa1e0258287085a 0xa3c0f886db0db9) (w 0x10c4216804b050e 0x66c0f886da8097 0x131432e4287805a 0x12ac0e38470851f)))) (q (q (q (w 0xfc426682f70952 0x9cc36c85010a06 0x10b40d982870322 0x12c338802d0862) (w 0x64412586da8323 0x10b426a8431085a 0x98c26741918cf6 0x147434141b3895a)) (q (w 0x64428781910096 0x9ac05f82548323 0x124c1ab848c850f 0xc160f9806c855b) (w 0xd5e0e281c705f1 0x195a216c0570225 0x642c44471895a 0xe3c1ce4019843a))) (q (q (w 0x324003448d8192 0x12442158494898b 0x132e30085b08857 0xb412b45778b8a) (w 0x106c21a45b18056 0x18e622684d28baf 0x392334c1f10339 0x16c433446918046)) (q (w 0x30c1ce825704aa 0x62405682568cd3 0x1afe25584d28d3b 0x111c26a46c58886) (w 0x7ea36cc51d0daf 0x65c12941fb80d2 0x1b7607782908db7 0x1b8e00780110471))))))) (q (q (q (q (q (q (w 0x7c412880290335 0x7be0f786b88dcb 0x1ae621d849f0a05 0x95a299c5330001) (w 0x66412b46e78046 0x1bae03481308dd3 0xbe2376c06700f5 0xbc435e42f98506)) (q (w 0x1bbe0fa82528d7b 0x1bc626b82f10a06 0x87412181f104ad 0xbe612182f90de7) (w 0xe6a0ecc1d9047d 0x16b42d546f587d2 0x1bde35e82428b57 0x8f437986cd05f1))) (q (q (w 0xb8412146cd843a 0x87437886ca8df3 0x1bee1ca85028de3 0x1bf6011802700e5) (w 0xc4e23383130849 0x158a37fc41b0865 0x12dc34445638b5a 0x141423f83948d13)) (q (w 0x2fc35247018a0e 0xbb42824703843a 0x61a382c3950392 0xc1200ac01503b6) (w 0x12b42c441db804e 0x162612e86f8860b 0x169237cc2610e05 0x33435447038a3a)))) (q (q (q (w 0x6613180188d53 0x2298c5310001 0x14b400045278a4e 0x14b62b981c28003) (w 0x70a2b9c5750385 0x15fc0f541c38af2 0x15d62db833a83d7 0xcea2bcc5b90675)) (q (w 0x170419d457f8b7a 0x158630685608677 0x15222afc5ad0abd 0x17fc2cd45498b5a) (w 0x15062ff85408b37 0x17522b2c5ff0ac9 0x17fc2f645ad8bfe 0x14b62ff852c8b6f))) (q (q (w 0x14f22bac5ff0ae9 0x18042ca453d8c02 0x16e630085e48b2b 0x15ca293c6010a4d) (w 0x18042bc45738c02 0x16ce2f985b28af3 0x22dec5ef0b91 0x17bc0e140018bde)) (q (w 0x15fe2f7857e8387 0x174a2e0c5d90b95 0x176429845c98bb2 0x15ae2d1856a8a63) (w 0x6229fc5a30a7d 0x5d41154019895a 0x172e00881868b47 0xd0a2d1c6050b45))))) (q (q (q (q (w 0x9522e9c3e307da 0x16a417f45d58d7a 0x73c1a785be8bb3 0x8fa1a7c41f0842) (w 0x65421a45e582fa 0x177c11545ed88ee 0x34437e82568457 0x8e400a81128bbf)) (q (w 0x17ce26b85048bdf 0x82610982090391 0x82426c821f0db9 0x91c0d642138616) (w 0x31c048421f81b6 0x27c0768221071e 0x8261048616848f 0x87e295848b043d))) (q (q (w 0x136605c80010aa5 0x154e30b816b0c6d 0x33c2ffc2df04a9 0x156a300c21d04ba) (w 0xf5c20446058316 0x6a434e80d88c1b 0xb440e082d28d3b 0x1994173864485a3)) (q (w 0xb7c170865285a7 0x5ac31142d385a6 0x2bc06c416b8c86 0xaac0e1859685bf) (w 0x1536000854c8dbb 0x61a306c3bd0c19 0xd7402e470783a6 0x107c0bb831080bb)))) (q (q (q (w 0x24c34e4709883a 0x97411d823d02e2 0x254082469d843a 0x2c404a80d88e17) (w 0x1c3e0e886dc8e1b 0x1f2388c31d0731 0x1bb2389c0550086 0xb9c18546ed807a)) (q (w 0x19c02b807285cf 0x1c5612e82548617 0x5142c686010c6d 0x542ef80068b1b) (w 0x97411d86d50da2 0x191c3228615043a 0x36a2efc4af0c6a 0x185a368c0330166))) (q (q (w 0x18d20b0c1610c02 0x16360a2813d0b1a 0x6bc21180350621 0xa6614c84ea8dab) (w 0x185c00383890e25 0x177c1238601019a 0x15c37e40cd857e 0x1434278402f805e)) (q (w 0x1c4c37680068a1b 0xba376c2470712 0x1c16c803d00ce 0x146c1c487130426) (w 0x91c15f80cd0c2e 0x2cc364402f8c02 0x11b416d85f2819b 0x9e2109c51b0a1a)))))) (q (q (q (q (q (w 0xafe11c8241043a 0xcc06d801f0355 0x17ca16cc52b0916 0x1bb4310450d85e6) (w 0x4f40a686410ca2 0x194230bc133028a 0x16e42c146c98c02 0x11922c1c20708ca)) (q (w 0x6aa376c5750bc6 0xbc2ef4717806a 0x1632017c4b90572 0x514099802f0972) (w 0xbe0a6813d029e 0xbc2efc14f0ccd 0x73c376402f8c2e 0xb9e28a82e68c2f))) (q (q (w 0xba38cc00b0845 0x170a017c1fd0342 0x1c2238dc3750aea 0x1c761ba85c50996) (w 0x1c74232c1cf08c9 0x1c761ba85c50b72 0x1c7e2fa85e106ca 0xd1420ec3490839)) (q (w 0x13242fa85e10e3e 0x14cc2da471f874e 0x1c8e00587218622 0x1c9610e825d0479) (w 0x1c94393c4b90cb9 0x1c7c01b80dd0126 0x10242fe848b0572 0x13242fd85dd081e)))) (q (q (q (w 0x7ea394c4af074e 0x11ec0cb864905de 0x7ee30d86750392 0x11dc395c50b0749) (w 0x372330c6610cca 0x814333400b8016 0x103c394871f0e5b 0x17ec2ee802f0812)) (q (w 0x1992017c3a70992 0x65c36542138426 0x7d4365471f8d0e 0xc2415a87008e53) (w 0xad628a825d05c2 0x19e2066c0cd02cd 0xb9c322402f805e 0xadc183825d0cca))) (q (q (w 0x19c003430785a6 0x4c41c487130613 0x196c06782f3048e 0xc1c32386190cda) (w 0x4f40a781330b1a 0x12cc25c872f829a 0x13b2398c3d503fa 0x1cce23181cd839a)) (q (w 0xdd239ac29709d5 0x161c2e084e708c2 0x17d42c78733040e 0x17ec2ee840f06ca) (w 0x199a2c3c3a70992 0x5c411c865d04ba 0x3740d580930b83 0x1cde2fe852b0916))))) (q (q (q (q (w 0x149c028870b0551 0xdd42e2853d0b2a 0xdd229ec0350066 0x5dc05b842f0b8e) (w 0x36c0d587370162 0x13ac1d582930a7a 0x14ac245822702ce 0x17d42c785fd0abe)) (q (w 0x1c6a29ec3650992 0x103c1b2853d07b2 0xe9c26485fb0bba 0x118623084e68a7b) (w 0x161c0e081e30a79 0x163c39884610e66 0x139e1d384c90bea 0x11841b286df0af5))) (q (q (w 0x1cd42fd85dd081e 0xe9c26485f50b1e 0x15de2bb83748a7b 0x1ccc27381ff0a79) (w 0x13242fa858f0e62 0x153404c44e7874e 0x19ec0ab82e68a7b 0xa4c0abc6490c76)) (q (w 0x17d42c7829909d6 0x170416c42e78992 0xaa404b842f016e 0x156c2c984eb0526) (w 0x17f411382e70a5a 0x24c26485f50b1e 0x5dc21040978102 0xf640598723019a)))) (q (q (q (w 0x36c040872d012e 0xdc102820101ba 0xd94259846109ce 0x122c0fe8731081e) (w 0x17ec2ee85e10bfa 0x17d42c7802f0e66 0x19b2017c3a70992 0x1cbc183864707fa)) (q (w 0x4f40a781330b1a 0x8060b882be812f 0x12cc173c4b9012d 0x17ec2ee802f0812) (w 0xbe0fe83a70992 0x1932273c6610cc5 0x1434336454d8c02 0x139c2a6866b0c8e))) (q (q (w 0x97414682388a1b 0x2e01a800a8b0f 0x37406d80810a65 0x19022c6c1a702ee) (w 0x1c922e0c2b9056e 0x1a2a320c4af0572 0x122c2fe42b5856a 0xbcc1fe85048c9b)) (q (w 0x191c336865b09ae 0x17040ab46618cd6 0x194236fc1450cce 0xd14188470b87fa) (w 0x1c2e385868a8e4b 0x1a9e34384490d4d 0x179a249c4770925 0x3a408f472d885e)))))))) (q (q (q (q (q (q (q (w 0x1c660bb871881d3 0x17ac291858d0e2d 0x1b2c120458d8bc6 0x8742c3866b095e) (w 0x12bc15c823a8b0f 0x162434546cb84ba 0xd9c03146cb8d96 0x81c0df82cf0242)) (q (w 0x15162cf85450b0a 0x168410381bf059d 0x18c2a0852f0b02 0x20c08e811b06ce) (w 0x36401a8545085e 0xdd2031c6d101b6 0x164208ec339066e 0x19ac336847f05e2))) (q (q (w 0xd0a19bc5870d96 0x84c1d6835f07f2 0x12bc15c82e309e2 0x84e331865b0cca) (w 0x19ac33686b109e1 0x95c12e8231046e 0xb3a11bc21d04b6 0x46c14081c30b42)) (q (w 0x146c32d41c38242 0xd4437642818cc6 0x6fe1a7841f037e 0xae61a683510845) (w 0x1744167c0950789 0xb8e2b8857f085e 0x14a1a6c1cf0b05 0x128c279405381fa)))) (q (q (q (w 0xd4430b40fd8482 0x11942be85ea869f 0x14fc029807086bf 0x185c1a685eb06d2) (w 0x14e1d4835108ca 0xd46285851b0cd9 0x12d427386cb0ccd 0x16b41f0451b8972)) (q (w 0x14f404c80b30a96 0x2041d483350782 0x5c41ea851a8a5f 0x122c0d380db015a) (w 0xe9c20384c90bfa 0xd3c38c80cc8a37 0x1c21a7c0810752 0x73c029834d0012))) (q (q (w 0xd3c1b487230846 0xae406d80dd0102 0xb8c16f85328013 0x14e1d481670676) (w 0x139c1a882b50cd5 0xd3420f40718a1a 0x122c2028009006e 0x17f420382d90a92)) (q (w 0x17d42f0851b0572 0x1c2004c3a70992 0x14c1ee84b50972 0x240f181ab006a) (w 0x7f428d82d90572 0x14ac245840707aa 0x13242fa85e10bfa 0x14543454009874e))))) (q (q (q (q (w 0x1b7a029c3510cd6 0x1c625981fd027a 0x14c109854d0cc1 0x13cc11986f082cf) (w 0x19ac33684af09ae 0x14c10983370d96 0x7940f3812083c7 0x8ce32684c88243)) (q (w 0x12e40f180ad01b6 0x69c0b883b9074e 0x3f625780fc856b 0x1a1438584770a0d) (w 0x190433c42e38d16 0x6340d543378cce 0xd342b2803700be 0x119409085e30386))) (q (q (w 0x12d420f8167039e 0x17842b085250572 0x17e2ab85550ab2 0x48633086410d91) (w 0x2542d985cf0789 0xcda0b3c7230622 0xe9c02f80d90126 0x1c8202fc0530426)) (q (w 0xae436884210016 0x24c04085e10242 0xe9c0d580dd0ada 0x198416987148243) (w 0x5ac18641c3843a 0x170411a816b8b12 0xb4e1de83370cce 0x199c2e0825d02d5)))) (q (q (q (w 0x14cc169833b0782 0x2bc0908035006e 0xe9c05681c30da2 0x2c39684648243) (w 0x15b42f08421083e 0xb4e1c4807682d7 0xb4c311430d8c32 0xc401b830d0b12)) (q (w 0xcd40ed816b0356 0xe9c368812106c6 0x78c11b818903fa 0x70c05781150772) (w 0x4560298213015a 0x10bc20f85e708c9 0x149415c81ab006a 0x2cc2ab85590bc2))) (q (q (w 0x6240e180af022a 0x2b40f18015046e 0xee40d0821300be 0x12e400482b500a6) (w 0x2601784b300e2 0x17e06d834f01b9 0x11dc2248389091d 0x1c634586210d0a)) (q (w 0x11dc22483210865 0x19e4285867a822b 0xb8c17986508243 0xac40fd416b8d16) (w 0x4840b580fd057a 0x17c1ee84b509ce 0xbc1dc81fd07aa 0x17d42f082050966)))))) (q (q (q (q (q (w 0x69c06e809302e2 0x53c26485fd0916 0x191202fc3a70012 0x199427381c387fa) (w 0x1c7c394859083c7 0xa4c17f82c304b6 0x78c0b5821d01fa 0x1c7207ec0ad096a)) (q (w 0x13242fa85e1040a 0x9fc08f4237874e 0x10bc2ad82c505fe 0x48407e411f8da2) (w 0x103411b8367023e 0x12cc01783b900be 0x158c2d5820303fe 0x5dc0b885fb0bba))) (q (q (w 0x36c06e80810126 0x13242fe848b034e 0x17e1d38009029e 0x17c1a3852f0819) (w 0x69c0bb80db01ba 0x53c259802f044e 0x17ec2ee85fd0916 0x17e1d380090992)) (q (w 0x108a07ec3a9037d 0x132c2dc831108ca 0x1034090c3750b8a 0xae42fd85dd01fa) (w 0x36c01a85f50bc2 0xe9c26485fd0916 0x16342e482ce837f 0x59c21184650bd2)))) (q (q (q (w 0xd40d281bf0672 0x14ac24580db01b2 0x178415c85fd05b2 0x59e1d384c90bea) (w 0x632090c2b90241 0x149c2b381a5896a 0x6ae0d580dd0102 0x3f607e81210819)) (q (w 0x112419083890659 0x40a090c6870c46 0x172402883c5052a 0xd7c2f585e90a7e) (w 0x142c090410388ca 0xae40818423061e 0x1c422f841e8207 0x1a9a038c1fd0206))) (q (q (w 0x13bc24f84d70e3e 0xbfa081c4af09ea 0x17cc27982c30526 0x108c187812109ae) (w 0x5ac257810308be 0x21425a84e700e2 0xee41ea83dd09b2 0x17842fe855f0b56)) (q (w 0x6fe19c84c90bea 0x96a11bc11f09b1 0xbfc16185910e52 0x48426b84f30526) (w 0x40c22f8423061e 0x874038816b095e 0x8dc057808503c6 0x6fc2068367096a))))) (q (q (q (q (w 0xc406b80fd0672 0x16ac10183b90356 0x157c2b1852b0916 0x17f416c85fb0bba) (w 0xe9c26485f50bc2 0x8140ff8167015a 0x2c2104031829e 0xbc02f80310017)) (q (w 0x17f4245814f0966 0x2426485f50bc2 0x108a004c4b9074e 0x16bc103831108c6) (w 0x7f417340318b02 0x162432e405f8966 0x70c33240718cf6 0x3f610e871481af))) (q (q (w 0x14f405b80710ccd 0x36c06e80ad0102 0x17f4245822700be 0xe9c1e184c90966) (w 0x7ea02fc177034e 0x10c433a40718576 0x125c24d85090742 0x96c31d8071057e)) (q (w 0x40e33d865d043a 0x48634385210855 0x4840b3c3fd0c91 0x103410e837304b6) (w 0x117c08183d501ae 0xa5c17f84e90586 0x138c201852d04f6 0x12d417d81710786)))) (q (q (q (w 0x14f42a580b70166 0x2b404980810132 0x8140ff80db01ba 0x69c0bb805f029e) (w 0x68411380d50396 0x17f424585ab03fa 0x17d425985dd0b1e 0xe9c1e184c90bf6)) (q (w 0x266040853c80bf 0xf7408f83670819 0x53c29984d90676 0x19240aa861a8167) (w 0x1c408180150226 0xe7a038c63b0cba 0x7400340b7805a 0x47e05380068207))) (q (q (w 0xb0c12d80b700e2 0xbec13d829705fe 0x1c632e821d0c76 0xc4417f84e50845) (w 0x14b42ce85af05aa 0x10ac12d41218ae6 0x874343852106e6 0xf5406b83fd081a)) (q (w 0xbec271840300e2 0x192414b82ff0586 0x13a422f84b500e3 0x1fc0578121052e) (w 0xefc0d080d50166 0x158c24585ab0776 0xf0c2fd85dd0b1e 0xb642fa85e10772))))))) (q (q (q (q (q (q (w 0xe9c26485fd029e 0x1784245800b015a 0x13242fe814f0bea 0x117c03840b3874e) (w 0x192414b80cf09d2 0xee41e183bf0242 0xa5c16282fe80e3 0x10341b3811a81af)) (q (w 0x35e06b85bf07ba 0x197406b84b500e1 0xd429e807f0106 0x35405980db01b2) (w 0xeec1df81a1044e 0x163c2b1848b0b56 0x17841e185fb0bba 0x17f40a782d90bea))) (q (q (w 0x80c25c83a70992 0x12cc0fe820503fe 0x1c6017800900be 0x18040b083070c6d) (w 0x79c074407f8c92 0xc41ee81c103ca 0x14cc291855d0676 0x199c03f80af0002)) (q (w 0x14f2059c00b03fa 0xdc06e80810016 0x1032005c2270166 0xc42ba83dd00c6) (w 0xc606d8037006a 0xc40f281e70231 0x199c29e807f0106 0x36c06c8035006e)))) (q (q (q (w 0x89c04b82d90016 0x12e42b1848b03fa 0x1774259805f00e2 0x17f42fa85fb0bc2) (w 0xefc1dd83c30992 0x19cc1d3802f0012 0x2e019856e8013 0x1c22017c1cf0399)) (q (w 0x17d42f0852d0b5e 0x17e250839a8063 0x17c031c4770a11 0x87412d80b7033a) (w 0x19ec02fc3fd0cba 0xc601884c880e3 0xb2432480cf00e1 0x197401881e10596))) (q (q (w 0xc0413e82c30342 0x17f42d583030542 0xefc27283a70992 0x13242fe85ab0606) (w 0xb640d24031874e 0x15cc2b481730352 0x1c6295859d0b42 0x9f403884b305a9)) (q (w 0x17f42d583010606 0x16d2038c3a70992 0x12d436a818d0ad6 0x5dc01a81ae80ff) (w 0xaac04a82de806b 0x14b42bd85930a62 0x6a415c807e8107 0x1b44041817303a2))))) (q (q (q (q (w 0x17d42f0848b00e2 0x16ac181830104fa 0x13242fe852b006a 0x4742064071874e) (w 0xf84206407f8752 0x1fc1e28335068e 0x16642d685bd0b92 0x1fe15585930b2e)) (q (w 0x19ec26b850b0d5d 0x3fc07c8679095e 0x6b401b807f0202 0x6f416582c903d2) (w 0x17742af852b044e 0xc0c180827d0bf6 0xe9c26485fd0b56 0x12e4113803100e2))) (q (q (w 0x7c04c40318012 0x1c60d680db01ba 0x5c411c82b70c75 0x62406c81a90126) (w 0x87407e8253015a 0x12cc33d407f84ba 0x199c32e807f05c2 0x13242fe848b0a56)) (q (w 0x19e203fc3a70786 0x3f432e4083895e 0xcdc32e40958cce 0x24c11980d8812f) (w 0xe9c04a80ad012e 0xa042598212812b 0x122c295869c812f 0xb7414684c90bfa)))) (q (q (q (w 0x199c04183a7012a 0x2403f809700fe 0x11dc21c40318062 0x256123830880ff) (w 0x802018c4b90061 0x25e06e81af0126 0x86c389809500f5 0x25631d861b0712)) (q (w 0x186c01e8043000d 0x192404a863b048e 0x4f40a281330bbe 0x1322018c031029a) (w 0x192201ec3030b52 0x14ac04b4095819e 0x25e0d080d50916 0x26629380b10cb9))) (q (q (w 0x13ac0d682a70c09 0x10bc2e38375006e 0x14ac245800b0e1a 0x103c20483650bfa) (w 0x163c14c85fb0bba 0x2e1d384c90bea 0x1c9a032c06500dd 0x1922037c6490c02)) (q (w 0x25413c405f80be 0x2b406c80930472 0x6a40b8867b00be 0x78416582c703d2) (w 0xa4c15082c30ae6 0x35401e83010e6a 0x14ac24585ab0342 0x13242fa858f0bfa)))))) (q (q (q (q (q (w 0x17140048667074e 0x17d42c7846106ea 0x1774207840906ca 0xe9c01884c90bf6) (w 0xf642ba405f806e 0xdc1ba85c300be 0x103c230840906ca 0x17d42c785fb0bba)) (q (w 0x17e01883a70992 0x7a42ad85510171 0x16ac1808735043e 0x20429581ad003e) (w 0x199c24580db01ba 0x13242fa858f0bfa 0xf7c1ec80cc812b 0x6bc0408173012a))) (q (q (w 0xd424580db01ba 0x10241b285fd0a56 0x17ec2ee840f08c2 0xe9c26485f50b1e) (w 0x17e018800900be 0x25639283450aed 0x6a421181e90e1d 0x17f429585f50bc2)) (q (w 0xb2c36e40b184fa 0x16b42de811d07c2 0x5cc15585930b2e 0x2c613e83650162) (w 0x1441ba853f0b99 0x42ae40518696 0x41404283ab01d6 0xafc04980d900a2)))) (q (q (q (w 0x2c414f842102e2 0x25c0198037012a 0xf4180829304fa 0x16ac0d0822701aa) (w 0x17d42f0855f0916 0xd942fe852b006a 0x17ec2ee840f0812 0x199c04183a70992)) (q (w 0xafc0b884208003 0x36401b8093012a 0xc041498117012e 0x16ac0d080d5007a) (w 0x14ac01a85f50bc2 0x17f4245808306ca 0x433383a70992 0x1774204840f0012))) (q (q (w 0xc41d384c90bf6 0x1784210400180be 0x8242a9830680a3 0x2641eb82490c6e) (w 0x1804324405f8af2 0x9ec13e805e8107 0x1440b981a30552 0x14ac01a8537044e)) (q (w 0x13242fa82fb0bfa 0x165401b8033074e 0xb44306857880bf 0x102420783650016) (w 0xe9c26485fb0bba 0x11d430685748017 0x68c25a800b03d6 0xa64153857300a2))))) (q (q (q (q (w 0x184275808300be 0x170c2cd85410b6e 0xdc04a83750b8a 0x14ac01a85f70066) (w 0xbec20483650bfa 0x17ec2ee840f08c2 0xe9c26485f50b1e 0xce11380708017)) (q (w 0x2e41ba818b00c9 0x149c2a1854f0b8a 0x20401984eb01f6 0x36c06e81ad003e) (w 0xd42a4848b0016 0x10241b285fd0a56 0x17ec2ee840f08c2 0xe9c26485f50b1e))) (q (q (w 0x7e01b871a8017 0x7c06d80af0199 0x118400583df07b2 0xd42fa858f0916) (w 0x10241b285fd0a56 0x13242fd85dd081e 0x107400f400b874e 0x17d42f08037012a)) (q (w 0x5c43658212803f 0x36c0d780ad016a 0xf7c1ec8053003e 0xd4245800b00de) (w 0x10241b285fd0a56 0x13242fd85dd081e 0x2400082fb074e 0x11b427840018062)))) (q (q (q (w 0x2004c4af057a 0xadc0ab400b8bbe 0x51430d863b0436 0x2c000814d027a) (w 0x1ac1bc80788003 0x19cc25980008017 0x142437283a08003 0x421f8672803f)) (q (w 0x11ec0cb84348003 0xce259867e8063 0x19ba004c50b0011 0x129421940018002) (w 0x112419084770742 0xde24f8508806b 0x1fc01a84330dca 0xe7201ac32108ee))) (q (q (w 0x19da028c32301a2 0x151c27d40018002 0x82c16d86fa80a7 0xd202fc515042a) (w 0x11dc15640358892 0x145423b805f0892 0x8ec00c818680bf 0xbe41ab8263095a)) (q (w 0xbd438040198b16 0xf0c151860280c3 0x1be0b3867a80cb 0x422038c31d0685) (w 0x1e2040c241002a 0x1a6c0004083841a 0x21600082630762 0x2561a9831b065d))))))))) (q (q (q (q (q (q (q (q (w 0x10dc21981f50335 0xcc4009832a812f 0x26626186748027 0x12b4056c45909a5) (w 0x1332042c0850002 0x404284ad08b2 0xc8c068839e8003 0x2be1c78006810b)) (q (w 0x2c6106806900f1 0x2ce23f82f50a05 0x1e205ac50f0999 0x17b2006c07b001a) (w 0x64421a40798896 0x13a203dc4f90866 0x22c07a40b7853a 0xf4c19f83d08173))) (q (q (w 0x35e28f84d4819b 0x14e411640d988b2 0x95c01180e281b7 0x3a602080e681bb) (w 0x3ae254851909a1 0x3e6254851709a1 0x39a07dc50f09a9 0x10d207ec0e10042)) (q (w 0x103207fc4330096 0x1ca080c14107b6 0x1bba082c06903da 0xdcc248411783f2) (w 0x110c20d80fe8233 0x476190832a8237 0x14ea090c1ed0339 0xbc181413d8576)))) (q (q (q (w 0xe1420b402f8542 0x12ac20d84a6828b 0x55e1c28410829b 0x14020b0c31f0865) (w 0xfb4283416788ee 0x9d4355416b88fa 0x5ce1bb841682e3 0x13320bbc4590169)) (q (w 0x8141804187889a 0x62e22184cc8313 0xe7c1b6838d0685 0xa41988353073a) (w 0x1474266418d8046 0x66e014839c8323 0x104a0d1c4590d3d 0xc8421c41a586f6))) (q (q (w 0x134a0d4c451034f 0xe3c20541ab889e 0x25c0c68436835b 0x68a04bc44d0642) (w 0x9ac35f418d8a2e 0x6be1c6839a8347 0x6f6060803f01c9 0x133a06ec0c101b9)) (q (w 0x95a0dfc4a90a2e 0x111c0df41c1832a 0x68e22a81a2837f 0x96a0e1c04f01c9) (w 0xa7417f41cb85e6 0x2740528006839b 0xe6c19480ae839f 0x16408540af873e))))) (q (q (q (q (w 0x740c2410b8796 0x5440a08614830b 0x7860a782e483a3 0x1aea0f1c6bd0b21) (w 0x126c04841e7854a 0x5f400781b883d3 0x6e609a82fe801f 0x4520f5c1970bad)) (q (w 0xe1c19941f58836 0x7fe23b859083f7 0x134a100c47700f5 0x126403d420384d2) (w 0x143c2238477099e 0x806223820080f7 0x81624d849d0cd1 0x13d205ec0bd0359))) (q (q (w 0x142c0ff41ad88da 0x4f6258813c83ff 0x192085c16d0215 0x98c00c40658292) (w 0xd641ae810e8033 0x116c13484ce840f 0x1400180aa8413 0x2ae1c683a0800b)) (q (w 0x702074c0a501d1 0x1052105c49d04ce 0xd0a109c37f0796 0x1a7a10ac38106ee) (w 0xeb4200421b8a2e 0x80e22b8202843f 0x26a116c5170411 0x9a40d542338282)))) (q (q (q (w 0xb3411941ab8416 0x65422781a68417 0x19cc10581750caa 0x11cc32e86750236) (w 0x12fc25d82cd09f6 0x19dc25e866f07be 0x6540d4411b8966 0x117402781ba8353)) (q (w 0x183c2d582fe8377 0x46e0a082cd0236 0x74e0ee81d3091d 0xe6a0eec4a90459) (w 0x1bca105c38f0192 0x63c369422d84c2 0x8ce134825904aa 0x61621381850849))) (q (q (w 0x94a11bc0290d21 0x5d4115423b843a 0xb6016819a8457 0x7320cdc25f0485) (w 0x126c1cd41cd829e 0x9262ec84c8848f 0x6720c4c1510311 0xbcc098802703e6)) (q (w 0x18d20f9c1590396 0x97631b86430396 0x141a0f9c3f103e5 0x9e617982678a26) (w 0x8be0ba829b045d 0x1bda13dc6f90c95 0xaec2f7427d84c2 0x28c13085f884ff)))))) (q (q (q (q (q (w 0x9ee13d865e8503 0x10da146c26104ad 0xb740e442938332 0xa3214ac25505ae) (w 0x9c0ce4297843a 0x1a0c13d862c804f 0x1be4321427b8cb2 0x1fa14cc6370c6a)) (q (w 0x11a4213407f8896 0xa860a58612853f 0x1ab213fc13d04fd 0xa9e17886bd055e) (w 0xa32154c13f0c21 0xba40e4428d8326 0x27c08f42ab85de 0xa32158c625023f))) (q (q (w 0x7f4359428d843a 0xade10e81c0856b 0xae606280cb000d 0xaf615585290391) (w 0x57e05f815f01c1 0x94c0da81d50d79 0x76414a86cc836b 0x147410441d5843a)) (q (w 0xc06080a88413 0xf2c1a14003810e 0x3b40f4823c8153 0xd0a0f4c221013e) (w 0xec185422187de 0x116c28e84d48077 0x28c1578238852b 0xdac18d83328147)))) (q (q (q (w 0xea04ac095067a 0xf1c054403b841e 0xafe28884cc841f 0x1a030c0610e09) (w 0xaac11942c581da 0xb1e2d880068467 0xa52164c2ed0a51 0x12ac267429584ea)) (q (w 0xc5c0c184288597 0xb4623c8342859f 0x78a0b0c47902c1 0x78e15982c108fe) (w 0x1342159c1430c79 0x2fc07242c184d6 0x120c0f542d384d6 0x23c1da839285ab))) (q (q (w 0x23e11186cf0522 0x2aa00bc01700b9 0x97c15b405d87e6 0x62e255818a8157) (w 0x70a0ddc2750375 0x12c416741c384ea 0x586224816084eb 0xa9a0f1c50b03c5)) (q (w 0x55401d429184be 0x8861f282208077 0xa9e15586eb0579 0x189215bc0f10259) (w 0x61a15ec149029e 0x1af40ff42cf8a2e 0x5841a140098012 0x5a60b4800485af))))) (q (q (q (q (w 0x1d2075c26501d5 0x3c60788127042a 0xfbc093c06b0261 0x1540ac80f0842b) (w 0xb3e25482ce81e3 0x1d216cc1e30799 0x71c17b407580ce 0x114c05a42db838a)) (q (w 0xb7e1f1816685bb 0x1af200bc01700ed 0x8340e4407783ae 0xb860fe8494841b) (w 0x8ea0dcc29b0371 0x102a11dc19504be 0x93428242e38186 0xb9e1f484d505cb))) (q (q (w 0x17fa176c4790dfd 0x99406b42f584ca 0xdf424281d281af 0x2da0e9c1c5067a) (w 0x87412b40b788be 0x19e2002c193000a 0xd0a17bc67103ce 0x48c24b849b076e)) (q (w 0x5ec0e98095024a 0x70c0b8804f0356 0x84406681bb0346 0x3dc27c81dd08b6) (w 0x46c32480bf0466 0x5c204ac29b0ce2 0x9a412a80cd893a 0x199c34c8095017e)))) (q (q (q (w 0x73c32b863b02ba 0x54c13480e3000a 0x1a92002c0bf05a6 0x9a4002867b019a) (w 0x3ea002c04f017e 0x12dc337409588b6 0x52c09d8614819b 0x191c09c861881f7)) (q (w 0x1a24337412381f6 0x4e61f38172824b 0x57624083270865 0x9c20b8c0d10989) (w 0x1b6417b417388b2 0x8bc29c860901f2 0x5cc32b82f50cce 0x1b1433981c10caa))) (q (q (w 0xa6c08d41a384d6 0x79c06d86088357 0x199c0758679054a 0x9ac03d40db8356) (w 0x6ee36c867081d7 0x1924075867b01b6 0x1b1433981750346 0x66432a86c30c76)) (q (w 0x195c13582570382 0x4da049c09302e6 0x24e049849d088e 0x199a03dc07b0cf5) (w 0x1b6428f86710356 0x18ec22384d500f6 0x2fc06086490d86 0x5cc32b826b0126))))))) (q (q (q (q (q (q (w 0x1ee135807a8127 0xb0c0a980650c75 0x192405f828701c2 0x1274333829d0236) (w 0x111c04984d301ae 0x6fc33c81730cae 0x9ac36c867100f6 0x1ee14e811a80cb)) (q (w 0x143c2d240938cce 0x3e433c40db84d6 0x36e06d85ba81d7 0x3aa07cc0c30cde) (w 0x5a411b40eb84d6 0x95c0f8819d01ba 0xa54160849d04aa 0x2b206ec26b0a3a))) (q (q (w 0x19bc032826b040a 0x24c32440db81b6 0x25400280d70cf6 0x37433880db08b6) (w 0x195c13580f901d6 0x61a002c06502e6 0x114c16540658a3a 0x2561e581a48127)) (q (w 0xa9a06bc2730d45 0x30414640db819e 0x3ae0a8828881bb 0x6ba07cc32705d9) (w 0xa7404d411b87ea 0x21c04581088137 0x3d61d780f4826f 0x1bd20b4c5130925)))) (q (q (q (w 0xafc24b849b05ce 0x61c24c820082e7 0x3fc24c84d28347 0x6ae3498398834b) (w 0x6be23e83f90e55 0x36a07cc44101f1 0x1adc06f40db82aa 0x8940648256837f)) (q (w 0x1b60fb806c8383 0xa4a019c6890065 0x93c29a41c3864a 0x96a0e9c21d047a) (w 0x7760cb81eb03f2 0x79e1b883130685 0xe44258841b086e 0xa0c125823c83d7))) (q (q (w 0xd6c16b41f1843a 0x8c40fbc429084e 0x12c420d808f0486 0xe44046838f0942) (w 0x7c40f58434811b 0x12c420d8089011a 0x10dc0f384348113 0x87404484a709be)) (q (w 0x7da046c4b10836 0x74c0438243046a 0xa1426f828b011a 0x106c04484a70222) (w 0x18ea044c4b1043a 0xa7a046c6670546 0x106c0cb81c90302 0xa7a047c0890962))))) (q (q (q (q (w 0x77412b81c9046a 0x224258821d010e 0x902088c41b011e 0x12c40c0842703be) (w 0x98c064812483a7 0x72416a811703ba 0x23c21a811103a6 0x22610e841b0112)) (q (w 0x10d40cc8275000d 0x23e23b80890836 0x10a400d81c3000d 0x87420d818103a6) (w 0x49200dc0890962 0x66421b85b104c6 0x224003821d0836 0x23e20d8275011e))) (q (q (w 0xb42088c3290525 0x1a08bc0070632 0x8a408b84290306 0x10cc0cb801b0392) (w 0x224258821d086e 0xc8420d808f0222 0x18d200dc445011e 0x30437440898276)) (q (w 0x7642ea86cc811f 0x4fc3254117843a 0xd242df41258c3a 0xc0c17f84ed03ca) (w 0x4ba017c02f0e6a 0x131c01940ef81de 0x60628781a28067 0x6aa0b1c1630429)))) (q (q (q (w 0x554153418387f2 0x5a61c28168832f 0x66628984db05bd 0x10d20d1c6bd0e01) (w 0x6ae24f839503da 0xd820e1c3a909d5 0xe2c04141d388de 0xfdc0a982b68107)) (q (w 0x77622c819082a7 0x17920b9c51102e5 0x14120efc21d04be 0x4720f2c4db07ee) (w 0x85c106411d889a 0x7ae255820283cf 0x7b619e8341079d 0x181a0f8c4ab05b9))) (q (q (w 0xbc20741f780ae 0x4bc08380b0805f 0x9e2083c06902aa 0x98408b412f88ee) (w 0x147c06b41178936 0x7e6147866e81af 0x7e2101c4c30cb9 0x80a0fcc0d904ca)) (q (w 0x25c33a80d904ca 0x116428f84cd0932 0x7e406b80d904ca 0x35e1218656812f) (w 0x36622483210025 0x1062054c0a90831 0x9620fcc417075a 0x18ea010c0230042)))))) (q (q (q (q (q (w 0xe9c31442038786 0x83625b867c840b 0x18aa10ac0050c51 0xecc270422f897a) (w 0xe3c0a6839b0463 0x4440b88103044a 0x71c33d84bd0cde 0x13dc2138185003a)) (q (w 0x8040f5818b090e 0x106c07f801b0956 0x62e32e82cf0886 0x40c112838f0299) (w 0x40e221841b0222 0x19ba0a6c24f0739 0x8c405742338b76 0x109c00e810302e2))) (q (q (w 0x12ac0e3846909ee 0x7620d82010886 0x119c11182290685 0x3e400e81850392) (w 0x106c22180310036 0x19f200ec4ab059e 0x804341801d097a 0x197425580650836)) (q (w 0x7632e81eb0316 0x195a018c2f10db5 0x3d408440018002 0xe1406c86e0815f) (w 0x1264100867a81f3 0x3e607c806580ca 0x10dc01584c50dc1 0x111c03280f90932)))) (q (q (q (w 0x1c0c28e8187049e 0x8ca032c6710cba 0xb3404d40f98302 0x19cc32481750276) (w 0x176c33386550cf6 0x5cc10d849b0cf2 0x19400e80f90322 0x19c428e81b30cae)) (q (w 0x6ec1348265088e 0x1960fc80a8803b 0x7632e801d0429 0x26e24c82010465) (w 0x197400e804b0299 0x19ec02981cc8097 0x96c1ea82c3042a 0x1ec32440538736))) (q (q (w 0x199c02980cf0cf6 0x195c36b82650096 0x127424d865d0366 0x126407f84730402) (w 0x19e404d8447003a 0x472029c1870952 0xd0c2448007062a 0x3fc08881610137)) (q (w 0x7422384a5071a 0x1974190848d00a6 0x69402584388153 0x14400380130912) (w 0x111c190848d0152 0x17c4029865d003a 0x18ea009c0530a3e 0x98c31c404b823e))))) (q (q (q (q (w 0x44404d40a98cba 0xe7c25283fb01fe 0x1924067840b0236 0xc84246867900f6) (w 0x197400e84470dc2 0x195c00980530a2e 0x3640b840138152 0x3fc24486e10816)) (q (w 0x111c00984990936 0x19ec029865d003a 0x1b1a009c0530a1e 0x199a009c0130302) (w 0x4c04c401d812e 0x1ee137865680a7 0x2661c780c70735 0xa8204dc4bb0ce9))) (q (q (w 0x79c00640a98286 0x31e12384cc801b 0x69a06cc3ff024d 0x11240b440f98892) (w 0x1861fe806081ff 0x195a081c58b0cad 0x5e432b41118576 0x47e11f8656823b)) (q (w 0x195a093c17f0cad 0x98c32b414d847a 0x5a611c865682c3 0x195a0b8c6950cad) (w 0x29c32b41758d1a 0x27e04f8656814f 0x195a04ec09d0cad 0x12c432b40a5814a)))) (q (q (q (w 0x5fe136865682f3 0x195a0bec17d0cad 0x98432b418184be 0x61e10e8656830b) (w 0x195a0c5c22704ed 0xabc32b4191860a 0x69e3718656834b 0x195a0d9c6f90cad)) (q (w 0x1b3432b41bb83b2 0x76637b86568393 0x195a0f5c6f30cad 0x17bc32b40198032) (w 0x206040865683f3 0x195a09ec13d0cad 0x3c32b41cf839e 0x3a60748656801f))) (q (q (w 0x195a100c22d0cad 0xa0432b419b8336 0x87613e86568437 0x195a111c2970cad) (w 0xac432b41d583aa 0x2ae0558656844f 0x195a0f4c1e90cad 0xa4432b422984fe)) (q (w 0x8c614c8656845b 0x195a051c0a30cad 0x8ec32b40098012 0x37606e86568467) (w 0x195a00dc01b0cad 0x45c32b41df83be 0x12e0258656822f 0x1b211ac0130ce9)))))))) (q (q (q (q (q (q (q (w 0x7c21c406d8256 0x1204235849f094a 0x7e19383f902ba 0x512095c22d0465) (w 0x564109414587d2 0x2940bf816882b3 0x5fe23881dc82bb 0x77626d83f30a01)) (q (w 0x44a109c01b0001 0x12d431740af815e 0x8e625b862a8467 0x140a11dc4b30d05) (w 0x144c0b5423d8d7a 0x154053811282d7 0x1c423e81828227 0x60e259863280e3))) (q (q (w 0x8fe31984b30c61 0x13f41a1837d03ad 0xd400f86e500ba 0x11240d480f90642) (w 0x12dc31584770d7a 0x7e11984b30c66 0x14741c5813900c9 0x18c4316822f02da)) (q (w 0x17f42d5802e806b 0x17ec2ee85f50b1e 0x17625a8674805f 0x532032c0c30401) (w 0x19da09cc4970946 0xad4156416d8e4e 0x30c10e41a98a06 0x4b403382c4845f)))) (q (q (q (w 0x63c0d242338262 0x63e0c0818704a6 0x4c40e280670339 0x36e17983fd01b6) (w 0x44402b8137015d 0x4d432440af838e 0x71408e80a30c76 0x3a4003411d830a)) (q (w 0x2ec06e8133026f 0x6140d9811d03b2 0x63c31d411d8c52 0x57406f81b504a2) (w 0x61c052817d008a 0x18ea022c1850266 0x2ec04e819b045a 0x11606e8045000e))) (q (q (w 0x2760a381350c29 0x18a40d9811d008a 0x88c11b819c808b 0x4da06ec1850402) (w 0x185406e80c10176 0x6cc0998147026a 0x37e0228629030a 0x6cc31a80a101b9)) (q (w 0x3a430d40a1830a 0x37609f81850c16 0x4cc02280df0142 0x8c0df40a18c52) (w 0x2841008223033a 0x18a40c2804501be 0x1a401340458266 0xfc417981310336))))) (q (q (q (q (w 0x914054863504ba 0x4ec27c8133030e 0x1922013c0450286 0x7cc32440a18276) (w 0x11409d8187004e 0x49c04f80068153 0x95c0ec822d0326 0x9c05481810336)) (q (w 0x8343404027830e 0x40c0cd80db0153 0x187432582f30396 0x4cc0c380270c7a) (w 0x50c09d814f0296 0x10c0394027808a 0x32c090819d00d2 0x2a2021c2b900aa))) (q (q (w 0x61c021825302c2 0x5d2021c0cf05e6 0xbcc0218181031e 0x18f430e864b0572) (w 0x5640f283428087 0xbcc1f8851302d6 0x4ec0a180270086 0x4cc022814b029e)) (q (w 0x18ec022813b0c92 0x4ba013c0450286 0x116013804387e2 0x4e405c81c70479) (w 0x28c0d280150212 0x61c0c286b50062 0xdfc0e940738036 0x174c10383cb00b6)))) (q (q (q (w 0xbac28081110172 0x10ec35c849f0d7a 0x1cc06980290056 0x4cc23b81990a26) (w 0x77a014c045004e 0x112c24c82c7001e 0x6040c3807900fe 0x3e0138029032a)) (q (w 0x1af40d2868f02d1 0x1422014c24d05e2 0x125c107848107da 0x189a015c081021a) (w 0xd0c08581230552 0x120c13383e307da 0x4ac014802b034a 0x3c04380bb0116))) (q (q (w 0x6c09982fb030e 0x189a007c045004e 0x1892014c143026a 0x372015c0290112) (w 0x114007802b0266 0x51c074861480e7 0xac0998231000e 0x23c05d807300f3)) (q (w 0x914007802b030a 0x11401384f9030e 0x120426e8508801f 0x44c084820f01ea) (w 0x120c133407380aa 0x7c039c073034a 0x18c400382270c22 0x4c099813b027e)))))) (q (q (q (q (q (w 0x34406483e9004e 0x3c061802b0052 0x1af4039401f808a 0x1c07d80a7015e) (w 0x344015801f0c4e 0x3c06183e90192 0x3e0138133008a 0x784325813b0c59)) (q (w 0xa606180cf003f 0xa4009814f0151 0x18c2015c027001e 0x9c009802b0472) (w 0x3d2015c00f0052 0x87c084806305d6 0x4e40fc81ed002a 0xc409581a50146))) (q (q (w 0x61405d821b0d6a 0x4cc0c3802b0366 0x3c01480270036 0x5240a086348053) (w 0x9ec09a863c8057 0x3540d9802b8056 0xa400784f9048a 0xaf4159862c8063)) (q (w 0x3e00780290062 0x18a401380430141 0xc60a786708053 0x9ea014c0290c52) (w 0xdbc0e8861d027e 0xebc0ed83cf06aa 0x8a40f7868f03da 0xac10d86b50146)))) (q (q (q (w 0x2ac27c8133048a 0x88c10081b301aa 0x8740e3818501ae 0xae013800f0052) (w 0x10e0c286b501c1 0x24431d813500f1 0x6cc27c8245022e 0x10c0c28187011e)) (q (w 0x4cc013800f0052 0x664079404585f6 0xac02181cf008a 0x614047821d038e) (w 0x9c00780290366 0x1852007c133030e 0x18d400381470082 0x1c0208612804f))) (q (q (w 0x2ec0138135027e 0x4cc07080fd01ce 0xe404e863a804f 0x9c0e7800301ca) (w 0x6f2001c1850266 0x57a013c1850266 0x6140018027039e 0x1ad40c2815e8007)) (q (w 0x6c42e540278006 0x95c0bc80a306ae 0x61c0e4820101ae 0x1922014c6b5030a) (w 0xa2015c61b027e 0x9c001800f05f6 0x182c020802a8053 0x4cc07380270052))))) (q (q (q (q (w 0xe0c280030d6a 0x1c07481d10249 0x4cc05f80c10176 0x752013c003030a) (w 0xc338402988e2 0x3840a486b68007 0x9c0c281330006 0xc00781828007)) (q (w 0x12cc32940278276 0x1d2013c027001e 0x5c400380cb0dce 0x61c093811100ae) (w 0x69c07881088057 0x2c40d2403980aa 0x12c00380550072 0xaac06b80cb018a))) (q (q (w 0x1d2015c0f70056 0xe2c01540238046 0x52c01381330c36 0xae00780030306) (w 0x10e308814f0c39 0x1160a581510c59 0xac00180310305 0x7bc37e402b801e)) (q (w 0x69402b80070322 0xaac17480a7013e 0x40c014825703d6 0x642018c1870d02) (w 0x15c01d86fd0e0e 0x29c11381a5027a 0xa412b81eb0556 0xc40a786310206)))) (q (q (q (w 0x3dc0078133030e 0x114021801f0056 0x41412940298006 0x15415581a50022) (w 0x460dd814d023e 0x18c4113800708e2 0x42018c0f7030e 0x1a0415c8471014e)) (q (w 0x32c0628031029e 0x7c02280430052 0xac0018133030e 0x1a402a80828023) (w 0x29c01c401f8572 0x31406581a5000e 0x4ec318401f803e 0x7c05040298c9e))) (q (q (w 0xd200fc1330022 0x4400f86330806 0x7e00780030056 0xac00187030c61) (w 0x1c0c30f40318022 0xac00f80310296 0x52c30d401f8022 0xd410a8630806b)) (q (w 0x8a01ac02b0006 0x24c0ce8019002a 0x6441c5851d0412 0x11c412b81eb034a) (w 0x4cc17d81870026 0xd400f8011001e 0x88402c8074802b 0x7dc15581970042))))))) (q (q (q (q (q (w 0x1a00cc38b00ce 0xaac0d2812703d2 0x193c00c80d705de 0xd4018813b002a) (w 0x4cc0158011003e 0x18fc0a186308023 0x660a1863a802b 0xc00781830022)) (q (w 0x7c10a8014803f 0x4400c80030022 0x5400c81828023 0x440b08003001e) (w 0x440b0823e802b 0xd0a00cc00f0006 0xfac34b80950236 0x7e00a8133019e))) (q (q (w 0x8cc0cb81110225 0x44c01180068043 0x88402c80b1034a 0x96c0b1820f0042) (w 0x43a010c38b030e 0x7dc0058129041e 0xaac0d28057042e 0x82005c38b05de)) (q (w 0x8600581130572 0x1a404180590441 0x8e1c581a5020e 0x1ac15c80ef0019) (w 0xf2c107822102c6 0x27c086400d8716 0x8c006802101da 0x52c019861f0016)))) (q (q (q (w 0x440b080150032 0x2e007801f0266 0x2c340800f0475 0x640a7801102c2) (w 0x2c01380288017 0xe001801102c2 0x1952005c02500d9 0x84432a400d88b6)) (q (w 0x460bd8654801f 0x195200ac2690ca9 0x13432a40198432 0x860278654803f) (w 0x1952011c1950ca9 0x1ec32a40258092 0xa60db8654804f 0x62a015c1a10339))) (q (q (w 0x12ac05a40318342 0x163c0e1802e8067 0x177420783650bea 0x142c16c402f8bf6) (w 0x954178802a806b 0x1c05e82250382 0x38c0238021007e 0xb40cf40218186)) (q (w 0x460088028805b 0x6aa014c1ad0345 0xbc204403983ae 0x17ec2ee8203011a) (w 0xfcc1e48028805f 0x6bc01a81e30686 0x3641a140298a16 0xba01ac15b02a6))))) (q (q (q (q (w 0xbe333863b0292 0xf2c1e380710685 0xee1f4851302ae 0x3e2017c02f0cf1) (w 0x1c9c02e84770046 0x1acc12a4023819a 0x61c0c280030186 0x2140528006807f)) (q (w 0x860c280210416 0x10e08a84a505c5 0x1a8407f84490071 0xe61c2851308ee) (w 0x1ad40b281a50859 0x1a022c065045e 0x19c076807d0082 0x4b402d838303ce))) (q (q (w 0xd41648131032e 0x46201ac155017e 0x192430d810103ce 0x1af4179818908da) (w 0x142c16182eb09fe 0x6e4014863a8083 0xbcc02086490cde 0x240ff83a50586)) (q (w 0x452004c4770a16 0x11dc12482c3006e 0x17740048679053a 0x16ac338805d0bf6) (w 0xa601184c90bfa 0x192431482f30069 0x186c0148141029e 0xbc33c829d01d6)))) (q (q (q (w 0x16ac2fd85dd0012 0x19c4264805d0bfa 0x18a2014c2fb0046 0x19bc01482130042) (w 0x12dc011867100ba 0x112405b848e8043 0xd0c01e838303fa 0x1bc1fc83f30282)) (q (w 0x163c02e847709f2 0xa74075861b0bea 0x13242fe85ab0ce2 0x2433c80cd0046) (w 0x17f42d585fb0bba 0x8c33884c900ba 0xbf2014c65d0042 0x84c314803f008a))) (q (q (w 0xee425b80230cde 0xf5401480030812 0x1774004802f0042 0x13242fe85fb0b56) (w 0x174338802305f6 0x10c1d140038cba 0x19c432e8003040a 0xe2001c4b900ba)) (w 0x11dc1c2844900ee 0x1c9c001851300ba 0x7 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8412152194057900466201),(1,140195853566017),(2,16711606425),(5,113262516691087),(6,16712015912),(7,11879686184),(8,70124191570776442023223336),(9,2040039),(10,136901614297128),(11,515042602433362833698198765704),(12,11879456808),(13,127008962437172),(14,2039872),(15,9731907624),(17,17113751592),(18,9195003944),(19,136901613223976),(21,1035923583015108649),(22,8486470663287214555303),(24,7084382990301290471465),(25,140204444549349),(29,140202833797277),(40,118211594346631),(41,2039863),(46,1884281),(47,140203236368577),(48,1153061706769203359),(75,2040001),(76,122060220391571),(77,1884287),(86,16712106168),(89,1153061709118038175),(99,9445854489604754432150),(102,1753209),(138,140203236540631),(162,1153061707440644256),(179,1153061709118496990),(182,2031798),(185,9408961001457536655543),(187,17114800372),(191,16711950388),(198,2072825),(212,6491004975546894094817601847304224),(230,96718677692073663508422681),(238,1153061708313092311),(248,17114800357),(250,140203236565207),(253,1044958821762605192),(277,30527775292244086824968224),(282,2039910),(365,864796144030818462),(368,1153051262549884977),(370,77380661420835824102465687),(568,16712114228),(721,1878056573977665577),(852,140202162249863),(864,136901613240344),(890,1148541614467727510),(904,140202162667727)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2728370,get4 s2728370 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2728370 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (w 0x10fc33981f50199 0x8c001843d0cea 0xfe402f83428007 0x2628a847703ba) (w 0x14540b3849f0229 0xc333805d0012 0xb841154003819a 0xb94063400986b6)) (q (w 0x11fc015402189aa 0x4c04d402384b6 0x9400840298cf6 0x16002865c8023) (w 0x19da012c01f03f5 0xa433b401d803a 0x1c00780108053 0x8404c802d0062))) (q (q (w 0x1841fe86a90166 0x143c26a80970026 0x5dc24d849708b2 0xe5c1618022800f) (w 0x169c19581cd0352 0xa7433985a30012 0xfcc1a1837d0cf2 0x197400a80510042)) (q (w 0x740a786750986 0x125c019818d0026 0x116428784d5093a 0xa40bb849b0e22) (w 0x5c01240098cee 0x2c16d801f0032 0x1bd4282816f0062 0xe141f4814502e6)))) (q (q (q (w 0x143c26a80970076 0x126c388849708b2 0x19c2003c00702ee 0x19dc01480070012) (w 0x14c00240078c52 0x163378677000e 0x1433b84c10469 0xe001867a800b)) (q (w 0x12cc0024007800a 0x7c433d4005800e 0x5b432e84bf000f 0x2e00284708013) (w 0x6a000c0050001 0x140bf400f800a 0x1600280268023 0x26a001c0030ced))) (q (q (w 0x172009c009001e 0x2633b8009001e 0x1e0048013000d 0x134a004c4b30ced) (w 0x24005800d000a 0x425f86c0800b 0x2c00280ad000e 0x625e86710012)) (q (w 0x600080110011 0xc33d800b02ed 0x2 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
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
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h36 h42 h56 h59 h64 h106 h108
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3995 u42 42) u106 106)
  have u81 := (R (R Z3996 u42 42) u106 106)
  have u33 := (R (R Z4081 u42 42) u106 106)
  have u97 := (R (R Z4082 u42 42) u106 106)
  have u100 := (R (R (R Z4103 u36 36) u42 42) u106 106)
  have u53 := (R (R Z4118 u42 42) u106 106)
  have u117 := (R (R Z4119 u42 42) u106 106)
  have u120 := (R (R (R Z4120 u42 42) u56 56) u106 106)
  have good : Claims4 f s2728370 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1188,Z2430,Z3868⟩,⟨(R u1 Z408 1),(R u21 Z1461 21),Z2849,Z4138⟩,⟨Z691,(R (R Z1631 u28 28) u64 64),(R Z3258 u123 123),Z691⟩,⟨Z927,Z2052,Z3545,Z927⟩⟩,⟨⟨(R u65 Z116 65),(R u121 Z1271 121),(R (R Z2565 u49 49) u58 58),Z3916⟩,⟨Z496,Z1515,(R u121 Z2940 121),Z496⟩,⟨Z749,(R u100 Z1799 100),Z3313,Z749⟩,⟨Z989,(R Z2222 u123 123),Z3610,Z989⟩⟩,⟨⟨Z178,Z1339,(R u120 Z2674 120),Z3959⟩,⟨Z546,Z1546,(R u59 (R u57 Z3013 57) 59),Z546⟩,⟨Z787,(R u101 Z1895 101),Z3382,Z787⟩,⟨(R u21 Z1050 21),Z2344,Z3670,(R u21 Z1050 21)⟩⟩,⟨⟨(R Z322 u5 5),Z1423,Z2770,Z4058⟩,⟨(R Z614 u108 108),Z1586,(R Z3155 u117 117),(R Z614 u108 108)⟩,⟨Z811,Z1957,Z3460,Z811⟩,⟨Z1129,Z2408,Z3776,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1216,(R Z2458 u64 64),Z3879⟩,⟨(R u65 Z441 65),(R u85 Z1487 85),(R u120 Z2893 120),Z4166⟩,⟨Z718,Z1654,(R Z3263 u123 123),Z718⟩,⟨Z936,(R u120 (R u100 Z2056 100) 120),Z3564,Z936⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1309 u25 25) u28 28),Z2591,(R (R Z3929 u42 42) u106 106)⟩,⟨(R Z507 u106 106),Z1521,(R u121 Z2973 121),(R Z507 u106 106)⟩,⟨Z764,Z1811,Z3321,Z764⟩,⟨(R Z1011 u28 28),(R u37 Z2278 37),Z3616,(R Z1011 u28 28)⟩⟩,⟨⟨(R u100 Z183 100),(R (R Z1362 u25 25) u28 28),(R u120 (R u100 Z2679 100) 120),(R (R Z3970 u42 42) u106 106)⟩,⟨Z554,Z1561,(R (R (R Z3078 u28 28) u58 58) u64 64),Z554⟩,⟨Z793,(R u37 Z1908 37),Z3399,Z793⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2365,Z3692,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z334,Z1429,(R u120 Z2792 120),Z4069⟩,⟨(R Z643 u5 5),Z1591,(R (R (R Z3180 u58 58) u61 61) u64 64),(R Z643 u5 5)⟩,⟨Z816,(R u37 Z1973 37),Z3503,Z816⟩,⟨(R u21 Z1140 21),Z2414,Z3816,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u120 Z1221 120),(R Z2482 u108 108),Z3895⟩,⟨Z455,Z1496,(R u120 Z2909 120),Z455⟩,⟨Z722,(R (R (R Z1734 u33 33) u36 36) u42 42),Z3296,Z722⟩,⟨Z969,(R u121 Z2109 121),Z3579,Z969⟩⟩,⟨⟨Z141,Z1325,Z2639,Z3937⟩,⟨Z515,Z1533,(R u121 Z2981 121),Z515⟩,⟨Z775,(R (R u100 Z1869 100) u108 108),Z3325,Z775⟩,⟨Z1018,(R u101 Z2313 101),Z3633,Z1018⟩⟩,⟨⟨(R Z270 u5 5),Z1384,(R u100 Z2683 100),Z3979⟩,⟨Z558,Z1576,(R (R Z3101 u108 108) u123 123),Z558⟩,⟨Z797,(R u37 Z1913 37),Z3425,Z797⟩,⟨(R u21 Z1085 21),(R Z2378 u106 106),Z3746,(R u21 Z1085 21)⟩⟩,⟨⟨Z375,Z1436,(R Z2804 u117 117),(R (R Z4115 u42 42) u106 106)⟩,⟨Z648,Z1597,Z3206,Z648⟩,⟨Z883,(R u101 Z1996 101),Z3515,Z883⟩,⟨(R u85 Z1166 85),Z2418,Z3830,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u120 Z1227 120),(R Z2487 u108 108),Z3903⟩,⟨(R Z484 u42 42),Z1510,(R u121 Z2932 121),(R Z484 u42 42)⟩,⟨Z745,Z1757,Z3303,Z745⟩,⟨Z982,(R (R Z2217 u108 108) u123 123),Z3603,Z982⟩⟩,⟨⟨Z172,Z1335,(R Z2645 u123 123),Z3946⟩,⟨Z538,Z1539,(R u59 (R u57 Z3003 57) 59),Z538⟩,⟨Z782,(R u37 Z1879 37),Z3333,Z782⟩,⟨Z1039,Z2329,Z3663,Z1039⟩⟩,⟨⟨Z288,(R Z1392 u123 123),(R u120 (R u100 Z2690 100) 120),Z4041⟩,⟨(R Z588 u28 28),Z1582,(R u121 Z3138 121),(R Z588 u28 28)⟩,⟨Z807,(R u101 Z1936 101),Z3436,Z807⟩,⟨(R u85 Z1107 85),Z2386,Z3756,(R u85 Z1107 85)⟩⟩,⟨⟨Z403,Z1445,(R u120 Z2838 120),(R (R Z4122 u42 42) u106 106)⟩,⟨Z681,Z1603,Z3211,Z681⟩,⟨Z920,(R u120 Z2047 120),Z3522,Z920⟩,⟨(R u85 Z1170 85),Z2425,Z3861,(R u85 Z1170 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1193,Z2435,Z3874⟩,⟨(R u1 Z411 1),(R u85 Z1475 85),Z2850,Z4140⟩,⟨Z692,(R (R Z1632 u28 28) u64 64),(R Z3259 u123 123),Z692⟩,⟨Z929,(R u120 Z2053 120),Z3546,Z929⟩⟩,⟨⟨(R u65 Z117 65),(R u121 Z1274 121),(R Z2567 u58 58),Z3917⟩,⟨Z497,Z1516,(R u121 Z2941 121),Z497⟩,⟨Z753,(R u100 Z1800 100),Z3317,Z753⟩,⟨Z992,Z2229,Z3613,Z992⟩⟩,⟨⟨(R u100 Z180 100),Z1340,Z2675,Z3960⟩,⟨Z548,Z1553,(R u59 (R u57 Z3014 57) 59),Z548⟩,⟨Z789,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3384,Z789⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2345,Z3689,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R Z323 u5 5),Z1424,Z2771,Z4063⟩,⟨(R Z615 u108 108),Z1587,Z3158,(R Z615 u108 108)⟩,⟨Z812,Z1958,Z3467,Z812⟩,⟨(R u21 Z1130 21),Z2411,Z3810,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u120 Z1217 120),(R Z2459 u64 64),Z3880⟩,⟨(R u65 Z443 65),(R u85 Z1488 85),(R u120 Z2906 120),Z4167⟩,⟨Z719,Z1656,(R u120 Z3292 120),Z719⟩,⟨Z941,(R u120 Z2057 120),Z3566,Z941⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1310 u25 25) u28 28) u58 58),Z2627,Z3930⟩,⟨(R Z510 u106 106),Z1525,(R u121 Z2974 121),(R Z510 u106 106)⟩,⟨Z767,(R (R u100 Z1865 100) u108 108),Z3322,Z767⟩,⟨(R Z1013 u28 28),(R u37 Z2291 37),Z3619,(R Z1013 u28 28)⟩⟩,⟨⟨(R u100 Z185 100),Z1372,(R u120 Z2680 120),Z3972⟩,⟨Z555,Z1562,Z3091,Z555⟩,⟨Z794,(R u37 Z1909 37),Z3412,Z794⟩,⟨(R u21 Z1077 21),Z2370,Z3694,(R u21 Z1077 21)⟩⟩,⟨⟨Z335,Z1430,(R u120 Z2793 120),Z4077⟩,⟨(R Z644 u5 5),Z1592,(R (R (R Z3181 u58 58) u61 61) u64 64),(R Z644 u5 5)⟩,⟨Z817,(R u101 Z1985 101),Z3506,Z817⟩,⟨Z1154,Z2415,Z3817,Z1154⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1222,(R Z2483 u108 108),Z3896⟩,⟨Z459,Z1500,(R u120 Z2910 120),Z459⟩,⟨Z723,(R u100 Z1750 100),(R u120 Z3298 120),Z723⟩,⟨Z970,(R (R Z2112 u97 97) u106 106),Z3598,Z970⟩⟩,⟨⟨Z149,Z1326,(R Z2641 u123 123),Z3939⟩,⟨Z517,Z1536,(R u59 (R u57 Z3000 57) 59),Z517⟩,⟨Z777,(R (R u100 Z1870 100) u108 108),Z3327,Z777⟩,⟨Z1020,(R u101 Z2316 101),Z3635,Z1020⟩⟩,⟨⟨(R Z272 u5 5),(R Z1389 u123 123),(R u120 Z2684 120),Z3980⟩,⟨Z560,Z1578,(R (R Z3102 u108 108) u123 123),Z560⟩,⟨Z804,(R u101 Z1932 101),Z3427,Z804⟩,⟨(R u85 Z1103 85),(R Z2381 u106 106),Z3747,(R u85 Z1103 85)⟩⟩,⟨⟨Z400,Z1438,Z2806,(R (R Z4116 u42 42) u106 106)⟩,⟨(R Z668 u69 69),Z1598,Z3207,(R Z668 u69 69)⟩,⟨Z896,Z2011,Z3517,Z896⟩,⟨(R u85 Z1167 85),Z2420,Z3854,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u120 Z1228 120),(R u121 Z2516 121),(R (R Z3907 u42 42) u106 106)⟩,⟨Z486,Z1512,(R u121 Z2933 121),Z486⟩,⟨Z746,(R (R Z1763 u97 97) u106 106),(R u120 Z3305 120),Z746⟩,⟨(R Z983 u81 81),(R (R Z2219 u108 108) u123 123),Z3606,(R Z983 u81 81)⟩⟩,⟨⟨Z173,Z1336,(R Z2646 u123 123),(R (R Z3950 u42 42) u106 106)⟩,⟨Z541,Z1543,(R u59 (R u57 Z3010 57) 59),Z541⟩,⟨Z783,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3339,Z783⟩,⟨Z1041,Z2332,Z3665,Z1041⟩⟩,⟨⟨Z293,(R Z1393 u123 123),(R u120 Z2691 120),Z4050⟩,⟨(R Z590 u28 28),Z1583,(R u121 Z3143 121),(R Z590 u28 28)⟩,⟨Z808,(R u101 Z1937 101),Z3439,Z808⟩,⟨(R u85 Z1108 85),Z2389,Z3759,(R u85 Z1108 85)⟩⟩,⟨⟨Z404,Z1447,(R u120 Z2839 120),(R (R Z4123 u42 42) u106 106)⟩,⟨Z688,Z1606,(R (R Z3235 u61 61) u64 64),Z688⟩,⟨Z921,(R u100 Z2048 100),Z3524,Z921⟩,⟨Z1180,Z2426,Z3863,Z1180⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1199,Z2437,Z3875⟩,⟨(R u1 Z417 1),(R u85 Z1482 85),(R Z2858 u117 117),Z4152⟩,⟨Z693,Z1642,(R Z3260 u123 123),Z693⟩,⟨(R Z930 u81 81),(R u120 (R u100 Z2054 100) 120),Z3547,(R Z930 u81 81)⟩⟩,⟨⟨(R u65 Z125 65),(R u121 Z1277 121),Z2588,Z3918⟩,⟨Z499,Z1519,(R u121 Z2942 121),Z499⟩,⟨Z760,(R u100 Z1801 100),Z3318,Z760⟩,⟨Z995,Z2230,Z3614,Z995⟩⟩,⟨⟨Z181,Z1341,(R u100 Z2676 100),Z3965⟩,⟨Z550,Z1556,(R u59 (R u57 Z3015 57) 59),Z550⟩,⟨Z790,(R u37 Z1906 37),Z3385,Z790⟩,⟨(R u85 Z1060 85),(R Z2354 u42 42),Z3690,(R u85 Z1060 85)⟩⟩,⟨⟨(R Z326 u5 5),Z1427,(R (R Z2777 u53 53) u56 56),Z4064⟩,⟨(R Z616 u108 108),Z1588,Z3178,(R Z616 u108 108)⟩,⟨Z814,(R u37 Z1960 37),Z3498,Z814⟩,⟨(R u21 Z1131 21),Z2412,Z3811,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u120 Z1218 120),(R Z2460 u64 64),Z3881⟩,⟨(R u65 Z447 65),(R u85 Z1490 85),(R u120 Z2907 120),(R u65 Z447 65)⟩,⟨Z720,Z1658,Z3294,Z720⟩,⟨(R Z962 u17 17),(R u121 Z2102 121),Z3570,(R Z962 u17 17)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1313 u25 25) u58 58),Z2630,Z3931⟩,⟨Z512,Z1527,(R u121 Z2976 121),Z512⟩,⟨Z773,(R u100 Z1867 100),Z3323,Z773⟩,⟨(R Z1014 u28 28),(R u101 Z2304 101),Z3620,(R Z1014 u28 28)⟩⟩,⟨⟨(R u100 Z186 100),Z1373,(R u100 Z2681 100),Z3974⟩,⟨Z556,Z1563,(R (R Z3099 u108 108) u123 123),Z556⟩,⟨Z795,(R u37 Z1910 37),Z3417,Z795⟩,⟨(R u21 Z1078 21),Z2375,Z3696,(R u21 Z1078 21)⟩⟩,⟨⟨(R Z352 u69 69),Z1434,(R u120 Z2794 120),Z4078⟩,⟨Z645,Z1595,(R (R Z3184 u58 58) u64 64),Z645⟩,⟨Z818,(R u101 Z1986 101),Z3509,Z818⟩,⟨(R u85 Z1156 85),Z2416,Z3818,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u120 Z1223 120),Z2485,Z3897⟩,⟨Z460,Z1503,(R u120 Z2911 120),Z460⟩,⟨Z724,(R u100 Z1751 100),(R u120 Z3299 120),Z724⟩,⟨Z971,Z2170,Z3599,Z971⟩⟩,⟨⟨Z155,Z1328,(R Z2642 u123 123),Z3940⟩,⟨Z518,Z1537,(R u59 (R u57 Z3001 57) 59),Z518⟩,⟨Z780,(R u37 Z1873 37),Z3328,Z780⟩,⟨Z1036,(R u101 Z2320 101),Z3641,Z1036⟩⟩,⟨⟨Z284,(R Z1390 u123 123),(R u100 Z2687 100),(R (R Z4023 u42 42) u106 106)⟩,⟨Z565,Z1579,(R (R Z3103 u108 108) u123 123),Z565⟩,⟨Z805,(R u101 Z1933 101),Z3432,Z805⟩,⟨(R u85 Z1104 85),Z2382,Z3750,(R u85 Z1104 85)⟩⟩,⟨⟨Z401,Z1440,(R (R Z2827 u53 53) u56 56),(R (R Z4117 u42 42) u106 106)⟩,⟨(R Z670 u69 69),Z1599,Z3208,(R Z670 u69 69)⟩,⟨Z898,(R (R Z2034 u36 36) u56 56),Z3519,Z898⟩,⟨(R u85 Z1168 85),Z2421,Z3859,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u121 Z1265 121),(R (R Z2562 u49 49) u58 58),Z3909⟩,⟨Z488,Z1513,(R u121 Z2934 121),Z488⟩,⟨Z747,(R u100 Z1796 100),(R u120 Z3307 120),Z747⟩,⟨(R Z985 u81 81),(R (R Z2220 u108 108) u123 123),Z3608,(R Z985 u81 81)⟩⟩,⟨⟨(R u100 Z174 100),Z1337,Z2656,Z3952⟩,⟨Z542,Z1544,(R u59 (R u57 Z3011 57) 59),Z542⟩,⟨Z784,(R u101 Z1889 101),Z3373,Z784⟩,⟨(R u21 Z1044 21),Z2333,Z3666,(R u21 Z1044 21)⟩⟩,⟨⟨(R Z298 u69 69),Z1421,(R u100 Z2693 100),(R (R Z4054 u42 42) u106 106)⟩,⟨(R Z591 u28 28),Z1584,(R u121 Z3144 121),(R Z591 u28 28)⟩,⟨Z809,(R u101 Z1938 101),Z3446,Z809⟩,⟨(R u85 Z1109 85),Z2391,Z3762,(R u85 Z1109 85)⟩⟩,⟨⟨Z405,(R u21 Z1449 21),(R u120 Z2840 120),Z4124⟩,⟨Z689,(R Z1627 u28 28),Z3247,Z689⟩,⟨Z923,(R u120 (R u100 Z2049 100) 120),Z3525,Z923⟩,⟨Z1182,Z2427,Z3864,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R Z1206 u56 56),Z2439,Z3876⟩,⟨(R u65 Z434 65),(R u85 Z1484 85),(R u120 Z2887 120),Z4153⟩,⟨Z705,Z1653,(R Z3262 u123 123),Z705⟩,⟨(R Z932 u81 81),(R u100 Z2055 100),Z3550,(R Z932 u81 81)⟩⟩,⟨⟨(R u65 Z126 65),Z1288,Z2589,Z3919⟩,⟨Z502,Z1520,(R (R u121 Z2945 121) u123 123),Z502⟩,⟨Z761,Z1808,Z3319,Z761⟩,⟨Z1001,Z2242,Z3615,Z1001⟩⟩,⟨⟨(R u100 Z182 100),Z1358,(R u120 Z2678 120),Z3966⟩,⟨Z551,Z1558,Z3052,Z551⟩,⟨Z791,(R u37 Z1907 37),Z3386,Z791⟩,⟨(R u85 Z1062 85),Z2359,Z3691,(R u85 Z1062 85)⟩⟩,⟨⟨Z331,Z1428,(R u120 Z2791 120),(R (R Z4068 u42 42) u106 106)⟩,⟨(R Z617 u108 108),Z1589,(R (R (R Z3179 u58 58) u61 61) u64 64),(R Z617 u108 108)⟩,⟨Z815,(R u37 Z1962 37),Z3500,Z815⟩,⟨(R u21 Z1132 21),Z2413,Z3813,(R u21 Z1132 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1220,(R Z2461 u64 64),Z3886⟩,⟨(R u65 Z450 65),(R u85 Z1493 85),(R u120 Z2908 120),(R u65 Z450 65)⟩,⟨Z721,Z1712,(R u120 Z3295 120),Z721⟩,⟨Z967,(R u121 Z2106 121),Z3572,Z967⟩⟩,⟨⟨Z139,(R (R Z1314 u28 28) u58 58),Z2636,Z3933⟩,⟨Z513,Z1532,(R u121 Z2979 121),Z513⟩,⟨Z774,(R (R u100 Z1868 100) u108 108),Z3324,Z774⟩,⟨(R Z1015 u28 28),(R u101 Z2311 101),Z3632,(R Z1015 u28 28)⟩⟩,⟨⟨(R u100 Z187 100),Z1375,Z2682,Z3978⟩,⟨Z557,Z1575,(R Z3100 u123 123),Z557⟩,⟨Z796,(R u37 Z1911 37),Z3424,Z796⟩,⟨(R u21 Z1080 21),(R Z2376 u106 106),Z3745,(R u21 Z1080 21)⟩⟩,⟨⟨Z374,Z1435,(R u120 Z2795 120),(R (R Z4114 u42 42) u106 106)⟩,⟨Z647,Z1596,Z3205,Z647⟩,⟨Z824,(R u101 Z1995 101),Z3512,Z824⟩,⟨(R u85 Z1157 85),Z2417,Z3823,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u120 Z1224 120),(R Z2486 u108 108),Z3902⟩,⟨Z470,Z1504,(R u121 Z2931 121),Z470⟩,⟨Z743,(R u100 Z1754 100),(R u120 Z3301 120),Z743⟩,⟨Z980,Z2214,Z3602,Z980⟩⟩,⟨⟨Z158,Z1329,(R Z2644 u123 123),Z3945⟩,⟨Z520,Z1538,(R u59 (R u57 Z3002 57) 59),Z520⟩,⟨Z781,(R u37 Z1875 37),Z3331,Z781⟩,⟨Z1038,Z2325,Z3661,Z1038⟩⟩,⟨⟨Z287,(R Z1391 u123 123),Z2688,(R (R Z4039 u42 42) u106 106)⟩,⟨Z567,Z1580,(R u121 Z3132 121),Z567⟩,⟨Z806,(R u101 Z1934 101),Z3433,Z806⟩,⟨(R u85 Z1106 85),Z2385,Z3752,(R u85 Z1106 85)⟩⟩,⟨⟨Z402,Z1441,(R u120 Z2837 120),(R (R Z4121 u42 42) u106 106)⟩,⟨Z671,Z1600,Z3210,Z671⟩,⟨Z899,Z2046,Z3521,Z899⟩,⟨(R u85 Z1169 85),Z2424,Z3860,(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u121 Z1268 121),(R (R Z2563 u49 49) u58 58),Z3915⟩,⟨Z491,Z1514,(R u121 Z2939 121),Z491⟩,⟨Z748,(R u100 Z1797 100),(R u120 Z3308 120),Z748⟩,⟨(R Z988 u81 81),(R (R Z2221 u108 108) u123 123),Z3609,(R Z988 u81 81)⟩⟩,⟨⟨(R u100 Z176 100),Z1338,Z2662,Z3958⟩,⟨Z544,Z1545,(R u59 (R u57 Z3012 57) 59),Z544⟩,⟨Z785,(R u101 Z1891 101),Z3380,Z785⟩,⟨(R u21 Z1046 21),Z2343,Z3668,(R u21 Z1046 21)⟩⟩,⟨⟨Z305,Z1422,Z2753,Z4056⟩,⟨Z612,Z1585,(R u121 Z3150 121),Z612⟩,⟨Z810,(R u101 Z1939 101),Z3458,Z810⟩,⟨(R u85 Z1111 85),Z2392,Z3763,(R u85 Z1111 85)⟩⟩,⟨⟨Z406,(R u21 Z1455 21),(R u120 Z2841 120),Z4132⟩,⟨Z690,(R (R Z1629 u28 28) u64 64),Z3257,Z690⟩,⟨Z926,(R u120 Z2051 120),Z3539,Z926⟩,⟨Z1187,Z2428,Z3866,Z1187⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
