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
private def s2728370 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3293515) (lf 286725) (lf 286725)) (lf 125906229502117) (lf 141300197744825) (lf 1071984270166999206)) (node (node (lf 17043571204103) (lf 138548129792016) (lf 17043571204103) (lf 17043571204103)) (lf 15906218149) (lf 1695939) (lf 9372026984762365821102)) (node (node (lf 47830433718279) (lf 1966115) (lf 47830433718279) (lf 47830433718279)) (lf 6936804533563976614036) (lf 14832804051) (lf 9445872513900345131228)) (node (node (lf 86441664369572614550765582) (lf 16644595832) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 68723570810925) (lf 9298167940976811344076) (lf 3227927))) (node (node (node (lf 9463472261) (lf 3293535) (lf 9463472261) (lf 9463472261)) (lf 100617059360903) (lf 1613893) (lf 136904835915977)) (node (node (lf 114910844559501) (lf 86871887822876) (lf 114910844559501) (lf 114910844559501)) (lf 11745419407) (lf 15906513101) (lf 2056419)) (node (node (lf 7895918115861830975622) (lf 139649252048936) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 828762948696850582) (lf 15101255881) (lf 1153061708313116862)) (node (node (lf 18144022437905) (lf 14363033686) (lf 18144022437905) (lf 18144022437905)) (lf 139101174472861) (lf 123710025162911) (lf 3162407))) (node (node (node (lf 13355835527) (lf 3482023) (lf 13355835527) (lf 13355835527)) (lf 101716705222823) (lf 113812943986823) (lf 1925347)) (node (node (lf 14161240211) (lf 10940039198) (lf 14161240211) (lf 14161240211)) (lf 97318524493969) (lf 13893165199) (lf 16443416757)) (node (node (lf 120407060603027) (lf 12214689846) (lf 120407060603027) (lf 120407060603027)) (lf 136901614280857) (lf 1117015867253129368) (lf 141304224555201)) (node (node (lf 88521357631633) (lf 136353804124246) (lf 88521357631633) (lf 88521357631633)) (lf 69823350956063) (lf 1585320401457250336) (lf 3244337))) (node (node (node (lf 110510650499205) (lf 3383707) (lf 110510650499205) (lf 110510650499205)) (lf 1433773) (lf 15638012101) (lf 8855504637150434525356)) (node (node (lf 99516071190661) (lf 12215148598) (lf 99516071190661) (lf 99516071190661)) (lf 8855301943827363070096) (lf 132506252353741) (lf 16980599003)) (node (node (lf 103914654638229) (lf 138551351017536) (lf 103914654638229) (lf 103914654638229)) (lf 16845889723) (lf 68725987057693) (lf 3326211)) (node (node (lf 1351843) (lf 138553901154406) (lf 1351843) (lf 1351843)) (lf 140200551866551) (lf 130307497681061) (lf 3277119)))) (node (node (node (node (lf 1335429) (lf 3244369) (lf 1335429) (lf 1335429)) (lf 8412526040113556504708) (lf 7121298999747529801888) (lf 1908841)) (node (node (lf 87420906365063) (lf 10939990040) (lf 87420906365063) (lf 87420906365063)) (lf 1433647) (lf 1925339) (lf 132507192107217)) (node (node (lf 100615985504407) (lf 16912449571) (lf 100615985504407) (lf 100615985504407)) (lf 9002857884217955877012) (lf 14832803989) (lf 9335178535360133824700)) (node (node (lf 87421577519247) (lf 17047249022) (lf 87421577519247) (lf 87421577519247)) (lf 95509714816837451367415836) (lf 53332690034775) (lf 3424537))) (node (node (node (lf 11074117765) (lf 3490145) (lf 11074117765) (lf 11074117765)) (lf 8486285992611741450374) (lf 112713432342661) (lf 132506789388489)) (node (node (lf 7674638256168252850316) (lf 100066027552796) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8781505959783715618958) (lf 15906611405) (lf 1859763)) (node (node (lf 1261025489527685128) (lf 123157382692916) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 101717107974313) (lf 15101239497) (lf 141304359002337)) (node (node (lf 53328528793617) (lf 1736811) (lf 53328528793617) (lf 53328528793617)) (lf 139100905906333) (lf 140202699612375) (lf 3408169))) (node (node (node (lf 7305658333200028598407) (lf 3424633) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 128105521160357) (lf 127008023109831) (lf 68726792429613)) (node (node (lf 29138736029715) (lf 13087522846) (lf 29138736029715) (lf 29138736029715)) (lf 132503030849681) (lf 1712209) (lf 991287)) (node (node (lf 51131384569883) (lf 138550679928886) (lf 51131384569883) (lf 51131384569883)) (lf 9150449853405433495704) (lf 14967087323) (lf 9482770506747171700928)) (node (node (lf 106113677910161) (lf 126458870415456) (lf 106113677910161) (lf 106113677910161)) (lf 96114251527134608588390430) (lf 141302345474257) (lf 3473717))) (node (node (node (lf 7379454317793767399558) (lf 86871082516496) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 1532067) (lf 647245) (lf 13503584176538450182222)) (node (node (lf 117110136348821) (lf 1597603) (lf 117110136348821) (lf 117110136348821)) (lf 12550856883) (lf 123709085524113) (lf 16846119099)) (node (node (lf 121508719730829) (lf 1736771) (lf 121508719730829) (lf 121508719730829)) (lf 1548349) (lf 139103053766869) (lf 3514795)) (node (node (lf 1351717) (lf 16643981419) (lf 1351717) (lf 1351717)) (lf 140200551833759) (lf 9003074085041039229092) (lf 3506497)))) (node (node (node (node (lf 1597575) (lf 3359063) (lf 1597575) (lf 1597575)) (lf 56628540153895) (lf 9445602264933327044768) (lf 66527500738601)) (node (node (lf 113811198713999) (lf 14228324376) (lf 113811198713999) (lf 113811198713999)) (lf 7449485359) (lf 6241787981) (lf 8892402629997261095088)) (node (node (lf 118209782161559) (lf 13423149096) (lf 118209782161559) (lf 118209782161559)) (lf 1396149973036613654) (lf 1540282755446259734) (lf 141304358985967)) (node (node (lf 8191075032088930599054) (lf 15302459492) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 103916399665309) (lf 69825498701911) (lf 3277083))) (node (node (node (lf 13221798021) (lf 3359079) (lf 13221798021) (lf 13221798021)) (lf 26940786663433) (lf 125908377247941) (lf 136905372803241)) (node (node (lf 1543675923) (lf 14228357148) (lf 1543675923) (lf 1543675923)) (lf 35737416622097) (lf 5436465223) (lf 16712114405)) (node (node (lf 6789122479188201341064) (lf 105565330604086) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115288719513) (lf 14295834777) (lf 141304358969537)) (node (node (lf 35736342732817) (lf 16913170556) (lf 35736342732817) (lf 35736342732817)) (lf 9298023808194401632412) (lf 140202699579551) (lf 3195179))) (node (node (node (lf 13745036271621) (lf 3187075) (lf 13745036271621) (lf 13745036271621)) (lf 8560118009301034123400) (lf 8486430125394151096454) (lf 132507057823949)) (node (node (lf 10182836931262867980292) (lf 123155906297886) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 106114751766673) (lf 132505178595529) (lf 843863)) (node (node (lf 51131384569869) (lf 13423345728) (lf 51131384569869) (lf 51131384569869)) (lf 4094124059) (lf 14698569883) (lf 3162371)) (node (node (lf 106113677893777) (lf 138553498501216) (lf 106113677893777) (lf 106113677893777)) (lf 140200686117051) (lf 15504023779) (lf 3522871))) (node (node (node (lf 86321394720901) (lf 9664225296) (lf 86321394720901) (lf 86321394720901)) (lf 4094042157) (lf 745551) (lf 140203907735759)) (node (node (lf 1237015) (lf 1736867) (lf 1237015) (lf 1237015)) (lf 169328817643556) (lf 8855378520966094717072) (lf 208915598770268)) (node (node (lf 8117414157133615939724) (lf 15033983072) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 68723570860085) (lf 139103322218709) (lf 3162383)) (node (node (lf 55528088969221) (lf 17046683755) (lf 55528088969221) (lf 55528088969221)) (lf 1581121) (lf 9003074085041038983332) (lf 3195205)))) (node (node (node (node (lf 1409359877) (lf 3277149) (lf 1409359877) (lf 1409359877)) (lf 127005338443943) (lf 1614019) (lf 128108608659625)) (node (node (lf 44532435656713) (lf 15771828248) (lf 44532435656713) (lf 44532435656713)) (lf 12819243183) (lf 7315497029) (lf 2056437)) (node (node (lf 100615985488007) (lf 125355600674856) (lf 100615985488007) (lf 100615985488007)) (lf 101717107859607) (lf 15101255893) (lf 140203773386943)) (node (node (lf 8191210140077751713934) (lf 1966280) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 106115557138589) (lf 105785658223678075989245982) (lf 3408159))) (node (node (node (lf 11208302727) (lf 3309933) (lf 11208302727) (lf 11208302727)) (lf 10920940888539839889416) (lf 7822338331541218279556) (lf 893035)) (node (node (lf 12013707411) (lf 16107405340) (lf 12013707411) (lf 12013707411)) (lf 35737416572945) (lf 14027448519) (lf 16980549845)) (node (node (lf 87421711769747) (lf 14228570166) (lf 87421711769747) (lf 87421711769747)) (lf 106115288703145) (lf 16711753881) (lf 141304224751841)) (node (node (lf 53328528744465) (lf 126458199326806) (lf 53328528744465) (lf 53328528744465)) (lf 35738356244511) (lf 53332690051153) (lf 3326251))) (node (node (node (lf 92918464454791) (lf 3441021) (lf 92918464454791) (lf 92918464454791)) (lf 385059) (lf 14027399367) (lf 132507057627309)) (node (node (lf 117110136283283) (lf 136350046027806) (lf 117110136283283) (lf 117110136283283)) (lf 132503030800529) (lf 132505178595473) (lf 25233924200)) (node (node (lf 85837127663781805736230924) (lf 12885778496) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 12685107355) (lf 68725987057755) (lf 3252619)) (node (node (lf 8265006124671624773784) (lf 138553766936676) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 106115691307167) (lf 1603340847951945796) (lf 3309885))) (node (node (node (lf 112710479093893) (lf 117657408552976) (lf 112710479093893) (lf 112710479093893)) (lf 12685025453) (lf 1695949) (lf 140203773452463)) (node (node (lf 17044108140551) (lf 15301640227) (lf 17044108140551) (lf 17044108140551)) (lf 103916265447589) (lf 14698602707) (lf 141304224768221)) (node (node (lf 86440483642843358226989070) (lf 1925187) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 68723839311925) (lf 139103053717709) (lf 3522833)) (node (node (lf 99517145063557) (lf 17047617662) (lf 99517145063557) (lf 99517145063557)) (lf 1441187618913386528) (lf 128108608413863) (lf 3162443))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3342667) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125906229436549) (lf 106115557171377) (lf 1044962122311188646)) (node (node (lf 9961593097067841052678) (lf 139647641436176) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 15906349229) (lf 1794255) (lf 9372022478413690945710)) (node (node (lf 47832447000599) (lf 1966243) (lf 47832447000599) (lf 47832447000599)) (lf 9002857885867424759972) (lf 14295916693) (lf 9445872513900345131196)) (node (node (lf 88521357615255) (lf 16912449603) (lf 88521357615255) (lf 88521357615255)) (lf 68723570810909) (lf 8265136760400524181660) (lf 3277079))) (node (node (node (lf 10000343173) (lf 3318163) (lf 10000343173) (lf 10000343173)) (lf 127005875364007) (lf 1459208065340948484) (lf 136904835915945)) (node (node (lf 6493974569610265067656) (lf 10469269532) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16040452263) (lf 14832738501) (lf 2056403)) (node (node (lf 1253401) (lf 13423247412) (lf 1253401) (lf 1253401)) (lf 855785096552431766) (lf 16711950551) (lf 1148555359906676926)) (node (node (lf 35736342749209) (lf 15034122336) (lf 35736342749209) (lf 35736342749209)) (lf 103915996946589) (lf 140202833862863) (lf 3211559))) (node (node (node (lf 11208417415) (lf 3252619) (lf 11208417415) (lf 11208417415)) (lf 101716168335497) (lf 127008023060679) (lf 2056427)) (node (node (lf 7748434236364146507923) (lf 100066161770526) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030849705) (lf 16040845519) (lf 1040505)) (node (node (lf 981886983818403986) (lf 15772074038) (lf 981886983818403986) (lf 981886983818403986)) (lf 136902151184553) (lf 1117015867118911640) (lf 141303956250849)) (node (node (lf 106113677910173) (lf 138552827412566) (lf 106113677910173) (lf 106113677910173)) (lf 69823216672815) (lf 1585320401323032608) (lf 3309873))) (node (node (node (lf 110511187435657) (lf 3539327) (lf 110511187435657) (lf 110511187435657)) (lf 1532077) (lf 13490495625) (lf 9298240007368015970476)) (node (node (lf 117110136316053) (lf 12885426211) (lf 117110136316053) (lf 117110136316053)) (lf 12282405043) (lf 123709085556881) (lf 16980598971)) (node (node (lf 121506840682645) (lf 139650862661696) (lf 121506840682645) (lf 121506840682645)) (lf 12550824091) (lf 12839492372788972978204) (lf 3350935)) (node (node (lf 1368227) (lf 139653412798566) (lf 1368227) (lf 1368227)) (lf 140200551866527) (lf 130307766132901) (lf 3350935)))) (node (node (node (node (lf 1597573) (lf 3260753) (lf 1597573) (lf 1597573)) (lf 1368103) (lf 9445602264933595545776) (lf 66527500755045)) (node (node (lf 96216999387271) (lf 100065759117336) (lf 96216999387271) (lf 96216999387271)) (lf 3288719399) (lf 1053962173398220994) (lf 141303419347177)) (node (node (lf 118208171548823) (lf 16912769148) (lf 118208171548823) (lf 118208171548823)) (lf 9002857885867424645268) (lf 9003002017000365523092) (lf 9445872510601273245884)) (node (node (lf 105014032031887) (lf 1736904) (lf 105014032031887) (lf 105014032031887)) (lf 106115557187765) (lf 69825498701915) (lf 3473689))) (node (node (node (lf 13221601413) (lf 3514795) (lf 13221601413) (lf 13221601413)) (lf 8486322024707295297670) (lf 125908377215173) (lf 132506789388457)) (node (node (lf 7674638256168252850312) (lf 105563585773596) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1450033) (lf 15906480269) (lf 1728691)) (node (node (lf 1261025489527668744) (lf 16107601972) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 101717107974297) (lf 16711950549) (lf 141304359002305)) (node (node (lf 53330676293663) (lf 1925332) (lf 53330676293663) (lf 53330676293663)) (lf 7084401006900703232156) (lf 140202699612319) (lf 3457321))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (lf 6789194545579406164104) (lf 127007486173319) (lf 13429720636300764741676)) (node (node (lf 15944596496389) (lf 13423067166) (lf 15944596496389) (lf 15944596496389)) (lf 106114751766697) (lf 53331750412305) (lf 1040487)) (node (node (lf 33537050976269) (lf 139650191573046) (lf 33537050976269) (lf 33537050976269)) (lf 9150449853405299277976) (lf 16846135515) (lf 9482770506747171569856)) (node (node (lf 123705863954577) (lf 15772418144) (lf 123705863954577) (lf 123705863954577)) (lf 96114251522628260181950494) (lf 17248821457) (lf 3506485))) (node (node (node (lf 7379454317793767399556) (lf 10939924496) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 1053944579064430754) (lf 630851) (lf 140203907735783)) (node (node (lf 117110136283269) (lf 1638435) (lf 117110136283269) (lf 117110136283269)) (lf 12282388627) (lf 132505178546321) (lf 9372081034554964132026)) (node (node (lf 6936696433977169445004) (lf 1736899) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 35738222026805) (lf 121510733455517) (lf 3547567)) (node (node (lf 29140078370853) (lf 16644923512) (lf 29140078370853) (lf 29140078370853)) (lf 140200551768223) (lf 8707908163813707907236) (lf 3522881)))) (node (node (node (node (lf 1335443) (lf 3408215) (lf 1335443) (lf 1335443)) (lf 88859811120685952352403462) (lf 9445602263833815416992) (lf 132506789404901)) (node (node (lf 96217938911367) (lf 117657945423896) (lf 96217938911367) (lf 96217938911367)) (lf 4228243495) (lf 7315529805) (lf 9445818464107209818288)) (node (node (lf 100615985488019) (lf 14228455464) (lf 100615985488019) (lf 100615985488019)) (lf 101717107957927) (lf 14967038151) (lf 141304358887615)) (node (node (lf 8191210140627843104918) (lf 15436677222) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100906021045) (lf 53332690001951) (lf 3490077))) (node (node (node (lf 7231862348606289805445) (lf 3178861) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 26940786647049) (lf 117111747289221) (lf 132506789159081)) (node (node (lf 1812111379) (lf 117658213859356) (lf 1812111379) (lf 1812111379)) (lf 35737416605737) (lf 6376005711) (lf 16712114389)) (node (node (lf 1269787) (lf 12214362166) (lf 1269787) (lf 1269787)) (lf 136902151184567) (lf 16711852185) (lf 141304358904033)) (node (node (lf 53328528777233) (lf 17047388286) (lf 53328528777233) (lf 53328528777233)) (lf 9298010295745849426076) (lf 140202699514015) (lf 3244331))) (node (node (node (lf 22541666164741) (lf 3219847) (lf 22541666164741) (lf 22541666164741)) (lf 8560118009301034107016) (lf 8486466154191170060422) (lf 132507057823917)) (node (node (lf 99516071190675) (lf 126454441230366) (lf 99516071190675) (lf 99516071190675)) (lf 132504104607917) (lf 114912858284177) (lf 843831)) (node (node (lf 85835946946058649289785356) (lf 14228652096) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 4228341787) (lf 16846119067) (lf 3187075)) (node (node (lf 123705863938193) (lf 139653010145376) (lf 123705863938193) (lf 123705863938193)) (lf 106115691372719) (lf 8634112179769926238370) (lf 3178813))) (node (node (node (lf 95118293082253) (lf 13087408144) (lf 95118293082253) (lf 95118293082253)) (lf 7315267629) (lf 876623) (lf 140203907735727)) (node (node (lf 17044108140563) (lf 14362001443) (lf 17044108140563) (lf 17044108140563)) (lf 169328817643540) (lf 14430150867) (lf 208915598770236)) (node (node (lf 8117414157133615890572) (lf 15301640259) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 68723570860061) (lf 123709890928797) (lf 3211535)) (node (node (lf 88255274378863047984037892) (lf 17047576702) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 11806208975238779502624) (lf 1892455) (lf 3227973)))) (node (node (node (node (lf 1409392645) (lf 3293533) (lf 1409392645) (lf 1409392645)) (lf 100616656707719) (lf 1630403) (lf 136905372803303)) (node (node (lf 44533509398537) (lf 16107372568) (lf 44533509398537) (lf 44533509398537)) (lf 11879702671) (lf 7315628109) (lf 2007267)) (node (node (lf 118208171532423) (lf 126455112319016) (lf 118208171532423) (lf 118208171532423)) (lf 105015642742935) (lf 14430150857) (lf 1153061709118554334)) (node (node (lf 1318945) (lf 16644636792) (lf 1318945) (lf 1318945)) (lf 139101174472885) (lf 140202833862875) (lf 3440927))) (node (node (node (lf 13355786375) (lf 3342701) (lf 13355786375) (lf 13355786375)) (lf 10920940892388331929608) (lf 8412634141899923931268) (lf 909419)) (node (node (lf 14161191059) (lf 136349911810076) (lf 14161191059) (lf 14161191059)) (lf 11215841098488869093392) (lf 14966989007) (lf 16980549813)) (node (node (lf 102815008792731) (lf 117659958689846) (lf 102815008792731) (lf 102815008792731)) (lf 106115288703129) (lf 1117015867253227720) (lf 141304224751809)) (node (node (lf 53330676293657) (lf 14362173526) (lf 53330676293657) (lf 53330676293657)) (lf 35738356211759) (lf 53332690051105) (lf 3440943))) (node (node (node (lf 110510650499207) (lf 3506557) (lf 110510650499207) (lf 110510650499207)) (lf 483375) (lf 15638012103) (lf 139104127590605)) (node (node (lf 86321931657349) (lf 138549069316126) (lf 86321931657349) (lf 86321931657349)) (lf 132504104607889) (lf 123709085556937) (lf 17249018041)) (node (node (lf 86322065875085) (lf 15772155968) (lf 86322065875085) (lf 86322065875085)) (lf 16845873339) (lf 53332555816989) (lf 3260675)) (node (node (lf 1335331) (lf 139653278580836) (lf 1335331) (lf 1335331)) (lf 140200686117039) (lf 1603340847951945764) (lf 3162431))) (node (node (node (lf 112711552966797) (lf 123154966773776) (lf 112711552966797) (lf 112711552966797)) (lf 15906250925) (lf 1679555) (lf 131407143362735)) (node (node (lf 30238650343447) (lf 15436374118) (lf 30238650343447) (lf 30238650343447)) (lf 103916265447573) (lf 14430134419) (lf 141304224768189)) (node (node (lf 86441664234464075638292494) (lf 1966147) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 35738221912093) (lf 121510330736797) (lf 3178773)) (node (node (lf 125906229469349) (lf 138555109113976) (lf 125906229469349) (lf 125906229469349)) (lf 106115691421857) (lf 127008828350631) (lf 3195211))))) (node (node (node (node (node (lf 1106053) (lf 3178833) (lf 1106053) (lf 1106053)) (lf 6641602578041397330052) (lf 106115557105825) (lf 1071984270166769830)) (node (node (lf 9961593105863934074886) (lf 85772107743256) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 15906218125) (lf 1925327) (lf 132507192107241)) (node (node (lf 84023517546408279781031942) (lf 16643981347) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 9002857885867424759956) (lf 117112149942421) (lf 9445872513900345000124)) (node (node (lf 105014166282391) (lf 16913031292) (lf 105014166282391) (lf 105014166282391)) (lf 68723570745373) (lf 9298167940976811278492) (lf 3375385))) (node (node (node (lf 11074084997) (lf 3375457) (lf 11074084997) (lf 11074084997)) (lf 127005875298439) (lf 117111747322053) (lf 128108608430249)) (node (node (lf 7674566190327676371080) (lf 10940022812) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16040583343) (lf 15906480325) (lf 2056371)) (node (node (lf 13745439023113) (lf 14228553780) (lf 13745439023113) (lf 13745439023113)) (lf 855784546461073558) (lf 16711868617) (lf 141304359002361)) (node (node (lf 53328528793625) (lf 15302557796) (lf 53328528793625) (lf 53328528793625)) (lf 139100905971885) (lf 123710025097375) (lf 3260711))) (node (node (node (lf 13355901063) (lf 3375481) (lf 13355901063) (lf 13355901063)) (lf 101716705222821) (lf 118210990497927) (lf 1941613)) (node (node (lf 1220629) (lf 105563719991326) (lf 1220629) (lf 1220629)) (lf 106114751783057) (lf 16040714383) (lf 991335)) (node (node (lf 981886983952621714) (lf 16107618358) (lf 981886983952621714) (lf 981886983952621714)) (lf 7084382990303170461848) (lf 6376104027) (lf 141303956250817)) (node (node (lf 123705863954589) (lf 139652339056726) (lf 123705863954589) (lf 123705863954589)) (lf 96114251527134608856891438) (lf 15101321437) (lf 3391797))) (node (node (node (lf 110512261177481) (lf 83572547584016) (lf 110512261177481) (lf 110512261177481)) (lf 1925293) (lf 14027399305) (lf 9298226494919463764140)) (node (node (lf 99516339626117) (lf 12886237248) (lf 99516339626117) (lf 99516339626117)) (lf 12550840499) (lf 132505178579089) (lf 17114816731)) (node (node (lf 121508719763613) (lf 1638467) (lf 121508719763613) (lf 121508719763613)) (lf 16845856923) (lf 123709890978005) (lf 3416479)) (node (node (lf 1466531) (lf 1966187) (lf 1466531) (lf 1466531)) (lf 105015642808479) (lf 130307497435301) (lf 3408193)))) (node (node (node (node (lf 1204359) (lf 3293521) (lf 1204359) (lf 1204359)) (lf 30239724216359) (lf 9445602264933595545760) (lf 57731273498665)) (node (node (lf 96217938927759) (lf 13087473688) (lf 96217938927759) (lf 96217938927759)) (lf 4228259887) (lf 1679437) (lf 9445818464107210014928)) (node (node (lf 100615582834823) (lf 17046683683) (lf 100615582834823) (lf 100615582834823)) (lf 1499191) (lf 1761367) (lf 2089087)) (node (node (lf 122606218076303) (lf 14362935382) (lf 122606218076303) (lf 122606218076303)) (lf 106115557187741) (lf 53332690034719) (lf 3490073))) (node (node (node (lf 11074183301) (lf 3539297) (lf 11074183301) (lf 11074183301)) (lf 1384489) (lf 117111478853765) (lf 128108474212521)) (node (node (lf 7674638256168252833928) (lf 13087506460) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416622121) (lf 8707854109071898083468) (lf 1126034062429536434)) (node (node (lf 10268893333) (lf 136351522422836) (lf 10268893333) (lf 10268893333)) (lf 136901614297269) (lf 15101239449) (lf 141304358969585)) (node (node (lf 35736342732825) (lf 1966292) (lf 35736342732825) (lf 35736342732825)) (lf 9298023808194401697964) (lf 140202699579599) (lf 3522857))) (node (node (node (lf 13745036271623) (lf 3506553) (lf 13745036271623) (lf 13745036271623)) (lf 8560118009301034123428) (lf 127008023044231) (lf 13429788191944845393964)) (node (node (lf 29139004497941) (lf 14228373534) (lf 29139004497941) (lf 29139004497941)) (lf 97318390276241) (lf 53331750395921) (lf 1040471)) (node (node (lf 51129237020685) (lf 12885450816) (lf 51129237020685) (lf 51129237020685)) (lf 1531963) (lf 14832853147) (lf 9482770504547611443392)) (node (node (lf 88521223381137) (lf 16107962464) (lf 88521223381137) (lf 88521223381137)) (lf 106115691405495) (lf 15101206689) (lf 3522869))) (node (node (node (lf 9887797121270329483268) (lf 100065222246416) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1417261) (lf 745549) (lf 132507192058063)) (node (node (lf 6641530511650192507012) (lf 1638563) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1482805) (lf 132506252353681) (lf 2072701)) (node (node (lf 8117288054694580748428) (lf 14362001475) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 35738222026781) (lf 139103053766813) (lf 3195149)) (node (node (lf 55528357437477) (lf 16912449643) (lf 55528357437477) (lf 55528357437477)) (lf 7084410014100092207262) (lf 9003056068993060733092) (lf 3547567)))) (node (node (node (node (lf 1597587) (lf 3539287) (lf 1597587) (lf 1597587)) (lf 100617059377319) (lf 565315) (lf 136904835916005)) (node (node (lf 113811198828687) (lf 123155503644696) (lf 113811198828687) (lf 113811198828687)) (lf 91277957943850287122137102) (lf 5436448781) (lf 9445818464106941382832)) (node (node (lf 118208171532435) (lf 117659019165736) (lf 118208171532435) (lf 118208171532435)) (lf 105015777091751) (lf 14430036119) (lf 141304358756543)) (node (node (lf 8191210140627843104910) (lf 1638507) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 139100906021021) (lf 53332689936415) (lf 3522845))) (node (node (node (lf 2617434119) (lf 3195245) (lf 2617434119) (lf 2617434119)) (lf 10920688686960707141640) (lf 125907840311429) (lf 9150666052579047833768)) (node (node (lf 1812127763) (lf 123155772080156) (lf 1812127763) (lf 1812127763)) (lf 26941055115281) (lf 5436465167) (lf 16712114357)) (node (node (lf 10404369013426366930962) (lf 13087719478) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 136901614297257) (lf 16711950537) (lf 141304358904001)) (node (node (lf 53330676293661) (lf 123159664394326) (lf 53330676293661) (lf 53330676293661)) (lf 9298023808193998979228) (lf 8265145767599913156766) (lf 3260715))) (node (node (node (lf 22541666230281) (lf 3391869) (lf 22541666230281) (lf 22541666230281)) (lf 385069) (lf 8486466157489704943750) (lf 139104396091597)) (node (node (lf 99516339626131) (lf 10604077086) (lf 99516339626131) (lf 99516339626131)) (lf 132503030833297) (lf 132506252353743) (lf 712759)) (node (node (lf 85837127537679366701088780) (lf 117660629778496) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 12819341499) (lf 9224371956933029675162) (lf 3195139)) (node (node (lf 106113677861009) (lf 126459138850916) (lf 106113677861009) (lf 106113677861009)) (lf 106115691372703) (lf 1876069) (lf 3195197))) (node (node (node (lf 112710479126669) (lf 13422952464) (lf 112710479126669) (lf 112710479126669)) (lf 7315365933) (lf 745539) (lf 132507191861423)) (node (node (lf 30238247673875) (lf 14362632278) (lf 30238247673875) (lf 30238247673875)) (lf 169328347742228) (lf 14698586323) (lf 208915598639164)) (node (node (lf 1302559) (lf 15435874371) (lf 1302559) (lf 1302559)) (lf 35738221977645) (lf 123709890863261) (lf 3244303)) (node (node (lf 99517413531813) (lf 16644964472) (lf 99517413531813) (lf 99517413531813)) (lf 1441187619047702560) (lf 13208364209916567142438) (lf 3293509)))) (node (node (node (node (lf 2483200005) (lf 3162463) (lf 2483200005) (lf 2483200005)) (lf 127005875314855) (lf 1728707) (lf 132506789404873)) (node (node (lf 82208726765350394861289480) (lf 136349643374616) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 16040468655) (lf 14027432133) (lf 2007251)) (node (node (lf 118209782210711) (lf 16107503656) (lf 118209782210711) (lf 118209782210711)) (lf 855785096552530086) (lf 16711868629) (lf 1153061709118554302)) (node (node (lf 35736342749213) (lf 16913072252) (lf 35736342749213) (lf 35736342749213)) (lf 106115557073053) (lf 123710025195679) (lf 3522847))) (node (node (node (lf 10134610055) (lf 3162479) (lf 10134610055) (lf 10134610055)) (lf 10920940892388331913224) (lf 1630279) (lf 1941739)) (node (node (lf 10403111059) (lf 138548935098396) (lf 10403111059) (lf 10403111059)) (lf 11215908654132681342992) (lf 14966972615) (lf 16443547861)) (node (node (lf 120407194837147) (lf 123157516910646) (lf 120407194837147) (lf 120407194837147)) (lf 136902151184565) (lf 1008923978503880856) (lf 141304224686305)) (node (node (lf 53330676293649) (lf 15772336214) (lf 53330676293649) (lf 53330676293649)) (lf 35738356146207) (lf 1585320401457348688) (lf 3178801))) (node (node (node (lf 110512261111943) (lf 3539325) (lf 110512261111943) (lf 110512261111943)) (lf 876591) (lf 13490512009) (lf 139104127590573)) (node (node (lf 99516339658901) (lf 139648580960286) (lf 99516339658901) (lf 99516339658901)) (lf 8855301943827497320616) (lf 132505178579145) (lf 1153058410180968632)) (node (node (lf 103914386186381) (lf 16107700288) (lf 103914386186381) (lf 103914386186381)) (lf 12819325107) (lf 68725987057741) (lf 3285391)) (node (node (lf 303139) (lf 16108011622) (lf 303139) (lf 303139)) (lf 140200686117023) (lf 1603338648727093284) (lf 3211583))) (node (node (node (lf 918828891648401540) (lf 16107307024) (lf 918828891648401540) (lf 918828891648401540)) (lf 12684992677) (lf 1794253) (lf 140203773255855)) (node (node (lf 47830836387863) (lf 1925155) (lf 47830836387863) (lf 47830836387863)) (lf 101716973625493) (lf 14698569875) (lf 139105067180221)) (node (node (lf 86441664369572614550798358) (lf 1966275) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 68723839311917) (lf 139103053717661) (lf 3277077)) (node (node (lf 125905424130181) (lf 139654620758136) (lf 125905424130181) (lf 125905424130181)) (lf 106115691389105) (lf 131407143297191) (lf 3244363))))) (node (node (node (node (node (lf 1204357) (lf 3211601) (lf 1204357) (lf 1204357)) (lf 8412490009117514285188) (lf 106115288670369) (lf 1071983720075411622)) (node (node (lf 9961593105864873598982) (lf 86871619387416) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 8707709976289488437388) (lf 1794243) (lf 141303419363565)) (node (node (lf 100615582834835) (lf 16644333688) (lf 100615582834835) (lf 100615582834835)) (lf 9002839869819446395028) (lf 14832804037) (lf 9445872513899808129212)) (node (node (lf 122606352326807) (lf 17046683715) (lf 122606352326807) (lf 122606352326807)) (lf 95507501207548606221221916) (lf 1826911) (lf 3408153))) (node (node (node (lf 13221568645) (lf 3408225) (lf 13221568645) (lf 13221568645)) (lf 6715398561535624495238) (lf 125907840344261) (lf 136905372803301)) (node (node (lf 7674638247921714299016) (lf 98966515908636) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16040452239) (lf 13758931085) (lf 1859795)) (node (node (lf 1261025489527685140) (lf 117659824472116) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 106115288719541) (lf 14430052505) (lf 141304359002353)) (node (node (lf 35736342749201) (lf 15436775526) (lf 35736342749201) (lf 35736342749201)) (lf 139100905971869) (lf 140202833862815) (lf 3326247))) (node (node (node (lf 13356032135) (lf 3408249) (lf 13356032135) (lf 13356032135)) (lf 101716168319113) (lf 127007083520135) (lf 68726792429645)) (node (node (lf 15944596496403) (lf 10603749406) (lf 15944596496403) (lf 15944596496403)) (lf 132504104607919) (lf 8781650092566125265038) (lf 991319)) (node (node (lf 1286173) (lf 136351656640566) (lf 1286173) (lf 1286173)) (lf 9150418326558640242840) (lf 6376087579) (lf 141303419248833)) (node (node (lf 88521357598865) (lf 125359358771296) (lf 88521357598865) (lf 88521357598865)) (lf 96114251527134608856891422) (lf 17248821469) (lf 3424565))) (node (node (node (lf 7379454317793297612932) (lf 85771570872336) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1532079) (lf 8560226109437932765320) (lf 1957999)) (node (node (lf 117108525670533) (lf 1335363) (lf 117108525670533) (lf 117108525670533)) (lf 12148170899) (lf 132506252353737) (lf 17114816699)) (node (node (lf 103914386137229) (lf 1638595) (lf 103914386137229) (lf 103914386137229)) (lf 9224227824150620029082) (lf 123709890977949) (lf 3482023)) (node (node (lf 1859747) (lf 1966315) (lf 1859747) (lf 1859747)) (lf 140200551833775) (lf 9003074085041039229124) (lf 3440961)))) (node (node (node (node (lf 1335431) (lf 3342673) (lf 1335431) (lf 1335431)) (lf 30239321546759) (lf 9445602264933595480224) (lf 66527500754985)) (node (node (lf 113810124972175) (lf 13423018008) (lf 113810124972175) (lf 113810124972175)) (lf 3288719375) (lf 5436448837) (lf 9445818464107210014896)) (node (node (lf 118207768879239) (lf 17046986878) (lf 118207768879239) (lf 118207768879239)) (lf 34638307581975) (lf 6376054807) (lf 1720444884026638398)) (node (node (lf 105014031999119) (lf 15034024032) (lf 105014031999119) (lf 105014031999119)) (lf 139101174472891) (lf 53332690001999) (lf 3522841))) (node (node (node (lf 13221666949) (lf 3391845) (lf 13221666949) (lf 13221666949)) (lf 22542605918217) (lf 125907571875973) (lf 136905372803273)) (node (node (lf 1204243) (lf 13423050780) (lf 1204243) (lf 1204243)) (lf 26941189333009) (lf 1695823) (lf 16980582645)) (node (node (lf 10805780631) (lf 139650057355316) (lf 10805780631) (lf 10805780631)) (lf 106115288719529) (lf 16711852233) (lf 141304358969569)) (node (node (lf 53328528777241) (lf 16644735096) (lf 53328528777241) (lf 53328528777241)) (lf 9298023808194401697948) (lf 122609976598687) (lf 3162411))) (node (node (node (lf 22541666164743) (lf 3539321) (lf 22541666164743) (lf 22541666164743)) (lf 8560118005452542083208) (lf 7896134315035445444742) (lf 139104396091621)) (node (node (lf 29138736029701) (lf 117658348077086) (lf 29138736029701) (lf 29138736029701)) (lf 132503030833321) (lf 1513254010252525584) (lf 1040439)) (node (node (lf 51131384569877) (lf 13087801408) (lf 51131384569877) (lf 51131384569877)) (lf 4228358203) (lf 14967070931) (lf 9482761497348356702400)) (node (node (lf 106113677893785) (lf 136354475212896) (lf 106113677893785) (lf 106113677893785)) (lf 106115691405471) (lf 9445746397716005126304) (lf 3424567))) (node (node (node (lf 9887797121271134789636) (lf 105562780467216) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 3288703013) (lf 876621) (lf 132507192058031)) (node (node (lf 7822122132367603810436) (lf 1736739) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1387141674136010772) (lf 8265082710607389065360) (lf 68726792364093)) (node (node (lf 8117414157133615939732) (lf 14362894422) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723839311931) (lf 123709890928845) (lf 3326221)) (node (node (lf 55528894308389) (lf 16913358972) (lf 55528894308389) (lf 55528894308389)) (lf 9371810785588751483038) (lf 9003074083391570215076) (lf 3178821)))) (node (node (node (node (lf 873787397950718084) (lf 3244381) (lf 873787397950718084) (lf 873787397950718084)) (lf 96218610196615) (lf 581699) (lf 128108608659657)) (node (node (lf 927837191354310790) (lf 126454038577176) (lf 927837191354310790) (lf 927837191354310790)) (lf 11879702695) (lf 6241755205) (lf 9445818463007429755056)) (node (node (lf 118209782145171) (lf 123156577386536) (lf 118209782145171) (lf 118209782145171)) (lf 105015777091735) (lf 999917328870719638) (lf 140204578824383)) (node (node (lf 8191210140627843072142) (lf 1925320) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 106115557138605) (lf 69825498701855) (lf 3359007))) (node (node (node (lf 10134560903) (lf 3244397) (lf 10134560903) (lf 10134560903)) (lf 10920940892388331929636) (lf 125908377182341) (lf 9150666052578913616040)) (node (node (lf 10134659219) (lf 10469859356) (lf 10134659219) (lf 10134659219)) (lf 35737416605713) (lf 6375989263) (lf 16980549861)) (node (node (lf 10404369013426501148690) (lf 13423263798) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 136901614297241) (lf 15101141145) (lf 141304224751857)) (node (node (lf 35736342700049) (lf 125358687682646) (lf 35736342700049) (lf 35736342700049)) (lf 1564735) (lf 1843297) (lf 3309867))) (node (node (node (lf 84122371432583) (lf 3416479) (lf 84122371432583) (lf 84122371432583)) (lf 483373) (lf 13490512069) (lf 139104396091565)) (node (node (lf 117108525670547) (lf 16107421726) (lf 117108525670547) (lf 117108525670547)) (lf 132504104607913) (lf 123709085573265) (lf 2039929)) (node (node (lf 85837127663781805736280084) (lf 123158187999296) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12685107379) (lf 1810525) (lf 3227907)) (node (node (lf 8264866511433774596240) (lf 136354743648356) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 140200686117047) (lf 59930430971941) (lf 3277117))) (node (node (node (lf 95118293049477) (lf 14228258832) (lf 95118293049477) (lf 95118293049477)) (lf 11879686309) (lf 12175328519692063703106) (lf 140203773452495)) (node (node (lf 47830433718291) (lf 15033720928) (lf 47830433718291) (lf 47830433718291)) (lf 1387141674136010772) (lf 14295916691) (lf 1711436585126035516)) (node (node (lf 52231030431767) (lf 15436636262) (lf 52231030431767) (lf 52231030431767)) (lf 35738221977629) (lf 139103322218653) (lf 3260687)) (node (node (lf 125905692598437) (lf 16913399932) (lf 125905692598437) (lf 125905692598437)) (lf 1441187619047604256) (lf 131407277777063) (lf 3342661)))) (node (node (node (node (lf 4630683653) (lf 3211615) (lf 4630683653) (lf 4630683653)) (lf 127004935774343) (lf 1859779) (lf 132506789404841)) (node (node (lf 82209907356971112272592904) (lf 139648178307096) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 12819226791) (lf 14832771277) (lf 2007219)) (node (node (lf 118209782145159) (lf 136350717116456) (lf 118209782145159) (lf 118209782145159)) (lf 855785096552530070) (lf 14430150809) (lf 1153061709118423230)) (node (node (lf 53328528793629) (lf 17047289982) (lf 53328528793629) (lf 53328528793629)) (lf 139101174472877) (lf 140202833862871) (lf 3227941))) (node (node (node (lf 11208351879) (lf 3285391) (lf 11208351879) (lf 11208351879)) (lf 101716168335525) (lf 127007486189767) (lf 1958123)) (node (node (lf 14161207443) (lf 139648446742556) (lf 14161207443) (lf 14161207443)) (lf 106114751783081) (lf 16040714439) (lf 16443547829)) (node (node (lf 102814874558611) (lf 126456051843126) (lf 102814874558611) (lf 102814874558611)) (lf 136901614280873) (lf 1117010369560772760) (lf 141304224686273)) (node (node (lf 88521357631641) (lf 16107880534) (lf 88521357631641) (lf 88521357631641)) (lf 69823350956079) (lf 1585320401457348640) (lf 3211569))) (node (node (node (lf 84122371432581) (lf 3359103) (lf 84122371432581) (lf 84122371432581)) (lf 10994736881380318609442) (lf 14027399365) (lf 9298240007368016167084)) (node (node (lf 117108525703317) (lf 12080930868) (lf 117108525703317) (lf 117108525703317)) (lf 8855301943827497287824) (lf 114912724066449) (lf 17114833147)) (node (node (lf 121506572230797) (lf 136352327729216) (lf 121506572230797) (lf 121506572230797)) (lf 12819325083) (lf 53332555702301) (lf 3293443)) (node (node (lf 319523) (lf 136354877866086) (lf 319523) (lf 319523)) (lf 105015911309471) (lf 13134568226422339960868) (lf 3244351))) (node (node (node (lf 1171471) (lf 136349106503696) (lf 1171471) (lf 1171471)) (lf 11611185293) (lf 1925325) (lf 8855513644349823500462)) (node (node (lf 30238247673863) (lf 1925283) (lf 30238247673863) (lf 30238247673863)) (lf 134702591025317) (lf 8043744303020015894674) (lf 141304224653533)) (node (node (lf 86441664369572614550798350) (lf 16643981379) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 68723839311901) (lf 139103053652125) (lf 3211543)) (node (node (lf 99517413499013) (lf 139654889193596) (lf 99517413499013) (lf 99517413499013)) (lf 106115691389089) (lf 1071984270166999238) (lf 3260747))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xddc384857d1175 0x1a7c1854a0186d2 0x7fc1d183018602 0xb8c18f430b81ca) (w 0x3940fc83009407 0x9f413f816a940b 0xf441ed826a940f 0x20be42b882e87a3)) (q (w 0x1c1a03ec4a700f9 0x1442383c70b0d32 0xcec182470b8b26 0x282643088108677) (w 0x209c505c85710a9 0x16fc507c6f1141b 0x284e323855d1423 0x17ae2f5869b0be1))) (q (q (w 0x1c6a2f8c6a90c01 0xd640a24a158d46 0x1c0250bc16d02e6 0x5aa50cc6b90dbe) (w 0xbca50dc13901aa 0x3f43854a1d819a 0x1e9641f87a48e17 0xf3e1e783d904d5)) (q (w 0xf66491852f1249 0x14bc4a94a1f925a 0x288e4af8a2192a2 0x14e629985391315) (w 0x14e44cd8531135d 0x223c2978890944b 0x28a6512889d144f 0x28ae36f872b0e09)))) (q (q (q (w 0x2582516c8570fc9 0x258a517c7310e4a 0x28be51789ff0e76 0x1c12518c8530ff5) (w 0x1aec5154a338dbe 0x21844124a358736 0x217e2e0885f104b 0x28de4c785311345)) (q (w 0x14de29b852d1315 0x212c3e34a37946e 0x12622280488f8f 0x27ec4fe872b12bd) (w 0x19ac38e4445945e 0x235c36f83d7145f 0x230c46988db11ba 0x28e61f4832291a7))) (q (q (w 0x204251dc3e9063d 0x110c3014811904a 0x20a64158828904b 0xfcc51eca2d0f89) (w 0x1b7c38142ef85de 0x1d763ae877687e7 0x22c23bbc60b138d 0x9aa453c8a701c6)) (q (w 0xf444d94a3f8596 0x1c1a520c8f11356 0x1da43c94a438c9e 0x1abc35c89ae8ed3) (w 0x1aec35c89248f27 0x1edc4118800948b 0x9aa523c25f08ee 0x292e31f8a498ce6))))) (q (q (q (q (w 0x293606c82e70609 0xc02527c2d70815 0xda43824a5183ea 0x294e0aa81530aae) (w 0x1ee612f87630f71 0x29561d386bb0e09 0xf841f3865704d5 0x296636689fc94af)) (q (w 0x1e0252dc3b707ed 0x37c49247819086 0x229e45380df81ba 0x1f1252ec27704d5) (w 0x260400b4a5f90ae 0x19543834981920e 0x20ac3e5457f8afe 0x15f436f8a5494c3))) (q (q (w 0x299610e860494c7 0xc8a533c3a70609 0xf841354a69842a 0x29b651e83f894d7) (w 0x94a537c7250db9 0x78c1274a7185ae 0x212c4244a7383c2 0x20c253ac7e71093)) (q (w 0x1aac190483190c2 0x1ede3db825e94ef 0x155253cc69f0e01 0x5a0a0c4fd0282) (w 0x562464c8c11192 0xc8447041598ac2 0x1a3a53dc1e303ca 0x29f631982530502)))) (q (q (q (w 0x299e17186bb14cd 0x29fe31982d704a1 0x2a06224843f1319 0x2162541c6cf133d) (w 0x1bd417987c78f8e 0x216606685610706 0x1bd2542c7371331 0x1acc4d04a878ac2)) (q (w 0x2a2e359898a9513 0x26ca516ca2d10a9 0xae443b4a8d8d9e 0x1d943e282f0951f) (w 0xfd4549c7e51523 0x2a5e21585ec952b 0x221a54cc6e90d59 0x7a411b4a9b8356))) (q (q (w 0x2a7e36f871a953b 0x1d5a3e7c84b0f9d 0xa043314aa19086 0x9aa551c5e70bda) (w 0x1ff2552c393074a 0x2a8623b80031542 0x1bd22deca0f0b79 0x1bd2507c76510aa)) (q (w 0x2aa62e18aa7941a 0xc1a42ac8550de5 0x14bc4474aab85c6 0x196e32d85e6955b) (w 0x2abe1ca83a904d5 0x30a3b0c7630ec1 0x9f4135476385ce 0x280c183830507be)))))) (q (q (q (q (q (w 0xba43564ab185c6 0x2ad606a8a669567 0x9aa55bc1ef046d 0x3945334ab985d2) (w 0x283650685c29577 0xfd255ec3cd0819 0x122a51ec2f3147a 0x1a5434784b90cb2)) (q (w 0x19643464abf8836 0x2a9e55385be9583 0x2b0e34a827b0d19 0xfb2562c8110b7d) (w 0x144c38d4ac78686 0x1c82564c6dd0d32 0x1b544a24acb8a26 0x26b4332868e959b))) (q (q (w 0xd7435686b30d62 0xd0c12083ed04c6 0x2b0c332435d853e 0x1ac422c89ad0d1a) (w 0x153c1ae86dd0d66 0x16d4227847d0912 0x89c20d871b097a 0xd7602381e3053e)) (q (w 0x1a643738ac70db9 0x78c14f822706ba 0x2afc566435d808e 0x1b9413586dd0482) (w 0x78c11386430d32 0x1a544d6454f808e 0x9aa563c52f08b2 0x2b042454acf957e)))) (q (q (q (w 0x11644d589ad04d6 0x2b1c12086dd0d66 0x1c6c25e85ab089e 0x89c1ae83e30a9e) (w 0x78c2db841b053e 0xd7628686ed008e 0x153e14b8241044d 0x1a6422786dd158e)) (q (w 0xd74390871d097a 0x143402381e30836 0x116434689ac86bb 0x9ac563827b0a5e) (w 0x12f432186e7089e 0x2b0620d87210e3a 0x26b413584591585 0x1b7435989ab0a7a))) (q (q (w 0x88c560831507c2 0x78c2db850d06ba 0x17ec2fe85f9008e 0x1b745648a8886bb) (w 0x1b9c1208ace9513 0x26b438d82270dca 0x144c14f83151356 0x11c0f18acb0a3a)) (q (w 0x2b3e373826a9583 0x1a54561871b052e 0x14bc22784b9097a 0x2b044d089bd137e) (w 0x78c20d835d1512 0xd762fe85f9008e 0xfe4516ca2d0de5 0x2632560c3791513))))) (q (q (q (q (w 0x27e2568c9a10a5e 0x113c25c86950d9a 0xccc1138297158e 0x2b4e02381e30836) (w 0x12e434a86cf1289 0x2b5620d8ac7089e 0x11c0f18227052e 0xaac3228a8895af)) (q (w 0x10fc4cc86950d1a 0x2a262fe85f90972 0x1f94322876510a9 0xaac4d683f90d1a) (w 0x113c22c8ac70a5e 0x1b5c50f83791512 0x17f42fc80470836 0x2b5c1968a210376))) (q (q (w 0x17e42fe8ad115a6 0x2886297899e90ab 0x215642a8a899366 0x12e434a8ad513f1) (w 0x106c569cac7089e 0x11c42a821d0482 0x24e242ac5f90bfa 0x1e3a56ac21d0d9e)) (q (w 0x14744c5478f8ed6 0x215456cc44315af 0x262a42ac35d144e 0x262a56dc68d08b2) (w 0x2b041558add958e 0x6ec4d68adb0c8a 0x21da560c5fd0bf2 0x8d44d6805505b6)))) (q (q (q (w 0x4a256dc2ab03de 0x6e402a831f01e2 0xb6c1358877079a 0x1e2c4d689ab05a6) (w 0x89c56d87ab0ece 0x11c10581e3052e 0x17f456a8add1226 0x269456089530d3e)) (q (w 0x1acc35a89250d62 0x1acc4d985f90dba 0x289c2fc88550dba 0x1d5c001435d86ba) (w 0xa5c20547578eb2 0x12843324759853e 0x64a3b3c68f0d2a 0x15409448558276))) (q (q (w 0x2a6627c8a989583 0x1eb256ac2e30605 0x1dac3e847ad8ed6 0x2b6e10c826a8fa3) (w 0x2b523b5c76b0f99 0xcb455547cd8402 0x1ece3d9825e9557 0x9aa3fec7fd08ed)) (q (w 0x1b3c49b4add8716 0xe8c1c8826a95bf 0x1c9439689f68723 0x27fc39b89f895c3) (w 0x1b8c5594ae195c2 0xa5c120826b044e 0x2b8e0f186951586 0x1b942d5813d0aa9))))))) (q (q (q (q (q (q (w 0x1f1442b878695cb 0x2b9e41787a890af 0x19a574c02d0609 0x9f41824aeb804a) (w 0x1cec1a186dc95db 0x1cc1434aef8d5e 0x2bc61968ad4850f 0x17a2579c32d1405)) (q (w 0x6bc4554af58cba 0x1d4400148ab8376 0x21043d547518ea6 0x1eae0d785be8ea7) (w 0x2b3a420c0f10a21 0x16ac3914acf8c86 0x3fc0944af78dca 0x1f9c425878895f3))) (q (q (w 0x1f9e17483668f13 0x153a425c6df0e39 0x14bc227454f83c6 0x2b6420d89a115f7) (w 0x2b4a56cc0471502 0x88c4258ad90a1a 0x11c20d829f052e 0xeaa569c5f90bfa)) (q (w 0x1c0455783590506 0x2b6635685010e0a 0x113c25c86951331 0x11c286841b158e) (w 0x22e257ec5fd0bf2 0x3341774aff819a 0x264445783c103de 0x2abc50f899f1196)))) (q (q (q (w 0x2b64382819906d2 0x2b8c32786a30a02 0xc4c18c89990d1a 0x78c11383151096) (w 0x24820ccc1bb0556 0x12e425e81990d9a 0x14f422784850982 0x212c28685b70836)) (q (w 0x11c0f18227062a 0xbbe36689b28333 0x17ec36b81990a5e 0xc54425832d144e) (w 0x11c0f18ad3044e 0x17f435785f90dba 0x66636b8a2315fa 0x1a5456384b9089d))) (q (q (w 0x143456683138836 0x66410e82410983 0x17e436e85fd008e 0x14bc4d041998d5e) (w 0x26fa29ec4430483 0x14744c643138626 0x66429e85fb9316 0x147426083128333)) (q (w 0x1b3429e898a8627 0xa7c42583131366 0x2bbc199854f044e 0x11c0f186dd0332) (w 0x66635785fd0bf2 0x1b344df4313950a 0x66439b83130886 0x6660cc86ed15c2))))) (q (q (q (q (w 0x17b2189c6ed15c1 0x1b3454044c1886e 0x1b344cf453d933e 0x26b439682ee9243) (w 0x2684221898a943f 0x2a061f48722944f 0xd72542c0cf0255 0x289c0cc89b1143e)) (q (w 0x289e03980a8943f 0x1d963b287c505e5 0x1f163c68a6105e5 0x298628888110b81) (w 0x49a563c2d50151 0xbac3564acd8f8a 0x10fc29e4ad389ee 0x14f621f89990e5a))) (q (q (w 0x35c56cc1390185 0x2b8e1f1872295c3 0x10fc29e835d1339 0x147457d41998332) (w 0x1474227435d8836 0x11c50f81990836 0xbca0ccca1f0a5e 0x4fc1f7453d8f96)) (q (w 0x14e40cc413f8272 0x287e39b86948333 0x133a577c13d02dd 0x268257dc823101a) (w 0x67c5534afd8d9a 0xd8c3564b018706 0x28c440f436386ca 0xeb240fc59908ee)))) (q (q (q (w 0x1b9c571435986b2 0x2b8e15c83f89463 0xed256ec39715b9 0x268a1d7c3af04c6) (w 0x2c0e22783b58a6a 0x2b2c39084bd06ba 0x106c0f18227053e 0x14ac4d64b05808e)) (q (w 0x2b3c55f8b07939a 0x2c260f186430dca 0x113a585c6d51271 0x2c2438d84bd0a6a) (w 0x6642a78b050432 0x11c20d85fd0bf2 0x1c6c25e835d1346 0x864023854f1612))) (q (q (w 0x17e42fe8199160a 0x2c362cf89a29613 0x2b3c55f85231399 0x2c3438d86430dca) (w 0x864584851d03c6 0x17e4023854f160a 0x27322a7c1990bfa 0x113c22c85351586)) (q (w 0x1c743908acf097a 0x153c11183151596 0x17e4023841b03c6 0x2c0a2a7c1990bfa) (w 0x1a64359871b097a 0x106c2a786dd1592 0x6642fe85f9008e 0x10fc1ae89b28a9f)))))) (q (q (q (q (q (w 0x153c2fcc047133e 0x1ad419686dc8a9f 0x17b425285e89593 0xdfc0d683f89597) (w 0x1cb439789cc9607 0x153e0cc854f0bf2 0x17e634a84a10d1d 0x48204bc2a1012d)) (q (w 0x652397c013001e 0x2340554b05812a 0x98413183ee9613 0x1c0028120961b) (w 0x2c460398172961f 0x2c4e35986b51249 0x24e258ac67904d5 0x2ba45784b178a56))) (q (q (w 0x45c4c04ae985c6 0x1a4c2fb86969633 0x2c76294899a9637 0x2b7258fc05510e9) (w 0x9aa4f7c39b13de 0x1c7a590c38d073a 0x214c3f84b238b4e 0xc0a592c8070fe3)) (q (w 0x2c9e13182e5040e 0x2ca602280470641 0x1802595c4bf0d01 0xa7c1144b2d8ba2) (w 0x29de3558a77063e 0x1042597c54d0285 0xf4c5904b31858e 0x2af2599c4110826)))) (q (q (q (w 0xb4c163826b1642 0x18bc4d64abd9666 0x4341144b359316 0xc7418f81e3052e) (w 0x1c742fb831c966f 0x3c419045f787ae 0x2341544b398416 0xf4c169826a9677)) (q (w 0x2cf62068413079a 0x223a59fc2230639 0x4ec1b34b418a52 0x2d161eb831c9687) (w 0x2d1e01180250601 0x264a5a4c13b02dd 0x10c1134b4b8c1e 0x1c0a5a6c29f0636))) (q (q (w 0xa6452e4b4f8c9e 0x2d46350871c94bb 0x139c34a4b538c0e 0x1d840014b558c52) (w 0x2d5e1638adc8ec3 0xc825acc0390641 0xf4c56e4b5b844a 0x65a5aec4130822)) (q (w 0x2240554b5f811a 0xfbe1aa83ee96c3 0xc1a535c3e714d5 0xc725b1c6bf0406) (w 0xf9c38e8b658546 0xa7c1904b678dbe 0x254a5b4c2e31406 0x2da41f74b6b8d82))))) (q (q (q (q (w 0x2bb418343ef9406 0x2db61ad86ac95db 0x280a3f5c7ed0fd5 0x9dc16e4b6f94d6) (w 0x2da455883ee96e3 0x280a5b9c2e3060a 0x2d9c5524b7587ae 0x2b3c38e4b7785c6)) (q (w 0x2c7658e89ae96f3 0x2dee01c803f0145 0x179a5bec0430639 0x9aa5bfc651084e) (w 0xeca5c0c39f071e 0x1c725c1c26104ce 0x17442ff4b858d4a 0x1e763f6879c970f))) (q (q (w 0xfda5c4c6c714b1 0x19cc5674b8b94ea 0x28ea5c6c7210e3e 0x2cf25c7c2e30212) (w 0x104a5abcb5d16ae 0x1c7a5aec39705a6 0x2e46567826b07c6 0x2e4e014827f040d)) (q (w 0x25a03ec02b00f9 0x78c5a64097807e 0x2e4e0f08b92969b 0x1a0a375c6430dd5) (w 0x106c22a46838c7e 0x19fe31f867e88ab 0x174a228c41b08a1 0x106c22745d3883e)))) (q (q (q (w 0x13fe20e84fe889f 0x10ea21cc4190871 0x78c113443b8832 0x8ae0f1822a844f) (w 0x114a114c1e30451 0x18fc34044538836 0x198631e86608d03 0x197a331c63d0cc5)) (q (w 0x18f4332465f8c7a 0x81e0f082068c7b 0x822102c1e10409 0x1ad4578420983c2) (w 0x2aae35a8aaa8ccb 0x2e3a578c32716e9 0x78452e4b758656 0x2cae31f8b2a94bb))) (q (q (w 0x192a326c6390c99 0x77c109464b8c72 0x108e20a84228427 0x7ca31dc63b0cd1) (w 0x1af454b41f383ba 0x2a5e35b8af48cd3 0x1302574c32d15d1 0xb3c53e44c18d7a)) (q (w 0x9961328abe94fb 0x2802134c269164d 0x15845804a018d72 0x2ac65b48ab0957f) (w 0xa3afc75f0005 0x1d6c00147558eaa 0x1d6e3d7825e8007 0x97a3d7c7b104bd)))))))) (q (q (q (q (q (q (q (w 0x1eec14a425f8f6a 0x1ec63fc8476852b 0x11da3dac7fb08ed 0x200423b47bb8ffe) (w 0x11de40184768ff3 0x1e323cbc8610f2d 0x1fb43ca478d9056 0x1de63f687788f2b)) (q (w 0x1dc23edc8510fb5 0x21443d0477190a2 0x1fb6428881c8f43 0x1d6a3fdc8511079) (w 0x21443d8475b90a2 0x1db6429876c8f63 0x20d23eac8530fa9 0x214c3aa47ff90a6))) (q (q (w 0x1ebe42987ae8eab 0x1e7a3dac8530f69 0x210c3f9479f9086 0x200641f880a8fe7) (w 0x97a001c83f0005 0x20fc3dd425f907e 0x1fd641187f48f77 0x206a401c8231019)) (q (w 0x208c410480b9046 0x1d7e411875e901b 0x1e9a3fcc8230ff1 0x1f8c3b747a78fc6) (w 0x120624080168edf 0x5a20ec41d002d 0x106c00b44198832 0x107e20f80168837)))) (q (q (q (w 0x5a23dc47b002d 0x259c00b4487890e 0x206e4b580168fc7 0x5a40ec94f002d) (w 0x262400b4821930a 0x20ae4be80169047 0x5a41ac96f002d 0x25dc00b483d926a)) (q (w 0x210e4468016907f 0x5a428c971002d 0x22b400b485390e6 0x5600a848a802f) (w 0x122a430c8e90915 0x44245400b8016 0x122e47f88608023 0x107a2e9c1e70ba5))) (q (q (w 0x1ad4574441f83ce 0x1f8e47687e290c3 0x2072439c8f11035 0x242c410481d91ca) (w 0x208e48788229043 0x20d2415c9031055 0x238441e483591ea 0x20fe47d883e907b)) (q (w 0x2142421c8891085 0x21ac429485191ee 0x5e452801690a7 0xbc2435c1ef05e9) (w 0x18444c8488d83de 0x2bb40128206915b 0x297c44648e9860e 0x4400a898091ff))))) (q (q (q (q (w 0x180a49ac9eb0016 0x168c008494f843a 0xa0c38249678b36 0xc124b7c66112d7) (w 0x1a943738aed0762 0x25de535831e92e3 0x291a4beca7507e9 0x177431c82730932)) (q (w 0x19ac34744998bb6 0xa941f649858c3e 0xfb636f8a9f0e3e 0x25c24c4c1f9060d) (w 0x25bc38049718d32 0x2ba621085d892df 0x2bd6335821d0c01 0xbc2580c62b0ba2))) (q (q (w 0xf4c2084a6d94da 0x2e3e210850a964f 0x2e5608f8b7b0641 0xb945cbc02d0605) (w 0x2e4c0b9426984d2 0x20bc2ed4b998602 0x2e7636f871e9737 0xc140168281040d)) (q (w 0x1c1c38286a50606 0xb941348304973f 0xb44162826a84d3 0xb4606a8872858b) (w 0xc2433086a50e11 0x5cc5c9807300ea 0x16342df4ba18d76 0x2d0e1728b429747)))) (q (q (q (w 0x2e9620782c50dc6 0xc3e094830f0475 0x2e9e0ef81dd046d 0xb9c27d81150185) (w 0xb1208ac0d50272 0xb16436894311c2 0xc3e3d6878f061d 0x1e0e08280030f05)) (q (w 0x2ea643681d11151 0xc7a5d5c0ff0ec1 0xc9c08e8bad87aa 0x8343d94baf85c6) (w 0x10241ea88ce9763 0x16fa5d9c19b034a 0x2ce40934bb58b16 0x19141f94b39846e))) (q (q (w 0x10544b989870bb2 0xf1c12d83c892e7 0x252c1ee88c2878f 0xf541eb88dc8793) (w 0x74444143c98792 0x3cc0934bb7917e 0x2eee04780a89773 0x2ef61c4825f0fad)) (q (w 0x142c5d0828500f9 0x15f4074870902e6 0x2e4c1844bbf8d76 0x1aec2be80e902e6) (w 0x15f40748ba09783 0x2efa5d0c8a110d2 0x1df25dfcbc10d4a 0x156c5da4bc18006)))))) (q (q (q (q (q (w 0x2f0e13b8206976b 0x108a5e2c0fb0251 0x2f1e2ec85db03e2 0xc140f480c51671) (w 0x2ce6171832715aa 0x10ea5e4c0c702a9 0x146c25283090062 0x1c14383850b0d4a)) (q (w 0x13cc35d857d01d2 0x3d406381269797 0x2f3e13a8bbc979b 0x2b25e8c4a90e09) (w 0x2d825e9c07100c2 0xf742074b6180b6 0x2c26980ac97ab 0x28a269c07100c2))) (q (q (w 0xc7a5ebc08900e6 0x2ebc4544bd9864e 0x23225edc1af1156 0x2aec55a8b93172a) (w 0x21a4171832715aa 0x1aec45088c51186 0x2aee1938bb2956b 0x2e5602780f90251)) (q (w 0x2ece0e48baf10d9 0x23e60ee85db11f1 0x2eaa5eec11f1045 0x4ac5e681290196) (w 0x6945ed88a09757 0xac21d4bdb835e 0x3a40b9850b094e 0x146c4a84bdf8d82)))) (q (q (q (w 0x177c029842297c3 0xdcc37a4be3847a 0x2f4c5b0898086e7 0x2c6608f8b1897cb) (w 0x21b441e84eb17a5 0x4545d7811b128a 0x2dea08dc3a7156a 0xfca024c04900e6)) (q (w 0x2d844104be78e56 0x208608a84eb17a6 0xf3c02d80890091 0x13ac5e98ba5107a) (w 0x21b44a188e10e7e 0x4541d3811b128a 0x199c3494049975e 0x21b607c8aa08237))) (q (q (w 0x2f9c32b83d11739 0xd225b0c73f1543 0x2e96180830905c6 0x13c09480350471) (w 0x2e725f4c7ad0f1e 0x2fb63938beb87d2 0x22f446d88211101 0x66c0d781a50372)) (q (w 0x2fbe5d788da9043 0xaf432687ff0f7d 0x1ec4419864c97e3 0x18e4139849317e7) (w 0x2fde029823897eb 0x2ad25f9c63917e5 0x2f2a024c39b0092 0xe6c4668ba10e7e))))) (q (q (q (q (w 0x1263648048956b 0x66c02486c917b5 0x6e40d281bb035e 0x2e865f089528093) (w 0x13cc5df4be18376 0x1245f04bbf935a 0x12441089f68093 0x24e41ee8a8c8093)) (q (w 0x2ebc39f8bcb081e 0x22bc1cd8ab5177e 0x6bc0cd82ab045a 0x2f7a410c1b9034a) (w 0x22ac279857d074e 0x6ec0cd882112a6 0x2a361398bf29043 0x177a5dfc73517a9))) (q (q (w 0x20844ce4bd5803e 0x126155822d0092 0x208626787b11009 0x2f1a5fcc9e512f6) (w 0x2fee26788070fe2 0x2fd45fd848f0bb1 0x1936139864c97eb 0x133c40387ff17f6)) (q (w 0x211c41784b317fb 0x300624985d897ff 0x211c4178bff091e 0x146c49c4bff8db2) (w 0x108c3b087f69807 0x301e20a801f180b 0x302617183270609 0x31460486c91805)))) (q (q (q (w 0xe6c5ff80550256 0x170c2df884f0f1e 0x1aec36c884d1052 0x23341f28b3a9817) (w 0x269c135866f0446 0x21dc4d688f11356 0x1c9c54f4b3b8a36 0x24fc4a5866b181b)) (q (w 0x2fb44d94c0f928a 0x4aa608c51b135a 0x146c4a94c13803e 0x170c6058bff0572) (w 0x213441480490b7e 0x2d844a24bff8db2 0x302e4a5894311c2 0x23b44cb8b61133d))) (q (q (w 0x161c1cd86c31332 0x1b6442688290b7e 0x25945fa4b618d76 0x30561118aa497eb) (w 0x1b64423882f17e9 0x25425fac58b0966 0x19ac2e94c178572 0x1c9c54f82e30d5a)) (q (w 0x24dc60cc4f30dbe 0x26644c58997133e 0x2fb44a04c1b8d76 0x207c4f288d513e2) (w 0x30644b148d58b0e 0x254c4ae895b1262 0x30544f149418d76 0x2a924f2c1e313e6))))))) (q (q (q (q (q (q (w 0x27ce0f1863f0546 0x305c5fa85871835 0x16fc5ff8b610d92 0x213441480490b86) (w 0xe5c5c640498db2 0x1cd419383d70816 0x21b6436881e96c3 0x2fb64d8851b1339)) (q (w 0x2efc46140498092 0x1024193894b128a 0x20725fac3c90732 0x65c2758bd30112) (w 0x24c408e83e9022a 0x2544462886f12c6 0x66c5ed8bf512ba 0x2ffe0dc81a50376))) (q (q (w 0x2ffa60ac6390de1 0x161c15586c30d92 0x77c0ee82389833 0x9c613886f683bf) (w 0xdbc37a4c1d8c92 0x1bc432384ce983f 0x307415e87c31006 0x170c25988471416)) (q (w 0x200e36c884d1052 0xc22601cc03126d 0x300c171832716d6 0x3145b5c1e90602) (w 0x1eb43c7812b0472 0x2f241c34c21909e 0x1db43ea875500da 0x14c02784cf100e)))) (q (q (q (w 0x1d5c40484ce8edb 0x308407a81f101fe 0xda43b681290472 0xbb440f86f50a8e) (w 0x213c3ca87ad0f1e 0x1b644238a0b182a 0x7245df4bc98966 0x261c4638add0393)) (q (w 0x25e44bd894d10e2 0x1a4a463cbc911ce 0x1cd44ba86450cd6 0x25344c385f50bb2) (w 0x20bc20b841512f6 0x105e4228831108e 0x3054463858d1041 0x105c25988471416))) (q (q (w 0x213441485c30992 0x191c37845f58db2 0xa4414585f48de3 0xaac401828904b6) (w 0x282c60c86f1183a 0x1f0a148c6d9108e 0x177415e84230fea 0xa4400081dd04b2)) (q (w 0x20bc50586f1183a 0x1eda12cc6d9108e 0x1bc42598c1515f6 0x307c42688290b86) (w 0xa4636c88471416 0x108c2facb25099d 0xa4400081dd0bba 0x12cc60e8259055a))))) (q (q (q (q (w 0x20a460c85c30de2 0x211c4178a0b109a 0x2f0406840018db2 0x1f0e0e18bbe84b3) (w 0x26b446688b11366 0x200e28d899e8feb 0x266445787c31195 0x20c63fa88030a36)) (q (w 0xae44a9851b182d 0x1bd41b48830918f 0x1b644238a0b06e6 0x3fc5b58be89063) (w 0xda41c380cb0eae 0x1f4c2cc84750dea 0x1edc3ad87b3101a 0x305442782ed1062))) (q (q (w 0x31436c88471416 0x7c42ee480d8162 0x24ca418c1df10da 0x20c4473c98715e2) (w 0x163407d80f9180e 0x3c405888c7101a 0xabc095812903be 0x1bc400080550572)) (q (w 0x30642e184b30d86 0x213c3d6878f0556 0x30544268829105e 0x211c5058049183a) (w 0x16c44b140018db2 0x2f6c5ff8bf5118a 0x1260d281bb0336 0x1220efc1e91749)))) (q (q (q (w 0x16fc361880d8d92 0x1b6442688290002 0x303c4a440018556 0x231e5d788d29063) (w 0x25844628beb12c5 0xc02469c831118e 0x25d61938a7b13de 0x25e635d839b1541)) (q (w 0x2424486890111c6 0x304a0edc1db11fa 0x2c43b048fd80a6 0x8cc0f8812b0252) (w 0x25064a089609543 0x22f61cd83991179 0x2bee35d839b1811 0x27dc4858b6113fd))) (q (q (w 0x2dae40189b2964b 0x1c7a5e0c78f109d 0x24c436f83e90b62 0x2f264b088c512c6) (w 0x2ad646d8ab51141 0xf744ff8bcb117d 0x22f42078ab50fea 0x258c5318952956b)) (q (w 0x66c55a89611156 0x236a531c1b9035e 0x123c2114ab58b62 0x2ad655a89fe9797) (w 0x267c4f1861d1049 0x19ac34a482593f2 0x2ffe3ab883697b7 0x2f5209ac13502fd)))))) (q (q (q (q (q (w 0x2a845fb4bd583e2 0x2a86419883b0ea2 0x256c35d8aa50611 0xb8c4ba896111ca) (w 0x1aec1cd897292eb 0x2b524b9c983129a 0x2fde19386bb0736 0x303e5fb8af113fd)) (q (w 0xf140c084b50109 0x1dd43e082bd04ae 0x95c1e247758fbe 0x1d743de87e1057a) (w 0x5ec25a80850ee2 0x1dd43ab80b302fa 0x2e54094812700a6 0x11c423684ce810b))) (q (q (w 0x19cc1f3884a82fb 0x303c4b0895d12c6 0x5441e446d92ea 0x12a42d6800b0022) (w 0x28ac1f98c0b0a92 0x252c4a186bb0736 0xfca3aec9491262 0x25744ad896314ae)) (q (w 0xc9c17c82ff12c2 0x78417183250642 0x97c3f083c48eeb 0xd4e0c0817b06a6) (w 0x25121e2c3d70815 0x1f064a489310e7e 0x176c12b849b17e5 0x126c2ef44998932)))) (q (q (q (w 0x31c2b14497892e 0x1eec3ab88190fbf 0x1cfc4a647bb8ffa 0x2fc240cc98312f6) (w 0x534037483d84e6 0xc24352870480df 0x24c624d8a8c829b 0x18e432687b91075)) (q (w 0x250e36089b08f73 0x12dc3b7806f013d 0x1934546883d1076 0x27c2037c5450936) (w 0x25264f68959146a 0x2566393872b12b9 0x25644b1873f13f1 0x20c4607894092b3))) (q (q (w 0x16624bac6c90d8a 0x34407c877b0fda 0x1514234855f04b2 0x161c4ba4a578162) (w 0x8cc09480f103d2 0x16ec36c884f0f1e 0x24c45ea886c92eb 0x27a546c0b10a8a)) (q (w 0x9cc037883d0036 0x2a3425b8c070bbe 0x125c094812b0162 0x1eec5dc87608037) (w 0x1be2a2881f08ee 0x20c44ac8b2512c1 0x20f42ed409f91a6 0x155c4a4801b00aa))))) (q (q (q (q (w 0x2fa43bc878f0b72 0x25d424b884f0b76 0x6e36c8847105e 0x165436286c9013d) (w 0xa2c11c805300de 0x25d45f484970036 0x161c2ab89490556 0x213c3d6878f0b76)) (q (w 0x6e36c8847105e 0x1be484895903b5 0x1bc00d881912e5 0x161c36c8847105e) (w 0x258439a89fe8037 0x298a037c95913ee 0x1bc155822d034a 0x231c5e4409f8d86))) (q (q (w 0x2dda0edc06f0eba 0x1aec36f870505f6 0x2584472895b12c6 0x1bc3ae846d181e) (w 0xa3414781808517 0x11b65e086d885f7 0x1b2414580f10252 0x12de11981e90aae)) (q (w 0x1c820a6c6bb0299 0x278455a85b98cd6 0x30222ddc9f713fe 0x2e8445e8afb1286) (w 0x84c11c47bb8ab6 0x20f43d080550102 0x193417d883306a6 0x1b142ed81db04e6)))) (q (q (q (w 0x20bc3cb8753092e 0x25243c387850f16 0x2bec5f740818aae 0x205c2b141db9792) (w 0x301c21180c70fe6 0x2fb457d8ba085f7 0x1d740408127018a 0x23f4602408180de)) (q (w 0x76c24b8b950bba 0x1ea406280b1105e 0x2f620edc2390256 0xd4e1718bc90792) (w 0xf265788bb70825 0x1eec5d088bd05fa 0xc9c1e4455b8ab6 0x11dc2af8ba1117a))) (q (q (w 0x14c02a87610ab6 0x3cc2ab894903b6 0x76e0788353172a 0x176c47e8bff0c99) (w 0xf263d4882f0bba 0x25442adc4eb014d 0x220a2afc95d10de 0x2bc44fc899f0ab6)) (q (w 0x8e402580550abe 0x12bc23480970792 0x82c1558b9503b6 0x5d42ab828b0eea) (w 0x1d74078835301e6 0x20dc32641db80de 0x8e402987570bb6 0x1e2c4178753092e))))))))) (q (q (q (q (q (q (q (q (w 0x3cc0ed80f90f0e 0x2e4c3ba820b06a6 0x1d7404080f10516 0x12dc0378557045a) (w 0x1b0c04f86c90036 0x28d4471401b8002 0x261a040c909121a 0x6c4c1894d146a)) (q (w 0x1b0c00085570102 0x23545ca8c068037 0x2a3449889ed0bb2 0x1514094812b0162) (w 0x187427586908103 0x22044f0899d0cd6 0x306a04fc9f713fe 0x110c2ff41db9676))) (q (q (w 0xd4e335861d0517 0x306c3938c1111ad 0xf264188bed16d6 0x27fc2dd83e911b5) (w 0xe941c981da895f 0x20c41e484af029a 0x161c04085950d8a 0x1b0c00085570556)) (q (w 0x7a4423882f0572 0x1e3c119812b018a 0x6c0dd86d9109e 0x252c39389448103) (w 0x12de2d888d683b7 0x27944f987270e46 0xedc0ed82e3064a 0x2e941b486fb07ea)))) (q (q (q (w 0x142a0edc3f10d76 0x16c4461455b89e6 0x16ee4a588310abf 0xc944f289f31095) (w 0x5341b483f5076e 0x1b142dd84af05c6 0xae45fe46fb81e2 0x1dd636c8847105e)) (q (w 0x1b140ed8ab50791 0x5fa0edc0c501e2 0x1ecc1dc83f506a2 0x1bea0bfcb950eae) (w 0x11cc25a817f03b6 0x48c04085c10eea 0x1b0c0008557045a 0x1e743f582b3055a))) (q (q (w 0x7c40f4884d1052 0x4a409580b1018a 0x1b64427878f0466 0x1702040c01b0376) (w 0x4ac040849114ae 0xbb411981f10252 0x1e3c0dd86c30002 0x1b644268829109e)) (q (w 0x151424c40818036 0x108c32685de83b7 0x133c40387f10ffe 0x20a40ed85c106a3) (w 0x211c4178497109a 0x213c3c7812900a6 0x202c3ef43c98db2 0x177c32688391542))))) (q (q (q (q (w 0x8c41e4847105f6 0x1e3c094812700a6 0x125c4278be90f5a 0x8c636c8847105e) (w 0x84a17dc49706a1 0x1d543d183518d8a 0xf2611c812b0162 0x76e0ed82fb0b81)) (q (w 0x187422184eb08cd 0x27e44cf89e31106 0x158c1b6815285f7 0x20e43b7880b00da) (w 0x54e32687b91076 0x1c9c46b8c111331 0x54c2ef842105f6 0x19142ed436d892e))) (q (q (w 0xaac418836d013e 0x1b7c4f28824813f 0x1aec38387010d42 0xedc1b483f486db) (w 0xbec36f8b9d0e0a 0xdb432285df0842 0x20c404f84af0d76 0x16543c180b50d8a)) (q (w 0x1e543f585570b0e 0x1b64423882f109e 0x5fc3c1449988e2 0xbec39384b68c9b) (w 0x2ad40a985df0842 0xc9204fc497013e 0xfd41db884b13e6 0xbec36f870506d2)))) (q (q (q (w 0xdb432285df0842 0xb8c04f84af0d76 0x193407980b50b76 0x12642e084b50d8a) (w 0x4940ed847108e6 0xacc2ab83c90096 0x1e743d6878f0fd6 0x2fa442688290f2a)) (q (w 0x1b64423882f109e 0xae4156823101e2 0x23f42ee409f8376 0x4040809f024b) (w 0x213c3c781bb0d86 0x6c36c8847105e 0x1914380401b8d92 0x20635d87270dbe))) (q (q (w 0x2424486890111f2 0x261c04085d8813f 0x6c20a898312f6 0x1b64423882f013e) (w 0x6e00085570d86 0xaf421186490bbd 0x176a040c7bd0fde 0x146c4b2409f8c72)) (q (w 0x3a45c7415392d2 0x17740edc6c109e6 0x7760ee88ef1146 0x8c636182ab1019) (w 0xaf65b58af11805 0x2f6217dc55f1295 0xaf45d0436d85c6 0x3c4058825901fe)))))) (q (q (q (q (q (w 0xbb411881290256 0x774361884f0f1e 0x1b640a98847105e 0x7c411985570ac2) (w 0x166426785c08463 0xf261118390857b 0xe8c59d89971326 0x146c458441583c6)) (q (w 0x17f44d34421915e 0x1a7436087230a2e 0x108420a8ba50d32 0x2dac60182e3064a) (w 0x278c3a58b1a88e3 0x146c466449993f2 0x12642d884af9196 0x170417184c9064a))) (q (q (w 0x1914238858705f6 0xdbc1fa86f3076e 0xaf4239875b069a 0x15642ae86ed0b6e) (w 0x7a42ab856103ba 0x1b1440087ed07e2 0x1dec3be80ff01f2 0x31405880d104b2)) (q (w 0xab4094812b01e2 0x7c411881bb0572 0xbb4091826f0466 0x1e3c3f582ab045a) (w 0x1b0c4148a0b109e 0x54c423882f03ba 0x155c2b086d9109a 0x8c6058825881a3)))) (q (q (q (w 0x16540bf84b50b81 0x6ec3b0878308ee 0x23340e0887682ff 0x2e4c17f81730ab6) (w 0xc9420a831f08e2 0xaf62108c0305c6 0x8944c9851b134d 0x1056018841885ff)) (q (w 0xbfc0f18471057a 0xaf660182e3064a 0xaf407480e510e5 0xfd41db832505fe) (w 0x10841f8834d06de 0x177a15ecc0305c6 0xf2c21183f50dde 0x1ebc3ad87dd0fde))) (q (q (w 0x2c6c1924423813e 0x27e44f1874b0992 0xbec2d885c105c6 0x1bb42db82bd0b0e) (w 0xdbc1fa83b707e2 0x191436282bd895e 0x3cc211836f0de6 0x8b4091817f015e)) (q (w 0x1e3c3f585590aba 0x54c4148a0b0f3a 0x155c2b081dd109a 0x2fa4423882f013e) (w 0x3c436c884f0376 0x211c417878f024a 0x5fe36c884f0376 0x47437986450579))))) (q (q (q (q (w 0x157421184af06de 0xaf62ab856103ba 0xbee1b783b907e9 0x17040bdc4b502f5) (w 0x108e17d8a470b2a 0x300c21186c50579 0x14c12c80af0166 0x48c0bf8129024e)) (q (w 0x15642ae822d05da 0x282c3ce878f0fd6 0x77442681531052 0x20bc04f85570ac2) (w 0x213c0dd8be9108e 0xab415986c90db2 0x34436182ab0572 0x22a20bfc0010036))) (q (q (w 0x12bc5d78bb317ea 0xa341478134857b 0x11dc040859504b6 0xc3b087510f22) (w 0xaac5d082bd01e6 0x4d6092809f03ba 0x4ac058812504b1 0x774176813500aa)) (q (w 0x165404285c0824b 0x14c04f80810f62 0x5e2040c12900aa 0x2cc040828d051e) (w 0x1545d08259057a 0x494094812700a6 0xaac176804917d2 0x1b240ee879d0f1e)))) (q (q (q (w 0x54c36180d102fe 0x211c426882f1052 0x15642b086d9109e 0x42ab801b0aba) (w 0x269428d89908003 0xc92000c0010037 0x13c57c40498446 0x21613982708103)) (q (w 0x20bc3ad87ef178d 0x1eb45d380d1908e 0x1fac1fc83f7069e 0x150a092c6d9109e) (w 0x2e9428b80e90886 0x1d3a09ac6990d46 0x5e638f87230cd6 0x8a409a866b0e45))) (q (q (w 0x1084171832505fe 0x2e9209ac5b11806 0x22fc4d986c101d2 0x77628d89ac82ff) (w 0x1b140bf81351332 0xa4c11b81e9095e 0x49414483bf077a 0x8b42db812301e2)) (q (w 0xfe41b487ad07e2 0x213c3f583f7076e 0x34436c41258db2 0x26b4362813481a3) (w 0x7a40bf8ba50d82 0xa4c2578237023a 0x34414483bf077a 0x49409380c51806))))))) (q (q (q (q (q (q (w 0xfc411685b70246 0xda43d68ba70f1e 0xdf41fb834f076e 0x1b6442787eb07f2) (w 0x22dc0ed85d881a3 0x158437780d11352 0x211c41785570aba 0x1b6442787eb07f2)) (q (w 0x8dc5f4835081a3 0x1f843d787a503da 0x4963d68ba70fba 0xd3c09286c30795) (w 0x213c3f583f707f2 0x1e9c3fb41258db2 0x76e3628be30426 0x84e0f880530479))) (q (q (w 0x1d7c1c480c71771 0x31e3ad87b70fa6 0x9d411b849703b5 0x4945ca80c703da) (w 0x2e9c423882f0f1e 0x1fac1fc83f7069e 0x1b6442787ad0426 0x26a428d8994818f)) (q (w 0x15140be85c0824b 0x12442cc85c083b7 0x202c0ed856308d2 0x1f5c3ec87ed1002) (w 0x294a0edc3890fa6 0x1aec5b586df0e4e 0x16c4608425b97da 0x9c646b89f91332)))) (q (q (q (w 0x9c40a7814904b5 0x54436285bb17da 0xa4c11d805503b6 0xbb412a83bf077a) (w 0x213441487950f5a 0x1fac1fc83f7069e 0x31a0a4c6d9109e 0x344092814902a6)) (q (w 0x31e00086c905da 0x4a409580350461 0x22c2068cba70476 0xc0418383990d82) (w 0x49c11b80c503d2 0xdb418e80f10416 0x2daa0a4c32705c6 0x300c0a483d70d86))) (q (q (w 0x213c3c787ad1742 0x250a0a4c5610db2 0xdb4601414f8d76 0x10b42ad41519742) (w 0x2bec40e895312a2 0x300c5f6811f022e 0x11b409341db829e 0x3c40ed80c504ab)) (q (w 0x1b0c3ae415182a2 0x1eb459c41db8f82 0x96e36c884f0f1e 0x96c1cd890b13dd) (w 0x2e840a7815107a6 0x5240ed81490aae 0x2f7a063c0c70002 0x13cc28d887503a2))))) (q (q (q (q (w 0x19ac30241498732 0x454044887282a3 0x31e36480c683b7 0x4ac11e80c503bd) (w 0x2f4c0ed80aa83bf 0x21dc4c584eb05b6 0x76e2108149135a 0x262c02d806110e5)) (q (w 0x10840a4811510ee 0x142a0a4c4af03b6 0x2f820edc4f301d2 0x6bc0cd85570292) (w 0x31e06381b9034a 0x10520a4c51b10e9 0x29d436c425b83c2 0x474466427187f2))) (q (q (w 0x1e3c3d681de84eb 0x22ba0efc22d0246 0x1b24601428f8a36 0x1d5407a8c02857b) (w 0xbfe28d88ca81eb 0x1bd411d83851761 0x1d5c40484cf00aa 0x1eb43c78081179a)) (q (w 0x170c2df84b3109e 0x282c1b9884d1052 0x26ca1a8c6d9108e 0x21c04e436d8d86) (w 0x24dc08e8134810f 0x233204ec9991196 0x27428d89ad026a 0x1b0413a8348813b)))) (q (q (q (w 0x49c0628ba50602 0x7a40bf809d01e2 0xeec14986c5046e 0xedc3d78289077e) (w 0xfdc60f836906fa 0x8b42db812304e2 0x1eb45d3878f0fd6 0x211c5058c15109e)) (q (w 0x201c0008ba10db2 0x211c50586f1099e 0x20a42e185bf0966 0x27606386d9109a) (w 0x1db209ac37f04e1 0x1bd43da83850a8e 0x2741b98135129a 0x1eb45d3879505da))) (q (q (w 0x201c60a8001109e 0x282c3788055099e 0x170c2df84b3108e 0x31c36c884d1052) (w 0x5fe1de83f6813b 0x1ec4324894d0522 0x201404e858d17f6 0x2e9c3f58055099e)) (q (w 0x12cc000884f0f5a 0x170c3788c150b7e 0x20bc505884d1052 0x27606386d9108e) (w 0xa4c3d987810209 0x1fac1fb8c1f061e 0x8ec01a8c15174e 0x4a409580b10f5a)))))) (q (q (q (q (q (w 0xda40ef42758f1e 0x9d44a986c10dea 0x1b644238a0b109e 0x21b41fb894c84eb) (w 0x9d42cb858d02ee 0x4ac11e80b103da 0x2e9c3c787eb0252 0x12cc42787ad0426)) (q (w 0x170c3788c150b7e 0x211c505884d1052 0x404e82758db2 0x123c2fa409d818e) (w 0xa4c5e742899796 0x20bc11b809f0bbe 0x213c3d68ba7108e 0xefc5de409f869e))) (q (q (w 0x5f4267859908de 0x1f4c3eb87ed1002 0x2e9c04f81ed0712 0xd3c259884f0f5a) (w 0x133c3b7880e813f 0x133a036c49500da 0x1e44400800308d6 0x55405a8547026e)) (q (w 0x2e94062812700da 0x27c1bd85dd03d2 0x77c02780550512 0x9c41fb8369069e) (w 0x1fac11682ed0246 0x211c41787950f1e 0x213c3d68213174e 0x20a42e185bf0966)))) (q (q (q (w 0x2e840a786d9109a 0x2e940f485dc8007 0x49c02a80c50512 0xfdc1b4817703be) (w 0x1fac116812304e2 0x1eb41098847105e 0x213c3c7814f0966 0x1b244a0406d8db2)) (q (w 0x4001859700da 0x20a42df85870b86 0x27406386d9109a 0x1b641785dc8007) (w 0x22a41628ba917e9 0x1ed407a858b0622 0x2743648932813b 0x2ce436088cc813b))) (q (q (w 0xd3c04e409f975e 0x7b41178387069a 0x2e9c3e882ed00da 0xfc442787ad0426) (w 0x1b644238a0b182a 0x2763ea8055009e 0xd441e184750b31 0x12cc42787ad174e)) (q (w 0x213441485c30b7e 0x1b644238a0b182a 0x24cc5da87b4816b 0xdcc3d780b5078e) (w 0x305442787ad174e 0x170c25986f5070a 0x282c42688290b7e 0x24ca05ac6d9108e))))) (q (q (q (q (w 0x18ec5da87b10d9e 0x8bc36280b5052a 0xdcc1c287af00da 0x1bd41b4809f013a) (w 0x1dc43f687fb0106 0x133c40388050fb6 0x212402780550512 0x1eb41098ba70f1e)) (q (w 0xfc42df84b3109e 0x20a42e186f1182a 0x1b644238a0b109a 0xbb40a980d080db) (w 0x1ebc10689328107 0x834043409d8eaa 0x1dfc4038105099e 0x52c04f809d0ee6))) (q (q (w 0x20c1b986f506d2 0x8ec01a80b103da 0x1b4094812b047a 0x84c5d387790f1e) (w 0x16fc259884f0f5a 0x20a42e186f1182a 0x1b644238a0b109a 0x8bc08d8416806b)) (q (w 0x261c2ee82db0e6a 0x201c32287b510e2 0xa242678bfb17f2 0x1324423882f00aa) (w 0x239c436406d87e2 0x4a407880f301f6 0xd42cb858d00da 0x282c3c78c150de2)))) (q (q (q (w 0x1eb41098ba7108e 0x170c2df84b3109e 0xd636c884d1052 0x2fb2041c6390bb1) (w 0x27c15e40878736 0x1b6442787ad0f1e 0x30040364087810e 0x20bc02a82890106)) (q (w 0x303c3ae4083908e 0x8f407880fb03d2 0x163403780830252 0x1e3c01a80870b2e) (w 0x12cc42787ad0426 0x213441485c30b7e 0x400183f10db2 0x195c1f94001818e))) (q (q (w 0xd635d83a50007 0x2662037cbe10001 0x2efc17f40838a36 0xe640a4808305b6) (w 0x1fd2043c28f1006 0x21dc45882db0732 0x6bc0cd8087135a 0x1bc00081b9034a)) (q (w 0x23c26c80a88003 0x21e0dc887680df 0x28ca000c6c30001 0x27e35d809d8e4e) (w 0x103a000c0010035 0xf740e18b8d05a6 0x20e432540b58e6a 0x2d3428b40c78ff2)))))))) (q (q (q (q (q (q (q (w 0x184400d40f58e46 0x6e4c680018002 0x4163538ae90a15 0x24ea08dc2330bb5) (w 0x7a407f8ba50792 0x4ac11c8bd50462 0x1804105811b0252 0x19ac3488645020a)) (q (w 0x8b417681230c3a 0x25b447988f5137a 0xaac45980e90d82 0x255415c887909d6) (w 0x46e36289b881ff 0x213c3d6878f01fe 0x184436c8847105e 0x4de335860081ff))) (q (q (w 0x26e410581498c3a 0x4140f486c5046e 0x9c41b486ef174a 0x158445980e901fe) (w 0x213c3d6822d0246 0x255436c8847105e 0x212a07fc6c10c22 0xda433983f5076e)) (q (w 0x270c04f8727154a 0x1fac47a89bd01fe 0x18444aa86d9109e 0x2a7c3398aa481ff) (w 0xa4204fc09f0e4e 0x16fc15c82ad0566 0x184436c884d1052 0xa4c54e8ba4820b)))) (q (q (q (w 0x154459829101d2 0x9d409a836906fa 0x416082827107ee 0x16fc2c3809f1386) (w 0x26fc116812301fe 0x1fac47988f5137a 0x2134414884f0f5a 0x1b0430889550db2)) (q (w 0xab415987b6813f 0x19bc111860081ff 0x52e36189c4826b 0x6c00089b7013e) (w 0x41200dc0011342 0x1fac479822d0246 0x20a42df884f0f5a 0x18444aa86d9109a))) (q (q (w 0x1b2449d409f8d82 0x26f45ce8a6b020b 0x1c9c01a872711ea 0x161c4df809f1386) (w 0x20a400d85570b7e 0x26dc30886d9109a 0x1c9c01a401b8002 0x400d89a0813f)) (q (w 0x41200dc0010296 0x22cc1cc80e91812 0x26844e186c10ac2 0x1b20a7c557146a) (w 0x163407d812900a6 0x1f0c60488cf1276 0x1c344dd839901d2 0x16fc259884f0f1e))))) (q (q (q (q (w 0x213441485c30de2 0x53c36c88471416 0x26843608611137e 0x151c3b686f482a7) (w 0xfc4029805500da 0x1bc4259884f0f2a 0x1b630888471416 0x203c3d982af02f9)) (q (w 0x24ec0408bab0eae 0x2c40658af110da 0x1b4094812b01e2 0xbb40a988b306e6) (w 0x1c344dd896d11e6 0x16fc259884f0f1e 0x213441485c30de2 0x282c0a78c1d0556))) (q (q (w 0x26dc30886d9108e 0x15416d887880db 0xbb445980d102a6 0x213c3d682130f1e) (w 0x25b44df86110db2 0x2d841698b8c8103 0x202058c73507ae 0x26ec4b688f306a2)) (q (w 0x84c4238a0b0de2 0x2c449d884f0f5a 0x213441485bf0b0e 0x23d40a786110db2) (w 0x1b64db806d137e 0x5400580111069 0xf445c64081937a 0x23d439a89788197)))) (q (q (q (w 0x19c438e40d1937a 0x12a406885490102 0x1b7c01a8be707a2 0x270c35d839b146a) (w 0x26f44df873500da 0x400d814b11ea 0xb6c55d81048037 0x22cc4aa88790732)) (q (w 0x6c0d781bb0372 0x266a000c001137e 0xd64d7801b8a36 0x6000806d9382) (w 0xf2a068c1c117c9 0x1a9c2ff414f8fc2 0x1874221866b0a2e 0x55630e899a82a7))) (q (q (w 0x2d340bbc6a10e45 0x19ac0a881530bfe 0x1b3c4a341538886 0x32e39a80ca82fb) (w 0xb4c16383d116f1 0x3a460441df8e6a 0x54a0f6c6c10732 0x19ac2fc41538c3a)) (q (w 0x1cd433581df0c3a 0x17fc151826a8427 0x195c35086e30c06 0x24d2117c7070e0a) (w 0x1c0a119c4d109ba 0x1b4c4c9423b8dc6 0x2144c61b04eb 0x2184103428f95ae)))))) (q (q (q (q (q (w 0xa4619686b515aa 0xa4214ac66f0c09 0xaf657983ef161a 0x1802162c01104b5) (w 0x1cb4335871b0d42 0x1a842ff42ff8c36 0xbfc33581990e36 0xfd217fc72d0c36)) (q (w 0x2b9c2ee430f945a 0x26cc2d888cc8693 0x267c2d888ca869b 0xd463a98238869f) (w 0xfca1b9c11d1475 0x614052437b8e4a 0x13342e14185831e 0xe162b085be831f))) (q (q (w 0xe1e16982c704d5 0xe260f281e10605 0xeee07480eb002d 0xefe1848b9302d5) (w 0x20aa1e1c2c90151 0xf1e4f380150022 0xeea1e4c0d90835 0x19042e943bb81b2)) (q (w 0x10565cb830487df 0xdea20bc2a50cfd 0x152c375442197a2 0x4292828e8847) (w 0x11a603a8172851f 0x2862235c6730e39 0x2a2237c6550af2 0x1c72238c2c9011a)))) (q (q (q (w 0xa42239c67307d6 0x2cfa148c32d16ee 0xe44182447587ca 0xa3c4c6448f81d2) (w 0x614780010482 0xa4438182810cc9 0x1ad439286df16ee 0x1aac184428f865a)) (q (w 0xac40bf42919726 0x2ac01080a882ff 0x125e15b83f88043 0x180224cc61f15e9) (w 0x1c342ff84af8a9e 0x12de1bc86f2896b 0x115226cc0bd0289 0x193c38044bd897a))) (q (q (w 0x2e041c38b268a87 0x77a2a3cb3d071e 0x194434b41df8cd6 0x15841c18aa68a9f) (w 0x158e2cb8abe8abf 0x151a2c5c72b1095 0xf4420645478e7e 0x283437b458d96ba)) (q (w 0x16ee03980ac8b33 0x17a22e9c6c10609 0x1b722ecc6530402 0x66430045dd8c36) (w 0x164c2e041998bfe 0x17442f445df8356 0x1cb431386dc8beb 0x36c02f81308c73))))) (q (q (q (q (w 0x23414b80a281b7 0x19061528b648c77 0x19261718b7d15e5 0x2d12326c4c90d25) (w 0x1bc61118679170a 0x28aa37dc0430451 0x6623a5c3a10afa 0x2b3a3a7c6150ba2)) (q (w 0x29ac390871f0c82 0x1d5614b82288ea3 0x2d8a3aec3a30f99 0x2141fc476d81ca) (w 0x6bc2e1408586fa 0xc14173825a8edf 0x33409347718602 0x1dd60dd81268ee7))) (q (q (w 0x1c823b8c7710a15 0x13b42e747798ce6 0x17fa3bec73d0ef7 0x1e0633b877f887e) (w 0x285a3c1c66b0e35 0x168c390479180f2 0xa0410247958ce2 0x1e861d087068f2f)) (q (w 0x1c823d1c5e50a15 0x16cc39047a58b4e 0x15f438447a78ce2 0xd0418247a98d72) (w 0x1ec615c83f68683 0x18e21a0c6b50681 0xd7c38f46398d62 0x10e42f6435f86ca)))) (q (q (q (w 0x1c6c20b871e86cb 0x1ee61bb82f2882f 0x150a3ddc1a50b7d 0x193c11d45438d6e) (w 0x1f0635b8b4e8477 0x15523a5c6b90e95 0x18122aac59b0dca 0x217c38747cd8886)) (q (w 0x139403a80ac8fa3 0x1ad419e86dc8fa7 0x1f5e26886948fab 0x93a3ecc5930b7d) (w 0x1e5c2f347db843e 0x1e5e34e86a70bda 0x1c023efc37707e9 0x1adc36f864f0e4e))) (q (q (w 0x1abc39b86dc8fc3 0x1fbe3b582f08fdb 0x1b623f8c21d0641 0x1fb23f9c8ff108e) (w 0xfa419247f58c36 0x1fee28a83208fef 0x21ca3ffc37907e9 0x26ac008800b002a)) (q (w 0x200e1f18b429003 0xb241358acf0722 0x1d40b6480585aa 0xafc51f48098aea) (w 0x19bc161868e9017 0x812406c707155e 0x17444a7480f8062 0x6f40d58868902f))))))) (q (q (q (q (q (q (w 0x20760dd8a9a9033 0x2c00880151085 0x29ac425481f9132 0xa0c1aa826a904b) (w 0xf1a380c7050e02 0x2a1a1e3c9e70016 0x18c29d48318706 0x186440b453b8262)) (q (w 0xa9c262867e902f 0x19fe29788ee854f 0x20ce2b0837f154d 0x262233fc67f11d5) (w 0x23aa41cc6c101d6 0x241436388f30a36 0x30a33fc8ef0cfe 0x8c127483b8d3a))) (q (q (w 0x2f4090483d83f2 0x6741fa48498436 0x21861118b2c90bf 0x17441a9486d8cde) (w 0x21e602a812a90e3 0x212a440c201152d 0x174414548838cd6 0x226639686dc8517)) (q (w 0x129421c48a38c62 0xa5610c8294916f 0x22f639a866b0ecd 0x2d7456e83d11661) (w 0x12fc227458d8b1a 0x10ac28548c38c02 0x230c4a748c78d7a 0x23560d287d891a7)))) (q (q (q (w 0x12d23ebc6710fad 0xa1433048db8cd6 0x15dc38248e38956 0x23ae351850a91cf) (w 0x12d2160c2c11611 0x186c33586dd0d36 0x186c46d44b58e5a 0x23be32b870691b7)) (q (w 0x19221bdc6af06f5 0x1c9c4414649865a 0x76e36081da9107 0x1d720e4c2db0391) (w 0x1adc11d475d8d7e 0x20260e988088477 0x25c214ac61f0529 0x1b7c21048f38dbe))) (q (q (w 0x5fe0d3817e8843 0x123a47cc32716ad 0x1aec5cf448f8d82 0x163639a858c91fb) (w 0xaf23b8c6c10ee1 0x187c40642bd865a 0x1a4002806a901b 0xb7c13082e080d3)) (q (w 0xb7e392842080d7 0x1bc2109c47f0425 0x18444ea42e187ce 0x19443f44218c1e) (w 0x129c0b846f1923e 0x7d45fb44a78946 0x53435187a29203 0xe9c2be87050e0e))))) (q (q (q (q (w 0x5416247a381d2 0x117c34a8675058b 0x198421d8249048a 0x9ac01884a5040e) (w 0x784140850b060a 0x1a8c35286e30dc2 0x29540a687070c86 0x1ae42be80e9074e)) (q (w 0x9165a58910829b 0x5ca124cb1f111d 0x168c38d445f91c6 0x1dea321c6990cee) (w 0xcd436e477b8e66 0x1fb631887ec91c7 0x277a482c63111c5 0x1ab2484c6c70da2))) (q (q (w 0x3ac1e4490b8dbe 0xf2422b850a8793 0x24c627c8516921b 0x202e40582d713cd) (w 0x252a499c6c3133d 0x4124a0c6c30d92 0x19e439141058d8e 0x251c36a89c09287)) (q (w 0x20442884945820a 0x21a40d988a09023 0x67c0d488669293 0x18fc58a419f9292) (w 0x1c9454f41a98c0e 0x13842ba85ce8c7f 0xf5419783229293 0x125e0db8496929b)))) (q (q (q (w 0x2a4acc3eb1609 0x2faa4adc4e309ae 0x1a9c28547298e52 0x68c09449618d36) (w 0x12442df497181fa 0x19fc3b044918b82 0x1d5e33f87568ec3 0x1eda3afc67f0ebd)) (q (w 0x19fc3d947b78cfe 0x1d6e33f875a8f67 0x97a3d7c67f0f5d 0x19fc523425f8cfe) (w 0x3fe33f80fe92e7 0x8c212cc67f04b1 0x15242da42318cfe 0x201c15b84ce8cff))) (q (q (w 0x241215bc7b512e6 0x185c14544cf8e6e 0x18142f887fa8517 0x244c19a821d0c46) (w 0x269c3a789a503de 0x2a54568851d1272 0xf0438786670356 0x1b3c36586cd0b2e)) (q (w 0x1c3e30f89f48d9f 0x1b200dc01b1381 0x1b636186cd0d9e 0x174410e86190c01) (w 0x218c3f583f48c33 0x1b60d583c100da 0xf0614082770d21 0x2142267c6af099d)))))) (q (q (q (w 0x272c00a800b0022 0xe160da83848d9f 0x160a3fdc1d1081d 0x160e38187070dc2) (w 0x201e12880250499 0x278a431c6a514f1 0x5ca4bac6c30d8a 0x2b6a4bcc2850506)) (q (w 0xcac5b4497b83c6 0x26a61948ad49307 0x26f62c785890ff9 0xc7c4e5c2151571) (w 0x25da4eac3350646 0x1c8a4e5c3231396 0xca441c49e594d6 0x1b04075850a9073))) (q (q (w 0x26ac297899693cf 0x20428d899693db 0x26ac4f689eb0d8e 0x11fe244847f090a) (w 0x180201dc03b089d 0x3ec18844858c26 0x12260d081288623 0xc7a398c7310e39)) (w 0x179a37dc31d0df6 0x407c5e9101e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8412530502476195242009),(1,77380661434358721370620077),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(13,136353737015382),(16,7674638256168252850309),(26,16644759672),(29,963883583378350217),(36,8523251546600273993878),(52,900812294652559497),(53,1080969475564830864),(54,4685909879624235917343),(55,72845418376549429549342860),(62,108313439240333),(64,981902380337037398),(65,16107888853),(66,114859759342597481028755488),(67,954842292349575193),(75,113260906135695),(78,9408979022454189686972),(79,1148557009375109293),(88,77077913330981370322133154),(90,631422266007399388426418774173),(99,269902968788186869195566759980),(101,77077913385040509440196770),(104,5030552625516973389041000359534712),(109,55616491367525793297211525),(111,86321931657268),(122,5172633490890096238072543470485671),(127,14905446628855839596585),(130,14362787961),(138,968373436358566035),(141,126458199482454),(146,1761387),(154,8892375605650314944687),(155,9408924972660920434854),(159,76773873955536453938405523),(160,9224371956933029240979),(164,9408924972110828871846),(165,139652339015766),(166,9445872501803636400285),(167,120897230824728158263427102),(168,9408924972660920205478),(169,77077913371529712034717864),(170,1117025214377287800),(172,703187724824897537175839735820),(187,1148548762098712766),(188,5172638446277990141194655717916862),(189,708130115216726802933680914454),(190,136351656697976),(191,1441187618040832017),(194,62871189992352237745176712),(199,12986944727638081798161),(204,9187550532977523703905),(207,711654512695975969),(212,631419243840446821342454792354),(228,9408924951217557463185),(237,8117535783463230546077),(238,16107888841),(239,77077913385045457242562722),(246,959372835784401053),(249,10773348923201055662084),(258,810742502202318980),(259,1026915284316102788),(260,1026919682631049348),(265,77077913371520365246292130),(275,819750800968704134),(276,1035923583082487942),(277,1035927981531652230),(279,348491185511912385671640094802524149088418),(280,19949194611138482535448580),(281,9150670547930928717944),(285,9445872508951535780027),(288,136903560601686),(290,1035937876733272169),(292,900803498021822473),(298,4464580457792821968916),(300,19949194611137382822494212),(301,108312969494662),(303,1806001728584532012),(306,633898146676441616215547707565),(308,73752887558569537844977832),(312,4464580475937112850464),(314,15436677175),(323,71333560125763489279221905),(324,1121528814004404279),(325,1071983720276877513),(327,5172640921855320734684142732902562),(328,604183655728356383366185123981),(330,1085494517078286505),(339,131957436235919),(347,17614096561584327188230061121174118446),(350,5152348602382944499075917903282326),(352,62870599741582824055120008),(354,8634058124478226407589),(360,7822234725107067043972),(367,9408979025203169960124),(368,77380661335251488196714671),(375,17047388247),(381,11806479192865621934111),(383,9408961006405741690977),(384,846777897163456660),(389,828761848849604741),(391,4612172442925433061408),(392,11437260579115939127321),(393,141304224751742),(413,73751596286481079238598804),(416,9187325324955051303060),(420,1337626270712234020),(422,1004420928631717918),(423,1004420927826411550),(424,15680200859556904206344),(425,9408924972110828986569),(428,9298023808193998979227),(430,1121513419029667974),(431,1153061707239088283),(433,1099002567986733211),(434,4949482416688578056024804088381572),(438,17047388281),(441,9408807852679108116639),(445,1148557009912430780),(450,12987070831177568362525),(451,8892384591956164354210),(452,1098981675520925859),(456,8633927506343123763357),(471,1135012671898681500),(474,136903426383968),(477,959366236432547868),(479,40546078726349731936860903593536077972),(480,8892402627796626940069),(481,72845455265533976401526924),(482,77380661164111953577566384),(483,131956026753228),(484,7859209291242790887558),(487,8633945526239057166495),(488,9408893426020367302818),(492,16711581748),(502,633902378470167539338148495518),(503,15436906723),(505,9445881522748867313852),(522,9002857885867424759941),(523,77380661420845722727334094),(524,887298196832829572),(525,896305396087570564),(526,950348591616016516),(527,124804368744580),(528,1035953266741813289),(529,1144052860663341242),(540,954875284611965060),(541,1026932878649892996),(546,1157494381789249600),(551,963883583378350214),(552,1035941177416278150),(553,1035945575462789254),(554,1035945575865442438),(559,594282856124500891624589729940),(564,66498484090639526938181777),(565,9445881521099398168751),(566,18858582120),(567,9445881522748665798861),(568,72845455265533977341075596),(569,9445881521099398045855),(570,8523224525002509770911),(571,15053020595190753755202),(573,923326993851793540),(575,235),(576,932334193106534532),(578,8892402627248280846502),(579,986377388634980484),(580,10330316306611169271816),(581,119860593524899),(583,579420320474669516182225436829),(584,1585320401457225760),(587,11806208974138261053457),(588,9408924972110828724393),(595,7564052382712339865754),(599,75264413966151874183225470),(602,1148554810352263352),(603,1711436585125814325),(606,1035950524204638342),(608,8560320698775009263749),(615,1139547611097129129),(617,4746623650774252489188737853563013),(620,981886983952621719),(639,981902380739747986),(667,1843353),(668,2039961),(669,41210611658986026705897795244264685713),(670,235299515310100),(673,9445872513900143747292),(675,626470506292979722898237571232),(679,77380144830940816776732848),(682,9408852908469007302810),(685,9003002018100078477460),(687,4612122919271846379549),(689,4686035998005518393373),(703,9445872508949925167261),(705,5192923329947888899567644306800796),(709,1148557009173881022),(710,631422266450121243997699850400),(716,37782916796576829731733536),(732,9445881516150925017278),(733,62870636653085369849487496),(734,4612172460519766851664),(745,7859159753297432559764),(748,73753367372096930460377261),(750,9445854496203099398328),(751,12986944724889504325663),(757,1062977070777794724),(760,1071984270166614182),(762,9003074085041173471396),(763,5192928283521324121560996096958642),(764,9445818464106941358256),(765,16711745622),(780,1071983720276615337),(796,1148554810352246968),(797,52896666541324006669254792),(798,1135037413527748780),(799,1148557009912447198),(800,1076461478293684399),(801,9445881518349948297423),(804,1121500773102297223),(805,1639370194458083372),(806,9445818464107209556049),(813,76473561146694288360972484),(815,1135039063399366828),(816,1080994217999302828),(817,1135039063399170220),(818,1121499673590669476),(820,8560320698775009566884),(831,8265145769249180598430),(832,1144046262788145326),(833,1144045712428351662),(871,1008926177124515936),(885,1144052860663316666),(888,9150490359409638965264),(893,69520245219352135872135336),(896,5192923331761572821935160869372066),(899,1153060608667254972),(901,12618009843414641926169),(903,1117020816196051064),(916,9408979012007553851551),(919,963859941059395735),(920,9408965514403885097150),(933,1148557007496159389),(935,1121527164602982497),(936,5192928278685214803058177340702882),(937,3481897),(938,1035925232349929606),(939,1787965337157812228),(940,9445602263833815408807),(941,1751958533056086060),(942,8449437548707872874653),(943,1823994134176776196),(944,1842008532686258180),(945,7748447747163028619411),(946,229252201357332),(947,5192920853161189796119410466226348),(948,3514653),(949,3547445),(950,8449437547608159789189),(951,12986944727638283100185),(952,544758000333941088814342766726),(953,10330415389651731947542),(954,10330613566177009647636),(955,8412724170455587283040),(956,9445881516150320775343),(957,77077913344508114605703313),(958,76473450434700800018350225),(959,8781695141208057831625),(960,9408884439714182586569),(961,9445881521099398504670),(964,2629913),(966,3514649),(967,3547417),(968,4462669916623847844076646281920645),(969,16980549752),(970,9445881516150522241214),(971,70126147096801536703266948),(974,3547423),(975,3252517),(976,9445872506202152771741),(977,77380587606841781669765277),(978,9445881514501254660255),(979,9445881516149314142367),(980,9335178530960543547549),(981,12986944728738600034329),(982,3547433),(983,1769972931565568044),(984,11806208975237504303121),(985,1783483730447679532),(986,14499618272979467206722),(987,1819512527466643500),(988,1387144422915022868),(989,12986944728738600050713),(992,9445872513900143747260),(993,77077913200374231879377053),(994,154485410668564),(995,3121461),(998,8781695141207319584934),(999,3449143),(1000,38387453493361538668937248),(1001,72845344589573134576918664),(1002,1153058409375342773),(1003,77380661380308926490812592),(1004,12986944727638752886815),(1005,70126220762165797121491079),(1007,11806208975238309609501),(1008,1148557009375502556),(1009,109960961769604),(1011,9224227824150620070042),(1013,3547457),(1014,1139547611097137321),(1015,238048294379556),(1016,8523224525002509721750),(1017,4464580495728322191401),(1018,1139547611097522360),(1019,9408663734191356371094),(1020,14942340130748496445506),(1021,77378373754336014173970577),(1022,14610298737421724516418),(1023,11806479192865823432736),(1024,119860996194508),(1025,77078245219249011094184093),(1026,5172611206758950477435745191829649),(1027,8560118009301034123397),(1028,8301958157414907936913),(1029,869296994543542434),(1030,42540427911505465998566319173846450333),(1031,604186074354943536044875022504),(1032,1589822351347335190),(1035,1040457421293019305),(1036,711647912471830561),(1037,954852191243387012),(1038,711652310518341665),(1039,981897982155882520),(1040,32039854998555396720312336),(1041,1143994578694602878),(1042,633902378470239620021729198242),(1044,3514721),(1045,131951194325124),(1047,3416421),(1048,1711436584387518493),(1049,4612122919272651685917),(1050,963850593599782998),(1052,7859137233649826865285),(1053,9039706321523815121043),(1054,70124486754712069675851909),(1055,1035908187637710950),(1056,1540314091997552710),(1057,684627416702812184),(1060,529893651406141811864989008023),(1061,1153061709319880894),(1064,1008886589873487968),(1065,657604719426961424),(1066,67102393593621030745907350),(1067,2531609),(1068,563003283292266521),(1071,11806208975238779363357),(1072,8781695141208258961583),(1073,1153060608667254963),(1077,1387164214124421140),(1078,8892375605650516271279),(1080,9408924972111030313161),(1081,116558031536260),(1084,10330361346455935025169),(1088,9335097462319832539309),(1089,1148557009375518910),(1094,1387164214594281513),(1100,9408961008055680303288),(1105,9408961008055679910057),(1107,84122639171612),(1109,864776896871931929),(1110,1026930674324283433),(1115,1067469673342738564),(1118,42374254129622143326086140134291800236),(1121,574474002033391393989526339718),(1123,8449599694789079015572),(1124,711649014467035166),(1129,4706091024657542299553403883536518),(1130,12986944727638752878617),(1133,1148554810352263394),(1137,9445854496202495025321),(1139,77380587633871626576560285),(1140,604183654732200676539210301577),(1141,9261364524271848161428),(1143,9445872508950931800237),(1145,77078282130749907755303060),(1148,633898146528692003997742284960),(1150,633901773084911518939671339176),(1151,1878056573977665577),(1152,9334921796642577686697),(1154,9445854496203099005097),(1156,16644882519),(1157,9408979022453182972082),(1158,4949452701291341583086985149694086),(1168,17047289943),(1176,999919528229519510),(1177,17047289977),(1178,1117012568181407864),(1184,17047142521),(1185,9408965504507206680751),(1186,16644751542),(1188,77380144799411770892746909),(1190,7121267464103569645718),(1191,8560329705973257527465),(1196,77077212287142677800280218),(1197,8634089656273022886021),(1200,1022438075987951764),(1203,9408893443614701092999),(1205,77380587633871627382128813),(1207,633901773896676373164203933900),(1208,10330568530181138620424),(1209,262470492037476332793191841836),(1210,17047535737),(1211,631420148985217471730276384918),(1212,8744747577974843482260),(1213,8634116660276118233255),(1214,1697892797807820832),(1216,1116972980930379896),(1217,824258249356419222),(1218,77380661380311127124476073),(1220,73751264213560905203613829),(1236,9002857885317668872356),(1246,119687567288493311217205314),(1253,5172593862300327173842513933123734),(1258,616564868735153834017265303702),(1266,631424986680973997978596769954),(1267,8117526774614708363397),(1280,5132068674705623946038599567777845),(1281,855785096552554646),(1282,6936804533563372576901),(1283,6383316631413488566420),(1284,3383639),(1285,3416445),(1287,229256563753020),(1288,4612172460519766851616),(1289,4612140935322375135264),(1290,1153061708313116883),(1291,544759509646406076895413289100),(1292,9445881522748330311893),(1293,56826191963905616159858828),(1294,1387141674135953433),(1295,76473745654672370307825840),(1296,139654688579710),(1297,12885884992),(1298,1253496),(1299,62870636653085369849487502),(1300,983064),(1301,9408979022452780179644),(1303,9445881521099398504638),(1304,1148548761762881695),(1307,1253472),(1308,9408668240539762811030),(1309,9408668240540568117398),(1310,2398355985748044546068),(1312,954869236693827710),(1313,9445872508951536042172),(1314,16980549684),(1316,77077913407565104177053858),(1317,9408924976506190790818),(1318,9002970478057333629075),(1319,77380144655278989490192553),(1320,6936804533563641110676),(1324,139654620708951),(1325,1441256888481480736),(1326,1053947328648847525),(1327,3416373),(1328,29319919505397767626555414),(1330,8781695141206178586793),(1331,9334881264245931221140),(1332,7010591510958125162646),(1333,9408893424920318804130),(1334,2398346974700163596320),(1335,9408979025203170181304),(1336,72846340790327503502999688),(1337,1044936279962443912),(1339,569516195697485668369336287366),(1341,101166009729078),(1342,633898146676301985933656662152),(1343,72845197092194933510815880),(1344,9408965508355497320607),(1345,17047289911),(1346,10330415389651463372805),(1348,17047691390),(1349,16712114376),(1351,954842290202222633),(1352,229252201357348),(1353,176475643224100),(1354,2398355985748044578848),(1356,9003029041897000100018),(1359,1153061709319880926),(1361,5111771407403575510474127448834244),(1362,9335106447525834768546),(1363,4612122919274463854624),(1364,4612122918174146920480),(1365,1121496924677243028),(1366,136903493091352),(1367,9335106447525364908189),(1368,4949487354846733167256305503748244),(1369,9224471039422762541239),(1371,89464348029142593159110694),(1374,5192893616363044901254203937390749),(1376,10330361346455935041553),(1377,9445818464106941382829),(1378,1544788004811014176),(1379,72845455256526777146785932),(1380,1153058409375260853),(1381,9003056068993060806820),(1382,2213847997219260776468),(1383,1148555905367113890),(1385,9224471039422963835027),(1386,9002857885867559002276),(1387,16711868616),(1388,63475173286816934754680979),(1390,8633945525140149616802),(1391,13423263871),(1392,64383048328718116948459667),(1393,11806208974137992675345),(1394,9408830389920510238877),(1397,7379454324941129851014),(1398,9002839869819446468756),(1399,66499000599473590939918484),(1400,1148524020133961878),(1401,1121500773102297238),(1403,1148548761561579679),(1405,1139516820879220884),(1406,14363033727),(1407,1080949676032860181),(1408,9408924972111030050985),(1409,11806479192864883712025),(1411,16712073312),(1412,62870636662092569238446216),(1413,14228570199),(1415,963857191877664901),(1416,66497856833787026402869393),(1417,16712114228),(1419,136904298643510),(1420,9150553435095270719608),(1422,16644841592),(1423,900799093062967305),(1424,8633945525139679756445),(1425,9445881521098324426911),(1427,77378373727311667630825632),(1428,896317493198864519),(1429,1144046262788087982),(1431,995397782700515474),(1433,5192876272810673208979631618916509),(1434,16712016084),(1435,569509848836932697064733999257),(1438,5192893616363044919269153611989152),(1439,8523251547150365376687),(1440,123709353558040),(1442,9408708773487305965734),(1443,846777897163235461),(1444,66497856896837421320347796),(1445,1035937873579024425),(1446,105014636109975),(1448,1153061708313157822),(1449,77380661366797577248817318),(1450,77380144857962415681773744),(1452,6789226075723526119559),(1453,8523224525002509566087),(1455,67102393539577835217404049),(1457,8449437547608159715461),(1459,77380661434325732129390767),(1460,828762948898250902),(1461,17047412862),(1462,9003029036947452944562),(1463,631420148985217473379543826582),(1464,8855301943827497287845),(1465,42207938353528343586404865519989735572),(1466,1148518522441425049),(1467,5192928284428055190603983178080418),(1469,6494006103054195196039),(1471,73753367372096930460573897),(1472,9335106449725394895010),(1473,1135011022027219100),(1475,1071984270167023814),(1476,17047683159),(1477,1697892797807722528),(1478,77380661380303427791585442),(1480,633902377769191254640641196191),(1481,125355601207437),(1484,4624934140076169162931527503552660),(1485,1878060425221546020),(1486,1153061709319749822),(1489,12986944727639021322271),(1490,5030641754480161663230886806749332),(1494,7121271975400583717014),(1501,62871780364728738858016908),(1503,77077913200374231879385247),(1505,1026918033095172228),(1506,10330424396851120906248),(1515,435807185773826451725500874887),(1517,77380661380308928101482672),(1518,76774722469722402436710526),(1519,4624934147632914851794182187778205),(1525,9445881522747390484639),(1526,16913195132),(1531,1139516820879220900),(1542,1148557009375576286),(1546,208915598762076),(1551,1711436584052072507)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2728370,get4 s2728370 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2728370 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x173a113c043044d 0x2e2c36c49978ae6 0x27ae171831c9357 0x25ca4f6c69f0639) (w 0x6ec1fb49ef86fa 0x27ce023845087ef 0x13dc175811315c1 0x1ecc107875693ff)) (q (w 0x3dc0808760841f 0x28b61948a02941b 0x1ffa519c045089d 0x15843d547ff8376) (w 0x63e2ae818e8f57 0x25ca4bec97d0db1 0x2b620bfc17f0996 0x6f43d84a3585d6))) (q (q (w 0x1ca62d38728947f 0x65c01f82a10451 0x291e0e287f707d2 0x239e39e83a711cd) (w 0x22a445f87f71141 0x291e2d38a4694a7 0x1c8252ac5a70ef5 0xbda52bc3e90e66)) (q (w 0xe745c64a6386ee 0x2dd446840b5816a 0xc840f18b6e94eb 0x29e623f832b05c6) (w 0x299a543c3a31731 0x24f2533c0dd0656 0xcac1904a7594ea 0x1bce1b786f2951b)))) (q (q (q (w 0x9aa54bc2250c05 0xc841e683d303c6 0x2a3254dc47f063e 0x18740a84a8d85c6) (w 0xabe15787b2953b 0x2a86309866b170d 0x11fc1eb88e514d5 0xabe15a82ae91cb)) (q (w 0xad632786290bd5 0x1eca1b8c37105e1 0x8a23d9c3b9077a 0xd545244ab5807e) (w 0x78413e8b8d153e 0x11fc36f87c1056a 0x65c26287229493 0x30e09f80c2898b))) (q (q (w 0x4fe0f281e30639 0x12162e8866b0909 0x225255cc3d70e3d 0x1a842f34a7594ea) (w 0x174430985e69577 0xf4623f83d0957f 0xf3a135c47f04d5 0x11fc55843cf88fe)) (q (w 0x1d9e23f87669563 0xe42557c47f155d 0x11fc551439188fe 0x2b4623f8adc9547) (w 0x2cca56cc47f1641 0x11fc47c4adb88fe 0x297623f8a5c91f3 0x2cf2535c47f14d5))))) (q (q (q (q (w 0x11fc5c04add88fe 0x2a9623f8aa495c3 0x2dca573c47f1721 0x11fc5bb4ae988fe) (w 0x2be623f8b6e95eb 0x2a4bbc47f12ed 0x11fc008400b88fe 0x5623f80148023)) (q (w 0x8ba4b3c47f12cd 0x11fc269422f88fe 0x32e23f80ca89a7 0xe1a247c47f091d) (w 0x11fc147438788fe 0x163623f858c851f 0x151a0efc47f03bd 0x11fc55e454788fe))) (q (q (w 0x1d4623f8750957b 0x2092380c47f0e01 0x11fc406482588fe 0x201623f8804901b) (w 0xb124adc47f12b5 0x11fc45e42c588fe 0x275623f89d4917b 0x25ea4f2c47f13c9)) (q (w 0x11fc4e5497b88fe 0x24a453a89d288ff 0x22845ba88be9253 0x4441f48a99152) (w 0x5424e5c00b002a 0x194c2f44a758c3e 0x17aa582c62b03ee 0x2c3631581f70ca6)))) (q (q (q (w 0x104c20683cd1015 0x2b844058b26962b 0x2b9a58dcb15071e 0xfac3bc447388e6) (w 0xc740c188489643 0x11fc13582e906ce 0x11fe1bc86f68307 0xc1a424c1b710cd)) (q (w 0x2922592c1e503c2 0xfac4a14a498e4e 0x2a1e3ae8a869287 0x2c9e0f1872f0641) (w 0xf9c535839114a1 0x2cb60d3886494a3 0x9aa598c04d0251 0x9aa599c2c3059e))) (q (q (w 0x60a59cc3e507be 0xf5c20582bf0596 0x212c26185b48307 0x4400b42cb973a) (w 0x210a59dc00b002a 0x2cf644280d501ca 0x1a3a5a1c2ab14b5 0x2d3e30f866b059e)) (q (w 0x1fc25abc3cd04d5 0x1aa44a74b5d85c6 0x2d963128b618fe2 0x9425b7c36704d5) (w 0xf4c5ab4b739666 0x44c08c885096af 0x11741748b7296ef 0x18cc10e8b650fe2)))))) (q (q (q (q (q (w 0x1cf426a85ce88bb 0x2ce442a826a89ab 0x7943f888fa96cb 0x2d8630f8b6096e7) (w 0x18ac32786b71575 0x8241264abb8a86 0x13443414b79900e 0x2b6c15f8ad896fb)) (q (w 0x2aac48342bf962a 0x260256dc1e111be 0x180a58ac1190226 0x2e0631188c39186) (w 0x2ba25c2c3e70e01 0x2a6e1718aed1536 0x6525c3c7431209 0xec1284b8b854e))) (q (q (w 0x9ac167845d0077 0x253c1528b2b097e 0x1aa419186230be2 0x1b7222ec32105d2) (w 0x19bc3004b8f8c46 0x2e562b389349723 0x200e1358acf1005 0x35409c883b0609)) (q (w 0x85c128483b85ce 0x169449a42178586 0x13562d284d4972f 0x2f5a5cfc5ab1269) (w 0x128c21c4ba180b2 0x1f6e31287da8947 0x37606e83910601 0x17b42f4802f116d)))) (q (q (q (w 0x1f6e02e87da916f 0x52166c2cd1741 0x29ba5d0c5670aea 0x19c449a4a6f8d5e) (w 0x2ea633e8722974f 0x17aa5cac5751729 0x2e7a5d5c651084e 0x19cc3b34b9f8b66)) (q (w 0xea5d7cad9073a 0xba42f884bf1666 0xee10e87f116c2 0x2e02599c1391301) (w 0x1c4c2f84b61843a 0x1fc610e87f10646 0x106a5d8c857024d 0x188c3f84bb39652))) (q (q (w 0xbae17589808fe3 0xc921f1c3e310a9 0x137434b485587ca 0x2ede0d18126976b) (w 0x1b725dcc13d02d9 0x78c12646b18d62 0x23c0554bbd83c2 0x19e41f5884a9783)) (q (w 0x16445f589fc978f 0x2f262c988d90b0e 0xcbc58d86df0305 0xa54557822e8307) (w 0xa5607e8bb6845f 0x2e725dbcaaf0e09 0x2e7636f871d0986 0x21e2560c1b91581))))) (q (q (q (q (w 0xda417b4bcb8372 0xc743ac86fa979b 0x2f3e33686048eb3 0x29aa5e8c65707a1) (w 0x8125e9c8830cae 0x152449a4bd584fa 0x220c5e8868e97af 0x17b25e8c1df0cd6)) (q (w 0x1a5a217c42f0406 0xe1c21382c509a2 0xb162f485e70dc2 0x245e48b8611138d) (w 0x946539880b04a1 0x1f0411d86a10589 0x162a162c64f0d6e 0x18745e8458b8cf2))) (q (q (w 0x2f4607e88d88d6f 0x162a5eccb570639 0x162e570839f07a2 0x2d5a162c6290589) (w 0x443f149019202 0x4fa5f0c0150016 0x8545bc4be387aa 0x215c17b4b79865e)) (q (w 0x8ee11d838697cb 0x2d3a5e7c43f179d 0x109c32d4b4f8cae 0x2f9e2b687048cb7) (w 0x19bc336848b04d5 0x1a8437086e30332 0x9aa5f4c6550cae 0x4d43838bef8cae)))) (q (q (q (w 0x2fc638286a10dc6 0x2a720aac61b02a9 0x2fce561831508b2 0x2fd632b82790d1d) (w 0x1dfa584c2c91611 0x19cc412477f8cda 0x1c7a5fccaaf0752 0x2094535867117ae)) (q (w 0xfcc38286570caa 0x2f5e39386df120e 0x20925fdcb9f17d5 0x6b445a46858d0a) (w 0x1a1632b868497fb 0x1a84371813504d5 0x17d630985f497ff 0x30064128679155d))) (q (q (w 0x2092601c3150c09 0xea46004c058cf2 0x29414d82dc8753 0x16cc5f0429b815a) (w 0x13c0944c018b56 0x30260e980aa980f 0x218242ac22310a9 0x7ac1784c0b8cf2)) (q (w 0x3042a884fe83d7 0xba455983670183 0xb7e35782de8aa3 0x20e2498c5a91261) (w 0xca45ae483985c6 0x2eae3148baa96bb 0x25625e7c61d179d 0x1afc3d149598b66))))))) (q (q (q (q (q (q (w 0x239e35d88e68f47 0x10ba52ac1cb14a9 0x18743bf442f8d7e 0x2c9e0f28b268eff) (w 0xafa401c3911005 0xcd43f842bf865e 0x2c6e1978b1a8fe3 0x2fe25f4c61b17d1)) (q (w 0x1a2c3424bf98e4e 0x1a2e5928ab08d0b 0x2942486c6c11219 0x2c945744a518652) (w 0x2d61ee80b49563 0xea0c1c72b0305 0x1cd45d7403b8c3e 0x8be30f822e8e57))) (q (q (w 0x118c23082170cc1 0xb9413584a50876 0x1414082070712 0x1aac28585e50ee2) (w 0x15f418286a50e12 0xe9c07483010d76 0x5363d1814c842f 0x2d2166c1c10599)) (q (w 0xe8439540b58e6a 0x29ec0968b2685cb 0xdea096c30d15b6 0xa3c57a8a6b0cba) (w 0x2d9c37d83e9025a 0xb8c19682ed0e4a 0x1c1c3718bee825b 0x1a52230caaf0e0a)))) (q (q (q (w 0x2c52231c4d10cea 0x1a9419245e580e2 0x1cae2ce8b968cbb 0x28ca3b8cb2108c1) (w 0x186440b803b097e 0x2ce45af8b648077 0x1e8e09e81928c33 0x221240bca5f05e9)) (q (w 0x119a519c1b50376 0x2ea253dc1290096 0x173a574c5b307d6 0x135c2e74b21838a) (w 0x2d9e456891096bf 0x108448c860b1235 0x2466307891c8843 0x27e04f8a6b1105))) (q (q (w 0x2fd4300869b0e05 0x19ac53583150cae 0x1c0e36f87271106 0x29aa48dc6a9063d) (w 0x24763938883169e 0x247648e81e70931 0x264a3bbc7771391 0x2d3e4c889c98c16)) (q (w 0x243a5cbc0151191 0x4de0f181e7026e 0x4400a800b083d 0x1a8434d8704883f) (w 0x2ebe29789b29753 0x2fd45eb4bef93fa 0x19ac3818a6b14de 0x180a381c7271106))))) (q (q (q (q (w 0x241c4398bcf06ba 0x2400781e303ce 0x21fa5ebc61d0026 0x1b345f74bf580aa) (w 0x1e4c30e8bd70e06 0x1e4c381892097af 0x2f5c4768bd702aa 0x251c1a287f49243)) (q (w 0x27d2490c3f11242 0x2fbe4d68bd78a5e 0x303e07b8bb105e9 0x24844cc892117dd) (w 0xed61da89ae9243 0x1b72583cb0713e9 0x24e44a9873b0666 0x24843c986210a5e))) (q (q (w 0x1b7419989368c43 0x2fbe3c989510e76 0x18845f7861b1331 0x15f43d046219242) (w 0x162e2c58a2a8f43 0x241c4cd86b71711 0x1cfc4fa46b793ea 0x24844af86b71457)) (q (w 0x11b409546218c42 0x1b7c4b58a1888db 0x19dc39146b78d72 0x24ba4b5c3e91243) (w 0xedc1f489630fbe 0xdae1b580fe8fbf 0x24be0f281e30641 0x5ca310c6c70c41)))) (q (q (q (w 0x29250cc07101ce 0x62609e818912b6 0x16945f7c08f032d 0x174430b86689823) (w 0x26bc26789ac9827 0x257c3dc88ba982f 0x238e31188e28f73 0x11723dcc7930f72)) (q (w 0x188c19a87f114e6 0x28041794a73843a 0x4ac0258a7312be 0x2dcc22e4a018f1e) (w 0x8742f983350fe2 0x23644b589fc88bb 0x161c2c8845d126a 0x1bfc500882d0b7e))) (q (q (w 0x3c407e87b90df2 0x15e42b485570a1a 0x2f2237fc57d1156 0x24823dcc79311c6) (w 0x24d446c89fd0fbe 0x1ee437c83131176 0x16fc46a85870b22 0x1e343c787e9105a)) (q (w 0x15e445586ff024e 0xc4e2ab857d0ad2 0x1c1436f88e314b1 0x1144a746f98f26) (w 0x82237fc62316c2 0x1f7e12688070502 0x1e343f483f712b9 0x69446247f1824e)))))) (q (q (q (q (q (w 0x9ec59c87f1103a 0xc741db87df0556 0x1aa40f385d10e12 0x14bc07886ff0d42) (w 0x188c267833508ba 0x9ee10e87930a1a 0x53a19ac91d13e9 0xcd45c4414f84be)) (q (w 0xc4c37c827b04bf 0x24d213dc621182e 0x9aa189c5690af2 0xda417942998532) (w 0x704160427b84f6 0x218c141826b0756 0xedc43f832505d2 0xda41fc83f50136))) (q (q (w 0x3c42ab84c90df2 0x16fc2e088d90096 0x6ec14a812b024e 0x1ee4471890712be) (w 0x1112160c21d0f26 0x3c409381bb0d9a 0xb0412f850d08ba 0x297c3c688290fca)) (q (w 0x1884376827b0f96 0x273c2678b0684bf 0x24aa12fc62104be 0x188412f892d099e) (w 0x9ee5f4870484bf 0xb0649c852f126d 0x238a12fc25f128e 0xcd63c98b1d0e72)))) (q (q (q (w 0x251a1d5c21d11a5 0x188412f8335162e 0xcd639d88e284bf 0x202c40386250a81) (w 0x253418e8b1505d2 0x241c10e832f07aa 0x14340c18a58888b 0x60e3c98335120e)) (q (w 0x19402c85d10755 0x10140eb825116f2 0xe841cf838f15c2 0x8741978b1b0306) (w 0x1e4c19a8445120e 0x1e4c19a8a2b0a1a 0x1663c983350e1e 0xec1cf8b7915c1))) (q (q (w 0xcbc2948bf105ae 0x2caa01dc7410ae2 0x1a94300894f0c82 0x60e10e87051752) (w 0xc74403803705d5 0xfec202825114d2 0xec0c1838f15c2 0x15c42c5821d065e)) (q (w 0xcd448387411636 0xcd44d780590e1e 0x2e3a01dc7930a1a 0xec4a383430e76) (w 0xee310879304be 0x1662b485791675 0x6220c1c27d04d5 0x2c9a0c4c071038a))))) (q (q (q (q (w 0x1b1c01d425197c6 0x2274267889a8077 0x188401d888b0d8e 0x9bc1fc403b8daa) (w 0x248a12fc37505ee 0x1945e0426f8a5e 0x1ae42be8bb685d7 0xdd60e9877c866b)) (q (w 0x122c00880150831 0x25f21d5c4370862 0x40460344058376 0x10ec002835c888b) (w 0x193c50f89610972 0xd761618b910caa 0xd721dac3b51315 0x186c406822f0432))) (q (q (w 0x15f4230866f0a5e 0x1e8210cc6af0e6e 0x1abc2be83a104f6 0x2f9c400422f8e6e) (w 0x1b7c5e3833484f7 0x1adc602833486bb 0x273a1d0c6df0afa 0x2fe42bf443b8d8e)) (q (w 0x118636389ae88bb 0x27d225cc4250a15 0x1b544a344cf8d8e 0x22ec39383a10ae3) (w 0x1b34363890713fa 0x1184267803b019a 0x133e3668a2108c3 0x1fd411782190689)))) (q (q (q (w 0x2bfc48183a08433 0x186c09b8702845f 0x1abc39286d7045e 0x19dc2d9863e845f) (w 0x2bfc481835c8743 0xd7402c45798e4a 0x186c44181370e02 0x3345e383a10af2)) (q (w 0x16639286df0d5e 0x16d21aec6d51279 0x2e022bcc47908fa 0xd1419a897b001e) (w 0x18543a786dd0cf2 0x1adc3a5852f0ba2 0x1c942be8705072a 0x86219ac6df0d5e))) (q (q (w 0xcd44b7861b026e 0xe541f6835d0af2 0x22bc2be874b0e0a 0x1c94297822f00b2) (w 0x143429584cf0dbe 0xec06686cd018a 0x9ea02cc4610d5e 0x2f1c1d08aaf05be)) (q (w 0x1c9436f88f10d5e 0x8be36b83b48433 0xb2c53586571359 0xea41bd87050ada) (w 0x1abc286822f0b6e 0x86439286df11e2 0x26cc01d80cd1162 0x2c2c02c84610d9a)))))))) (q (q (q (q (q (q (q (w 0x1b1c496403b80b2 0xec492826f0076 0xac01380a48077 0xec363889c8057) (w 0xee01d8891155a 0x23ea02cc0890149 0x1aac18e42198d8a 0x9ee304880684df)) (q (w 0xb2e16b83390815 0x20fa19ac1031581 0xd5c35643458da2 0x195c13c869286bb) (w 0x2ec443543958976 0xea606681af0743 0x28a21dacbe50255 0x1f143ba43ed8dae))) (q (q (w 0x17aa230c377019a 0x189c3e082f90a0e 0x133e36f87e10c9e 0x141e0f388db11f5) (w 0x24da267c4cf0c71 0x1b5c28685f3025a 0x141c1478936825b 0x14bc26786d5025a)) (q (w 0x20941ca8a9e825b 0x166c3c1428f8ce2 0xcee071833a872b 0x2b32267c3dd0f4d) (w 0xce418145078206 0x15fe0f081e50736 0x3b22c5c0fd1599 0x1a0c34945b5816e)))) (q (q (q (w 0x122e245841c8c43 0x29aa1e2c32f0789 0x1fe407f46239586 0x18fe0d587d881ff) (w 0x1a841cf839b101d 0xe7e32785431486 0x6522a1c2c904d5 0x9e416e4683811e)) (q (w 0x1be61c488de8d5f 0x5ca37fc91913b9 0x1ea2148cbdf0522 0x283222fc57d08be) (w 0x14c542470380a6 0x1ce608187728e1f 0x1cee06780c90ec1 0x119a3a0c7270ee1))) (q (q (w 0xb2a3a5c62d0856 0x1d3e1cd89010e7e 0x2b92316c62d0cd1 0x464192476189ea) (w 0x1dce1bb885e8ee3 0x1dd626884dd0015 0x27aa3b8c2250ee1 0x257a3bec21d0652)) (q (w 0x266a3d0c7370e7e 0x1b444c947a78d8e 0x1b34096899e8f53 0x1e9c39b85330076) (w 0x219a096c9990f52 0x85a39bc1b5037a 0x99413542178db6 0x1b9437381350bfe))))) (q (q (q (q (w 0x19ac0ef871d0d42 0x26ea132c3d70e6a 0x2b642054125824a 0xa0434286608db7) (w 0x19941bd82df0bc6 0x2eb216fcac915ea 0x6bc2af437b8666 0x85416b86da8bc7)) (q (w 0x836106820e8cc3 0xc82107c645096d 0x1b1c4d0468585c6 0x1e9e1978a688db7) (w 0x1ee60db81a310d1 0x1ee446281a110dd 0x1f6602383248343 0x2ae23f8c529135d))) (q (q (w 0x14ac46647f58b36 0x162e066858a8ff3 0x201e44e852b1121 0x2682405c6c711e9) (w 0x154244480d9712 0x1d862b587608913 0x17fa229c51508a5 0x106228ac6770892)) (q (w 0x2872407c11f022e 0x6409348258706 0x18542ff40198252 0x11c242485f8ba2) (w 0xe040f540479542 0xe060d9855e83d7 0x23e2158c2b11041 0xd5c2fb44858e8a)))) (q (q (q (w 0x103413c826b159e 0xb861eb82e10822 0xe1a036c37900d9 0x17de37d841105d2) (w 0x482431c6391365 0x6dc5714867816e 0x222e3188a7090df 0x22ae0f181e70c05)) (q (w 0x249a462c8f50886 0xe6407748d38d8e 0x189e31386b081df 0x1f8a358c2d71779) (w 0x2400788730a5e 0x230a471c9070026 0x230e0f381e3001e 0x3c00480130fc5))) (q (q (w 0x240630e890291f3 0x23ec48086c71189 0x238c36288f991f2 0x784314866891f7) (w 0x1f1c418490183ce 0x19c422885169063 0x114638f87210d46 0x237c1cd86bb0df1)) (q (w 0x79c0f08aca8df3 0x7941dd830691bf 0x1fda0f2c1e1001e 0x6dc43c4919823a) (w 0x247608e861890f3 0xec2490c07302d5 0xec61aa826107b6 0x2d12493c0fb1581)))))) (q (q (q (q (q (w 0xb8c1938af10086 0x174e07185d29257 0x2b8a4a6c05b00b1 0xa341e5494f837a) (w 0x25ae54489fc8797 0x4a24b7c7450c4d 0x215e08182f110ae 0x179a4b7c33312dd)) (q (w 0x1b1c4e2497b8ca2 0x27ae08b8bdc93bb 0x28062bd856b0015 0x283605b80bd02d5) (w 0x2876066838305ed 0xaea50fc54d0289 0x1d7c3df81011662 0xfd414687b70f5e))) (q (q (w 0x2dac4ee47af87f2 0xd640b947b792d6 0x12bc42f435982da 0x2e420d44af8ba2) (w 0x69c3d840b9805a 0x1efe3998bda8f63 0x161242fc6591769 0x2a9a4b5c4790906)) (q (w 0x15d43c84a2b8b22 0xa94135479188fa 0x3b600280ec94e3 0x1a5c34a828314e1) (w 0x2d440cc4a7186aa 0xe7433787668333 0x13742a7466f95b2 0xb1c570823a8a9f)))) (q (q (q (w 0x29ce3288abe8477 0x47428b4a858756 0x18b60fe862c955b 0x1c8a557c7350f05) (w 0x194c55f4acb9716 0x1c24343870495c3 0x8ee39f823a8e0b 0x24b4469851b1249)) (q (w 0xb6c3fd43d987b2 0x19c42d68c0c8e13 0xf661ec89228ff7 0x1d2a469c1c11239) (w 0x142a220c05d0882 0x1af421584f701ae 0x165e2cb87ba8e97 0x2ee2076c00d01d9))) (q (q (w 0x1b9420b47bb8ad6 0x1af421b855a882f 0x16e639a85b8886f 0xfdc1fc83bd13dd) (w 0x11ba1fbc1bb05f6 0xa9454f446f8e4e 0x1c9c36f871f0e02 0x292c4f247018d72)) (q (w 0x248e1528680923b 0x9e61aa82790531 0x25320a4c69b0291 0x2e240a5429989be) (w 0x137e0da88328297 0x20ce07980f90ead 0xee61de83b90eb5 0x18023adc447152d))))) (q (q (q (q (w 0xc1418a8a6b1246 0x1d8a492c2e30aa2 0x1d8e17183050632 0x88c43082a50649) (w 0x113c5bf8924925b 0xc9425f8355002a 0x1afc17185d10c06 0x1a8c1318013001a)) (q (w 0x2fc05d84fb09ee 0xc54182492589fa 0x5218ac2e306aa 0x10e44f7c6630efe) (w 0xbe42f685e9094a 0x17442a88a030726 0x1a8c13180070d7e 0x13f405f84fb09ee))) (q (q (w 0xc54492860089f7 0x1afc2e880bb09f6 0x545bf844e862b 0xc9425f8b2b022e) (w 0x1ba400686030c02 0xc543568acf06c2 0x4c35f85d105c6 0x27ba27dc26304ce)) (q (w 0x22dc2f685e9094a 0x36405b8a0305fa 0x1ba41b084fb0ec6 0x1ab41b186e306b6) (w 0xb8c2e88263062a 0x1e0437543158d7e 0xdfc45843638906 0xa2c40644fb92a6)))) (q (q (q (w 0xd8c00a86e50d02 0x36405d88b70d5a 0xa0c32983090cca 0x22042f685e9094a) (w 0x1744111826b0402 0xc5400986bf05c6 0x17a432989228517 0x1ab413582fd0e2e)) (q (w 0x2ec49683250642 0x4c35f82e3016e 0x180430184bf062a 0xc2205dc5d10516) (w 0x1afc10085e90506 0x196c370801485fb 0x108c486880c86c7 0x2fc22786ad06c6))) (q (q (w 0x1904496832d022e 0x2ec17e826b1816 0xa2c3018601097e 0x17440068013062a) (w 0x2d8a05dc6bf05c6 0x1afc101842f116e 0x9ac27f8b6c8517 0x22dc32984830612)) (q (w 0x80c21785e9089e 0x179a18ac6bf000a 0x193c5ff87050946 0x112c4968681154a) (w 0x8943018601008a 0x220435f82e30eb6 0xd8e05d88730ba2 0x218433d844f0c05))))))) (q (q (q (q (q (q (w 0x22dc1848aa50446 0xd8c0028203085e 0xd8e35f82e30ba2 0xc24331839304d5) (w 0x17a445b843505fa 0x80c21783150bda 0x21840f182250836 0xb8c2e886010bfe)) (q (w 0x2dba18ac0bb0d7e 0x19e453580c1154a 0x22041b1890b0dbe 0xc5435f82e30ba2) (w 0x96c3ad84388183 0x198c55185e90406 0x2b3c35684ff08fa 0x2ec35f82e30ba2))) (q (q (w 0x30618a866b0182 0xbc45b875b0831 0x174410082fd0bda 0xd8e05d86bf05c6) (w 0x2ca4211c32d1019 0xb8c2e882250c06 0xd8c06080bb10e6 0x10e4211828a8873)) (q (w 0xd8c17185d10182 0x106c217844e8183 0x19ec4968603008a 0xb8c2e880c10446) (w 0x30647883150176 0xa2e48189011185 0x4218ac6bf0bb1 0x1ab427a83ab12f6)))) (q (q (q (w 0x113c022832506c2 0x9ac35f82e30bfa 0xa2c2e88135062a 0x106209ac66d0182) (w 0x1f8a18ac5ed0982 0x8941b0c3150406 0x1afc05d81350c06 0x4d6060828b0ba2)) (q (w 0x89420d82030629 0x1afc2e886010bfe 0x108e060828b0176 0x1afc18a82031055) (w 0xbf428285ec862b 0x1c5c53586ad0402 0x11449683251656 0x174418a82250c06))) (q (q (w 0xa2c05d86bf05c6 0x20d2060c4230182 0x1d6c21787b70d9a 0x108c06081350cd6) (w 0x146c060c0bb0ba2 0x174405d8360826b 0x4d447681350d7e 0xa2e2268a96826b)) (q (w 0x2c1c9866d0cc5 0x96c21a83090bd2 0x1afc2e88419005e 0x17b4101887285fb) (w 0xd8c1358a9905fa 0x180c2ff88ab0446 0x4d405d86bf05c6 0xbf62e880c10516))))) (q (q (q (q (w 0x88c5c886fd0cc5 0x2a6427c826b0d5a 0x22dc21a83090016 0x106c10185ed0bd2) (w 0x2ec35f82e306c6 0x110c2e8828b026a 0x2ee06082fd0892 0x240f088df06c9)) (q (w 0x4d417e84430176 0x1afc2e880c10516 0x3062718c088177 0x2ec30b86131331) (w 0x8041d283088177 0x1b9c0d441358d7e 0x806156814e8353 0x2282145c6c71319))) (q (q (w 0x4345ad42ad8346 0xd8608f8b5a85fb 0xb8c57689771561 0x354072882a86c7) (w 0x21ec0d388d086cb 0x1af41d585e68727 0x106601d89a0874b 0x106e35e842b15c1)) (q (w 0x1bdc146849312e5 0x21460f83f907ea 0xa3630a84ae810b 0xfd6481861d026d) (w 0xf5c1e886c911c1 0x1c341fa82188847 0x74e0e9877a8433 0x65210cc21911d9)))) (q (q (q (w 0x4dc48143f58276 0x10be47c88e2826f 0x52a21ac9011205 0x1aec2bf414b8dae) (w 0x112e39a84ce8873 0x792226c6b11205 0x11422941e58d82 0x114e3608a4c889f)) (q (w 0x1e9a05cc1e10171 0x1b0419d447d87a6 0x72e0e58c108677 0x1d3a1bac57706e9) (w 0x1c9c00144398872 0x124e37287f48007 0x153a251c3431115 0x1cfc16244af8c52))) (q (q (w 0xa3e393828e858b 0x1e4216fc72505bd 0x9e45384007800e 0x6a635081a8897f) (w 0x1862267cb251535 0x1cfc1cf44f98382 0xd8e5928362873f 0x198227ec0c9181d)) (q (w 0x97415844ff865e 0xa46074829084bb 0x21212ec25d056d 0x182c4ec4085982a) (w 0x139c3df42b193c2 0x14162138a72856f 0xe5639986e50729 0x153e2b3859d1641)))))) (q (q (q (q (q (w 0xbaa2a8ca6b1719 0xdf424b42eb85b2 0x86610c8a6a86fb 0x1a8456782970c01) (w 0x4e4005882a8aff 0x1d143ea459d827a 0x15162a286f48bb3 0x1ec2f6c6590959)) (q (w 0x15dc1d381728bff 0x182e1938bd88c07 0x2240ab81b310e9 0x4ce0c981970266) (w 0x2af20abc0750531 0x13b41e141b38666 0x29a4582826a8533 0xf0e18f82e91236))) (q (q (w 0x6fe2d581bf0f45 0x185617183291311 0x185e3358bf314d5 0x1866372813d1595) (w 0x196e396866b0331 0x198637285ab0e3d 0x270a331c73517b5 0x14a43a6466d8d8e)) (q (w 0x4aa10bc14d042e 0x18f233dc1270e06 0x1bea142c2850956 0xb542a144ab8c82) (w 0x11e424185808a87 0x164c408863e8c83 0x1a060398ac68c7f 0x1dba309c61304c9)))) (q (q (q (w 0x2b3c55946ad8ac2 0x17f439146b184d6 0x2142e145fd8a2e 0x1b8e03a80a88d7f) (w 0x198a374c0fd0a21 0x105a37bc2d70c3e 0x9a41c344178906 0xb5c1cd86bb0476)) (q (w 0x9a652188fc8477 0xf62241c61d1319 0xe6c1ec46fd95a2 0x6540ae84708e07) (w 0x295a0aec08d0382 0xcac1b147058cd6 0x15ac577469d8d3a 0x1c7e47983d88e2f))) (q (q (w 0x14bc12884851359 0x1212392c33d0a4a 0x14e4392899911da 0xcf42c68a82890b) (w 0x8ec2094725926e 0x18bc2ec474d8736 0x3ba392c7250bb3 0x23b41c48b250a5e)) (q (w 0xcf439280130012 0x14bc4d640ef8d6a 0x121407783899332 0xf1a077c53907b2) (w 0x60a242c5750ace 0x119453f84a3053e 0x10442098355097e 0x1d141a182d7089a))))) (q (q (q (q (w 0x1b3452041838c5e 0x21c3e8429f9342 0x21c2c889a0810f 0xf744d94087876e) (w 0x23342c588b08e4b 0x21c392819f1342 0xe74141868f0cce 0x12fc26484eb053e)) (q (w 0x18bc208841306d2 0x21e29287450a5e 0xf340cfcb0b1341 0x16440dc855e853f) (w 0x104e4d088771162 0x1bec4d386d31271 0x26c420989b3096a 0x10341c7838d06ae))) (q (q (w 0xb1c1c382db053e 0x1d142978183010e 0x21e29788f10a4a 0x67a0c1c6d51341) (w 0xe2429780870666 0xa945be408781de 0xa7e1fe868f0d2e 0x267a043c525010d)) (q (w 0xf541eb88cb0ac6 0x22bc5c1899d0bee 0x2b7448285470bba 0x1d1417683330366) (w 0x1b544c641b391da 0x2a2c0d98ade854b 0xd5e04380ef0712 0x264413a866b0519)))) (q (q (q (w 0x267c54581b3126e 0xe363358274851b 0xbfc03f85870301 0x264c0d280fb0146) (w 0xf4436988cb00e6 0xb6c47683b707ba 0x1a8446d827480ff 0xe34025807f0e62)) (q (w 0x1f24108835080ff 0x236c44686091326 0x103c350836905ca 0x175447687450e62) (w 0x6945e2418183de 0x1fc0c083dd1196 0x2d203fc2db071a 0xcd4465898d069e))) (q (q (w 0x6064cf88ed124e 0x7241db83111195 0x324067820d081e 0x21ac0f5837106d2) (w 0x1e6c52f87cf111a 0x21d416d807f0f32 0x26544b287450302 0x25e203fc1ef133e)) (q (w 0x14745df84bb0cfe 0x22f433182ff0d1e 0x264c0aa866b03be 0x262c1b480c50da6) (w 0x1e1c52f888d10d6 0x16dc3a286d700fe 0x17544cf86ed11da 0x4cc17f845080ff))))))))) (q (q (q (q (q (q (q (q (w 0x2634465834f07ba 0x3c408180fb0ed2 0x158441283a90f96 0x1fc45780cd0706) (w 0x24441ab899f051a 0x2a2c0d989370e8a 0x1fe07780870712 0x1fc1a186310db9)) (q (w 0x21c1c48a8b0e8a 0x3be1a187ec80ff 0x3bc2fd812d1315 0x21c1c4807f133a) (w 0x14ac4c7407f87da 0x8bc297807f045e 0x1ea44c6407f80fe 0x1d14359851d0bba))) (q (q (w 0xa2449b40879316 0x17344c740ef8666 0x264c541865b0cc6 0xffc49b80ef0da6) (w 0x1fc0438333080e 0x14bc4b78b0a810f 0x21c29785251342 0x21c292819e81df)) (q (w 0x3f41bd88cc81f7 0x66c1d0412d81e2 0xf5c13287588267 0x297c446836905de) (w 0x74443b8ac10f0e 0x4b409980cd1162 0x244c4d289a11346 0x1b74292869f04a2)))) (q (q (q (w 0x1d1407d83330a6a 0x14e403f80870c5e 0x3be043852f01de 0x3ee292852f15f9) (w 0x11943448a7d0c79 0x824251412d89ba 0x21a099c00500ba 0x29bc4d940fb81f6)) (q (w 0x27540c381d68303 0xf5c55c8ad90506 0x19402e822b078a 0x129423340658a6a) (w 0x32c31e8133097a 0xa8c03284a30502 0xb5c09687df0d2a 0x1d14292862f089a))) (q (q (w 0x228c34c84b50c72 0x19840eb40658686 0x824205877515b2 0x67a096c4eb07a2) (w 0x128c096827d078a 0x1a5c34784650ce6 0x6045d7863900ca 0x14bc226852501f6)) (q (w 0x3bc29a834305ae 0x1fc29c80870c5e 0x1961f682ed0e8a 0x1ea203fc5d907b1) (w 0x1d1435a807f0bba 0x19603283d9067a 0x1fe2fd85250481 0x21e1c4806580ca))))) (q (q (q (q (w 0x26fa077c8311439 0x2b3c1b340fb8d8e 0x3ea096c26b0846 0x266404389f503ba) (w 0x60650183d88267 0x46a0cfc32707b1 0xdc191411b8d8e 0x124c0a541b38072)) (q (w 0xf5c3ca41c98e8e 0x1b1c0e480810296 0x20fa040c1330e8e 0x148404041c98d8a) (w 0x77630e88c48103 0xf4c1c386590c41 0x7ae23c83cd16ae 0xf62104c11708f5))) (q (q (w 0x84c08d420d8162 0x148429488f106da 0xa2c040c1330102 0x8ae36289928423) (w 0x2044c585190421 0x84639a89328103 0xb8413242418266 0x23b409982411266)) (q (w 0x161c1c042418662 0xf5c44185b9133a 0x73c45786c3133e 0x2cfa0e7c1d510ea) (w 0xb8c19d8ad107f6 0x73c1ec41d58662 0x23b4099824103aa 0x8ac4c58081131e)))) (q (q (q (w 0x7561eb8932839f 0x1b0c4cf88830455 0xe6c134424183aa 0x94639f83270872) (w 0x8f41b88833055d 0x1e3c3d6876b1582 0x9240f786d9109e 0x26544b2891116ce)) (q (w 0x8f64c88875111e 0x264a134c32f149d 0x1b0c362899f0c26 0xa0611e827591da) (w 0x22bc0e181d11196 0x1af42ad42838ac2 0x232c2a0823d0513 0xb4c1c3807d0276))) (q (q (w 0x103c0b9816f05b6 0x23b406280cf0506 0x1584457898b0aae 0x7541348241133a) (w 0x2d9a03ec98f111e 0x69411ec46d04ea 0xa0e4888249111e 0x21d412481b90479)) (q (w 0x9a4488807d0e12 0x1584457888f03aa 0x1f64c78241133a 0x1824122886d16cd) (w 0x8b4124846d047b 0x150413d880e8493 0x9bc078850b04aa 0x13fc23e816113da)))))) (q (q (q (q (q (w 0x924488832f057e 0xb1c4c5855703aa 0x158445788ed15b2 0x21d40dc8241133a) (w 0x92a124c88f131e 0x150440780270062 0x11f44f6826f0a16 0xc6163832f09fe)) (q (w 0x24444c88b670fe5 0x314018826984ea 0x262c2ab81d50492 0x23b403e8ad906d2) (w 0x9044ce8561115e 0x22c1544031931e 0xafc134408b8442 0x1f41b4803103a2))) (q (q (w 0x26742b088af11da 0x21c09981cf0482 0x4cc1088081131e 0x1bc2728be08063) (w 0x1c456c84710f76 0x1f616d88ed1432 0x232c0e8c7c31265 0xaa433989328423)) (q (w 0x84456c82210126 0x24e46581d511da 0xb1c1c38ad91691 0x4740cb42118386) (w 0x2c2a085af012a 0x1dc03c813b04d6 0x4ee0b9816f0e2e 0x9264cf85870195)))) (q (q (q (w 0xda41ce86c3154e 0x1f443a81b90276 0x262c4ff80930fc6 0x26744c7888f03aa) (w 0x232c10881c30482 0x22c3f1409391da 0x267c43a867300fa 0x1e3436189ff1796)) (q (w 0xda456c853d1316 0x8440e1891103aa 0x4ca03ec1d111da 0x73c04080870126) (w 0x9242df408b8062 0x1b6442688290b2e 0x6944768261047a 0x1cd438482808127))) (q (q (w 0x2b644cf813b83aa 0x23b404580930d86 0x263c0998241133a 0xc40e7888f0102) (w 0x267c39a87088117 0x24c361828315b2 0x70e44781d511da 0x70c465821100f9)) (q (w 0x4cc476808b019e 0x73c4478081131e 0xd3c145407d8062 0x232c476899f016a) (w 0x4cc06281c30d86 0xc40e78081131e 0x30042bd898a8117 0x232c361899f016a))))) (q (q (q (q (w 0x22c03e813311da 0x267c067813a80fb 0x24c36181c315b2 0x9044ce88ed00fa) (w 0x223c040898f0266 0x19ba018c031039e 0x264c39a83c50c3e 0x1b0c3628275133e)) (q (w 0x22bc01882d711da 0x9044ce888f10b2 0x2044c78133039e 0x1f60f6898a8063) (w 0xb6c2058369154d 0x2bc42c3818703ae 0xc9c39a858d0162 0x22bc0d785611266))) (q (q (w 0x267401883d900fa 0x73c44781d50482 0x20409988ed131e 0x1f62b088b08063) (w 0x102c16581df0ea9 0x15e403082088117 0x18a4142863d014e 0x75c27586950d26)) (q (w 0x2c45788187025e 0xe6419387350b1a 0x8841c58387072e 0x78c56882a30542) (w 0x2b445ab8b3f12ea 0xe5c171832703c6 0x2d14487860a8127 0xb8c19383970126)))) (q (q (q (w 0x2d1409f808a8127 0x1edc1eb87351256 0x20409986c30126 0xf6417183270062) (w 0x217c30e81ea8117 0x160a049c3d709ba 0x81c32b80930a12 0x1054162840b02c6)) (q (w 0x2bec3a6823b04a2 0x1aec21c839b17ee 0xb8c04586f90e7e 0x20409983d9064e) (w 0x1b1c4dc40318062 0x22e36389b48103 0x2172049c5391121 0x1b3444940a78fde))) (q (q (w 0x2d660586b08163 0x263a097c5ab0f45 0x262a09dc52b0a5e 0x4ec11741638a6a) (w 0x70e17789a08277 0x2e6a0e7cac50a21 0xf9c59f41d183de 0x7ae099895c83ab)) (q (w 0xf620cccc030331 0x287c0b540018002 0x58e295816283db 0x8262ba85670015) (w 0x70a108c39102e5 0xe24359869b11b6 0x886292898a8387 0x26320e1c1c30d66))))))) (q (q (q (q (q (q (w 0x2b5c117c99d0076 0x177419b861b1592 0x8ee16083890386 0x14bc29284191361) (w 0xcdc30d8ac90476 0xb041c481c30bba 0x88628e82208477 0xe2430d83e90cb5)) (q (w 0x1fa11ec2c10276 0x14bc48842418d9a 0x90454442499226 0x8f430b88ca84a3) (w 0x90409b82510cb6 0x70c2ee813b0c36 0x298211ec2c10712 0x664561843d0992))) (q (q (w 0x186c335865b14d6 0xe240e185dd0582 0x69403f80fd0b26 0x2a2409d83ed047a) (w 0x4de1c4861b026e 0x8f409b806d1445 0x70c2ee83330476 0x186c36b8ac907b2)) (q (w 0x1b6160813b0712 0x4de45880e505a1 0xe24036872d04a1 0x4ee414853c80db) (w 0x3341c187c50e71 0x60e0c1806c8333 0xf620e1c5331345 0xfac0ca423b8682)))) (q (q (q (w 0xe44490423d811a 0x1b9409e89431006 0x906005848a827b 0x13c2128c1ad1171) (w 0x142ce816d00e2 0x906008824084d3 0x60e4c585250305 0x60c297851d0549)) (q (w 0x1b5403f406d80da 0x9be19f83d88307 0x212213ac6cb134d 0x12140b9427b835a) (w 0x2b4046808f0d5e 0x70401780270056 0x150c010402780e2 0xbe1cc83d88057))) (q (q (w 0xf62140c35b0dd5 0x16cc2624283882a 0xa9625c8540851b 0x23aa157c5b317dd) (w 0x18743e642bf8d32 0x2ac01080668583 0xb2e2a28084858b 0xf6215bc61d056d)) (q (w 0xde43e242d181d2 0xb8657983d885a7 0x2a9a172c2e707b1 0x13342cc42e78ab2) (w 0x3a410842ef8c8e 0x84635e8a8481d3 0xf6217fc9491001 0x7fc1ec43118746))))) (q (q (q (q (w 0x7d60fa83d883ff 0xf62181c30307b1 0xc2c1ec4307860e 0xc1618283d88617) (w 0xf62191c32d07b1 0x38c1ec4327872e 0xc2618483d881c7 0xf62180c30107b1)) (q (w 0x28141ec432d9436 0x39607283d88663 0xf6206ac0d507b1 0x3641ec40d381a6) (w 0x38607083d881b3 0xf62075c0eb07b1 0xce41ec43338d82 0x7e60fc83d8866b))) (q (q (w 0xf62194c32907b1 0xb8c1ec432b8656 0xcde17683b285c7 0xf620fdc1fb07b1) (w 0xbb41a542038406 0xcee17683468673 0xeba102c2ed0409 0xbb41d6433d85da)) (q (w 0xbe617c83d8867f 0xf621a0c3a707b1 0x19941ec434395aa 0xd2e34583d8868f) (w 0xf621a8c39107b1 0x2b241ec43579556 0xd9e57883d886b7 0xf621b6cb4707b1)))) (q (q (q (w 0x2bb41ec437b96ea 0xe1e57c83d88703 0xf621c4cb6907b1 0x4541ec438b96c6) (w 0xe3647483d8822b 0xf620edc1db07b1 0x2f7c1ec438f974a 0xe5e24783d88723)) (q (w 0xf621ccc3bb07b1 0xaf41ec439b8c92 0xe765cc83d8857b 0xf621d0c3bf07b1) (w 0x1d741ec43a38b1a 0xea63b683d8874f 0x1e5a1d6c83d07b1 0x20141ec43af85da))) (q (q (w 0x5360a683d88767 0xf621ddc3c907b1 0x279c1ec43bf9072 0xf264d483d8878b) (w 0xf621e6c98307b1 0x299c1ec43d3945a 0xf7653c83d887ab 0xf621f5c8e707b1)) (q (w 0x133c1ec43fb951a 0xffe59e83d887fb 0xf62203cb5d07b1 0x20ec1ec440d9006) (w 0x104e54383d8881f 0xf6220aca5107b1 0x3741ec44199152 0x27e04f83d881bb)))))) (q (q (q (q (q (w 0xf6221cc77d07b1 0xb7c1ec42918522 0x7960f283d885bf 0x16d201dc2ed0075) (w 0x174c1ec444d85da 0xd66176835888a3 0xf62232c2ed17a9 0x24ac1ec445388a6)) (q (w 0xd8e1b183d888fb 0xf6218ac31507b1 0xd941ec4135826a 0x3b617680ec86cb) (w 0xf6205dc0bb07b1 0x180c1ec448b8c16 0x124e34283d8891f 0xf62251c61507b1))) (q (q (w 0x1a741ec4217842e 0x4de09b83d8896b 0xf62117c2ed045d 0x3a41ec413d827a) (w 0x26bc03689a681d3 0x1a9c07a860485db 0x145433b8a650d42 0x2e5a07ac4490b5a)) (q (w 0x10321ecc0110016 0x29225cc3511622 0x105421c44bb80c2 0x152424f8934897f) (w 0x1336364893e898b 0x2522267c6c31045 0x4e441541c5838a 0x153c2d382fe89e3)))) (q (q (q (w 0x16a438d42ff8e66 0x2ec00044ff8dca 0x110c3128a648a13 0x7b60f681728a23) (w 0x179a162c4ed0589 0x109e21386510c52 0x85c22f86a30721 0x85e1a082d10afa)) (q (w 0x1bd425b849b0c95 0x52c4e0439186f2 0x1b2c4dc806d08bf 0x14cc4d0449b8e1a) (w 0x9e434745399382 0x120c13245419096 0x25544df811b11ea 0x1944e04483820a))) (q (q (w 0x1964df89550906 0x161420f864f0749 0x270c42c8892883f 0x1b1444b44839166) (w 0x156e36388928a8f 0x141623c850508a9 0xebc20e84d10881 0x10ac21a84f70482)) (q (w 0x7244c044418c52 0x157e28d811a8393 0x52a2b1c6c71165 0x116428d855f1542) (w 0x15f42b4841e88b3 0x13dc27a8240883f 0x157e28d808a8483 0x15e616b8735095d))))) (q (q (q (q (w 0xc922afc5290abd 0x160e2338039006e 0x274a2c5c0450fb1 0x1a1c391458d8d86) (w 0x130c20f447388e6 0x292439387e10d1a 0x18a4215864f08de 0x16cc0bb441f8a52)) (q (w 0x110627a84408987 0x32c48e833d0fcd 0x1b942b585490a9a 0x146c0a544f594d6) (w 0x166620f814a8b2f 0x251408d8b010295 0x46a2cec52f0a36 0x46a2d7c51b1826))) (q (q (w 0x165c27a800b087e 0x1401284670a0a 0x10ac35e8435040a 0x16bc22c851b0c52) (w 0xce437d443f8b3a 0x46a282c7350e26 0x166428d843f0836 0x146c4a284590a36)) (q (w 0x161c0bb443f8a5e 0x166605d811a8b2f 0x24ea21fc43f0a36 0x1b2421f851b0d8e) (w 0x14bc28d8944887f 0x16be33881768b3b 0x141434b44bd897a 0x17ac35482770782)))) (q (q (q (w 0x2c3420d86530bce 0x14c421586bd04c2 0x167422c852f0c52 0x20d4023811a8a0b) (w 0x1b1c24189ff01ce 0x16742af851b0a62 0x160a241c459083e 0x104233455f8b16)) (q (w 0xb0c10a805d0552 0x19a413582050ce6 0x10ac2af86a905d2 0x141453584590c52) (w 0xc92020c59d086a 0x91c11f84670172 0x10ac35e82050786 0x141453584590c52))) (q (q (w 0x104433859d086a 0x2e6298851b0906 0x11aa11fc4bd08a9 0xce411482478e6a) (w 0xc9411f84670486 0x19a435086a91236 0x10ac02088670172 0x14bc28d86290a62)) (q (w 0x1414535848308b2 0x119a020c59d086a 0xb40118669047e 0x18a42158041000a) (w 0x141453584590a36 0x2d2011c59d086a 0x10d428280230ba2 0x140c2ce86290d7a)))))))) (q (q (q (q (q (q (q (w 0x46a011c51b0296 0x231c21382410efe 0x10ac35e802312c2 0x16742cc843f0a36) (w 0x304c48440238a36 0x14bc28d80231382 0x2d6535871c8083 0x146c4e080bb1211)) (q (w 0x270205cc52f0046 0x2e44a2411b9212 0x27f205cc52f0a36 0x1e3c53d423f8196) (w 0x16fc0e7882d087a 0x1f0453187a0839f 0x20b43b58bcd019a 0x3344fe85910b7e))) (q (q (w 0x22ec350841f035e 0x15f42f381e909a2 0x1af432782b50626 0x273c51486290856) (w 0x14bc01189c10a52 0x90e2ab80b90a36 0x1a5c2bc84030955 0x131433f8b9f0e3a)) (q (w 0x27f44a380cb0e6a 0xcdc515850706aa 0x6bc066896b067a 0x27044e78629028e) (w 0xad61b489fb0aae 0x2b6416386750d21 0x161c2d789fc8787 0x6ec1aa8aa71456)))) (q (q (q (w 0x24d41e18a23067e 0x22ec2b5857b0466 0x1aa42e885e1056a 0x273c5148629086a) (w 0x155c28d89c10a52 0x14bc011824313f6 0xad613e83690172 0xf0e13e835d067d)) (q (w 0x69443f8bbb11b1 0x1cd44fe8a2b0372 0x24d456c82c708c6 0x15ac0b281690466) (w 0xcda0b2c3690aae 0x109c1e1816506ba 0x18a435e8435056a 0x270429489cf1452))) (q (q (w 0x90c4fd85010a36 0x9f405c852f0046 0x16140b2833e82d3 0x152c14086e7084e) (w 0x10d413e81690d42 0x273c51486290d7a 0x27ec28d89c10a52 0x2e429780230486)) (q (w 0x1524515823e82d3 0x59445d8585035e 0xda44fd8557139e 0x19c42cb85be82cb) (w 0x216c49a89fd1052 0x11fc2b583551456 0x288c19e833f0376 0x17ac322865302ca))))) (q (q (q (q (w 0xda40b48bab0cd2 0x28a4314842b086a 0x146c4e08529139e 0x8c12189fb0aae) (w 0x11ca0b2c0b90a5e 0x16fc1db88d90b0e 0x1fac41487ff11aa 0x28ac42e885b13fa)) (q (w 0x19141bc81bb08fe 0x1c742a48ba682d3 0x8fe1e887350196 0xf3c20489ff0675) (w 0x24d417582db01a2 0x6942b5887f11b2 0x132445d819b0372 0x16442de85e31422))) (q (q (w 0x5a44af823f13fa 0x17ac35086450ca6 0x10ac21a8bab0cd2 0x273c51486290a62) (w 0x155c28d89c10a52 0x14bc011824313f6 0x8120b2c1650172 0x236417582db09a6)) (q (w 0x66c0dc81a510fe 0x15c20b4c9350466 0x1f5c35084c51572 0x194c13b85e70d2e) (w 0x2e2439a842b0d7a 0x8c28d89c102ca 0x6620dcc6290a5e 0x13d445d8947035e)))) (q (q (q (w 0xed20ccc9fb0ad6 0x12bc48f82db17ea 0x6bc1c180cd0af2 0x27ec4e788bb0b0a) (w 0x3f40e7423f8e6a 0x112c39088d90b0e 0x15ec0b489350ce2 0xf440cc8233047e)) (q (w 0x10d45c487350372 0x273c51486290856 0x2e428d89c10a52 0x14bc01182430aae) (w 0x2120b4c16503d2 0x163c2c485c3014e 0x283c55387e5104e 0x5a451183790376))) (q (q (w 0x90c4fd816503d2 0x273c4bf8a290aae 0x14bc01189c10a52 0x972053c0b90a36) (w 0x1dac43f8371031e 0x2144ff885d01a2 0x164c1fc85c311b2 0x1f94413858f0b12)) (q (w 0x27a44bf8a0f154e 0xf2c1fc408586f2 0x5961bc81bb0ffe 0x288c05c83791525) (w 0x1f1c1b841698046 0x125c0b280c70de6 0x27fc068887f02d2 0x16443da88d90fba)))))) (q (q (q (q (q (w 0x25fc2ea858f0b26 0x1564186837913d2 0x28a40dd80850aba 0x146c4e080b91446) (w 0x14a42978023139e 0x1bcc26580c682cb 0x1dac414885d0b82 0x31e12b83710f96)) (q (w 0x1f942e0825d07f1 0xbc43e58a5f1052 0x1eba0b4c1bb06f2 0x21bc24b82f7019e) (w 0x20b43f5878f0ed6 0x31c0b484cb0b82 0x31e0dd84fd06f2 0x231c4b084270481))) (q (q (w 0x5a6053842b0d7a 0x35c56680d117a1 0xce453b4199818a 0x1104002862d161e) (w 0x13dc213877f01a2 0x664463896102d2 0x15740b280c710fe 0x10d42ea80850ab2)) (q (w 0x25fc298842b0d7a 0x29c28d89c113d2 0x14bc4e78a290376 0x288c05c83790a52) (w 0x63c4de40058046 0x14441487570b82 0xbdc1da87cb009a 0x134443f8169018a)))) (q (q (q (w 0x27a44bf84c909d6 0x288c0dd84fd06f2 0x270429489cf1452 0x2e428d852f0046) (w 0x31e54880b8810b 0x14077c0ef1175 0x31c3f283f90556 0x2e41bc80850b3a)) (q (w 0x273c5148a230376 0x16294852f0046 0x144fd87e114b1 0x146c29780231382) (w 0x2aea002c1e9014e 0x3ba042c39f0e7e 0xcbc205841102c2 0x1104463857116ae))) (q (q (w 0x273c5148435095e 0x7a428d89c10a52 0x18a4053808513f6 0x2e429780230d7a) (w 0xb5c0fe842b161a 0x1cd452c40c7800a 0x146c4e080c701df 0x31e2978023000a)) (q (w 0x21fc5e588170f0d 0xa7a0b0c55f09d6 0xcec0b083d70802 0xf5c52c4161923e) (w 0x594369894682cb 0x584077840a82cb 0x9dc232874b1302 0x59432985e70d52))))) (q (q (q (q (w 0x314102841b13be 0x14c406383af118e 0x1af42158629014e 0x270405c81e9000a) (w 0x28a429489cf0a36 0x251a077c52f0046 0xe0c1148507064a 0x22ec076844d035e)) (q (w 0x179c354816501de 0x106c32980c513be 0xebc10288c704c2 0x270429489cf1452) (w 0x1404289fb0a36 0x1af42158629014e 0x14bc06380b90a62 0x1dfc48440058046))) (q (q (w 0x14016896102d2 0x14bc01189c10856 0x1602080a70a36 0x111439d402d93ea) (w 0x1c545c240418cf6 0xc8c16f40858dbe 0x10840118244814f 0x2e639987948047)) (q (w 0x12da063c1ff0611 0x3b61bc83f904e6 0x2442077c57b08d1 0x58636389150a36) (w 0x5860b08249123d 0x59603880e502e5 0x43e02b810f0261 0xb2a0b4c25d07ed)))) (q (q (q (w 0x1c1a0ccc4b306f2 0xfe20d7c73d0682 0x244a04cc0990136 0x1b344e0409b82c2) (w 0x2d7a0dcc9fd02c3 0x1b44e541cf8b4a 0x105418e423f926a 0x1b0c44f424385c6)) (q (w 0x227c361889c848b 0x187427583c08493 0x207c26e8ac284af 0x3d45a689310e2a) (w 0x1444160844302a6 0x19ac4448a6b0c3a 0x227c3638893111e 0x54e2a3889b0d86))) (q (q (w 0x227444a85230161 0x213c3f586be8163 0x213441488471416 0x19603289c484bb) (w 0x9ce36b80311289 0x14e41f886c300c9 0x94e129809a84ef 0x262a0fdc1fb0135)) (q (w 0x149c13b427d8a4e 0xa7e36289a68503 0x9dc140851f1315 0xa0608883cc84ef) (w 0x2c241d985bb0819 0x1a643528304856b 0x9dc2868272858f 0x9de364893884e7))))))) (q (q (q (q (q (q (w 0x1bfa165c6c91279 0x9cc51240238046 0x93e127809a84e7 0x16b428a86a1155d) (w 0x187c25086cf05b7 0x23dc0ef89850dee 0xb7e335873509fe 0x1a8428b82270c0d)) (q (w 0x2abc50a83db07ae 0x19ac2d684490b72 0x84c4c742278e6a 0xb7c27f82270d9e) (w 0x89e47b87350cd6 0x89c4da806d0875 0x1b416589ce844f 0xb7e160898e8597))) (q (q (w 0xb2c3358511131d 0xb2e03689cf0116 0x16c43fb88411369 0xb7c4da42eb8b0e) (w 0x282417588d10dd2 0x10f42c386a9108a 0x245c36c866b0c0a 0x1b44e785d10596)) (q (w 0x1c745a185f885bf 0xc2416889a285d7 0x2adc45a81e906d2 0x68c581823707f2) (w 0x7bc16881d8846f 0x12a42ed80a912c2 0x268c3228285094a 0xae443d84e50d22)))) (q (q (q (w 0x1c9c4e882370556 0x1fac3d6882f05d6 0x68c36c884f108e 0x16a446880970d9e) (w 0x26c33580f50b62 0x1aa4350822712ae 0x17444e382cb122e 0xb7c105806d139e)) (q (w 0x1b44e7808b112a 0xc2412b898e8153 0x1ec443d89a305a2 0xdfc42788b50fd6) (w 0x1b644e8836906f2 0xedc39381a312fa 0x27940bb878311a2 0x174448b80a91502))) (q (q (w 0x19ac47b86a10d52 0x1b44e782cb0136 0x2a644a822712ae 0x766088832b070d) (w 0x37c08a810f1301 0x2cca06dc10b01b6 0x42e0cb81930112 0x4fc18e821506a1)) (q (w 0x28a087c32905c6 0xa84464807100be 0x2cdc18e810d020e 0x8641c3810d821e) (w 0xdec171831106a2 0x114446642278656 0x21a419582e3044e 0x29ac086422786f6))))) (q (q (q (q (w 0x8ec1c0836306a2 0x37c11388d91626 0xdec195841910d2 0x23ec38682e3061a) (w 0x1c4012863a821b 0xd5c1c08843081a 0xb8418e83ff0226 0xb8c58983230736)) (q (w 0xccc1c6422787d2 0x85414b80a31122 0xea4038840d011a 0x44c1ff88430616) (w 0xb8c51d831d0232 0x224114423787d2 0x16c4469819704c2 0xc942ad823b87d2))) (q (q (w 0x22741f488fb05c6 0x95c08e855a84af 0x89c44e82370652 0x43440e88651466) (w 0x66c0da81ab037a 0x2252086c3f111f6 0x89e08688911682 0x105a11bc4e30dc5)) (q (w 0x135c27680110b96 0x30606080ab12ce 0x98414e855313c9 0x3a40b68a1712ce) (w 0x15cc00680a109c6 0x1b94008400d85a2 0xb7414e84c713ca 0x1cc03a896703a6)))) (q (q (q (w 0x15cc060800d014a 0x1cc50681ec801b 0x2332050c2630622 0x43451b40c18a5a) (w 0x23455a410d844e 0xfa40cb83d303db 0x9ec4508a530b4e 0x1c340cd82e3061a)) (q (w 0x89e08681ad0346 0x95e390873311ad 0x166c2d1823707b1 0xf9c15082a304ae) (w 0xb8c52382290eaa 0x95e07488cc846f 0x166c2d183d90aea 0x29ac03983e70336))) (q (q (w 0xa163dc81a31182 0x74e0b981d306c9 0x74c14ec5731199 0x29ac1888073050a) (w 0x1ee40cd8237064a 0xb8c1138a471182 0x95a0e9c10d0346 0x29ac1f38073053a)) (q (w 0x8de1718a471182 0xfc006c00d1199 0x8dc192858b0072 0x291c3dc88c103a6) (w 0x68c0cd83f105c6 0x23220e9c227021a 0x105410d830b01aa 0x28ec4978321070e)))))) (q (q (q (w 0x89c0e9832907a6 0x74e08681a305c6 0x8ec045c08b139d 0xfa43fb82e107a6) (w 0x22d447b887b11a2 0x6dc0cd82e303a6 0x4340d681a30376 0x28c030898e83a7)) (q (w 0x4643aa8229011a 0x31a113cb7700e2 0x22a063c40d06a2 0xb8c113831d0646) (w 0xcc2113c11d07d2 0xfa41138329021e 0x22d443d88d116ee 0x2c8c34c83c8844f))) (q (q (w 0x20ac206873303ea 0x4fc18e8331042a 0xfa41718329021e 0x13b42b982fe827f) (w 0x214c41580b914aa 0x1984005423787d2 0x169c39980b9038a 0x12741e2853e8173)) (w 0x2c10485cf09b6 0x71433e80c6838b 0x2c8c3d286990d46 0x31e07280090b4e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8412152194057900466201),(1,9408979022454189424813),(2,132506520821961),(3,68009641239055924328562821),(5,119860593524869),(6,104912466775814162189331168230489191811468347933869467884742672414),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(12,1261025489527685125),(13,136353737015382),(16,7674638256168252850309),(17,1035945023558852713),(19,39881403930750900836600231248417398917),(21,596749969941091719748711989381),(22,1117018615965098104),(23,106115556941876),(24,106115153993780),(26,16644759672),(29,1139537709519003701),(32,1012719580152844824450391343129),(35,1148550411634647175),(36,8523251546600273993878),(44,62870046294216368882516103),(50,117656200593472),(52,900812294652559497),(53,1080969475564830864),(54,2040039),(55,72845418376549429549342860),(62,954848891298914397),(63,2039894),(64,126458199482470),(65,16107888853),(66,631425893596650097140116676770),(67,2040001),(69,136354475982944),(73,16711843864),(75,113260906135695),(76,11806281034482084618249),(77,1376296),(78,9408979022454189686972),(79,77078356138428422992183348),(80,428375616455404435738861903924),(83,9408979025199075967028),(84,42374091870344709612901436496071032928),(88,684616970402529304),(90,77380661420844620061180066),(92,77077913344490518325993605),(93,127008962437172),(96,123705662578718),(97,42207248647614553676782130088520089747),(99,191585238056179763533882155053513191859138388858806324),(101,9408924967160811716770),(104,5030552625516973389041000359534712),(105,84122639949876),(106,86321663205428),(108,117107988783156),(109,41210429043007474525735458561089011764),(110,55617007907890002828402740),(111,86321931657268),(112,84122639835188),(113,117108257234996),(114,86321663090740),(116,544757999005658408721193205812),(117,117107988668468),(118,114859759342582636816474144),(119,64382863906313925882445969),(122,9408884439713444389047),(125,16107880569),(127,2150158270771006118245676664365097),(130,14362787961),(133,41210571034729980558852987841370161272),(134,77077507326900985707896856),(135,7010614028955859263540),(138,968361341596360756),(141,136354878636152),(146,876630),(150,5172492350612421461391375986802809),(151,77077101530108795473338518),(153,1966273),(154,9335083923479846879284),(155,954845043611828252),(157,194067829268500),(158,347126400220972720893749396340695752646708),(159,5172571577263446342255114468769844),(160,9224371956933029240979),(164,9408942992007232037030),(165,17047404665),(166,1153060607123234868),(167,311992928758686608703401328670),(168,9408924972660920205478),(169,860288144343244824),(170,132506789404792),(171,61964864567030738534408327),(172,703187724824897537175839735820),(174,4888610422728648514998616997470353),(176,136353804181624),(177,2040033),(178,66497856775238581174181940),(180,29231426687488808817564277442019747744960854876185),(187,1148548762098712766),(188,5172638446277990141194655717916862),(189,708130115216726802933680914454),(190,136351656697976),(191,3568263527607189246879915393821370851401130001),(192,855785096552300596),(193,2039863),(194,62871189992352237745176712),(196,557121078272726585324201902213),(199,12987070831176427241489),(204,63144820480370397701593152072028954656),(207,106115288719412),(208,864777999537676313),(212,77078282306397989200248994),(215,76473450484242045186842676),(217,855785096552194183),(220,139654621479032),(223,77077101530108245583274134),(225,136904231297120),(228,1117019161224069252),(229,8301967182756440096913),(231,77379554481075164693127313),(232,15385071003414905135145),(233,77077507326947715824648225),(234,9408879910273146044591),(236,77076953924637605676392500),(237,8117535783463230349364),(238,1085494517279514710),(239,9408924972108614082722),(242,959367886638841884),(245,1966144),(246,8486258970463684403343),(249,10773348923201055662084),(250,95119098552372),(252,92919806599220),(253,125905154768936),(255,95118829854772),(256,20937491029981659904123799625613516830),(257,125905155432500),(258,774711505958502453),(259,1026915284316102788),(260,1013431426018943109),(262,77077913330981370321977396),(263,1711498158917820469),(264,72846304058987637320040653),(265,77077913371520365246292130),(267,5152358509531364541649347306299444),(268,1148522920622260345),(272,2040023),(275,347126234107948934698944841847764819345424),(276,1035923583082487942),(277,15436677241),(279,8523359642335434473525),(280,19949194611138482535448580),(281,9150670547930928717944),(283,42373706360939432352659764812520128528),(286,77077212143019243320066193),(287,981897982155620454),(288,117112150016204),(289,5172470066180224972600519649558580),(290,139648178266136),(291,9408965510002818662575),(292,139654620971032),(295,8560118003803140194344),(296,1080949676838232089),(297,8560118009300698333224),(298,4464580457792821968916),(300,19949194611137382822494212),(301,108312969494662),(302,62642404842752793205375061250470805536),(303,96725429056282854917668884),(306,77077913376038257987870882),(308,326707630253518710233325391745822972084357),(309,102266259734690),(311,136901614182452),(312,4464580475937112850464),(313,12953264180),(314,15436775551),(315,14228570233),(316,105016045478050),(317,702640711069343769),(318,14430142617),(320,968374536943902772),(321,9002857885867223064628),(322,347125403320188973515083164556678538731545),(323,71333560125763489279221905),(324,8449599695888791928980),(325,14362935417),(326,77078245304819051872379030),(327,77078356138415229255475362),(328,40546078805587566669428973854493220916),(330,10330568530181138620436),(332,72846082454832482526281868),(333,4868293345967529398097962876371080),(334,1013431422797717534),(335,15436775545),(338,41211017331939319483696475488218448020),(339,131957436235919),(342,5829873724570430832665),(343,77076658808251026444042385),(344,9298194966416557285481),(346,42374030941390697243467870422810296372),(347,9408924972110761762992),(350,5152348602382944499068770406547508),(351,1130524467044843668),(352,8892402627247341117606),(354,40047557410410626946114397745225777286),(355,1130506872912248884),(358,6383334645262242160775),(360,117108525670452),(361,1265580219130355732),(365,77077913376038259464462529),(368,1121500773102043188),(369,12282388532),(370,12013690932),(371,4612122919274396745760),(374,14228062310),(375,309515538777373061912037949457),(380,103916265316404),(381,11806479192865621934111),(382,8523224525002509590663),(384,846777896022474804),(385,9002857885867223318580),(386,9002857885867223187508),(387,9002839868169239298100),(388,9002857882567748780084),(389,828757449729155124),(391,4612172442925433061408),(392,103915459944500),(393,9335169515514951745656),(394,4868352778273971378809521342300212),(401,136901614297140),(403,106115557072948),(404,101717107875892),(405,101717107744820),(406,56825417196149820548546612),(409,16443416628),(410,106115288604724),(412,9150449853404493840437),(416,139100905775156),(417,9002857885867558862900),(418,1035908187637710935),(419,1121499673590530100),(420,1337626270712234020),(421,73751264222557657822822452),(422,1004420928631717918),(423,1004420927826411550),(424,851275997957562420),(425,9408924972110828986569),(428,5111711971772292256281481385705525),(429,1153058409375260724),(431,1153061707239088283),(432,8523364137141049639047),(433,73751559374979630942552116),(434,1080950232232017972),(435,1148524020133707828),(437,122105418783588687511167017),(438,846777894210412596),(440,1387177408666705956),(441,9408807852679108116639),(442,9335137992517186986129),(445,1148518520964980788),(446,11806479192864682352657),(448,9002839868169843277876),(450,12987070831177568362525),(452,828762948495392820),(453,8449437545956878884916),(454,604183654732187160241427783732),(455,5030641754480161604681891822338100),(456,114861382656080365515874348),(457,8264852992934283845665),(458,1148550411634614491),(459,64382089098034530724585524),(460,959348643239198748),(462,4624934140076169104380334099824692),(464,40546078726348824873525280700976234548),(465,77077913200372031916605492),(466,71335183677961896652873934),(467,8449437548707335872564),(468,8449437545957482864692),(469,1031444175731146949),(470,70124486700667223738982452),(472,9408974489714014150812),(476,14352044306644888551455),(477,7859209280796557885492),(479,959367337286344756),(483,131956026753228),(486,824254949345116212),(488,1148524020670759074),(490,1139511321576022068),(492,981897982155931678),(494,9408663730891948998708),(497,77077212197062438848536726),(501,9335178533710127669300),(502,2039832),(503,15436906723),(505,9445881522748867313852),(506,67102393593621030745907342),(509,824250001542791220),(510,76775792385399869672685620),(511,5608481308422950846488),(514,36573843402994766265679897),(515,1040432130579152948),(518,77075441242078467832651828),(519,56826302639865358808408116),(521,4462585730052564090721055274074164),(522,631407152995700067127346233396),(526,950348591616016516),(529,1148524020670759033),(535,1335398),(539,8449599695888791535749),(540,1040435979809529908),(546,10330568516987066195975),(551,126457260597399),(553,959370087072161844),(558,633902378470253114877692625053),(559,139654621478998),(560,3578961113414436593686),(566,4464580457792821952520),(567,1148557009375371469),(568,72845455265533977341075596),(570,8523224525002509770911),(571,15053020595190753755202),(573,923326993851793540),(574,1148524020133584948),(576,932334193106534532),(578,1080987620459790493),(579,986377388634980484),(580,10330361345906179227665),(581,58337423106472138188800052),(583,76472859846120726573711412),(584,1585320401457225760),(585,828762947891413044),(588,9408924972110828724393),(589,14362337366),(593,9002835359620735737908),(595,7564052382712339865754),(597,72241804080033096134967464),(602,63777921358638847949439028),(604,42373604926609097886983108837594243124),(605,62871558931734012827369605),(607,631419242253896213419093295156),(608,8560320698775009263749),(609,9408911459111648346271),(614,126456051998822),(615,1143994578694602873),(618,76473450434699699634307231),(620,981886983952621719),(623,563003286044024861),(632,8855153314043402436740),(636,549700692145365843257385468049),(637,954868684588818493),(639,1153061708313092311),(643,26296350433634148407255060),(644,69822218027972258880102425),(667,1843353),(669,41210611658986026705897795244264685713),(670,235299515310100),(672,5192928284428313665725987443679394),(673,1085469776657268881),(674,1711436584253612092),(679,9445746396065931976861),(680,77380661380303427321823394),(682,9408852908469007302810),(685,117657945710616),(689,117658214146076),(696,136351656640599),(703,631425288912419899384035377314),(710,139653010104416),(727,9408924969911537230014),(732,9408924972110560370878),(751,12986944724889504325663),(754,614073573708567749238702841976),(757,1062977070777794724),(758,72845898136035275568423052),(760,1071984270166614182),(762,9003096605238333579428),(764,9445818464106941358256),(766,5172633488774476053746941877870742),(767,72845898136035275568423069),(780,5172608729671458909241187981582493),(785,5192928280801425499380663983726754),(787,1153058409979617464),(797,52896666541324006669254792),(799,29319845718415974894657558),(800,1135030266232471759),(801,9445881518349948297423),(806,9445818464107209556049),(814,1130507972356915350),(815,1135039063399366828),(822,138552827412601),(831,8265145769249180598430),(832,72845455256526777952116878),(833,67103020796430335752749201),(854,12987070831176628543513),(856,631423172849414610433667858594),(859,9445881522747256512685),(871,1008926177124515936),(877,14363033721),(888,9150490359409638965264),(893,69520245219352135872135336),(894,869298643609600052),(896,77078356138423477673304226),(897,139101174472756),(898,77077913371531361771774111),(901,12618009843414641926169),(903,10330415394599735599109),(911,77078282130749906077515828),(916,1148557008301383839),(917,9150598493085333971064),(919,963859941059395735),(923,702640713217089569),(925,15089733919008555704326),(928,5172640920344421687581630123991197),(936,633902377326298265033976938658),(937,3481897),(939,1787965337157812228),(943,1823994134176776196),(944,1148538315798208669),(946,229252201357332),(947,633901471333153050184327233708),(948,3514653),(949,3547445),(952,8523251546600273862791),(953,11806208975238309601309),(955,8486529217774857560160),(956,9445881516150320775343),(960,9408884439714182586569),(961,9445881521099398504670),(964,2629913),(966,3514649),(967,3547417),(969,16980549752),(974,3547423),(975,3252517),(981,12987070831177568067609),(982,3547433),(985,14610298723676822274079),(987,2080894),(988,711647910324084761),(1001,72845344589573134576918664),(1003,77380661380308926490812592),(1005,8523301086745326813319),(1008,1148557009375502556),(1009,109960961769604),(1013,3547457),(1016,136354542985336),(1019,9408663734191356371094),(1020,136904298446878),(1021,1148557009375387855),(1022,14610298737421724516418),(1023,96718677692073663508422681),(1024,119860996194508),(1027,123705259655192),(1028,8301958157414907936913),(1029,14362632313),(1036,711647912471830561),(1037,954852191243387012),(1038,711652310518341665),(1039,981897982155882520),(1040,32039854998555396720312336),(1044,3514721),(1045,131951194325124),(1049,14647012049144898576388),(1050,963850593599782998),(1057,684627416702812184),(1061,1153061709319880894),(1064,1008886589873487968),(1065,657604719426961424),(1066,8523220018653901873302),(1067,215419702752330945951726510088),(1068,563003283292266521),(1073,9187564042125862961278),(1075,7895918115861831000198),(1079,11806208974137992618001),(1080,9408924972111030313161),(1081,116558031536260),(1084,10330469437794794242065),(1089,1148557009375518910),(1100,9408961008055680303288),(1107,84122639171612),(1110,1026930674324283433),(1124,711649014467035166),(1129,549710363957796167558068674705),(1138,1148522920622260288),(1143,9445872508950931800237),(1149,163),(1151,1878056573977665577),(1154,9445854496203099005097),(1156,16644882519),(1164,9408807852129016660127),(1166,631424986791600399434116333730),(1172,67704494910301063121977368),(1175,101167352012950),(1178,1117012568181407864),(1184,17047142521),(1185,9408965504507206557855),(1186,16644751542),(1190,62871558931741709610090631),(1191,11806353092076122742801),(1196,9408771818932743168154),(1197,1013429776952729733),(1200,1022438075987951764),(1203,1148541615004549255),(1208,10330568530181138620424),(1210,17047535737),(1214,4464580475937247166496),(1216,1116972980930379896),(1227,77379554490085665703985309),(1237,4464580475937247068192),(1246,119687567288493311217205314),(1252,1035937873579024485),(1262,139652339056761),(1266,77078245444448234050519202),(1269,9371914363979785339006),(1273,1035941177416278183),(1279,959367336615452819),(1280,995412629462950021),(1283,6383316631413488566420),(1284,3383639),(1285,3416445),(1286,6936696433976968110220),(1287,229256563753020),(1289,4612140935322375135264),(1295,995397782834733202),(1296,139654688579710),(1299,62870636653085369849487502),(1300,983064),(1303,9445881521099398504638),(1304,1148548761762881695),(1305,702645111263600673),(1306,63475357754257671850197139),(1308,9408668240539762811030),(1309,9408668240540568117398),(1310,2398355985748044546068),(1311,11806353092076256960529),(1314,16980549684),(1322,9408924968811890991249),(1325,1441256888481480736),(1326,105015844151461),(1327,3416373),(1328,29319919505397767626555414),(1333,1148522920622260386),(1334,2398346974700163596320),(1338,9408924972108949561510),(1344,9408965508355497320607),(1351,954842290202222633),(1354,2398355985748044578848),(1358,9408924972109151125670),(1359,1153061709319880926),(1363,4612122919274463854624),(1364,4612122918174146920480),(1366,8191322758108935544991),(1369,9224471039422762541239),(1375,9003096605238333579460),(1376,10330613552982870114321),(1377,9445818464106941382829),(1382,2213847997219260776468),(1383,1148555905367113890),(1385,9224471039422963835027),(1388,869298643609600157),(1389,824248351939559476),(1395,77380661294708645384437919),(1396,1148555357825917087),(1397,7379454324941129851014),(1403,1148548761561579679),(1415,963857191877664901),(1416,66497856833787026402869393),(1417,16712114228),(1418,9150409306713055330424),(1420,9150553435095270719608),(1422,16644841592),(1423,900799093062967305),(1430,5608458752490387791896),(1431,995397782700515474),(1434,16712016084),(1436,860288145685758111),(1437,981897982155915292),(1445,1035937873579024425),(1447,1035953272043544681),(1449,77380661366797577248817318),(1450,77380144857962415681773744),(1452,6789226075723526119559),(1458,4503148070659668846165739286274198),(1461,17047412862),(1464,8855301943827497287845),(1467,8264965591174996852832),(1469,6494006103054195196039),(1475,9187577559522687246505),(1476,17047683159),(1481,125355601207437),(1482,9150598491985956544632),(1486,1153061709319626942),(1488,1013431426018943123),(1489,12986944727639021322271),(1497,60150848751903525773131908),(1505,1026918033095172228),(1509,10330613552982870097937),(1511,1085494517682479270),(1513,77078356138431724748464290),(1515,131955691167864),(1525,9445881522747390484639),(1526,16913195132),(1532,77078356138405333248000157),(1533,633902378470284639525328380024),(1534,8264843959344669401113),(1539,10330361346455935041543),(1541,9408884439714383716527)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2728370 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x254154818900d5 0x94101840d0742 0x394004830903fe 0x131c030844e838b) (w 0x2564035895b0312 0x7141a880950552 0x242d386990e22 0x1dc2e3817280d7)) (q (w 0x1ac574840d06a2 0x31c1f880e50012 0x48c2d380b90c32 0xc5432f406b8336) (w 0x14fc2198961095a 0x25603c80e50012 0x138c24e80690065 0x1e40728635012a))) (q (q (w 0xcc030887c80d3 0xc4417c80690852 0x2c104807902e6 0xb8c191831900d6) (w 0x1864072813f0e52 0x46408982370172 0x74c11385a7023a 0x6dc0dd81a3035a)) (q (w 0xfa40cd810d0246 0xe340c4887c8067 0x2a041508699032a 0xc7425586fb0752) (w 0x8dc07280b90066 0xfa408c8113027e 0x74c11382e30b4e 0x6dc0dd81a3035a)))) (q (q (q (w 0x2332019c19b021a 0x19f4263844f0a52 0xd442d184d70122 0x20240b7855507b2) (w 0x232443380bd017e 0x32034cb0f1182 0x1a401e8045006e 0x854121400d9182)) (q (w 0xca446682d1072e 0xfc4171829d001a 0x1464466400d9182 0x89c01987b9001a) (w 0x6ec0d181ad03a6 0x66c0868123036e 0x841df82dc801b 0x1ccc2e482a71162))) (q (q (w 0x22941358ae71462 0x50c34140338b4e 0x22c42b785651676 0x2cbc11e403d84c6) (w 0xf4019406984ce 0x5c1f485a700d2 0xcc52a88b88067 0x9ec45081190226)) (q (w 0x6b40e98227001a 0x4340db81bb0346 0x942006c19b07e2 0x226c00685a70e0a) (w 0x34019c5a70e0a 0x3a415f8942807b 0x256c01389ad0ae6 0x169c43e813d00e2))))) (q (q (q (q (w 0xb8c3b883651206 0x169c38283e90872 0xf444d81b707e2 0x1dc408987051056) (w 0xb8c08485a707d2 0x235a013c00d0336 0xf644d80270346 0x9ac2e285c706bd)) (q (w 0xc2c014839d02d6 0x75441580dd06a2 0xf419582fd01be 0x2ec0cd82e31206) (w 0x98c05a403d801a 0x2e4c0b582c709b2 0x37c0ea80dd06a2 0x17cc171832b085e))) (q (q (w 0x13842f640698176 0x259c253857500f6 0xf8438d831109b2 0x181c5a986a114d6) (w 0x1cbc0908043008a 0x19ac1ca873300d2 0x9c006819b007a 0x2ecc1d684a2807b)) (q (w 0x29d430f869b03ce 0x87419482e30932 0x7d43ed853e8087 0x29ac1cb836501be) (w 0x7540218903082a 0xb8c01e83290872 0xc0201ec00d00da 0xf9c5358351140e)))) (q (q (q (w 0x2e4c1804043862e 0xb8c0ea8351141a 0x4c05b84bf0176 0x19dc2d18722808b) (w 0xe840b786991742 0x1ccc22d863680d3 0x5dc39081a90c02 0x1ae009806d0e46)) (q (w 0x20240d08b2d110d 0x1ac2cd85a3002a 0x1a418883510cf2 0x12fc02180450632) (w 0x4c05b8107017a 0x66c1f882e3007a 0xf6013800d0176 0x10e0d6819d110d))) (q (q (w 0x11602182ad1109 0x1140ce852d1161 0x112034c027007a 0xf4034806b8182) (w 0x172414d403d804e 0xd44399839d06da 0x2ec17181d50ea2 0x1c8a034c071097e)) (q (w 0x82450f86770dce 0x1e6038816502d6 0x6a43998449078d 0x19e439187210dca) (w 0x1a418c807906a2 0x1c0a980a100d3 0x227442183ff10ca 0xfc40d181a711f6)))))) (q (q (q (q (q (w 0x167c006806d0336 0x114021811f022e 0x10e013803d0222 0x1c0508a6b00d1) (w 0x230446487b901ca 0x47c0228043110e 0xf4088859f022e 0x340cd83f1004e)) (q (w 0x23440d18894800f 0x44408e8027903a 0x1b40dd808a807b 0x10e0068007007a) (w 0x1b4021855b1139 0x10e003803d001a 0x5ac0bc83e1143d 0xe743208b930cfe))) (q (q (w 0xd441cb80dd058e 0xf5406f81d5097e 0xdec195842f020e 0x66c1f882e30086) (w 0x3405d85f300da 0x228201ec007007a 0x22d2021c1b50356 0x10e0218929033a)) (q (w 0x1c34186812306f6 0x2252034c03d000e 0x1a403cca3317fa 0x1e2003c007007a) (w 0xce00680450066 0xc2410486990519 0x20ac03b81ff02e6 0x2d941a883650272)))) (q (q (q (w 0x169c0f187050326 0xfa43b888550fee 0x1c46b803d85c6 0x11600681a30336) (w 0xa44142804906a1 0x15cc1998529132e 0x11439984ed119a 0xb8c0d187b91182)) (q (w 0x1c01e84070176 0xa4201ec19b001a 0x22442b983330a52 0x54c192822306a2) (w 0xb8c01e88fb113a 0x101c05d806d0336 0xf6019800d000e 0x12e440f857b1121))) (q (q (w 0xffc0de8865055e 0x66c0978147112a 0x3bc4d14045804e 0x1b3c196885101ca) (w 0x6ec43d82af00e6 0x10341a88045036e 0x21543fb812f03c6 0xf401383e90ee2)) (q (w 0x1c0cd82e30066 0x69c4944033801a 0x127c513881910f6 0x19042a680970b02) (w 0x3742098a5d140e 0x10c1ea80df072e 0x1c340cd82e3061a 0xf341bd8123080e))))) (q (q (q (q (w 0xcac0c083fb085e 0x1c01983dd04c6 0x2e8201ec00d0be6 0x159c2e381450c86) (w 0x3742098363140e 0xcac1bd840701be 0xf74131842f079a 0x67403540438be6)) (q (w 0xdec1b183331162 0xcc01e80430656 0xfc40cd800d000e 0x5c0ce88c8808b) (w 0x10c02280e101a6 0xdec19582fd007a 0xb8c00680070066 0x2d62003c19b07e2))) (q (q (w 0x70c4e7400d85c6 0x24a00bc5370356 0x48c00b88d90a66 0x20641c940178212) (w 0x1c0d5858c8067 0x233a01ec537002e 0x42400b803d0d8e 0x6c445a40178222)) (q (w 0xf3406e873710f6 0x384098805f004a 0x14dc47d832b0336 0x28d4428403d802e) (w 0x37c09884b5001a 0x2c4c1fe40438656 0x4c4031898e808b 0x6c443d832b0093)))) (q (q (q (w 0x5c01e8043116a 0x10e29b83f10336 0x234402180e31345 0x6d445340438a6e) (w 0x1cdc03188ae80d3 0x1a40cd8131036a 0x18e19580170086 0x1c00b833307f9)) (q (w 0x1ae02180690656 0x236443f80db0a75 0x60406184ce80ef 0x4c41718057079a) (w 0x214a02bc32b096a 0x15c019800d146a 0x114031806b00ee 0x6f40348131096a))) (q (q (w 0xcac003819b0086 0xf400b853707e2 0x22d406f8048801b 0x5d40ce81ab0066) (w 0xcac29b8017001a 0x1c122400d8336 0x237200bc1a3001a 0x5e00b80070d86)) (q (w 0x21cc08c8b5900b1 0xc2c1888073065a 0x6240b5403385c6 0x26b201ec07106da) (w 0x1c401e835108e2 0x464089813710e6 0x23c40198b390302 0xe402c4033828e))))))) (q (q (q (q (q (q (w 0xcc274853e8087 0x5c36b819b10ee 0x1c0068245036e 0x28c58f82388067) (w 0x107442780290f5a 0xa8414b850b0db2 0x14a40118aeb0416 0x43c18e825b0136)) (q (w 0x11d41f281e90232 0x27fc183834b060a 0xccc16881e5072e 0xb8c12280330ae6) (w 0x51c00680070336 0xd844ba4023802e 0xc2c5d98aad083a 0x45449781811672))) (q (q (w 0x5c011811d0b42 0x21ea011c00705c6 0x2252019c8650376 0x268a024c1b7037a) (w 0x23dc1718389072e 0xa5c1c680a280af 0xccc1cb83bf011a 0x1c459c831d1346)) (q (w 0x2ddc072838b0616 0x6ec47b82e300ae 0x9c0248033048a 0x66c0038023001a) (w 0xd1c52e8b7a8047 0x3541a8807310a2 0xe2459c83df01ca 0x273c17080450642)))) (q (q (q (w 0xd1a02bc2e311ee 0x1cc1668b7b1786 0x3941ff8351074e 0x11419083891672) (w 0x6ec47d889d05c2 0x1c0cd82e300ae 0xcc0138023028e 0xc7202bc00d0092)) (q (w 0x2ce41a880250c76 0xe04182830700e2 0xffc4218b13004b 0x51c17188fb113a) (w 0x2c4c072802480c7 0x6ec47b89cf16ee 0x15c08c811300c6 0xb8c01380490066))) (q (q (w 0x96011800d0336 0x138c274848504d1 0x1c4010829909ae 0xb12010c08d01ca) (w 0x8458a882b0a6a 0x44c08c8215052e 0xb8c1f2831d011a 0x206c072803c8043)) (q (w 0x464171839706a2 0x19c0c240338226 0xd1c0b389050df6 0x14d43a1806d1626) (w 0x240c4838adb09da 0x84019800903c2 0x2272010c2e30232 0x1fe2019c8d90346))))) (q (q (q (q (w 0x9401080330346 0x8600680230336 0x8444f85b70161 0x1c0068023004a) (w 0x8c00688068043 0x14d443a403d804a 0x8401e81b710fe 0x21da010c0250046)) (q (w 0x6dc43f804505a2 0x1260108023000e 0x227402282d10125 0x8c00680070092) (w 0x2ce446540498042 0x28c055807309d2 0xe401f821b16e2 0x3940cd83f11056))) (q (q (w 0xe61a8834701aa 0x8a415e8b930085 0x13b43a18b870c4e 0xe241a883470072) (w 0xb84022892f0642 0xfc4171806d1626 0x8401280070336 0xe601e81a30092)) (q (w 0x6cc395807500b1 0x2243408b3909f2 0x260201fc4ed120e 0x2ce41a8830b081e) (w 0x241c01f818107ca 0x68c01c88d913ea 0x940108049007a 0x2272010c19b0046)))) (q (q (q (w 0x22fa011c8bb035a 0x1c01081ad0d86 0x158c28c88b0804b 0x941224039835a) (w 0x8a012c00d000e 0x8403c802502c6 0x7b40cb4021801a 0x1e2012c11d064a)) (q (w 0x8419180230072 0x1c0118245001a 0xe60108323001a 0x3401083230491) (w 0x195c0d7403d800e 0x4d410b403f8aee 0xe401f89ad05a2 0xb8c1f8819b000e))) (q (q (w 0x21f42d08024807f 0x1dc44fa86c7137e 0x13c2012cb3905c6 0x123c1c7816f0052) (w 0x15dc1a08a4506ca 0x5344004025804a 0x1cf426a86e10caa 0xfc01283eb035e)) (q (w 0xca4006819b07e2 0xf40db80210646 0xdd2012c0390aee 0x1b1c42988f50b42) (w 0x240078903120e 0x8419180250026 0x2601e81b70072 0x224033820902c9)))))) (q (q (q (q (q (w 0xc4434080ad00de 0x234c03984ed05aa 0x23c443b85210b42 0xca4006819b0a32) (w 0xf40db80390042 0x13e41888164801f 0x10c4c040138216 0x1d4238835102ca)) (q (w 0x72c5ca80130e56 0x4e27682e3064a 0x1bc0c58b9502e1 0xd4403982d50d02) (w 0x9627683e51672 0x940b28b150025 0xa6403a872a8027 0x13b41a8815d011a))) (q (q (w 0x2c541fa802a807f 0x2e5439581cb011e 0x5ba015c4ed0aea 0xac009813901aa) (w 0x4e43f8025007e 0x960ca83170321 0xf40db814b0025 0x66c01083230072)) (q (w 0x23b2007c007001e 0x3e00788f10a52 0x18424040139332 0x4e40af80a5129a) (w 0x169404781cf004a 0x12ec23d402589d2 0xd940b68139031a 0xf1c2e7807502ae)))) (q (q (q (w 0x13a42a78025090a 0x240c01c819b0026 0x84191800f0e92 0x21f41f880070012) (w 0x2601e81b7001e 0x244e780070b19 0xf40dd80210646 0x1c00b8032800f)) (q (w 0x1e00680210646 0x26483806d0689 0x20ac0ee85250391 0x22006c7e30a1a) (w 0x2600688351016 0x8fa006c51b0fc5 0x120424386c70da2 0x20d2007c00908f6))) (q (q (w 0x121c400800f001a 0x26004848108f6 0x842006c6330135 0xf6c123400f88f2) (w 0x5e171848a8027 0x26a010c7270a81 0xb3c04d40258c62 0xce0fa809a8057)) (q (w 0x26a01cc2d70135 0x187c04d403d8c56 0x10e19a809a807f 0x26a022c2d90135) (w 0x17404d40498586 0x1660fc809a80af 0x26a02ec3290135 0x87c04d4063842a))))) (q (q (q (q (w 0x1a610e809a80cf 0x26a035c1f70135 0x86c04d406f83fa 0x1ce137809a80e3) (w 0x26a03ac24d0135 0x8b410340778496 0x22e116820480f3 0x2e8a046c22d0671)) (q (w 0x151412e40918ab2 0x170c25988471416 0x9c204ac84d1052 0x146c33640978376) (w 0x102a04dc9b1133a 0x12413540a18086 0x1c9c22e40498056 0x194421885ea8147))) (q (q (w 0x9fc014808a814b 0x22014c5ef095a 0x1812045c0e701ae 0xff2033c44700ce) (w 0x94a058c3330656 0x9444c40b58056 0xc7413c8074804b 0x2734002898e816f)) (q (w 0x18c00b40b98eee 0x19a00bc3270dfa 0x2672033c00d0cd6 0xcc03a40bd800a) (w 0x2f605e82b080eb 0x1a5a05fc8ef0aa1 0xae01e86530056 0x194401e81fb0bd5)))) (q (q (q (w 0x2b0c2bf403d8756 0x4400580088183 0x164183400b802a 0x1c408f84928023) (w 0x1e7c41b401580ba 0x2542df40c383e6 0x20a44b4807d09f6 0x30c1c8407d909a)) (q (w 0x23e047800a8187 0x2c2d4856d017d 0x1c9c3fd80a317f2 0x6fc157800a8147) (w 0x6d403e40bf838e 0xaea03ec9531162 0xcc05a40c78f7a 0xc6c13c8076816b))) (q (q (w 0x1f603e89b080ef 0x75a069c6c50999 0x2d5400584eb0b56 0x1de43b385f90d2a) (w 0xe8c37e83b10ce6 0x1c0c13987350fae 0xfca017c327005e 0x19ac3938bd30042)) (q (w 0x13fc16d800a8043 0xfc2fc866b0e6a 0x35601c87350cd6 0x19ac03482c11315) (w 0x1b6c13b829f135a 0x29ac024807481af 0x174034831d07c2 0x25f2024c03f05c6)))))))) (q (q (q (q (q (q (q (w 0x17f203ac9ab06d6 0x1d206dca390d56 0x1d5c3af825f0f66 0x3e402987eb0ed6) (w 0x954236884f01e6 0x36a029c1a50db2 0x1d61b9811d0d4a 0x1c0888a5b063d)) (q (w 0x30206dc2e30656 0x19ac51782b70c3a 0x2c42060c4e70e66 0x76406f81cd06a2) (w 0x17c00440dd8502 0x150c0448139015a 0x13e40c9807b09ca 0x42405f83e3032e))) (q (q (w 0x150c326405f8382 0x195c46688770bbe 0x1c6453583e9147e 0x1c9c47883b707c2) (w 0x1dcc05188b080f7 0xfa403d88cd1342 0x27c4418a9f076e 0x1ee33588f10e4e)) (q (w 0x5dc044c3531315 0xde4335897d076e 0x2134414807b1362 0x1fac4d189ad053e) (w 0x27e06b86d9109e 0x233444883e900bd 0x21dc04f81ab0376 0x26c44788379129e)))) (q (q (q (w 0x2134414807b00fa 0x26b414f884f0fd6 0xfc406b89a30db2 0x142413e889080bf) (w 0x268c14f89a100be 0x1a4202fc6c701ae 0xaac4c5861d041e 0x6ac005827109ca)) (q (w 0x1c341a685ad0b52 0x282c4d6829f0cd6 0xde44a78877108e 0x1b6442787eb1346) (w 0x1ec4d886db01ae 0x213c3f5884d1052 0x268c36c89ad053e 0x27e49c805f01ae))) (q (q (w 0x224406d80dd151d 0x35c47889a10a12 0x1c2df85570d8e 0x1f402f8587013e) (w 0x21343f5882900f6 0x35c1f886d9109e 0x24e44d6829f1346 0x188c06040078d92)) (q (w 0x19ac4c584e70c3a 0x1c39988f1053e 0x1b6a003c277135a 0x26b430889a510e2) (w 0x1c30789a71316 0x84c4c5400781ae 0x13fc47885ad0016 0x22202fc7350cd6))))) (q (q (q (q (w 0x17c39a87830d42 0x26b40038953053e 0xe641b140078db6 0x1ee28d800680bf) (w 0x2a03ec083000d 0x11bc3fd87010ad2 0xe142b080948107 0x6d4426882906fe)) (q (w 0x25636489368113 0x267204fc0070a36 0x2b6414340a38106 0x13bc4478859115e) (w 0x1a3c05286710a3e 0x2d3c329806b0056 0x2e404180bd0c12 0x98439a8039000e))) (q (q (w 0xae47d807d0196 0x296003851b0455 0x213c3f587ff12a1 0x26740a986d90152) (w 0x180434d8177076e 0xfc06a851b00d2 0x1f404180a50cd6 0x23ec04f80070a3e)) (q (w 0xba44f98324814b 0x23ec4f2891d0ce2 0x19740318ace815b 0x27ca056c8fb015a) (w 0x1aa40bb83250ce2 0x2b4329806b0bd2 0x16bc500406b8a2e 0x2403784370982)))) (q (q (q (w 0x47c08b8acd018a 0x1af4279806b01e2 0x7450580c280d7 0x2a5451e826d0fca) (w 0x1ac1db8a6b0ffe 0x21641bc81bb115e 0x2d3c015888f12a2 0x2f405c807b1392)) (q (w 0x1c28f807d0106 0x23ec0528609013e 0x742eb80c28057 0x282c54a8a3d061e) (w 0x2a413687ff0fca 0xde44f283b7004e 0x1a8434d81771232 0x17c404d8951111e))) (q (q (w 0x35428d80690c02 0x294304802b0cd6 0x27c28f807d0106 0x4200ec8fb000e) (w 0x45c12a8009018a 0x5402e82e301e2 0xd8c1dd8516804f 0xae47d833309e6)) (q (w 0x45c00480eb0021 0xb8c02e80150056 0x27c00e820d0666 0x146447d807d000e) (w 0x28c03e4011800e 0x1d5a00ec8fb000e 0x3243c78833180e 0x213c15987b3019e)))))) (q (q (q (q (q (w 0x1b6404b840500a6 0x15ac0a0402b8376 0x17d41d2825b0dca 0x11c3588653157e) (w 0x3d460586bd0ba2 0x1c2798609115a 0x232a023c8fb0022 0x101401583b700ea)) (q (w 0xde4457822b008e 0x234447895110b2 0x1434092807d0dae 0x1c04f851f12ca) (w 0x8aa00ec01d0022 0x1f400e83d70b72 0x76003851b013e 0x74023c51b131d))) (q (q (w 0x1424115401d800e 0x44286851f111e 0x1c28d8095000e 0x11c0034011803a) (w 0x4600385190022 0xa2200ec46f1331 0x11bc5f640538756 0x442d685a90016)) (q (w 0xee4063406b800e 0x5fc138897d077a 0x1fac1bc82fb01da 0x2444238a0b109e) (w 0x1be36c884d1052 0x223a03ac51f000d 0x1d600380750a36 0x22b200ec01d1339)))) (q (q (q (w 0x72007cb4b001e 0x213441485c100de 0x2c24685870db2 0xd3c00385ad0b52) (w 0x26544b280110e1a 0x1ee034815080df 0x18244cc80950456 0x2544008851300de)) (q (w 0x72037c0070a36 0x2594003802b06f2 0x3c4cc402b932a 0xd3c4a8802b001f) (w 0x16b42d4800b0e1a 0x146c003801100ea 0x4cc015c00700de 0x1bc06a822a80df))) (q (q (w 0x1f6003851b0056 0x59c0ad80130259 0xa425686a10d52 0xeac32880530bfe) (w 0x16a400580070d7a 0x4e47d80110b5a 0x196415f84230e39 0x19ac0ef8693094a)) (q (w 0xbd436280c51326 0x22bc009899103de 0x1bc39a806b10b2 0x16fc2e085570992) (w 0x213c426876b1052 0x16a400585870db2 0x1d400380110b5a 0x3c47d807d0056))))) (q (q (q (q (w 0x16b42d4800b000e 0x1c28d807d0022 0x69428d834e8027 0x22402f40298e1a) (w 0x1b6402e8015004e 0x25941998951012a 0x1d40148013133a 0x16a4005899908de)) (q (w 0x9e00380110b5a 0x4c01380310129 0x4400380750052 0x2540248b4e804f) (w 0x16a40058999007a 0x1d401480130b5a 0x23ec01380070022 0x22bc3d5801c804f))) (q (q (w 0x20a42df855703b6 0x2c2c386d9109a 0x143401380010756 0x16a403a80290026) (w 0x3c00885ad000e 0x16a40058007004e 0x1c28d80110b5a 0x1c008859f008e)) (q (w 0x1f4c04780aa801f 0x4e02280118382 0x21fa00ec00f133d 0x4e11986f10026) (w 0xc7a013c2210069 0x23ec59c826b05d2 0xae016899a8053 0xb643c878910dd)))) (q (q (q (w 0xc62bd856b0015 0x20b42df81990b85 0x1e343c78a0b0fd2 0x23ec1e840358f0e) (w 0x11647d826a807b 0x832029c8fb14d5 0x23ec1cb405f91f6 0x1be47d83a280d7)) (q (w 0x2fe203ac8fb0819 0x23ec147407d91f6 0x22647d80a68107 0x1c02047c8fb04c9) (w 0x23ec2a1409591f6 0x21647d80848137 0xad204fc8fb0e81 0x23ec01040a391f6))) (q (q (w 0xbe47d802e8043 0x5a03bc8fb00ed 0x23ec05b401791f6 0x12647d8048814b) (w 0x1644053c529139d 0x2ae01389448153 0x46a056c02702c1 0x23c5c440b7804e)) (q (w 0x2dc0aa80271382 0x23e4fa895f0156 0x27f4393846f17f5 0xfa40bb8600816f) (w 0xfc2c380ab00d2 0x4aa05cc9f50cd6 0x6ec0668561006a 0x251c0818460817b))))))) (q (q (q (q (q (q (w 0x273c2c988d917d6 0x9c4e087f10e4e 0x266c04789f5113a 0x2b44fe88bb0b0e) (w 0x26424a8820815b 0x20a43f281590d5a 0x2f429e87650ed2 0x3341bb85890b1e)) (q (w 0x2fe58e89ce817b 0x8c05689fb017a 0x27044f4897f1176 0x8e44e808f004e) (w 0x27f42c9809f11b1 0x1fc42be80a9139e 0x27044fd89af0f26 0x1fc44e7409f8b0e))) (q (q (w 0x266c4e085910153 0x4ec0c740ad804e 0x1460288757137a 0x70406883e30135) (w 0x40407b805110fe 0xb4c095812701e2 0x25fc283894713fe 0x6ec1bc858713d2)) (q (w 0x23c4d787610466 0x2b44fe889d013e 0x27042c988d90046 0x1464fa899b004e) (w 0x2f623b855d05dd 0x2b44fe80b91211 0x9c4e0859311b2 0xdc407f83f88173)))) (q (q (q (w 0xd452f87e90aba 0xd61bc87870f1a 0x1a9449a86711501 0x3c423b8a3b091a) (w 0x2ac01a81290082 0x25fc05c808d03de 0x6ec2c383f113d2 0x27f43b0858f0b12)) (q (w 0x27042c988d9015a 0x23c4d7800513ae 0x22740138023013e 0x2f201ac9f51336) (w 0x283a026c04d0e76 0xfe423b87e50aba 0x4402782ab0e76 0x12c026887f0026))) (q (q (w 0x275c1198051006a 0x23644d780050ec2 0x6ec2c4858f0b26 0x22744e089e912fe) (w 0x266c011809f06f2 0x27f4047802713ea 0x8e4cd80a9015a 0x27d44d786cd016d)) (q (w 0x3f446c86d5128e 0x270404788bb08c2 0xe1201ac89d004e 0x8c01a89fb0276) (w 0x22ec066808f06ee 0x6e201ac0bf113a 0xec484404d804e 0x13e01389c113f6))))) (q (q (q (q (w 0x1460dd82d30255 0x20a43f280990b81 0x14417987cb14be 0x1d844cd89f50026) (w 0x236401a89af009a 0x8c0dd8acd01fa 0x2704047804f06f2 0x342009c89d004e)) (q (w 0x28ec43f82e90136 0x8cc009808d005a 0x23644ff804d0ec2 0x26bc4a380f101fa) (w 0x27040dd8507159a 0x22741f889f5004e 0x13c1bc80351336 0x15c2009c0bf011e))) (q (q (w 0x1e4c2be809d00fa 0xd44fa80271382 0xa92016c04d135e 0x52430089350d4e) (w 0x19ac0348557179e 0x16dc4848945154e 0x8c062800d1382 0x27d44cd80270376)) (q (w 0x23c01689fb06f2 0x227400989af0ec2 0x2b02027c04d006a 0x42028c86f0f12) (w 0x215c536804b0556 0xa42f283588023 0x27fc06882c905aa 0x3140e08011128e)))) (q (q (q (w 0x13401a87610466 0x2a9c2ab83f1011a 0x144eb804f03de 0x27d44cd8013135e) (w 0xde401389c10046 0x23c0dd802d13f6 0xae45364011913a 0x13c0f7801110fe)) (q (w 0x266c4d7800513ae 0x22740dd837913ea 0x46047802d13f6 0x2a74300845712c1) (w 0xa6006866b00d2 0xd621e807b1211 0x18fc2ab80291211 0x134062800d006a))) (q (q (w 0x27d44cd8013135e 0x236436a894701fa 0x2704047889d0022 0x23fc3c34013804e) (w 0x13647f8826806b 0x1c2a027c8ff1025 0x1342e0804f0962 0x157401a804108ee)) (q (w 0x4446c8013154e 0x27a44bf81bb05ce 0x275c01180271382 0x266c44e89af000a) (w 0xb44fd837913ea 0x266c4d780a7011e 0x1c6c33883128023 0x4e39386df012a)))))) (q (q (q (q (q (w 0x1adc1f78ab30089 0xc4c12086730fc2 0x1b7c4418b9d1096 0xc4a011c46f0e4e) (w 0x14c04280030106 0xe3c980130046 0x26bc4cd85310021 0xe00189ae8023)) (q (w 0x4429780271319 0x264a009c0271342 0x8e03689a70a5e 0x8a013c58905cd) (w 0x4600980110da2 0x26ca009c0630639 0x3c4a5402d800e 0x3c4dc40359276))) (q (q (w 0x1b0c008404193c6 0x26d400789d2808b 0x13e3648010809b 0x18e4dd800f13e1) (w 0x1ee4b6800f130d 0x1f64ed800f136d 0x20e4df800f13f1 0x2daa042c51b1365)) (q (w 0x2360088045001e 0x130a047c6c70021 0xa204ac7810cee 0x2f3c03380310116) (w 0x1874010402980d2 0x1ae4027893b137e 0x4401d89c5000e 0x234040822f008a)))) (q (q (q (w 0x44046866d0022 0x2632010c0110d8a 0x3c459401d803a 0xa44df403b917e) (w 0x212014c9a1138a 0x13c01a8029001e 0x2164020801d0076 0xa602280110042)) (q (w 0xee04a87610015 0x1b1400886c70051 0x14a401640298022 0x1060088045003a) (w 0x1b0c0264067811e 0x23c014801100ce 0x13c07682008053 0xde40dd87ff012e))) (q (q (w 0xdc44238a0b0fd6 0x184436c884f0ed6 0x192027c1ef0022 0x1403e804f0a36) (w 0xb4008808300c6 0x2b02027c011003a 0x16543fe88211066 0x1bbc32385bf0b86)) (q (w 0x1c3c04888ff03a2 0x211c426878f1052 0x1f430886d9109e 0x7403d8063000a) (w 0x13c0d280110106 0x1040268011005a 0x11401480210022 0x912010c0110d8e))))) (q (q (q (q (w 0x44014c893001e 0x10b400440218042 0x4436380208083 0x2632022c5310043) (w 0x1b1c02280210a3e 0x4436d80458022 0x46010804504fa 0x2c2010c5311319)) (q (w 0x1407d40458222 0x1b0c00e404f8516 0xac027851b0d8e 0xb9406c83068057) (w 0x38c022404f8022 0x14bc01540458022 0x1474368898c80c7 0x1b44c9802b000a))) (q (q (w 0x2662002c02b000a 0x26ba002c00500c6 0x25044d7402b800e 0xae002802b000a) (w 0x18e00881c10145 0x14032c1831271 0x184004402b8056 0x44181405b80b6)) (q (w 0x19e008830680c3 0xc22036c011033d 0x44180407b8022 0x20600882d080fb) (w 0x3aa041c01101b1 0x4458940858022 0x23600883328117 0xd0a047c01105c5)))) (q (q (q (w 0x441ad40978022 0x26e00883668133 0xe0204ec01106d9 0x4438f409f8022) (w 0x17e008805e8147 0x8c2053c01104b1 0x4400040a98022 0x1ae008806a8003)) (q (w 0xa0a037c01100dd 0x4403a40ab8022 0x226008808880eb 0x11f2056c01108a5) (w 0x441b140b18022 0x2e600880ba816f 0xc8a05dc0110655 0x4407140bd8022))) (q (q (w 0x1ce0088072817f 0x10a060c01104e5 0x4402c40438022 0x176008805c80b3) (w 0x282019c0110065 0x4401740a18022 0x2d600880b4805f 0x5a00ac0110029)) (q (w 0x4402440178022 0xb601689ae8023 0xac05c800504e9 0xac05c829e8093) (w 0x26b205cc005135e 0xac05e800510c6 0x5f2002c0b90092 0x2ac004402b8d86))))))))) (q (q (q (q (q (q (w 0x22024c08d015a 0x19a055c083010a 0x2e6046808500b2 0x2c640048083016d) (w 0x402e80150172 0x26bc0468045113a 0x1c34015808f0d86 0xae386845f000a)) (q (w 0xac4d180471369 0x11602c807c8057 0x23c00a80170091 0x21402240158086) (w 0x5f2022c0ad0012 0x544d74047861a 0x273c0008047128e 0x304361889d1382))) (q (q (w 0x1b3403f80050056 0xae04f8078802b 0x1b0c4cd85210029 0x1b3424d80150a46) (w 0x140158066802b 0x5e00b80448057 0x2702023c5f301a5 0x54023802d0a36)) (q (w 0x17cc48480471336 0x240518ad2808f 0x23c1f380128093 0x2ac024401380ba) (w 0x1dc04b4049811a 0xc7401b80530066 0x1ac02480710642 0x174047808d0172)))) (q (q (q (w 0x27f401680138026 0x17cc1f780470d8a 0x11e002801507e2 0x1264a0800f1289) (w 0x12402382ed0036 0x6e02489470daa 0xfbc4f18013000d 0x272029c005002a)) (q (w 0x23c02c824f014a 0x52a02cc06900ba 0x4401f805913d6 0x1a419089f9002a) (w 0x11c029805d011e 0xfe00a801b07e2 0x19c03b80370155 0x864046803300c2))) (q (q (w 0xc8418e803f000e 0x11c1f8805300d2 0x1e00d805d011e 0x184004803700ed) (w 0x174047808d009e 0x277c00889f48013 0x11c00d800713fa 0x545108007802a)) (q (w 0x2662008c0151366 0x1cc297808b004a 0x944d680070022 0x1c04580730022) (w 0x5429a89d2800f 0x6e00a87b68023 0x28402b80b50079 0xe4006802f008a))))) (q (q (q (q (w 0x257c4cd80430e6a 0x6c00381eb0092 0x22006c015005a 0xc7419088e50066) (w 0x23c05c800700d2 0x2c400b400980ba 0x17400483ef0026 0x1400d802d001a)) (q (w 0x944ae4009802a 0x24045807312c6 0x22003c015000e 0xb2003c007010e) (w 0x28a2004c0150126 0xa444e400d8d92 0x251c36380348027 0x361f68015001a))) (q (q (w 0x2ec05b81110041 0x4c04680c1017e 0x28a400680090d8e 0x13ac02d80628013) (w 0x261f68008801b 0x2007c00f0209 0x1400380090daa 0x5e36380008027)) (q (w 0x27f200dc005000e 0x267c004801b0a5e 0x14844ee401b802a 0x27f2010c015133e) (w 0x6c4e980210022 0x3c008c015133e 0x14bc0098946801f 0x14bc4e74013801e)))) (q (q (q (w 0x3e00780130037 0xc421284dd0bfd 0x215404a803b00ea 0x4e1f4808f0c3a) (w 0x1400380170011 0x5c363804c802f 0xc4fd4017802a 0x2244fb40038a5e)) (q (w 0x102001c00313ea 0x187454e8467044a 0x20843ce817a8043 0x1c2c5308559102a) (w 0x284c010843d0c7e 0x13ac05780b31212 0x6443f80a70096 0x1114244829512e2))) (q (q (w 0x275c4f480030376 0x3f4008852f12fe 0x1c00480010b26 0x12c40b44019800a) (w 0xbec2ef80910922 0x28243f4882d0e16 0x643c2878d0f1e 0x2400081bb0b26)) (q (w 0x14bc4bf89e90006 0x6600280070022 0x277c11a860d0691 0x4c0f8801f0416) (w 0x2f2c07880a90fee 0x275c04784451582 0x21fc02a814712fe 0x1c29789ff001a)))))) (q (q (q (q (w 0xa4c11a4013800a 0xdbc03d814f03d2 0x28fc4a7837d06d2 0x1e2c3c687530fd2) (w 0x21fc02a82b90026 0x6446c89ff001a 0xc3404681470102 0x2400081bb011e)) (q (w 0x44001852f13d2 0x360028015000e 0x2082009c593154d 0x254028800b091a) (w 0x18742c7850f15ee 0x242426f8aa90cd6 0x41bf80270ac2 0xfa400280070376))) (q (q (w 0x15841bf801311b2 0x27a44bf800d1176 0x2400081bb0a5e 0x1400380110006) (w 0xe007801717ae 0x61c015851b161d 0x2c402f806f0156 0x14bc4af806d0136)) (q (w 0x1c047808d03d6 0x2c001801a8017 0x24091800f002e 0x1b1c00e40038022) (w 0x3600a80030017 0x263c00486d10001 0xc006899b0046 0x14a4000c005000e)))) (q (w 0x14ac005899a8007 0x600a80010006 0x2cd4396809900c9 0x401689b3135a) (w 0x2a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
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
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h36 h42 h56 h59 h64 h108
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2728370 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3668,(R u1 Z6 1),(R u1 Z6 1)⟩,Z927,Z1639,(R Z2642 u123 123)⟩,⟨⟨Z305,Z3916,Z305,Z305⟩,(R u85 Z1109 85),(R u101 Z1894 101),Z2856⟩,⟨⟨Z521,(R Z4009 u56 56),Z521,Z521⟩,Z1335,(R u108 Z2144 108),Z3205⟩,⟨⟨Z749,Z4098,Z749,Z749⟩,Z1518,Z2376,Z3425⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3755,(R u65 Z62 65),(R u65 Z62 65)⟩,Z979,Z1712,Z2681⟩,⟨⟨Z395,Z3940,Z395,Z395⟩,(R u85 Z1167 85),(R u101 Z1934 101),(R u121 Z2939 121)⟩,⟨⟨Z560,Z4033,Z560,Z560⟩,(R Z1391 u123 123),(R u108 Z2254 108),(R Z3262 u123 123)⟩,⟨⟨Z782,(R Z4114 u42 42),Z782,Z782⟩,Z1542,Z2415,Z3498⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3830,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1020,Z1798,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u65 Z450 65),Z3962,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1214,(R u101 Z1997 101),(R u121 Z2982 121)⟩,⟨⟨Z651,Z4059,Z651,Z651⟩,Z1436,(R u108 Z2274 108),Z3306⟩,⟨⟨Z805,Z4130,Z805,Z805⟩,Z1563,(R (R Z2460 u44 44) u64 64),Z3547⟩⟩,⟨⟨⟨Z180,Z3881,Z180,Z180⟩,(R u85 Z1060 85),(R u108 Z1858 108),Z2802⟩,⟨⟨Z499,Z3986,Z499,Z499⟩,Z1234,Z2051,(R u121 Z3137 121)⟩,⟨⟨Z709,Z4077,Z709,Z709⟩,(R u85 Z1488 85),Z2345,Z3327⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4152,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1592,Z2574,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3691,(R u65 Z22 65),(R u65 Z22 65)⟩,Z934,Z1653,Z2647⟩,⟨⟨Z331,Z3921,Z331,Z331⟩,Z1129,(R u101 Z1901 101),Z2888⟩,⟨⟨Z544,Z4013,Z544,Z544⟩,Z1339,(R u108 Z2156 108),Z3209⟩,⟨⟨Z761,Z4102,Z761,Z761⟩,Z1525,Z2383,Z3434⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3762,(R u65 Z67 65),(R u65 Z67 65)⟩,Z985,Z1751,Z2685⟩,⟨⟨Z403,Z3945,Z403,Z403⟩,Z1180,(R u101 Z1939 101),(R u121 Z2943 121)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4041,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1422,(R u108 Z2260 108),Z3293⟩,⟨⟨Z786,(R Z4118 u42 42),Z786,Z786⟩,Z1546,Z2420,Z3509⟩⟩,⟨⟨⟨Z139,Z3860,Z139,Z139⟩,Z1030,Z1808,Z2771⟩,⟨⟨Z462,Z3968,Z462,Z462⟩,Z1218,Z2011,(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨Z681,Z4063,Z681,Z681⟩,Z1445,(R u101 Z2304 101),Z3312⟩,⟨⟨Z811,Z4134,Z811,Z811⟩,Z1578,Z2475,Z3568⟩⟩,⟨⟨⟨Z192,Z3897,Z192,Z192⟩,(R u85 Z1069 85),(R u37 Z1873 37),(R Z2827 u56 56)⟩,⟨⟨Z504,Z3992,Z504,Z504⟩,(R u121 Z1274 121),Z2055,(R u121 Z3150 121)⟩,⟨⟨Z717,(R Z4081 u42 42),Z717,Z717⟩,Z1500,Z2361,Z3337⟩,⟨⟨Z883,Z4156,Z883,Z883⟩,Z1598,Z2589,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3716,(R u65 Z27 65),(R u65 Z27 65)⟩,Z945,Z1657,Z2662⟩,⟨⟨Z336,(R Z3929 u42 42),Z336,Z336⟩,(R u21 Z1133 21),(R u37 Z1907 37),Z2908⟩,⟨⟨Z548,(R Z4022 u36 36),Z548,Z548⟩,(R (R Z1362 u25 25) u28 28),(R (R Z2192 u41 41) u44 44),Z3239⟩,⟨⟨Z772,(R Z4106 u36 36),Z772,Z772⟩,Z1532,Z2388,Z3446⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3784,(R u65 Z71 65),(R u65 Z71 65)⟩,Z995,Z1755,Z2691⟩,⟨⟨(R u1 Z408 1),(R Z3950 u42 42),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1190,(R u37 Z1959 37),(R u121 Z2974 121)⟩,⟨⟨Z612,Z4050,Z612,Z612⟩,Z1426,(R u108 Z2264 108),Z3297⟩,⟨⟨Z791,(R Z4122 u42 42),Z791,Z791⟩,Z1550,Z2427,Z3519⟩⟩,⟨⟨⟨Z152,Z3866,Z152,Z152⟩,Z1040,Z1814,Z2791⟩,⟨⟨(R Z484 u42 42),Z3972,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1222,Z2043,(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z691,(R Z4067 u36 36),Z691,Z691⟩,(R u21 Z1455 21),(R u101 Z2320 101),Z3317⟩,⟨⟨Z817,Z4139,Z817,Z817⟩,Z1583,(R u121 Z2516 121),Z3579⟩⟩,⟨⟨⟨Z284,Z3904,Z284,Z284⟩,(R u21 Z1078 21),(R u37 Z1879 37),Z2840⟩,⟨⟨Z512,(R Z3996 u42 42),Z512,Z512⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2060,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z721,Z4086,Z721,Z721⟩,Z1507,Z2367,Z3382⟩,⟨⟨Z899,Z4160,Z899,Z899⟩,Z1606,Z2593,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3746,(R u1 Z37 1),(R u1 Z37 1)⟩,Z969,(R u101 (R u65 Z1692 65) 101),Z2677⟩,⟨⟨Z371,Z3935,Z371,Z371⟩,(R u85 Z1157 85),(R u37 Z1911 37),(R u121 Z2931 121)⟩,⟨⟨Z555,Z4026,Z555,Z555⟩,Z1375,(R u108 Z2250 108),Z3257⟩,⟨⟨Z776,(R (R Z4110 u36 36) u56 56),Z776,Z776⟩,Z1538,Z2408,Z3462⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3816,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1013 u28 28),Z1760,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u65 Z440 65),(R Z3957 u56 56),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1199,(R u101 Z1985 101),(R u121 Z2978 121)⟩,⟨⟨Z645,(R Z4054 u42 42),Z645,Z645⟩,Z1431,(R u108 Z2269 108),Z3302⟩,⟨⟨Z795,Z4126,Z795,Z795⟩,Z1556,Z2437,Z3525⟩⟩,⟨⟨⟨Z173,Z3876,Z173,Z173⟩,(R u21 Z1049 21),(R u108 Z1849 108),Z2795⟩,⟨⟨Z495,Z3978,Z495,Z495⟩,Z1227,Z2047,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z697,Z4073,Z697,Z697⟩,(R u85 Z1481 85),Z2332,Z3322⟩,⟨⟨Z826,Z4146,Z826,Z826⟩,Z1587,(R (R Z2562 u49 49) u58 58),Z3603⟩⟩,⟨⟨⟨Z291,Z3908,Z291,Z291⟩,(R u85 Z1104 85),(R u101 Z1889 101),Z2850⟩,⟨⟨Z517,Z4001,Z517,Z517⟩,Z1325,(R u121 Z2102 121),Z3187⟩,⟨⟨Z745,Z4092,Z745,Z745⟩,Z1513,Z2372,Z3399⟩,⟨⟨Z923,(R Z4164 u56 56),Z923,Z923⟩,(R (R Z1632 u28 28) u64 64),Z2630,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3670,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z929,Z1643,(R Z2644 u123 123)⟩,⟨⟨(R Z322 u5 5),Z3917,(R Z322 u5 5),(R Z322 u5 5)⟩,(R u85 Z1111 85),(R u101 Z1895 101),Z2858⟩,⟨⟨Z522,(R Z4010 u56 56),Z522,Z522⟩,Z1336,(R u108 Z2147 108),Z3206⟩,⟨⟨Z751,Z4099,Z751,Z751⟩,Z1519,Z2377,Z3427⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,(R u65 Z63 65),(R u65 Z63 65)⟩,Z980,(R (R Z1734 u36 36) u42 42),Z2682⟩,⟨⟨Z400,Z3941,Z400,Z400⟩,(R u85 Z1168 85),(R u101 Z1936 101),(R u121 Z2940 121)⟩,⟨⟨Z565,(R Z4038 u36 36),Z565,Z565⟩,(R Z1392 u123 123),(R u108 Z2255 108),(R Z3263 u123 123)⟩,⟨⟨Z783,(R Z4115 u42 42),Z783,Z783⟩,Z1543,Z2416,Z3500⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3854,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1023,Z1799,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z455,Z3965,Z455,Z455⟩,Z1215,(R u101 Z1998 101),(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨(R Z669 u69 69),Z4060,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1438,(R u108 Z2275 108),Z3307⟩,⟨⟨Z806,Z4131,Z806,Z806⟩,Z1571,(R (R Z2461 u44 44) u64 64),Z3550⟩⟩,⟨⟨⟨Z185,Z3886,Z185,Z185⟩,(R u85 Z1062 85),(R u108 Z1859 108),Z2803⟩,⟨⟨Z501,Z3987,Z501,Z501⟩,(R u121 Z1265 121),Z2052,(R u121 Z3138 121)⟩,⟨⟨Z710,Z4078,Z710,Z710⟩,(R u85 Z1490 85),(R Z2354 u42 42),Z3328⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4153,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1595,Z2580,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3692,(R u65 Z23 65),(R u65 Z23 65)⟩,Z936,Z1654,Z2649⟩,⟨⟨Z332,Z3924,Z332,Z332⟩,(R u21 Z1130 21),(R u101 (R Z1904 u69 69) 101),Z2896⟩,⟨⟨Z545,Z4014,Z545,Z545⟩,Z1340,Z2168,Z3210⟩,⟨⟨Z764,(R (R Z4103 u36 36) u42 42),Z764,Z764⟩,Z1527,Z2385,Z3436⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,(R u65 Z68 65),(R u65 Z68 65)⟩,Z988,Z1752,Z2686⟩,⟨⟨Z404,Z3946,Z404,Z404⟩,Z1182,(R u101 Z1941 101),(R u121 Z2944 121)⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z4046 u56 56),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1423,(R u108 Z2261 108),Z3294⟩,⟨⟨Z787,(R Z4119 u42 42),Z787,Z787⟩,Z1547,Z2424,Z3512⟩⟩,⟨⟨⟨Z141,Z3861,Z141,Z141⟩,Z1036,Z1810,(R Z2776 u56 56)⟩,⟨⟨Z470,(R Z3969 u36 36),Z470,Z470⟩,Z1219,Z2020,(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨Z688,Z4064,Z688,Z688⟩,Z1446,(R u101 Z2310 101),Z3313⟩,⟨⟨Z812,Z4136,Z812,Z812⟩,Z1579,(R u108 Z2478 108),Z3569⟩⟩,⟨⟨⟨Z193,Z3899,Z193,Z193⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1874 37),Z2837⟩,⟨⟨Z505,(R Z3993 u36 36),Z505,Z505⟩,(R u121 Z1277 121),Z2056,Z3155⟩,⟨⟨Z718,(R Z4082 u42 42),Z718,Z718⟩,Z1501,Z2362,Z3339⟩,⟨⟨Z894,Z4157,Z894,Z894⟩,Z1599,Z2590,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3718,(R u65 Z31 65),(R u65 Z31 65)⟩,Z962,Z1658,Z2674⟩,⟨⟨Z343,Z3930,Z343,Z343⟩,(R u21 Z1140 21),(R u37 Z1908 37),Z2909⟩,⟨⟨Z550,(R Z4023 u42 42),Z550,Z550⟩,Z1369,(R u108 Z2201 108),Z3246⟩,⟨⟨Z773,(R Z4107 u36 36),Z773,Z773⟩,Z1533,Z2389,Z3456⟩⟩,⟨⟨⟨Z87,Z3810,Z87,Z87⟩,Z1001,Z1756,Z2692⟩,⟨⟨(R u1 Z411 1),Z3951,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1193,(R u37 Z1960 37),(R u121 Z2975 121)⟩,⟨⟨Z618,Z4051,Z618,Z618⟩,Z1427,(R u108 Z2265 108),Z3298⟩,⟨⟨Z792,(R Z4123 u42 42),Z792,Z792⟩,Z1551,Z2428,Z3521⟩⟩,⟨⟨⟨Z155,Z3868,Z155,Z155⟩,Z1041,Z1815,Z2792⟩,⟨⟨Z488,Z3974,Z488,Z488⟩,Z1223,Z2044,(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨Z692,(R Z4068 u42 42),Z692,Z692⟩,(R u21 Z1461 21),(R u101 Z2322 101),Z3318⟩,⟨⟨Z818,Z4140,Z818,Z818⟩,Z1584,Z2537,Z3598⟩⟩,⟨⟨⟨Z287,Z3905,Z287,Z287⟩,(R u21 Z1080 21),(R u37 Z1880 37),Z2841⟩,⟨⟨Z513,Z3997,Z513,Z513⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),(R u121 Z2093 121),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z723,Z4087,Z723,Z723⟩,Z1510,Z2368,Z3384⟩,⟨⟨Z906,Z4161,Z906,Z906⟩,(R Z1627 u28 28),Z2594,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3747,(R u1 Z40 1),(R u1 Z40 1)⟩,Z970,(R u101 (R u65 Z1698 65) 101),Z2678⟩,⟨⟨Z372,(R Z3936 u56 56),Z372,Z372⟩,(R u85 Z1158 85),(R u37 Z1913 37),(R u121 Z2932 121)⟩,⟨⟨Z556,Z4027,Z556,Z556⟩,Z1384,(R u108 Z2251 108),(R Z3258 u123 123)⟩,⟨⟨Z777,(R Z4111 u36 36),Z777,Z777⟩,Z1539,Z2411,Z3463⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3817,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1014 u28 28),Z1761,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u65 Z441 65),Z3958,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1205 u56 56),(R u101 Z1986 101),(R u121 Z2979 121)⟩,⟨⟨Z647,Z4055,Z647,Z647⟩,Z1432,(R u108 Z2270 108),Z3303⟩,⟨⟨Z796,Z4127,Z796,Z796⟩,Z1558,Z2439,Z3539⟩⟩,⟨⟨⟨Z174,Z3878,Z174,Z174⟩,(R u21 Z1050 21),(R u108 Z1852 108),Z2796⟩,⟨⟨Z496,Z3979,Z496,Z496⟩,Z1228,Z2048,(R u108 Z3097 108)⟩,⟨⟨Z702,Z4074,Z702,Z702⟩,(R u85 Z1482 85),Z2333,Z3323⟩,⟨⟨Z830,Z4147,Z830,Z830⟩,Z1588,(R (R Z2563 u49 49) u58 58),Z3606⟩⟩,⟨⟨⟨Z293,Z3909,Z293,Z293⟩,(R u85 Z1106 85),(R u101 Z1890 101),Z2851⟩,⟨⟨Z518,Z4004,Z518,Z518⟩,Z1326,(R u121 Z2106 121),Z3188⟩,⟨⟨Z746,(R Z4095 u56 56),Z746,Z746⟩,Z1514,Z2373,Z3412⟩,⟨⟨Z924,Z4165,Z924,Z924⟩,Z1635,Z2636,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3689,(R u65 Z19 65),(R u65 Z19 65)⟩,Z930,Z1646,(R Z2645 u123 123)⟩,⟨⟨(R Z323 u5 5),Z3918,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1112 85),(R u101 Z1896 101),Z2886⟩,⟨⟨Z538,Z4011,Z538,Z538⟩,Z1337,Z2152,Z3207⟩,⟨⟨Z756,Z4100,Z756,Z756⟩,Z1520,Z2379,Z3432⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3758,(R u65 Z64 65),(R u65 Z64 65)⟩,Z982,Z1749,Z2683⟩,⟨⟨Z401,Z3942,Z401,Z401⟩,(R u85 Z1170 85),(R u101 Z1937 101),(R u121 Z2941 121)⟩,⟨⟨Z567,(R Z4039 u42 42),Z567,Z567⟩,(R Z1393 u123 123),(R u108 Z2257 108),Z3291⟩,⟨⟨Z784,(R Z4116 u42 42),Z784,Z784⟩,Z1544,Z2417,Z3503⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3858,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1026,Z1800,Z2753⟩,⟨⟨Z459,Z3966,Z459,Z459⟩,Z1216,(R u101 Z2000 101),(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨(R Z670 u69 69),(R Z4061 u56 56),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1441,(R u37 Z2278 37),Z3308⟩,⟨⟨Z807,Z4132,Z807,Z807⟩,Z1575,(R u108 Z2462 108),Z3564⟩⟩,⟨⟨⟨Z186,Z3895,Z186,Z186⟩,(R u85 Z1064 85),(R u108 Z1862 108),Z2804⟩,⟨⟨Z502,Z3988,Z502,Z502⟩,(R u121 Z1268 121),Z2053,(R u121 Z3143 121)⟩,⟨⟨Z713,(R Z4079 u36 36),Z713,Z713⟩,(R u85 Z1493 85),Z2356,Z3331⟩,⟨⟨(R u85 (R u65 Z873 65) 85),(R Z4154 u56 56),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1596,Z2586,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3694,(R u65 Z25 65),(R u65 Z25 65)⟩,Z941,Z1655,Z2651⟩,⟨⟨Z334,Z3927,Z334,Z334⟩,(R u21 Z1131 21),Z1905,Z2906⟩,⟨⟨Z546,Z4015,Z546,Z546⟩,Z1341,Z2170,Z3211⟩,⟨⟨Z765,(R Z4104 u36 36),Z765,Z765⟩,Z1529,Z2386,Z3437⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3764,(R u65 Z69 65),(R u65 Z69 65)⟩,Z989,Z1753,Z2689⟩,⟨⟨Z405,Z3948,Z405,Z405⟩,Z1187,Z1957,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨(R u108 Z595 108),Z4047,(R u108 Z595 108),(R u108 Z595 108)⟩,Z1424,(R u108 Z2262 108),Z3295⟩,⟨⟨Z789,(R (R Z4120 u42 42) u56 56),Z789,Z789⟩,Z1548,Z2425,Z3515⟩⟩,⟨⟨⟨Z146,Z3863,Z146,Z146⟩,Z1037,Z1811,(R Z2777 u56 56)⟩,⟨⟨Z471,(R Z3970 u42 42),Z471,Z471⟩,Z1220,Z2026,(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨Z689,Z4065,Z689,Z689⟩,Z1447,(R u101 Z2311 101),Z3315⟩,⟨⟨Z814,(R Z4137 u56 56),Z814,Z814⟩,Z1580,(R u108 Z2479 108),Z3570⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3902,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1076,(R u37 Z1875 37),Z2838⟩,⟨⟨Z506,(R Z3994 u36 36),Z506,Z506⟩,Z1288,Z2057,Z3158⟩,⟨⟨Z719,Z4083,Z719,Z719⟩,Z1503,Z2365,Z3373⟩,⟨⟨Z896,Z4158,Z896,Z896⟩,Z1600,Z2591,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3724,(R u65 Z32 65),(R u65 Z32 65)⟩,Z967,(R u37 (R u1 Z1666 1) 37),Z2675⟩,⟨⟨Z346,Z3931,Z346,Z346⟩,Z1154,(R u37 Z1909 37),Z2910⟩,⟨⟨Z551,Z4024,Z551,Z551⟩,Z1372,(R u108 Z2205 108),Z3247⟩,⟨⟨Z774,(R Z4108 u36 36),Z774,Z774⟩,Z1536,Z2391,Z3458⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3811,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1010 u28 28),Z1757,Z2698⟩,⟨⟨(R u1 Z417 1),Z3952,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1194,(R u37 Z1962 37),(R u121 Z2976 121)⟩,⟨⟨(R Z643 u5 5),Z4052,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1429,(R u108 Z2266 108),Z3299⟩,⟨⟨Z793,Z4124,Z793,Z793⟩,Z1552,Z2430,Z3522⟩⟩,⟨⟨⟨Z158,Z3874,Z158,Z158⟩,(R u21 Z1044 21),Z1817,Z2793⟩,⟨⟨Z491,Z3975,Z491,Z491⟩,Z1224,Z2045,(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨Z693,Z4069,Z693,Z693⟩,(R u85 Z1475 85),Z2325,Z3319⟩,⟨⟨Z820,Z4141,Z820,Z820⟩,Z1585,Z2541,Z3599⟩⟩,⟨⟨⟨Z288,(R Z3906 u36 36),Z288,Z288⟩,(R u21 Z1085 21),(R u37 Z1882 37),Z2842⟩,⟨⟨Z515,Z3998,Z515,Z515⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),(R u121 Z2096 121),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z724,Z4089,Z724,Z724⟩,Z1511,Z2370,Z3385⟩,⟨⟨Z920,(R Z4162 u56 56),Z920,Z920⟩,(R (R Z1629 u28 28) u64 64),(R Z2617 u49 49),Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3750,(R u1 Z43 1),(R u1 Z43 1)⟩,Z971,(R u101 (R u65 Z1703 65) 101),Z2679⟩,⟨⟨Z374,Z3937,Z374,Z374⟩,(R u85 Z1159 85),(R u101 Z1932 101),(R u121 Z2933 121)⟩,⟨⟨Z557,(R Z4030 u56 56),Z557,Z557⟩,(R Z1389 u123 123),(R u108 Z2252 108),(R Z3259 u123 123)⟩,⟨⟨Z780,(R Z4112 u36 36),Z780,Z780⟩,Z1540,Z2412,Z3467⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3818,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1015 u28 28),Z1765,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u65 Z443 65),Z3959,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1206 u56 56),(R u101 Z1995 101),(R u121 Z2980 121)⟩,⟨⟨Z648,Z4056,Z648,Z648⟩,Z1433,(R u108 Z2271 108),Z3304⟩,⟨⟨Z797,Z4128,Z797,Z797⟩,Z1561,(R (R Z2456 u44 44) u64 64),Z3545⟩⟩,⟨⟨⟨Z177,Z3879,Z177,Z177⟩,(R u21 Z1052 21),(R u108 Z1853 108),Z2797⟩,⟨⟨Z497,Z3980,Z497,Z497⟩,Z1230,Z2049,(R Z3100 u123 123)⟩,⟨⟨Z705,(R Z4075 u56 56),Z705,Z705⟩,(R u85 Z1484 85),Z2343,Z3324⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4150 u56 56),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1589,(R (R Z2565 u49 49) u58 58),Z3608⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z3914 u56 56),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1107 85),(R u101 Z1891 101),Z2852⟩,⟨⟨Z519,Z4006,Z519,Z519⟩,Z1328,(R u121 Z2109 121),Z3193⟩,⟨⟨Z747,(R Z4096 u56 56),Z747,Z747⟩,Z1515,Z2374,Z3417⟩,⟨⟨Z925,Z4166,Z925,Z925⟩,Z1637,Z2639,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3690,(R u65 Z21 65),(R u65 Z21 65)⟩,Z932,Z1649,(R Z2646 u123 123)⟩,⟨⟨(R Z326 u5 5),Z3919,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1128,(R u101 Z1898 101),Z2887⟩,⟨⟨Z541,Z4012,Z541,Z541⟩,Z1338,(R u108 Z2154 108),Z3208⟩,⟨⟨Z757,Z4101,Z757,Z757⟩,Z1521,Z2382,Z3433⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,(R u65 Z65 65),(R u65 Z65 65)⟩,Z983,Z1750,Z2684⟩,⟨⟨Z402,Z3944,Z402,Z402⟩,(R u85 Z1171 85),(R u101 Z1938 101),(R u121 Z2942 121)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4040,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1421,(R u108 Z2258 108),Z3292⟩,⟨⟨Z785,(R Z4117 u42 42),Z785,Z785⟩,Z1545,Z2418,Z3506⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3859,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1029,Z1801,Z2770⟩,⟨⟨Z460,Z3967,Z460,Z460⟩,Z1217,Z2009,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z671,Z4062,Z671,Z671⟩,Z1444,(R u37 Z2291 37),Z3310⟩,⟨⟨Z808,Z4133,Z808,Z808⟩,Z1576,(R u108 Z2473 108),Z3566⟩⟩,⟨⟨⟨Z191,Z3896,Z191,Z191⟩,(R u85 Z1066 85),Z1867,Z2806⟩,⟨⟨Z503,Z3991,Z503,Z503⟩,(R u121 Z1271 121),Z2054,(R u121 Z3144 121)⟩,⟨⟨Z714,(R Z4080 u36 36),Z714,Z714⟩,Z1496,Z2359,Z3335⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4155 u56 56),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1597,Z2588,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3696,(R u65 Z26 65),(R u65 Z26 65)⟩,Z944,Z1656,Z2656⟩,⟨⟨Z335,(R Z3928 u36 36),Z335,Z335⟩,(R u21 Z1132 21),(R u37 Z1906 37),Z2907⟩,⟨⟨Z547,Z4016,Z547,Z547⟩,Z1358,(R u59 Z2189 59),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z767,(R Z4105 u36 36),Z767,Z767⟩,Z1530,Z2387,Z3439⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3776,(R u65 Z70 65),(R u65 Z70 65)⟩,Z992,Z1754,Z2690⟩,⟨⟨Z406,(R Z3949 u36 36),Z406,Z406⟩,Z1188,Z1958,(R u121 Z2973 121)⟩,⟨⟨(R u108 Z598 108),Z4049,(R u108 Z598 108),(R u108 Z598 108)⟩,Z1425,(R u108 Z2263 108),Z3296⟩,⟨⟨Z790,(R Z4121 u42 42),Z790,Z790⟩,Z1549,Z2426,Z3517⟩⟩,⟨⟨⟨Z149,Z3864,Z149,Z149⟩,Z1039,Z1813,Z2790⟩,⟨⟨Z473,Z3971,Z473,Z473⟩,Z1221,(R (R Z2034 u36 36) u56 56),(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨Z690,Z4066,Z690,Z690⟩,(R u21 Z1449 21),(R u101 Z2313 101),Z3316⟩,⟨⟨Z815,Z4138,Z815,Z815⟩,Z1582,Z2485,Z3575⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3903,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1077 21),(R u37 Z1876 37),Z2839⟩,⟨⟨Z507,(R Z3995 u42 42),Z507,Z507⟩,(R (R Z1309 u25 25) u28 28),Z2059,Z3178⟩,⟨⟨Z720,Z4084,Z720,Z720⟩,Z1504,Z2366,Z3380⟩,⟨⟨Z898,Z4159,Z898,Z898⟩,Z1603,Z2592,Z3632⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3745,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z968,(R u37 (R u1 Z1672 1) 37),Z2676⟩,⟨⟨(R Z352 u69 69),Z3933,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1156 85),(R u37 Z1910 37),Z2911⟩,⟨⟨Z554,Z4025,Z554,Z554⟩,Z1373,(R Z2222 u123 123),Z3252⟩,⟨⟨Z775,(R Z4109 u36 36),Z775,Z775⟩,Z1537,Z2392,Z3460⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3813,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1011 u28 28),Z1758,Z2699⟩,⟨⟨(R u65 Z434 65),Z3955,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1196,(R u37 Z1973 37),(R u121 Z2977 121)⟩,⟨⟨(R Z644 u5 5),(R Z4053 u36 36),(R Z644 u5 5),(R Z644 u5 5)⟩,Z1430,(R u108 Z2267 108),Z3301⟩,⟨⟨Z794,Z4125,Z794,Z794⟩,Z1553,Z2435,Z3524⟩⟩,⟨⟨⟨Z172,Z3875,Z172,Z172⟩,(R u21 Z1046 21),(R u108 Z1846 108),Z2794⟩,⟨⟨Z492,(R Z3977 u56 56),Z492,Z492⟩,Z1226,Z2046,Z3052⟩,⟨⟨Z694,Z4070,Z694,Z694⟩,(R u85 Z1478 85),Z2329,Z3321⟩,⟨⟨Z825,Z4145,Z825,Z825⟩,Z1586,Z2554,Z3602⟩⟩,⟨⟨⟨Z290,(R Z3907 u42 42),Z290,Z290⟩,(R u85 Z1103 85),(R u37 (R Z1888 u5 5) 37),Z2849⟩,⟨⟨Z516,Z4000,Z516,Z516⟩,(R (R Z1314 u28 28) u58 58),(R u121 Z2100 121),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z743,Z4090,Z743,Z743⟩,Z1512,Z2371,Z3386⟩,⟨⟨Z922,(R Z4163 u56 56),Z922,Z922⟩,(R (R Z1631 u28 28) u64 64),Z2627,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3752,(R u1 Z44 1),(R u1 Z44 1)⟩,Z972,(R u101 (R u65 Z1704 65) 101),Z2680⟩,⟨⟨Z375,Z3939,Z375,Z375⟩,(R u85 Z1166 85),(R u101 Z1933 101),(R u121 Z2934 121)⟩,⟨⟨Z558,Z4031,Z558,Z558⟩,(R Z1390 u123 123),(R u108 Z2253 108),(R Z3260 u123 123)⟩,⟨⟨Z781,(R Z4113 u36 36),Z781,Z781⟩,Z1541,Z2414,Z3491⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1017,Z1797,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u65 Z447 65),Z3960,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1213,(R u101 Z1996 101),(R u121 Z2981 121)⟩,⟨⟨Z650,Z4058,Z650,Z650⟩,Z1435,(R u108 Z2273 108),Z3305⟩,⟨⟨Z804,(R Z4129 u56 56),Z804,Z804⟩,Z1562,(R (R Z2458 u44 44) u64 64),Z3546⟩⟩,⟨⟨⟨Z178,Z3880,Z178,Z178⟩,(R u21 (R Z1059 u5 5) 21),(R u108 Z1855 108),Z2801⟩,⟨⟨Z498,Z3984,Z498,Z498⟩,Z1233,Z2050,(R u121 Z3132 121)⟩,⟨⟨Z706,Z4076,Z706,Z706⟩,(R u85 Z1487 85),Z2344,Z3325⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4151,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1591,(R Z2567 u58 58),Z3609⟩⟩,⟨⟨⟨Z300,Z3915,Z300,Z300⟩,(R u85 Z1108 85),(R u101 Z1892 101),Z2855⟩,⟨⟨Z520,Z4008,Z520,Z520⟩,Z1329,Z2112,Z3198⟩,⟨⟨Z748,Z4097,Z748,Z748⟩,Z1516,Z2375,Z3424⟩,⟨⟨Z926,Z4167,Z926,Z926⟩,Z1638,(R Z2641 u123 123),Z3666⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
